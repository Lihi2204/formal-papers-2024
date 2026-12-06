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

public import Papers.arxiv_2403_07123.Defs
public import Papers.arxiv_2403_07123.HalfArgStieltjes
public import Papers.arxiv_2403_07123.HarmonicZetaAnalytic
public import Papers.arxiv_2403_07123.HurwitzZetaPos
public import Papers.arxiv_2403_07123.LaurentValues
public import Papers.arxiv_2403_07123.LimitAsymptotics
public import Papers.arxiv_2403_07123.OddZetaAndSums

import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.RamanujanSoldner
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Papers.arxiv_2403_07123.HankelContinuation

/-!
# Errata Counterexamples on Canonical Carriers (`arXiv:2403.07123`, Errata 1–5 & 7)

Compiling, `sorry`-free counterexamples on the paper's genuine canonical carriers establishing
documented discrepancies in `C_H_Zeta.tex`:

1. **Corollary `ghm` (`C_H_Zeta.tex`:942, 945)**: `ghmPrinted` formalizes the printed formula
   (product instead of difference at L942; `(-1)^{m-v}` instead of `(-1)^v` at L945). We prove
   `-Real.eulerMascheroniConstant ≤ (stieltjesConst 1 1).re`, yielding `ghmPrinted 0 ≠ gammaH 0 1`
   (L942) and `ghmL942Fixed 1 ≠ gammaH 1 1` (isolating L945 at `m = 1`).
2. **Corollary `ghm1b2-1` / Eq. `(ev2a)` (`C_H_Zeta.tex`:1408)**: `ghm1b2Printed 1 n ≠ gammaH 1
   (1 / 2)` for every `n ≠ 1` (e.g. `n = 0`), caused by the stray `n` in `\frac{\ln 2}{n + 2}`.
3. **Eqs. `(8a)`, `(8b)`, and Intro table `\gamma_{H^-}(0)` (`C_H_Zeta.tex`:520, 1543, 1586)**:
   missing factor `\log 2` gives `eq8aPrinted 0 ≠ gammaH 0 (1 / 2)` and
   `eq8bPrinted 0 ≠ gammaHMinus 0`, while `45 / 100 < (gammaHMinus 0).re` disproves the tabulated
   approximation `+0.42762775101889...`.
4. **Corollary `cor0` & factorial sum (`C_H_Zeta.tex`:1761, 1781, 1816)**:
   `paramEulerSumPP 0 0 (1 / 2) = 1 / 2 ≠ 1` (with `hurwitzZetaPos (1 / 2) 0 = 0 ≠ 1 / 2`) and
   `∑' n, dCoeff n / n! = γ - 1 / 2 ≠ γ`.
5. **Lemma `lemAnk` intermediate steps (`C_H_Zeta.tex`:1214–1216, 1228, 1244–1245)**: at
   `k = 2, N = 1`, the printed sums equal `1 / 2` whereas the true partial sum is `3 / 2`, and the
   asymptotic at L1244–1245 (`(3 - k)/(2k) \log N`) cannot hold to `O(N⁻¹)` at `k = 2` for any
   additive constant `c`.
7. **Lemma `lem3` Taylor-series domain (`C_H_Zeta.tex`:1268–1281)**: `lem3` asserts the Taylor
   series of `f(s, k)` around `s = 1` for `Re(s) > 0`, whereas at `s = 3` (`Re(3) > 0`) and
   `k = 1` the series is not summable (`erratum7_lem3_series_not_summable`,
   `erratum7_lem3_not_hasSum`).

See `Papers.arxiv-2403.07123.ErrataRemarkCounterexample` for Erratum 6.
-/

public section

open Complex Real Filter MeasureTheory Finset
open scoped Topology

namespace Papers.arxiv_2403_07123

/-! ### 1. Erratum 1: Corollary `ghm` (`C_H_Zeta.tex`:942, 945) -/

/-- Exact printed right-hand side of Corollary `ghm` (`C_H_Zeta.tex`:941–946). -/
noncomputable def ghmPrinted (m : ℕ) : ℂ :=
  (-1 : ℂ) ^ m * iteratedDeriv m riemannZeta 2 +
    stieltjesConst (m + 1) 1 *
      ((-1 : ℂ) ^ m * Complex.polygamma (m + 1) 1 / ((m : ℂ) + 1)) +
    (-1 : ℂ) ^ m * ∑ v ∈ Finset.range (m + 1),
      (m.choose v : ℂ) * (invGammaDerivAtOne (m - v) * zetaAI v 1 -
        (-1 : ℂ) ^ (m - v) * Complex.polygamma (m - v) 1 * stieltjesConst v 1)

/-- Version of Corollary `ghm` with L942 repaired to a difference while preserving the L945 sign
$(-1)^{m-v}$ in place of $(-1)^v$. -/
noncomputable def ghmL942Fixed (m : ℕ) : ℂ :=
  (-1 : ℂ) ^ m * iteratedDeriv m riemannZeta 2 + stieltjesConst (m + 1) 1 -
    (-1 : ℂ) ^ m * Complex.polygamma (m + 1) 1 / ((m : ℂ) + 1) +
    (-1 : ℂ) ^ m * ∑ v ∈ Finset.range (m + 1),
      (m.choose v : ℂ) * (invGammaDerivAtOne (m - v) * zetaAI v 1 -
        (-1 : ℂ) ^ (m - v) * Complex.polygamma (m - v) 1 * stieltjesConst v 1)

private lemma zetaTerm_le_one (n : ℕ) {s : ℝ} (hs : 1 < s) :
    ZetaAsymptotics.term (n + 1) s ≤ ZetaAsymptotics.term (n + 1) 1 := by
  rw [ZetaAsymptotics.term, ZetaAsymptotics.term,
    intervalIntegral.integral_of_le (by linarith : ((n + 1 : ℕ) : ℝ) ≤ (n + 1 : ℕ) + 1),
    intervalIntegral.integral_of_le (by linarith : ((n + 1 : ℕ) : ℝ) ≤ (n + 1 : ℕ) + 1)]
  refine setIntegral_mono_on (ZetaAsymptotics.term_welldef n.succ_pos (zero_lt_one.trans hs)).1
    (ZetaAsymptotics.term_welldef n.succ_pos zero_lt_one).1 measurableSet_Ioc fun x hx ↦ ?_
  have hx1 : 1 ≤ x := le_trans (by exact_mod_cast (by omega : 1 ≤ n + 1)) hx.1.le
  have hnum : 0 ≤ x - ((n + 1 : ℕ) : ℝ) := sub_nonneg.mpr hx.1.le
  have hden : x ^ (1 + 1 : ℝ) ≤ x ^ (s + 1) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  exact div_le_div_of_nonneg_left hnum (Real.rpow_pos_of_pos (zero_lt_one.trans_le hx1) _) hden

private lemma summable_zetaTerm {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ ↦ ZetaAsymptotics.term (n + 1) s) :=
  ZetaAsymptotics.term_tsum_one.summable.of_nonneg_of_le
    (fun n ↦ ZetaAsymptotics.term_nonneg (n + 1) s)
    (fun n ↦ zetaTerm_le_one n hs)

private lemma zetaTerm_one_sub_le (n : ℕ) {s : ℝ} (hs : 1 < s) :
    ZetaAsymptotics.term (n + 1) 1 - ZetaAsymptotics.term (n + 1) s ≤
      (s - 1) * (-(Real.log (((n + 2 : ℕ) : ℝ)) + 1) / ((n + 2 : ℕ) : ℝ) -
        (-(Real.log (((n + 1 : ℕ) : ℝ)) + 1) / ((n + 1 : ℕ) : ℝ))) := by
  let a : ℝ := ((n + 1 : ℕ) : ℝ)
  have ha1 : 1 ≤ a := by dsimp only [a]; exact_mod_cast Nat.succ_pos n
  have hab : a ≤ a + 1 := by linarith
  have hi1 : IntervalIntegrable (fun x : ℝ ↦ (x - a) / x ^ (1 + 1 : ℝ)) volume a (a + 1) := by
    simpa [a] using ZetaAsymptotics.term_welldef (n := n + 1) n.succ_pos zero_lt_one
  have his : IntervalIntegrable (fun x : ℝ ↦ (x - a) / x ^ (s + 1)) volume a (a + 1) := by
    simpa [a] using
      ZetaAsymptotics.term_welldef (n := n + 1) n.succ_pos (zero_lt_one.trans hs)
  have hlog_int : IntervalIntegrable (fun x : ℝ ↦ Real.log x / x ^ 2) volume a (a + 1) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    exact (Real.continuousOn_log.mono fun x (hx : x ∈ Set.Icc a (a + 1)) ↦
      (zero_lt_one.trans_le (ha1.trans hx.1)).ne').div (continuousOn_pow 2)
      fun x hx ↦ pow_ne_zero 2 (zero_lt_one.trans_le (ha1.trans hx.1)).ne'
  have hpt : ∀ x ∈ Set.Icc a (a + 1),
      (x - a) / x ^ (1 + 1 : ℝ) - (x - a) / x ^ (s + 1) ≤ (s - 1) * (Real.log x / x ^ 2) := by
    intro x hx
    have hx1 : 1 ≤ x := ha1.trans hx.1
    have hx0 : 0 < x := zero_lt_one.trans_le hx1
    have hxa_nn : 0 ≤ x - a := sub_nonneg.mpr hx.1
    have hxa_le : x - a ≤ 1 := by linarith [hx.2]
    have hxp1 : x ^ (1 + 1 : ℝ) = x ^ 2 := by norm_num
    have hxs1 : x ^ (s + 1) = x ^ 2 * x ^ (s - 1) := by
      rw [← Real.rpow_two x, ← Real.rpow_add hx0]; congr 1; ring
    have hdiff_eq : (x - a) / x ^ (1 + 1 : ℝ) - (x - a) / x ^ (s + 1) =
        (x - a) * (1 - x ^ (-(s - 1))) / x ^ 2 := by
      rw [hxp1, hxs1, Real.rpow_neg hx0.le]
      field_simp [pow_ne_zero 2 hx0.ne', (Real.rpow_pos_of_pos hx0 (s - 1)).ne']
    have h1_sub : 1 - x ^ (-(s - 1)) ≤ (s - 1) * Real.log x := by
      rw [Real.rpow_def_of_pos hx0]
      have hexp := Real.add_one_le_exp (Real.log x * -(s - 1))
      linarith
    have h1_nn : 0 ≤ 1 - x ^ (-(s - 1)) := by
      rw [sub_nonneg]
      exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
    rw [hdiff_eq]
    calc (x - a) * (1 - x ^ (-(s - 1))) / x ^ 2
        ≤ 1 * ((s - 1) * Real.log x) / x ^ 2 :=
          div_le_div_of_nonneg_right
            (mul_le_mul hxa_le h1_sub h1_nn zero_le_one) (sq_nonneg x)
      _ = (s - 1) * (Real.log x / x ^ 2) := by ring
  have hint_le := intervalIntegral.integral_mono_on hab (hi1.sub his) (hlog_int.const_mul (s - 1))
    hpt
  let F : ℝ → ℝ := fun x ↦ -(Real.log x + 1) / x
  have hF_deriv : ∀ x ∈ Set.uIcc a (a + 1), HasDerivAt F (Real.log x / x ^ 2) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx0 : 0 < x := zero_lt_one.trans_le (ha1.trans hx.1)
    have hnum : HasDerivAt (fun y : ℝ ↦ -(Real.log y + 1)) (-x⁻¹) x :=
      ((Real.hasDerivAt_log hx0.ne').add_const 1).fun_neg
    refine (hnum.div (hasDerivAt_id' x) hx0.ne').congr_deriv ?_
    field_simp [hx0.ne']
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hlog_int
  have hterm_eq : ZetaAsymptotics.term (n + 1) 1 - ZetaAsymptotics.term (n + 1) s =
      ∫ x in a..(a + 1), ((x - a) / x ^ (1 + 1 : ℝ) - (x - a) / x ^ (s + 1)) := by
    rw [ZetaAsymptotics.term, ZetaAsymptotics.term]
    exact (intervalIntegral.integral_sub hi1 his).symm
  have ha0_eq : a = ((n + 1 : ℕ) : ℝ) := rfl
  have ha1_eq : a + 1 = ((n + 2 : ℕ) : ℝ) := by dsimp only [a]; push_cast; ring
  rw [hterm_eq]
  refine hint_le.trans_eq ?_
  rw [intervalIntegral.integral_const_mul, hftc]
  dsimp only [F]
  rw [ha1_eq, ha0_eq]

private lemma termTSum_one_sub_le {s : ℝ} (hs : 1 < s) :
    ZetaAsymptotics.termTSum 1 - ZetaAsymptotics.termTSum s ≤ s - 1 := by
  have hsum1 : Summable (fun n : ℕ ↦ ZetaAsymptotics.term (n + 1) 1) :=
    ZetaAsymptotics.term_tsum_one.summable
  have hsums : Summable (fun n : ℕ ↦ ZetaAsymptotics.term (n + 1) s) := summable_zetaTerm hs
  have hpartial : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, ZetaAsymptotics.term (n + 1) 1) -
        (∑ n ∈ Finset.range N, ZetaAsymptotics.term (n + 1) s) ≤ s - 1 := fun N ↦ by
    rw [← Finset.sum_sub_distrib]
    have htele : ∑ n ∈ Finset.range N,
        (-(Real.log (((n + 2 : ℕ) : ℝ)) + 1) / ((n + 2 : ℕ) : ℝ) -
          (-(Real.log (((n + 1 : ℕ) : ℝ)) + 1) / ((n + 1 : ℕ) : ℝ))) =
        1 - (Real.log (((N + 1 : ℕ) : ℝ)) + 1) / ((N + 1 : ℕ) : ℝ) := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring_nf
    have htele_le :
        (1 : ℝ) - (Real.log (((N + 1 : ℕ) : ℝ)) + 1) / ((N + 1 : ℕ) : ℝ) ≤ 1 := by
      have hlog : 0 ≤ Real.log (((N + 1 : ℕ) : ℝ)) :=
        Real.log_nonneg (by exact_mod_cast Nat.succ_pos N)
      have hdiv : 0 ≤ (Real.log (((N + 1 : ℕ) : ℝ)) + 1) / ((N + 1 : ℕ) : ℝ) := by positivity
      linarith
    calc ∑ n ∈ Finset.range N,
          (ZetaAsymptotics.term (n + 1) 1 - ZetaAsymptotics.term (n + 1) s)
        ≤ ∑ n ∈ Finset.range N, (s - 1) *
            (-(Real.log (((n + 2 : ℕ) : ℝ)) + 1) / ((n + 2 : ℕ) : ℝ) -
              (-(Real.log (((n + 1 : ℕ) : ℝ)) + 1) / ((n + 1 : ℕ) : ℝ))) :=
          Finset.sum_le_sum fun n _ ↦ zetaTerm_one_sub_le n hs
      _ = (s - 1) * ∑ n ∈ Finset.range N,
            (-(Real.log (((n + 2 : ℕ) : ℝ)) + 1) / ((n + 2 : ℕ) : ℝ) -
              (-(Real.log (((n + 1 : ℕ) : ℝ)) + 1) / ((n + 1 : ℕ) : ℝ))) :=
          (Finset.mul_sum _ _ _).symm
      _ = (s - 1) * (1 - (Real.log (((N + 1 : ℕ) : ℝ)) + 1) / ((N + 1 : ℕ) : ℝ)) := by
          rw [htele]
      _ ≤ (s - 1) * 1 := mul_le_mul_of_nonneg_left htele_le (by linarith)
      _ = s - 1 := mul_one _
  have hlim : Tendsto (fun N : ℕ ↦
      (∑ n ∈ Finset.range N, ZetaAsymptotics.term (n + 1) 1) -
        (∑ n ∈ Finset.range N, ZetaAsymptotics.term (n + 1) s))
      atTop (𝓝 (ZetaAsymptotics.termTSum 1 - ZetaAsymptotics.termTSum s)) :=
    hsum1.hasSum.tendsto_sum_nat.sub hsums.hasSum.tendsto_sum_nat
  exact le_of_tendsto hlim (Eventually.of_forall hpartial)

/-- Lower bound on the first Stieltjes constant: `-γ ≤ Re(γ(1, 1))`. -/
theorem neg_eulerMascheroniConstant_le_stieltjesConst_one_re :
    -Real.eulerMascheroniConstant ≤ (stieltjesConst 1 1).re := by
  have hst : stieltjesConst 1 1 = -deriv riemannZeta₀ 1 := by
    rw [stieltjesConst_def, show hurwitzZetaReg 1 = riemannZeta₀ from funext hurwitzZetaReg_one,
      pow_one, iteratedDeriv_one]
    ring
  have hdiff_c : HasDerivAt riemannZeta₀ (deriv riemannZeta₀ 1) 1 :=
    (differentiable_riemannZeta₀ 1).hasDerivAt
  have hdiff_r : HasDerivAt (fun s : ℝ ↦ (riemannZeta₀ (s : ℂ)).re)
      (deriv riemannZeta₀ 1).re 1 := by
    simpa [Function.comp_def] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 1 (hdiff_c.comp_ofReal)
  have hslope_lim : Tendsto
      (fun s : ℝ ↦ ((riemannZeta₀ (s : ℂ)).re - (riemannZeta₀ 1).re) / (s - 1))
      (𝓝[>] (1 : ℝ)) (𝓝 (deriv riemannZeta₀ 1).re) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp hdiff_r).mono_left
      (nhdsWithin_mono (1 : ℝ) fun x (hx : x ∈ Set.Ioi (1 : ℝ)) ↦
        Set.mem_compl_singleton_iff.mpr hx.ne')
    refine h.congr fun s ↦ ?_
    simp [slope_def_field]
  have hterm_lim : Tendsto (fun s : ℝ ↦ 1 - ZetaAsymptotics.termTSum s)
      (𝓝[>] (1 : ℝ)) (𝓝 Real.eulerMascheroniConstant) := by
    have hcont : ContinuousWithinAt ZetaAsymptotics.termTSum (Set.Ici (1 : ℝ)) 1 :=
      ZetaAsymptotics.continuousOn_termTSum.continuousWithinAt (Set.mem_Ici.mpr le_rfl)
    have ht : Tendsto ZetaAsymptotics.termTSum (𝓝[>] (1 : ℝ))
        (𝓝 (ZetaAsymptotics.termTSum 1)) :=
      hcont.tendsto.mono_left (nhdsWithin_mono (1 : ℝ) (Set.Ioi_subset_Ici_self (a := (1 : ℝ))))
    have hts1 : 1 - ZetaAsymptotics.termTSum 1 = Real.eulerMascheroniConstant := by
      have := ZetaAsymptotics.term_tsum_one.tsum_eq
      rw [← ZetaAsymptotics.termTSum] at this
      linarith
    simpa only [hts1] using tendsto_const_nhds (x := (1 : ℝ)).sub ht
  have hbound : ∀ᶠ (s : ℝ) in 𝓝[>] (1 : ℝ),
      ((riemannZeta₀ (s : ℂ)).re - (riemannZeta₀ 1).re) / (s - 1) ≤
        1 - ZetaAsymptotics.termTSum s := by
    filter_upwards [self_mem_nhdsWithin] with (s : ℝ) (hs : (1 : ℝ) < s)
    have hs1 : (s : ℂ) ≠ 1 := by exact_mod_cast hs.ne'
    have hre1 : (riemannZeta₀ 1).re = 1 - ZetaAsymptotics.termTSum 1 := by
      rw [riemannZeta₀_one, Complex.ofReal_re]
      have := ZetaAsymptotics.term_tsum_one.tsum_eq
      rw [← ZetaAsymptotics.termTSum] at this
      linarith
    have hres : (riemannZeta₀ (s : ℂ)).re = 1 - s * ZetaAsymptotics.termTSum s := by
      have hz := riemannZeta_eq_inv_sub_add hs1
      have hzeta0 : riemannZeta₀ (s : ℂ) = riemannZeta (s : ℂ) - 1 / ((s : ℂ) - 1) := by
        rw [one_div]; linear_combination -hz
      have hsC : 1 < (s : ℂ).re := by simpa using hs
      have hsum_r : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ s) :=
        (Real.summable_one_div_nat_rpow.mpr hs).comp_injective Nat.succ_injective |>.congr
          fun n ↦ by simp [Nat.cast_add, Nat.cast_one]
      have hhas_r : HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ s)
          (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ s) :=
        hsum_r.hasSum
      have hhas_c : HasSum (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ (s : ℂ))
          ((∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ s : ℝ) : ℂ) := by
        refine (Complex.ofRealCLM.hasSum hhas_r).congr_fun fun n ↦ ?_
        have hpow : ((n : ℂ) + 1) ^ (s : ℂ) = (((n + 1 : ℝ) ^ s : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
            ← Complex.ofReal_cpow (by positivity)]
        rw [Complex.ofRealCLM_apply, hpow, one_div, one_div, Complex.ofReal_inv]
      have hsum_eq : riemannZeta (s : ℂ) = ((∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ s : ℝ) : ℂ) := by
        rw [zeta_eq_tsum_one_div_nat_add_one_cpow hsC]
        exact hhas_c.tsum_eq
      have hre_inv : (1 / ((s : ℂ) - 1)).re = 1 / (s - 1) := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re]
      rw [hzeta0, Complex.sub_re, hsum_eq, Complex.ofReal_re, hre_inv]
      exact ZetaAsymptotics.zeta_limit_aux1 hs
    have hsub1 : (riemannZeta₀ (s : ℂ)).re - (riemannZeta₀ 1).re =
        (ZetaAsymptotics.termTSum 1 - ZetaAsymptotics.termTSum s) -
          (s - 1) * ZetaAsymptotics.termTSum s := by
      rw [hre1, hres]; ring
    have hs_pos : 0 < s - 1 := sub_pos.mpr hs
    rw [hsub1, div_le_iff₀ hs_pos]
    linarith [termTSum_one_sub_le hs]
  have hle : (deriv riemannZeta₀ 1).re ≤ Real.eulerMascheroniConstant :=
    le_of_tendsto_of_tendsto hslope_lim hterm_lim hbound
  rw [hst, Complex.neg_re]
  linarith

/-- Erratum 1 (`C_H_Zeta.tex`:942): at `m = 0`, the printed product
`+\gamma(m+1)(-1)^m \psi^{(m+1)}(1)/(m+1)` differs strictly from the true value `gammaH 0 1`. -/
theorem erratum1_ghm_m0 : ghmPrinted 0 ≠ gammaH 0 1 := by
  intro heq
  have hdiff := congrArg (fun z : ℂ ↦ (z - gammaH 0 1).re) heq
  rw [sub_self, Complex.zero_re] at hdiff
  have htrue := corollary_ghm 0
  have hsub : ghmPrinted 0 - gammaH 0 1 =
      (1 + stieltjesConst 1 1) * (Complex.polygamma 1 1 - 1) + 1 := by
    rw [htrue, ghmPrinted]
    simp only [zero_add, pow_zero, one_mul, Nat.cast_zero, div_one, Finset.range_one,
      Finset.sum_singleton, tsub_self, Nat.choose_self, Nat.cast_one]
    ring
  rw [hsub, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.add_re, Complex.one_re,
    Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.polygamma_one_one] at hdiff
  have him : (((Real.pi : ℂ) ^ 2 / 6).im) = 0 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.ofReal_im]
  have hre : (((Real.pi : ℂ) ^ 2 / 6).re) = Real.pi ^ 2 / 6 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [him, Complex.one_im, sub_zero, mul_zero, sub_zero, hre] at hdiff
  have hpi : 3 / 2 < Real.pi ^ 2 / 6 := by nlinarith [Real.pi_gt_three]
  have hst := neg_eulerMascheroniConstant_le_stieltjesConst_one_re
  have hγ : Real.eulerMascheroniConstant < 6 / 10 := by
    linarith [Real.eulerMascheroniConstant_lt_d6]
  nlinarith

/-- Erratum 1 (`C_H_Zeta.tex`:945): even with L942 repaired to a difference, at `m = 1` the
printed sign `(-1)^{m-v}` in place of `(-1)^v` gives a strictly wrong value of `gammaH 1 1`. -/
theorem erratum1_ghm_l945_m1 : ghmL942Fixed 1 ≠ gammaH 1 1 := by
  intro heq
  have hdiff := congrArg (fun z : ℂ ↦ (z - gammaH 1 1).re) heq
  rw [sub_self, Complex.zero_re] at hdiff
  have htrue := corollary_ghm 1
  have hsub : ghmL942Fixed 1 - gammaH 1 1 =
      -2 * (Real.eulerMascheroniConstant : ℂ) * (Complex.polygamma 1 1 + stieltjesConst 1 1) := by
    rw [htrue, ghmL942Fixed]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, tsub_zero,
      Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, pow_one, one_mul,
      tsub_self, Complex.polygamma_zero, Complex.digamma_one, stieltjesConst_zero_one]
    ring
  rw [hsub, Complex.polygamma_one_one] at hdiff
  have hre_pi : (((Real.pi : ℂ) ^ 2 / 6).re) = Real.pi ^ 2 / 6 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.ofReal_re]
  have hcoeff : (-2 : ℂ) * (Real.eulerMascheroniConstant : ℂ) =
      ((-2 * Real.eulerMascheroniConstant : ℝ) : ℂ) := by
    push_cast; ring
  have hre_mul : (-2 * (Real.eulerMascheroniConstant : ℂ) *
      ((Real.pi : ℂ) ^ 2 / 6 + stieltjesConst 1 1)).re =
      -2 * Real.eulerMascheroniConstant * (Real.pi ^ 2 / 6 + (stieltjesConst 1 1).re) := by
    rw [hcoeff, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, hre_pi,
      zero_mul, sub_zero]
  rw [hre_mul] at hdiff
  have hpi : 3 / 2 < Real.pi ^ 2 / 6 := by nlinarith [Real.pi_gt_three]
  have hγ_gt : 1 / 2 < Real.eulerMascheroniConstant := by
    linarith [Real.eulerMascheroniConstant_gt_d6]
  have hγ_lt : Real.eulerMascheroniConstant < 6 / 10 := by
    linarith [Real.eulerMascheroniConstant_lt_d6]
  have hst := neg_eulerMascheroniConstant_le_stieltjesConst_one_re
  nlinarith

/-! ### 2. Erratum 2: Corollary `ghm1b2-1` / Eq. `(ev2a)` (`C_H_Zeta.tex`:1408) -/

/-- Exact printed right-hand side of Corollary `ghm1b2-1` (`C_H_Zeta.tex`:1407–1411) carrying the
stray index `n` in `\frac{\ln 2}{n + 2}`. -/
noncomputable def ghm1b2Printed (m n : ℕ) : ℂ :=
  -gammaH m 1 +
    (-1 : ℂ) ^ m * ((Real.log 2 / ((n : ℂ) + 2) + Real.eulerMascheroniConstant) * 2 *
      (Real.log 2 : ℂ) ^ (m + 1) / ((m : ℂ) + 1)) +
    4 * ∑ j ∈ Finset.range (m + 1),
      (m.choose j : ℂ) * (-1 : ℂ) ^ (m - j) * gammaA 2 j * (Real.log 2 : ℂ) ^ (m - j)

/-- Erratum 2 (`C_H_Zeta.tex`:1408): at `m = 1`, `ghm1b2Printed 1 n` disagrees with `gammaH 1 (1/2)`
for every `n ≠ 1`. -/
theorem erratum2_ghm1b2_1_stray_n {n : ℕ} (hn : n ≠ 1) :
    ghm1b2Printed 1 n ≠ gammaH 1 (1 / 2) := by
  intro heq
  rw [corollary_ghm1b2_1 1] at heq
  have hdiff := congrArg (fun z : ℂ ↦ z -
    (-gammaH 1 1 + (-1 : ℂ) ^ 1 *
      ((Real.log 2 / ((1 : ℂ) + 2) + Real.eulerMascheroniConstant) * 2 *
        (Real.log 2 : ℂ) ^ (1 + 1) / ((1 : ℂ) + 1)) +
      4 * ∑ j ∈ Finset.range (1 + 1),
        ((1 : ℕ).choose j : ℂ) * (-1 : ℂ) ^ (1 - j) * gammaA 2 j *
          (Real.log 2 : ℂ) ^ (1 - j))) heq
  simp only [ghm1b2Printed, Nat.cast_one, sub_self] at hdiff
  have hsimp : (-gammaH 1 1 +
      (-1 : ℂ) ^ 1 * ((Real.log 2 / ((n : ℂ) + 2) + Real.eulerMascheroniConstant) * 2 *
        (Real.log 2 : ℂ) ^ (1 + 1) / ((1 : ℂ) + 1)) +
      4 * ∑ j ∈ Finset.range (1 + 1),
        ((1 : ℕ).choose j : ℂ) * (-1 : ℂ) ^ (1 - j) * gammaA 2 j *
          (Real.log 2 : ℂ) ^ (1 - j)) -
    (-gammaH 1 1 + (-1 : ℂ) ^ 1 *
      ((Real.log 2 / ((1 : ℂ) + 2) + Real.eulerMascheroniConstant) * 2 *
        (Real.log 2 : ℂ) ^ (1 + 1) / ((1 : ℂ) + 1)) +
      4 * ∑ j ∈ Finset.range (1 + 1),
        ((1 : ℕ).choose j : ℂ) * (-1 : ℂ) ^ (1 - j) * gammaA 2 j *
          (Real.log 2 : ℂ) ^ (1 - j)) =
      -(Real.log 2 : ℂ) ^ 3 * (((n : ℂ) + 2)⁻¹ - ((1 : ℂ) + 2)⁻¹) := by
    ring
  rw [hsimp] at hdiff
  have hlog2 : (Real.log 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos one_lt_two).ne'
  have hden : ((n : ℂ) + 2)⁻¹ - ((1 : ℂ) + 2)⁻¹ ≠ 0 := by
    intro h
    have hinv := sub_eq_zero.mp h
    have h1 := inv_inj.mp hinv
    have h2 : (n : ℂ) = ((1 : ℕ) : ℂ) := by
      rw [Nat.cast_one]
      linear_combination h1
    exact hn (Nat.cast_injective h2)
  exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 hlog2)) hden hdiff

/-- Erratum 2 specialization at `n = 0` (`m = 1`). -/
theorem erratum2_ghm1b2_1_m1_n0 : ghm1b2Printed 1 0 ≠ gammaH 1 (1 / 2) :=
  erratum2_ghm1b2_1_stray_n (by omega)

/-! ### 3. Erratum 3: Eqs. `(8a)`, `(8b)`, and Intro Table `\gamma_{H^-}(0)` -/

/-- Exact printed right-hand side of `(8a)` (`C_H_Zeta.tex`:1542–1546) with `log^{m+1} 2`. -/
noncomputable def eq8aPrinted (m : ℕ) : ℂ :=
  gammaH m 1 + 2 * (-1 : ℂ) ^ m * (Real.log 2 : ℂ) ^ (m + 1) / ((m : ℂ) + 1) +
    2 * ∑ v ∈ Finset.range (m + 1),
      (m.choose v : ℂ) * (-(Real.log 2 : ℂ)) ^ (m - v) * (gammaHTilde v + gammaHMinus v)

/-- Exact printed right-hand side of `(8b)` (`C_H_Zeta.tex`:1582–1586) with `log^{v+1} 2`. -/
noncomputable def eq8bPrinted (m : ℕ) : ℂ :=
  -gammaHTilde m + (1 / 2 : ℂ) * ∑ v ∈ Finset.range (m + 1),
    (m.choose v : ℂ) * (Real.log 2 : ℂ) ^ (m - v) *
      (gammaH v (1 / 2) - gammaH v 1 - 2 * (-1 : ℂ) ^ v * (Real.log 2 : ℂ) ^ (v + 1) /
        ((v : ℂ) + 1))

/-- Erratum 3 (`C_H_Zeta.tex`:1543): at `m = 0`, printed `(8a)` with `\log^{m+1} 2` differs
strictly from `gammaH 0 (1 / 2)`. -/
theorem erratum3_eq8a_m0 : eq8aPrinted 0 ≠ gammaH 0 (1 / 2) := by
  intro heq
  rw [gammaH_half_eq_gammaHMinus 0, eq8aPrinted] at heq
  simp only [pow_zero, mul_one, zero_add, pow_one, Nat.cast_zero, div_one, pow_two] at heq
  have hlog : (Real.log 2 : ℂ) * (1 - Real.log 2) = 0 := by linear_combination (1 / 2 : ℂ) * heq
  have hne1 : (Real.log 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos one_lt_two).ne'
  have hne2 : (1 : ℂ) - Real.log 2 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith [Real.log_two_lt_d9]
  exact mul_ne_zero hne1 hne2 hlog

/-- Erratum 3 (`C_H_Zeta.tex`:1586): at `m = 0`, printed `(8b)` with `\log^{v+1} 2` differs
strictly from `gammaHMinus 0`. -/
theorem erratum3_eq8b_m0 : eq8bPrinted 0 ≠ gammaHMinus 0 := by
  intro heq
  rw [gammaHMinus_eq 0, eq8bPrinted] at heq
  simp only [Finset.range_one, Finset.sum_singleton, tsub_self, Nat.choose_self, Nat.cast_one,
    pow_zero, one_mul, zero_add, pow_one, Nat.cast_zero, div_one, pow_two] at heq
  have hlog : (Real.log 2 : ℂ) * (1 - Real.log 2) = 0 := by linear_combination -heq
  have hne1 : (Real.log 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos one_lt_two).ne'
  have hne2 : (1 : ℂ) - Real.log 2 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith [Real.log_two_lt_d9]
  exact mul_ne_zero hne1 hne2 hlog

private lemma abs_skewHarmonic_sub_log_two_le (m : ℕ) :
    |skewHarmonic m - Real.log 2| ≤ ((m : ℝ) + 1)⁻¹ := by
  have hint_pos : ∀ k : ℕ, ∫ t in (0 : ℝ)..1, (-t) ^ k = (-1 : ℝ) ^ k / ((k : ℝ) + 1) := by
    intro k
    calc ∫ t in (0 : ℝ)..1, (-t) ^ k
        = ∫ t in (0 : ℝ)..1, (-1 : ℝ) ^ k * t ^ k :=
          intervalIntegral.integral_congr fun t _ ↦ by
            rw [neg_eq_neg_one_mul t, mul_pow]
      _ = (-1 : ℝ) ^ k * ∫ t in (0 : ℝ)..1, t ^ k := intervalIntegral.integral_const_mul _ _
      _ = (-1 : ℝ) ^ k * ((1 ^ (k + 1) - 0 ^ (k + 1)) / ((k : ℝ) + 1)) := by
          rw [integral_pow]
      _ = (-1 : ℝ) ^ k / ((k : ℝ) + 1) := by
          simp [zero_pow (Nat.succ_ne_zero k)]; ring
  have hskew_eq : skewHarmonic m = ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k / ((k : ℝ) + 1) := by
    induction m with
    | zero => simp [skewHarmonic_def]
    | succ m ih =>
      rw [skewHarmonic_succ, Finset.sum_range_succ, ih]
      simp [Nat.cast_add, Nat.cast_one]
  have hgeom_sum : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 + t)⁻¹ - (-t) ^ m / (1 + t) = ∑ k ∈ Finset.range m, (-t) ^ k := fun t ht ↦ by
    have h1t : (1 : ℝ) + t ≠ 0 := by linarith [ht.1]
    have hs := geom_sum_mul (-t) m
    rw [show (-t) - 1 = -(1 + t) by ring] at hs
    have hs' : (∑ k ∈ Finset.range m, (-t) ^ k) * (1 + t) = 1 - (-t) ^ m := by
      linear_combination -hs
    field_simp [h1t]
    linear_combination -hs'
  have hlog_int : ∫ t in (0 : ℝ)..1, (1 + t)⁻¹ = Real.log 2 := by
    have h := integral_inv_of_pos (a := (1 : ℝ)) (b := 2) zero_lt_one (by norm_num)
    have hcomp := intervalIntegral.integral_comp_add_right (fun y : ℝ ↦ y⁻¹) 1 (a := (0 : ℝ))
      (b := 1)
    rw [zero_add, one_add_one_eq_two, h, div_one] at hcomp
    simpa [add_comm] using hcomp
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ (1 + t)⁻¹) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact (continuousOn_const.add continuousOn_id).inv₀
      fun t (ht : t ∈ Set.Icc (0 : ℝ) 1) ↦ by simpa using (by linarith [ht.1] : 1 + t ≠ 0)
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ (-t) ^ m / (1 + t)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact (continuousOn_id.neg.pow m).div (continuousOn_const.add continuousOn_id)
      fun t (ht : t ∈ Set.Icc (0 : ℝ) 1) ↦ by linarith [ht.1]
  have hcont_sum : ∀ k : ℕ, Continuous (fun t : ℝ ↦ ∑ j ∈ Finset.range k, (-t) ^ j) := by
    intro k
    induction k with
    | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact continuous_const
    | succ k ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (continuous_neg.pow k)
  have hsum_int : ∀ k : ℕ, ∑ j ∈ Finset.range k, ∫ t in (0 : ℝ)..1, (-t) ^ j =
      ∫ t in (0 : ℝ)..1, ∑ j ∈ Finset.range k, (-t) ^ j := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      simp_rw [Finset.sum_range_succ]
      rw [intervalIntegral.integral_add]
      · exact (hcont_sum k).continuousOn.intervalIntegrable
      · exact (continuous_neg.pow k).continuousOn.intervalIntegrable
  have hid : Real.log 2 - skewHarmonic m =
      (-1 : ℝ) ^ m * ∫ t in (0 : ℝ)..1, t ^ m / (1 + t) := by
    have hcongr_sum : ∫ t in (0 : ℝ)..1, ∑ k ∈ Finset.range m, (-t) ^ k =
        ∫ t in (0 : ℝ)..1, ((1 + t)⁻¹ - (-t) ^ m / (1 + t)) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le zero_le_one] at ht
        exact (hgeom_sum t ht).symm
    have hpow_neg : ∫ t in (0 : ℝ)..1, (-t) ^ m / (1 + t) =
        (-1 : ℝ) ^ m * ∫ t in (0 : ℝ)..1, t ^ m / (1 + t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [neg_eq_neg_one_mul t, mul_pow]; ring
    rw [hskew_eq]
    simp_rw [← hint_pos]
    rw [hsum_int m, hcongr_sum, intervalIntegral.integral_sub hi1 hi2, hlog_int, hpow_neg]
    ring
  have hmono_le : ∫ t in (0 : ℝ)..1, t ^ m / (1 + t) ≤ ((m : ℝ) + 1)⁻¹ := by
    have hle : ∫ t in (0 : ℝ)..1, t ^ m / (1 + t) ≤ ∫ t in (0 : ℝ)..1, t ^ m := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (ContinuousOn.intervalIntegrable <| by
          rw [Set.uIcc_of_le zero_le_one]
          exact (continuousOn_pow m).div (continuousOn_const.add continuousOn_id)
            fun t (ht : t ∈ Set.Icc (0 : ℝ) 1) ↦ by linarith [ht.1])
        (continuous_pow m).continuousOn.intervalIntegrable fun t ht ↦ ?_
      exact div_le_self (pow_nonneg ht.1 m) (by linarith [ht.1])
    rw [integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero, one_pow, one_div] at hle
    exact hle
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, t ^ m / (1 + t) :=
    intervalIntegral.integral_nonneg zero_le_one fun t ht ↦
      div_nonneg (pow_nonneg ht.1 m) (by linarith [ht.1])
  rw [abs_sub_comm, hid, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg hnn]
  exact hmono_le

private lemma hasSum_telescoping_inv_mul_succ (k : ℕ) :
    HasSum (fun n : ℕ ↦ (1 : ℝ) / (((n + k : ℕ) : ℝ) + 1) / (((n + k : ℕ) : ℝ) + 2))
      (((k : ℝ) + 1)⁻¹) := by
  have hlim : Tendsto (fun N : ℕ ↦
      ∑ n ∈ Finset.range N, (1 : ℝ) / (((n + k : ℕ) : ℝ) + 1) / (((n + k : ℕ) : ℝ) + 2))
      atTop (𝓝 ((k : ℝ) + 1)⁻¹) := by
    have hsum : ∀ N : ℕ,
        ∑ n ∈ Finset.range N, (1 : ℝ) / (((n + k : ℕ) : ℝ) + 1) / (((n + k : ℕ) : ℝ) + 2) =
          ((k : ℝ) + 1)⁻¹ - (((N + k : ℕ) : ℝ) + 1)⁻¹ := fun N ↦ by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        have h1 : ((N + k : ℕ) : ℝ) + 1 ≠ 0 := by positivity
        have h2 : ((N + k : ℕ) : ℝ) + 2 ≠ 0 := by positivity
        have h3 : ((N + 1 + k : ℕ) : ℝ) + 1 = ((N + k : ℕ) : ℝ) + 2 := by push_cast; ring
        rw [h3]; field_simp [h1, h2]; ring
    simp_rw [hsum]
    have ht0 : Tendsto (fun N : ℕ ↦ (((N + k : ℕ) : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
        ((tendsto_add_atTop_nat 1).comp (tendsto_add_atTop_nat k)) |>.congr
        fun N ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one])
    simpa only [sub_zero] using tendsto_const_nhds.sub ht0
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity)]
  exact hlim

private lemma gammaHMinus_zero_re_eq :
    (gammaHMinus 0).re = Real.log 2 * Real.eulerMascheroniConstant +
      ∑' n : ℕ, (skewHarmonic (n + 1) - Real.log 2) / ((n : ℝ) + 1) := by
  let S₁ : ℝ → ℝ := fun s ↦ (zetaHMinus (s : ℂ)).re - Real.log 2 * (riemannZeta (s : ℂ)).re
  let S₂ : ℝ → ℝ := fun s ↦ Real.log 2 * ((riemannZeta (s : ℂ)).re - 1 / (s - 1))
  have hdecomp : ∀ s : ℝ, s ≠ 1 →
      (zetaHMinus (s : ℂ) - (Real.log 2 : ℂ) / ((s : ℂ) - 1)).re = S₁ s + S₂ s := fun s _ ↦ by
    dsimp only [S₁, S₂]
    have hre : ((Real.log 2 : ℂ) / ((s : ℂ) - 1)).re = Real.log 2 * (1 / (s - 1)) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re]
      ring
    rw [Complex.sub_re, hre]
    ring
  have hlim_L : Tendsto (fun s : ℝ ↦ (zetaHMinus (s : ℂ) - (Real.log 2 : ℂ) / ((s : ℂ) - 1)).re)
      (𝓝[>] (1 : ℝ)) (𝓝 (gammaHMinus 0).re) := by
    obtain ⟨h, hh_an, hh_ev⟩ := exists_analyticAt_zetaHMinus_one
    have hc : gammaHMinus 0 = h 1 := by
      have h0 := laurentCoeffAtOne_eq_of_analyticAt (f := zetaHMinus) (c₂ := 0)
        (c₁ := (Real.log 2 : ℂ)) 0 hh_an
        (by filter_upwards [hh_ev] with z hz; simpa only [zero_div, sub_zero] using hz)
      rw [← gammaHMinus_def, pow_zero, one_mul, iteratedDeriv_zero] at h0
      exact h0
    have hc_tend : Tendsto (fun z : ℂ ↦ zetaHMinus z - (Real.log 2 : ℂ) / (z - 1))
        (𝓝[≠] (1 : ℂ)) (𝓝 (gammaHMinus 0)) := by
      rw [hc]
      exact hh_an.continuousAt.continuousWithinAt.tendsto.congr' hh_ev.symm
    have hreal : Tendsto (fun s : ℝ ↦ (s : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with (s : ℝ) (hs : (1 : ℝ) < s)
      exact Set.mem_compl_singleton_iff.mpr (by exact_mod_cast hs.ne')
    exact Complex.continuous_re.continuousAt.tendsto.comp (hc_tend.comp hreal)
  have hlim_2 : Tendsto S₂ (𝓝[>] (1 : ℝ)) (𝓝 (Real.log 2 * Real.eulerMascheroniConstant)) := by
    have hreal : Tendsto (fun s : ℝ ↦ (s : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with (s : ℝ) (hs : (1 : ℝ) < s)
      exact Set.mem_compl_singleton_iff.mpr (by exact_mod_cast hs.ne')
    have hz := tendsto_riemannZeta_sub_one_div.comp hreal
    have hre := (Complex.continuous_re.continuousAt.tendsto.comp hz).congr fun s ↦ by
      simp only [Function.comp_apply, Complex.sub_re]
      have : (1 / ((s : ℂ) - 1)).re = 1 / (s - 1) := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re]
      rw [this]
    simpa [S₂] using tendsto_const_nhds.mul hre
  have hbound : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) / ((n : ℝ) + 2)) := by
    simpa using (hasSum_telescoping_inv_mul_succ 0).summable
  have hlim_1 : Tendsto S₁ (𝓝[>] (1 : ℝ))
      (𝓝 (∑' n : ℕ, (skewHarmonic (n + 1) - Real.log 2) / ((n : ℝ) + 1))) := by
    have htsum_eq : ∀ s : ℝ, 1 < s →
        S₁ s = ∑' n : ℕ, (skewHarmonic (n + 1) - Real.log 2) / ((n : ℝ) + 1) ^ s := by
      intro s hs
      have hsC : 1 < (s : ℂ).re := by simpa using hs
      have h1 := Complex.reCLM.hasSum (hasSum_zetaHMinus hsC)
      have hsum_r : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ s) :=
        (Real.summable_one_div_nat_rpow.mpr hs).comp_injective Nat.succ_injective |>.congr
          fun n ↦ by simp [Nat.cast_add, Nat.cast_one]
      have hhas_r : HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ s)
          (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ s) :=
        hsum_r.hasSum
      have hhas_c : HasSum (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ (s : ℂ))
          ((∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ s : ℝ) : ℂ) := by
        refine (Complex.ofRealCLM.hasSum hhas_r).congr_fun fun n ↦ ?_
        have hpow : ((n : ℂ) + 1) ^ (s : ℂ) = (((n + 1 : ℝ) ^ s : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
            ← Complex.ofReal_cpow (by positivity)]
        rw [Complex.ofRealCLM_apply, hpow, one_div, one_div, Complex.ofReal_inv]
      have hzeta_re : (riemannZeta (s : ℂ)).re = ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ s := by
        rw [zeta_eq_tsum_one_div_nat_add_one_cpow hsC, hhas_c.tsum_eq, Complex.ofReal_re]
      have h1' : HasSum (fun n : ℕ ↦ skewHarmonic (n + 1) / ((n : ℝ) + 1) ^ s)
          (zetaHMinus (s : ℂ)).re := by
        refine h1.congr_fun fun n ↦ ?_
        have hpow : (((n + 1 : ℕ) : ℂ)) ^ (s : ℂ) = (((((n : ℝ) + 1) ^ s) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (by positivity)]; push_cast; rfl
        simp only [Complex.reCLM_apply, hpow]
        rw [← Complex.ofReal_div, Complex.ofReal_re]
      have h2' : HasSum (fun n : ℕ ↦ Real.log 2 / ((n : ℝ) + 1) ^ s)
          (Real.log 2 * (riemannZeta (s : ℂ)).re) := by
        rw [hzeta_re]
        exact (hhas_r.mul_left (Real.log 2)).congr_fun fun n ↦ by ring
      have hsub := h1'.sub h2'
      dsimp only [S₁]
      rw [← hsub.tsum_eq]
      refine tsum_congr fun n ↦ ?_
      ring
    have hdct := tendsto_tsum_of_dominated_convergence
      (f := fun s : ℝ ↦ fun n : ℕ ↦ (skewHarmonic (n + 1) - Real.log 2) / ((n : ℝ) + 1) ^ s)
      (g := fun n : ℕ ↦ (skewHarmonic (n + 1) - Real.log 2) / ((n : ℝ) + 1))
      (𝓕 := 𝓝[>] (1 : ℝ))
      hbound
      (fun n ↦ by
        have hcont : ContinuousAt (fun s : ℝ ↦ (skewHarmonic (n + 1) - Real.log 2) /
            ((n : ℝ) + 1) ^ s) 1 :=
          continuousAt_const.div (continuousAt_const.rpow continuousAt_id (.inl (by positivity)))
            (Real.rpow_pos_of_pos (by positivity) _).ne'
        simpa using hcont.continuousWithinAt.tendsto)
      (by
        filter_upwards [self_mem_nhdsWithin] with (s : ℝ) (hs : (1 : ℝ) < s) n
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
        have hrp : ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ s := by
          calc ((n : ℝ) + 1) = ((n : ℝ) + 1) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ ((n : ℝ) + 1) ^ s := Real.rpow_le_rpow_of_exponent_le (by linarith) hs.le
        have hdiv : |skewHarmonic (n + 1) - Real.log 2| / ((n : ℝ) + 1) ^ s ≤
            |skewHarmonic (n + 1) - Real.log 2| / ((n : ℝ) + 1) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hrp
        refine hdiv.trans ?_
        have hb := abs_skewHarmonic_sub_log_two_le (n + 1)
        rw [Nat.cast_add_one, add_assoc, one_add_one_eq_two, ← one_div] at hb
        calc |skewHarmonic (n + 1) - Real.log 2| / ((n : ℝ) + 1)
            ≤ (1 / ((n : ℝ) + 2)) / ((n : ℝ) + 1) :=
              div_le_div_of_nonneg_right hb (by positivity)
          _ = 1 / ((n : ℝ) + 1) / ((n : ℝ) + 2) := by ring)
    refine hdct.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with (s : ℝ) (hs : (1 : ℝ) < s)
    exact (htsum_eq s hs).symm
  have hlim_sum := hlim_1.add hlim_2
  have heq_f : (fun s : ℝ ↦ (zetaHMinus (s : ℂ) - (Real.log 2 : ℂ) / ((s : ℂ) - 1)).re) =ᶠ[
      𝓝[>] (1 : ℝ)] fun s : ℝ ↦ S₁ s + S₂ s := by
    filter_upwards [self_mem_nhdsWithin] with (s : ℝ) (hs : (1 : ℝ) < s)
    exact hdecomp s hs.ne'
  rw [add_comm]
  exact tendsto_nhds_unique (hlim_L.congr' heq_f) hlim_sum

/-- Erratum 3 (`C_H_Zeta.tex`:520): the true value satisfies `0.45 < Re(γ_{H^-}(0))`, disproving
the tabulated approximation `+0.42762775101889...`. -/
theorem erratum3_table_gammaHMinus_zero :
    (45 / 100 : ℝ) < (gammaHMinus 0).re ∧
      gammaHMinus 0 ≠ ((42762775101889 : ℂ) / 10 ^ 14) := by
  have hs_dom : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) / ((n : ℝ) + 2)) := by
    simpa using (hasSum_telescoping_inv_mul_succ 0).summable
  have hs_norm : Summable (fun n : ℕ ↦
      ‖(skewHarmonic (n + 1) - Real.log 2) / ((n : ℝ) + 1)‖) := by
    refine hs_dom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have hb := abs_skewHarmonic_sub_log_two_le (n + 1)
    rw [Nat.cast_add_one, add_assoc, one_add_one_eq_two, ← one_div] at hb
    calc |skewHarmonic (n + 1) - Real.log 2| / ((n : ℝ) + 1)
        ≤ (1 / ((n : ℝ) + 2)) / ((n : ℝ) + 1) :=
          div_le_div_of_nonneg_right hb (by positivity)
      _ = 1 / ((n : ℝ) + 1) / ((n : ℝ) + 2) := by ring
  have hsplit := hs_norm.of_norm.sum_add_tsum_nat_add 5
  have htail_bound : |∑' k : ℕ, (skewHarmonic (k + 5 + 1) - Real.log 2) / ((k + 5 : ℝ) + 1)| ≤
      (1 : ℝ) / 6 := by
    have hs5 : Summable (fun k : ℕ ↦
        (skewHarmonic (k + 5 + 1) - Real.log 2) / ((k + 5 : ℝ) + 1)) := by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using
        (summable_nat_add_iff 5).mpr hs_norm.of_norm
    have htele := hasSum_telescoping_inv_mul_succ 5
    have hnorm := norm_tsum_le_tsum_norm
      (f := fun k : ℕ ↦ (skewHarmonic (k + 5 + 1) - Real.log 2) / ((k + 5 : ℝ) + 1))
      (by simpa only [Real.norm_eq_abs] using hs5.abs)
    rw [Real.norm_eq_abs] at hnorm
    refine hnorm.trans ?_
    calc ∑' k : ℕ, ‖(skewHarmonic (k + 5 + 1) - Real.log 2) / ((k + 5 : ℝ) + 1)‖
        ≤ ∑' k : ℕ, (1 : ℝ) / (((k + 5 : ℕ) : ℝ) + 1) / (((k + 5 : ℕ) : ℝ) + 2) := by
          refine hs5.abs.tsum_le_tsum (fun k ↦ ?_) htele.summable
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (k + 5 : ℝ) + 1)]
          have hb := abs_skewHarmonic_sub_log_two_le (k + 5 + 1)
          have hb' : |skewHarmonic (k + 5 + 1) - Real.log 2| ≤ ((k : ℝ) + 7)⁻¹ := by
            refine hb.trans_eq ?_
            push_cast
            ring_nf
          calc |skewHarmonic (k + 5 + 1) - Real.log 2| / ((k + 5 : ℝ) + 1)
              ≤ ((k : ℝ) + 7)⁻¹ / ((k + 5 : ℝ) + 1) :=
                div_le_div_of_nonneg_right hb' (by positivity)
            _ = (1 : ℝ) / (((k + 5 : ℕ) : ℝ) + 1) / (((k + 5 : ℕ) : ℝ) + 2) := by
                push_cast; ring
      _ = ((5 : ℝ) + 1)⁻¹ := htele.tsum_eq
      _ = 1 / 6 := by norm_num
  have hsk1 : skewHarmonic 1 = 1 := by simp [skewHarmonic_def]
  have hsk2 : skewHarmonic 2 = 1 / 2 := by
    simp [skewHarmonic_def, Finset.sum_Icc_succ_top]; norm_num
  have hsk3 : skewHarmonic 3 = 5 / 6 := by
    simp [skewHarmonic_def, Finset.sum_Icc_succ_top]; norm_num
  have hsk4 : skewHarmonic 4 = 7 / 12 := by
    simp [skewHarmonic_def, Finset.sum_Icc_succ_top]; norm_num
  have hsk5 : skewHarmonic 5 = 47 / 60 := by
    simp [skewHarmonic_def, Finset.sum_Icc_succ_top]; norm_num
  have hhead : ∑ n ∈ Finset.range 5, (skewHarmonic (n + 1) - Real.log 2) / ((n : ℝ) + 1) =
      6589 / 3600 - 137 / 60 * Real.log 2 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [hsk1, hsk2, hsk3, hsk4, hsk5]
    norm_num
    ring
  have hlow : (45 / 100 : ℝ) < (gammaHMinus 0).re := by
    rw [gammaHMinus_zero_re_eq, ← hsplit, hhead]
    have htail_ge : -(1 / 6 : ℝ) ≤
        ∑' k : ℕ, (skewHarmonic (k + 5 + 1) - Real.log 2) / (((k + 5 : ℕ) : ℝ) + 1) := by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using (abs_le.mp htail_bound).1
    have hlog_gt : 69 / 100 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog_lt : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
    have hγ_gt : 577 / 1000 < Real.eulerMascheroniConstant := by
      linarith [Real.eulerMascheroniConstant_gt_d6]
    have hprod : 69 / 100 * (577 / 1000 : ℝ) < Real.log 2 * Real.eulerMascheroniConstant :=
      mul_lt_mul' hlog_gt.le hγ_gt (by norm_num) (by linarith)
    linarith
  refine ⟨hlow, fun h ↦ ?_⟩
  have hre := congrArg Complex.re h
  have hre_c : (((42762775101889 : ℂ) / 10 ^ 14)).re = 42762775101889 / 10 ^ 14 := by
    norm_num
  rw [hre_c] at hre
  linarith

/-! ### 4. Erratum 4: Corollary `cor0` and Factorial Sum (`C_H_Zeta.tex`:1761, 1781, 1816) -/

/-- Erratum 4 (`C_H_Zeta.tex`:1761): `S_{1,0}^{++}(0, 1/2) = 1/2 ≠ 1` (and `1781`:
`\zeta(0, 1/2) = 0 ≠ 1/2`). -/
theorem erratum4_cor0_paramEulerSumPP :
    paramEulerSumPP 0 0 (1 / 2) ≠ 1 ∧ hurwitzZetaPos (1 / 2) 0 ≠ 1 / 2 := by
  rw [paramEulerSumPP_zero_zero_half, hurwitzZetaPos_zero (by norm_num)]
  constructor <;> norm_num

/-- Erratum 4 (`C_H_Zeta.tex`:1761): the analytic continuation limit at `s = 0` is `1/2 ≠ 1`. -/
theorem erratum4_cor0_limit :
    ¬ Tendsto (fun s : ℂ ↦ paramEulerSumPP s 0 (1 / 2)) (𝓝 0) (𝓝 1) := by
  intro h
  have heq := tendsto_nhds_unique (h.mono_left nhdsWithin_le_nhds) tendsto_paramEulerSumPP_zero
  norm_num at heq

/-- Erratum 4 (`C_H_Zeta.tex`:1816): `\sum_{n=0}^\infty d_n / n! = \gamma - 1/2 ≠ \gamma`. -/
theorem erratum4_dCoeff_factorial_sum :
    (∑' n : ℕ, dCoeff n / (n.factorial : ℂ)) ≠ (Real.eulerMascheroniConstant : ℂ) := by
  rw [hasSum_dCoeff_div_factorial.tsum_eq]
  intro h
  have hzero : (1 / 2 : ℂ) = 0 := by linear_combination -h
  norm_num at hzero

/-! ### 5. Erratum 5: Lemma `lemAnk` Intermediate Steps (`C_H_Zeta.tex`:1214–1245) -/

/-- Printed expression in `C_H_Zeta.tex`:1214. -/
noncomputable def lemAnkPrintedL1214 (k N : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc ((j - 1) * k + 1) (j * k),
    ((m : ℝ)⁻¹ * (((N - j : ℕ) : ℝ) + (periodIndicator k (k * N) m : ℝ)))

/-- Printed expression in `C_H_Zeta.tex`:1215–1216. -/
noncomputable def lemAnkPrintedL1215 (k N : ℕ) : ℝ :=
  (N : ℝ) * Harmonic.genHarmonic (k * N) 1 -
    (∑ j ∈ Finset.Icc 1 N, (j : ℝ) * ∑ m ∈ Finset.Icc 1 k, ((m + (j - 1) * k : ℕ) : ℝ)⁻¹) +
    Harmonic.genHarmonic N 1 / k

/-- Printed expression in `C_H_Zeta.tex`:1228. -/
noncomputable def lemAnkPrintedL1228 (k N : ℕ) : ℝ :=
  (N : ℝ) * Harmonic.genHarmonic (k * N) 1 + Harmonic.genHarmonic N 1 / k -
    Harmonic.genHarmonic (k * N) 1 - N +
    (k : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 k, ((m : ℝ) / k) * (shiftedHarmonic (N - 1) ((m : ℝ) / k)).re

/-- Erratum 5 (`C_H_Zeta.tex`:1214–1228): at `k = 2, N = 1`, the true partial sum is `3 / 2`
whereas L1214, L1215–1216, and L1228 all evaluate to `1 / 2`. -/
theorem erratum5_lemAnk_finite_steps :
    ∑ n ∈ Finset.Icc 1 (2 * 1), periodicHarmonic 2 n = 3 / 2 ∧
      lemAnkPrintedL1214 2 1 = 1 / 2 ∧
      lemAnkPrintedL1215 2 1 = 1 / 2 ∧
      lemAnkPrintedL1228 2 1 = 1 / 2 := by
  have hA1 : periodicHarmonic 2 1 = 1 := by
    simp [periodicHarmonic_def, periodIndicator_def]
  have hA2 : periodicHarmonic 2 2 = 1 / 2 := by
    rw [periodicHarmonic_def, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
    simp [periodIndicator_def]
  have htrue : ∑ n ∈ Finset.Icc 1 (2 * 1), periodicHarmonic 2 n = 3 / 2 := by
    rw [show Finset.Icc 1 (2 * 1) = {1, 2} by decide, Finset.sum_pair (by decide), hA1, hA2]
    norm_num
  have h1214 : lemAnkPrintedL1214 2 1 = 1 / 2 := by
    rw [lemAnkPrintedL1214, show Finset.Icc (1 : ℕ) 1 = {1} by decide, Finset.sum_singleton,
      show Finset.Icc ((1 - 1) * 2 + 1) (1 * 2) = {1, 2} by decide, Finset.sum_pair (by decide)]
    simp [periodIndicator_def]
  have hH1 : Harmonic.genHarmonic 1 1 = 1 := by
    simp [Harmonic.genHarmonic_eq_sum_range]
  have hH2 : Harmonic.genHarmonic 2 1 = 3 / 2 := by
    rw [Harmonic.genHarmonic_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [Real.rpow_neg_one]
  have h1215 : lemAnkPrintedL1215 2 1 = 1 / 2 := by
    rw [lemAnkPrintedL1215, show Finset.Icc (1 : ℕ) 1 = {1} by decide, Finset.sum_singleton,
      show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide, Finset.sum_pair (by decide), Nat.mul_one,
      hH1, hH2]
    norm_num
  have h1228 : lemAnkPrintedL1228 2 1 = 1 / 2 := by
    rw [lemAnkPrintedL1228, show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide,
      Finset.sum_pair (by decide), Nat.mul_one, hH1, hH2, tsub_self, shiftedHarmonic_zero,
      shiftedHarmonic_zero]
    norm_num [Complex.ofReal_ofNat]
  exact ⟨htrue, h1214, h1215, h1228⟩

/-- Erratum 5 (`C_H_Zeta.tex`:1244–1245): at `k = 2`, the intermediate asymptotic with
`\frac{3 - k}{2k} \log N` fails to hold with `O(N⁻¹)` error for every additive constant `c`. -/
theorem erratum5_lemAnk_l1244 (c : ℝ) :
    ¬ ((fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 (2 * N), periodicHarmonic 2 n) -
        ((N : ℝ) * Real.log (2 * N) + (N : ℝ) * (Real.eulerMascheroniConstant - 1) +
          ((3 - (2 : ℝ)) / (2 * 2)) * Real.log N + c))
        =O[atTop] (fun N : ℕ ↦ (N : ℝ)⁻¹)) := by
  intro hO
  let D : ℝ := 1 / 4 * ((stieltjesConst 0 (1 / 2)).re + 2 * (stieltjesConst 0 1).re) - c
  have hmain : (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 (2 * N), periodicHarmonic 2 n) -
      ((N : ℝ) * Real.log (2 * N) + (N : ℝ) * (Real.eulerMascheroniConstant - 1) +
        ((3 - (2 : ℝ)) / (2 * 2)) * Real.log N + c) -
      (1 / 2 * Real.log N + D)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    let eH : ℕ → ℝ := fun N ↦ Harmonic.genHarmonic (2 * N) 1 - Real.log (2 * N) -
      Real.eulerMascheroniConstant
    let eS₁ : ℕ → ℝ := fun N ↦ (shiftedHarmonic (N - 1) ((1 / 2 : ℝ))).re -
      Real.log (((N - 1 : ℕ) : ℝ) + 1 / 2) - (stieltjesConst 0 (1 / 2)).re
    let eS₂ : ℕ → ℝ := fun N ↦ (shiftedHarmonic (N - 1) ((1 : ℝ))).re -
      Real.log (((N - 1 : ℕ) : ℝ) + 1) - (stieltjesConst 0 1).re
    have heH_bound : ∀ᶠ (N : ℕ) in atTop, |(N : ℝ) * eH N| ≤ 1 / 2 := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with (N : ℕ) hN
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
      have hb := abs_harmonic_sub_log_sub_gamma_le (N := 2 * N) (by omega)
      have hb' : |eH N| ≤ ((2 * N : ℕ) : ℝ)⁻¹ := by simpa [eH] using hb
      calc (N : ℝ) * |eH N| ≤ (N : ℝ) * ((2 * N : ℕ) : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg N)
        _ = 1 / 2 := by
            have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            push_cast; field_simp [hN0]
    have heS₁_O : eS₁ =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
      refine Asymptotics.IsBigO.of_bound 2 ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with N _
      have hb := abs_shiftedHarmonic_sub_log_sub_stieltjesConst_le (by norm_num : (0 : ℝ) < 1 / 2)
        (N - 1)
      have hle : (((N - 1 : ℕ) : ℝ) + 1 / 2)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]
        linarith [Nat.cast_nonneg (α := ℝ) (N - 1)]
      rw [norm_one, mul_one, Real.norm_eq_abs]
      exact hb.trans hle
    have heS₂_O : eS₂ =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with N _
      have hb := abs_shiftedHarmonic_sub_log_sub_stieltjesConst_le zero_lt_one (N - 1)
      have hle : (((N - 1 : ℕ) : ℝ) + 1)⁻¹ ≤ 1 := by
        rw [inv_le_one_iff₀]; right; linarith [Nat.cast_nonneg (α := ℝ) (N - 1)]
      rw [one_mul, norm_one, Real.norm_eq_abs]
      exact hb.trans hle
    have hlog_half : (fun N : ℕ ↦ Real.log (((N - 1 : ℕ) : ℝ) + 1 / 2) - Real.log N) =O[atTop]
        (fun _ : ℕ ↦ (1 : ℝ)) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
      have hN_pos : (0 : ℝ) < N := by positivity
      have hsub_eq : ((N - 1 : ℕ) : ℝ) + 1 / 2 = (N : ℝ) - 1 / 2 := by
        rw [Nat.cast_sub (by omega : 1 ≤ N)]; push_cast; ring
      have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
      have hpos : 0 < (N : ℝ) - 1 / 2 := by linarith
      rw [hsub_eq, ← Real.log_div hpos.ne' hN_pos.ne', one_mul, norm_one, Real.norm_eq_abs, abs_le]
      have hup := Real.log_le_sub_one_of_pos (div_pos hpos hN_pos)
      have hinv := Real.log_le_sub_one_of_pos (div_pos hN_pos hpos)
      rw [Real.log_div hN_pos.ne' hpos.ne'] at hinv
      have hq1 : ((N : ℝ) - 1 / 2) / N - 1 ≤ 1 := by
        have : ((N : ℝ) - 1 / 2) / N - 1 = -(1 / 2) / N := by field_simp [hN_pos.ne']; ring
        have hneg : -(1 / 2 : ℝ) / N ≤ 0 := by
          rw [neg_div, neg_nonpos]; positivity
        linarith
      have hq2 : (N : ℝ) / ((N : ℝ) - 1 / 2) - 1 ≤ 1 := by
        rw [div_sub_one hpos.ne', div_le_one hpos]; linarith
      have hflip : Real.log (((N : ℝ) - 1 / 2) / N) =
          -(Real.log N - Real.log ((N : ℝ) - 1 / 2)) := by
        rw [Real.log_div hpos.ne' hN_pos.ne']; ring
      exact ⟨by linarith, by linarith⟩
    have hlog_one : (fun N : ℕ ↦ Real.log (((N - 1 : ℕ) : ℝ) + 1) - Real.log N) =O[atTop]
        (fun _ : ℕ ↦ (1 : ℝ)) := by
      refine Asymptotics.IsBigO.of_bound 0 ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
      have heq : ((N - 1 : ℕ) : ℝ) + 1 = N := by
        rw [Nat.cast_sub hN]; push_cast; ring
      simp [heq]
    have hcomb :
        (fun N : ℕ ↦ (N : ℝ) * eH N +
          1 / 4 * (eS₁ N + (Real.log (((N - 1 : ℕ) : ℝ) + 1 / 2) - Real.log N) +
            2 * (eS₂ N + (Real.log (((N - 1 : ℕ) : ℝ) + 1) - Real.log N))))
          =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
      have heH_O : (fun N : ℕ ↦ (N : ℝ) * eH N) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
        Asymptotics.IsBigO.of_bound (1 / 2) (by
          filter_upwards [heH_bound] with N hN; simpa [Real.norm_eq_abs] using hN)
      exact heH_O.add (((heS₁_O.add hlog_half).add
        ((heS₂_O.add hlog_one).const_mul_left 2)).const_mul_left (1 / 4))
    refine hcomb.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hkN_eq : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
    have hlog2N : Real.log (2 * (N : ℝ)) = Real.log 2 + Real.log N :=
      Real.log_mul two_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    rw [sum_Icc_periodicHarmonic_mul (by omega : 1 ≤ 2) hN,
      show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
    have hm1 : (((1 : ℕ) : ℝ) : ℂ) / ((2 : ℕ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; norm_num
    have hm2 : (((2 : ℕ) : ℝ) : ℂ) / ((2 : ℕ) : ℂ) = ((1 : ℝ) : ℂ) := by push_cast; norm_num
    rw [hm1, hm2]
    dsimp only [eH, eS₁, eS₂, D]
    push_cast
    ring
  have hbig : (fun N : ℕ ↦ 1 / 2 * Real.log N + D) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    have hO_one : (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 (2 * N), periodicHarmonic 2 n) -
        ((N : ℝ) * Real.log (2 * N) + (N : ℝ) * (Real.eulerMascheroniConstant - 1) +
          ((3 - (2 : ℝ)) / (2 * 2)) * Real.log N + c)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
      hO.trans ((Asymptotics.isBigO_iff.mpr ⟨1, by
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
        rw [Real.norm_eq_abs, abs_of_pos (by positivity), one_mul, norm_one]
        exact inv_le_one_iff₀.mpr (Or.inr (by exact_mod_cast hN))⟩))
    exact (hO_one.sub hmain).congr (fun _ ↦ by ring) (fun _ ↦ rfl)
  obtain ⟨M, hM⟩ := hbig.bound
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (2 * (|M| + |D| + 1)))
  have hN_ge : ∀ᶠ n in atTop, n ≥ max N 1 := eventually_ge_atTop (max N 1)
  obtain ⟨n, hn_le, hn_ge⟩ := (hM.and hN_ge).exists
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right N 1) hn_ge
  have hn_gt : Real.exp (2 * (|M| + |D| + 1)) < n :=
    lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left N 1) hn_ge)
  have hlog_gt : 2 * (|M| + |D| + 1) < Real.log n := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hn_gt
  rw [Real.norm_eq_abs, norm_one, mul_one] at hn_le
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg hn1
  have habs_D : 1 / 2 * Real.log n - |D| ≤ |1 / 2 * Real.log n + D| := by
    have := abs_sub_abs_le_abs_sub (1 / 2 * Real.log n) (-D)
    rw [sub_neg_eq_add, abs_neg, abs_of_nonneg (by positivity)] at this
    exact this
  have hM_le : M ≤ |M| := le_abs_self M
  linarith

/-! ### 7. Erratum 7: Lemma `lem3` Taylor-Series Domain (`C_H_Zeta.tex`:1268–1281) -/

/-- Erratum 7 (`C_H_Zeta.tex`:1274–1279): Lemma `lem3` asserts the Taylor series of `f(s, k)`
around `s = 1` for `Re(s) > 0`, whereas at `s = 3` (`Re(3) > 0`) and `k = 1` the series fails to
be summable because `zetaA 1` has a simple pole at `s = 0` with nonzero residue `1 / 2`. -/
theorem erratum7_lem3_series_not_summable :
    ¬ Summable
        (fun m : ℕ ↦ (-1 : ℂ) ^ m * gammaA 1 m / (m.factorial : ℂ) * ((3 : ℂ) - 1) ^ m) := by
  intro hsum
  let c : ℕ → ℂ := fun m ↦ (-1 : ℂ) ^ m * gammaA 1 m / (m.factorial : ℂ)
  have hlim0 : Tendsto (fun m : ℕ ↦ c m * (2 : ℂ) ^ m) atTop (𝓝 0) := by
    have h := hsum.tendsto_atTop_zero
    rwa [show ((3 : ℂ) - 1) = (2 : ℂ) by norm_num] at h
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim0 1 zero_lt_one
  let C : ℝ := max 1 (∑ m ∈ Finset.range N, ‖c m * (2 : ℂ) ^ m‖)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC_le : ∀ m : ℕ, ‖c m * (2 : ℂ) ^ m‖ ≤ C := by
    intro m
    by_cases hm : m < N
    · exact (Finset.single_le_sum (f := fun j ↦ ‖c j * (2 : ℂ) ^ j‖)
        (fun j _ ↦ norm_nonneg _) (Finset.mem_range.mpr hm)).trans (le_max_right _ _)
    · have hlt : ‖c m * (2 : ℂ) ^ m‖ < 1 := by
        simpa [dist_zero_right] using hN m (Nat.le_of_not_lt hm)
      exact hlt.le.trans (le_max_left _ _)
  have hbound : Summable (fun m : ℕ ↦ C * (1 / 2 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C
  let g : ℝ → ℂ := fun t ↦ ∑' m : ℕ, c m * ((t : ℂ) - 1) ^ m
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)
  have hg_lim : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (∑' m : ℕ, c m * ((0 : ℂ) - 1) ^ m)) := by
    refine tendsto_tsum_of_dominated_convergence
      (f := fun t : ℝ ↦ fun m : ℕ ↦ c m * ((t : ℂ) - 1) ^ m)
      (g := fun m : ℕ ↦ c m * ((0 : ℂ) - 1) ^ m)
      (𝓕 := 𝓝[>] (0 : ℝ))
      hbound
      (fun m ↦ by
        have hc : ContinuousAt (fun t : ℝ ↦ c m * ((t : ℂ) - 1) ^ m) 0 :=
          continuousAt_const.mul
            ((Complex.continuous_ofReal.continuousAt.sub continuousAt_const).pow m)
        simpa using hc.continuousWithinAt.tendsto)
      ?_
    filter_upwards [hIoo] with t ht m
    have hsplit : c m * ((t : ℂ) - 1) ^ m =
        (c m * (2 : ℂ) ^ m) * (((t : ℂ) - 1) / 2) ^ m := by
      have hpow : (((t : ℂ) - 1) / 2) ^ m = ((t : ℂ) - 1) ^ m / (2 : ℂ) ^ m := div_pow _ _ _
      rw [hpow]
      field_simp [pow_ne_zero m (by norm_num : (2 : ℂ) ≠ 0)]
    have hnorm_t : ‖((t : ℂ) - 1) / 2‖ ≤ 1 / 2 := by
      rw [norm_div, show ((t : ℂ) - 1) = ((t - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_of_neg (sub_neg.mpr ht.2), show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
      linarith [ht.1]
    rw [hsplit, norm_mul, norm_pow]
    exact mul_le_mul (hC_le m)
      (pow_le_pow_left₀ (norm_nonneg _) hnorm_t m) (by positivity) hC_pos.le
  have ht_lim : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    simpa using (Complex.continuous_ofReal.continuousAt.continuousWithinAt.tendsto :
      Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) : ℂ)))
  have htg_lim : Tendsto (fun t : ℝ ↦ (t : ℂ) * g t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    simpa using ht_lim.mul hg_lim
  have hpole_lim :
      Tendsto
        (fun t : ℝ ↦
          (t : ℂ) * ((1 : ℂ)⁻¹ / ((t : ℂ) - 1) ^ 2 +
            ((Real.eulerMascheroniConstant : ℂ) / (1 : ℕ)) / ((t : ℂ) - 1)))
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    have hsub0 : ContinuousAt (fun t : ℝ ↦ (t : ℂ) - 1) 0 :=
      Complex.continuous_ofReal.continuousAt.sub continuousAt_const
    have hne1 : ((0 : ℝ) : ℂ) - 1 ≠ 0 := by norm_num
    have hc :
        ContinuousAt
          (fun t : ℝ ↦
            (t : ℂ) * ((1 : ℂ)⁻¹ / ((t : ℂ) - 1) ^ 2 +
              ((Real.eulerMascheroniConstant : ℂ) / (1 : ℕ)) / ((t : ℂ) - 1)))
          0 :=
      Complex.continuous_ofReal.continuousAt.mul
        ((continuousAt_const.div (hsub0.pow 2) (pow_ne_zero 2 hne1)).add
          (continuousAt_const.div hsub0 hne1))
    simpa using hc.continuousWithinAt.tendsto
  have hzero_lim : Tendsto (fun t : ℝ ↦ (t : ℂ) * zetaA 1 (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    have hadd := htg_lim.add hpole_lim
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [hIoo] with t ht
    have ht0 : 0 < ‖(t : ℂ) - 1‖ := by
      rw [show ((t : ℂ) - 1) = ((t - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_pos]
      linarith [ht.2]
    have ht1 : ‖(t : ℂ) - 1‖ < 1 := by
      rw [show ((t : ℂ) - 1) = ((t - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_of_neg (sub_neg.mpr ht.2)]
      linarith [ht.1]
    have hlaur := (hasSum_zetaA_laurent_at_one (k := 1) le_rfl ht0 ht1).tsum_eq
    have hg_eq : g t = zetaA 1 (t : ℂ) - (1 : ℂ)⁻¹ / ((t : ℂ) - 1) ^ 2 -
        ((Real.eulerMascheroniConstant : ℂ) / (1 : ℕ)) / ((t : ℂ) - 1) := by
      simpa [g, c] using hlaur
    rw [hg_eq]
    ring
  have hwithin : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨ht_lim, eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦
        Complex.ofReal_ne_zero.mpr ht.ne'⟩
  have hhalf_lim :
      Tendsto (fun t : ℝ ↦ (t : ℂ) * zetaA 1 (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2 : ℂ)) :=
    (tendsto_zetaA_residue_zero_eq_half (k := 1) le_rfl).comp hwithin
  have hneBot : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have heq : (0 : ℂ) = 1 / 2 := tendsto_nhds_unique hzero_lim hhalf_lim
  norm_num at heq

/-- Erratum 7 (`C_H_Zeta.tex`:1274–1279): at `s = 3` (`Re(3) > 0`) and `k = 1`, the Taylor series
of Lemma `lem3` fails to satisfy `HasSum` to `f(3, 1) - (1/1 - γ/1 - C_1)`. -/
theorem erratum7_lem3_not_hasSum :
    (0 : ℝ) < (3 : ℂ).re ∧
      ¬ HasSum
        (fun m : ℕ ↦ (-1 : ℂ) ^ m * gammaA 1 m / (m.factorial : ℂ) * ((3 : ℂ) - 1) ^ m)
        (asympAuxiliary 3 1 -
          ((1 : ℂ) / 1 - (Real.eulerMascheroniConstant : ℂ) / 1 - (asympConst 1 : ℂ))) :=
  ⟨by norm_num, fun h ↦ erratum7_lem3_series_not_summable h.summable⟩

end Papers.arxiv_2403_07123
