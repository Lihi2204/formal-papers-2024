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
public import Papers.arxiv_2403_07123.HankelContinuation
public import Papers.arxiv_2403_07123.HankelIntegral
public import Papers.arxiv_2403_07123.HurwitzZetaPos

import PaperLib.NumberTheory.BernoulliPolynomial.GeneratingKernel
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Laurent Coefficients, Generating Function, and Special Values of $\zeta_{A(k)}(s)$

Formalizes the Laurent coefficient formula for $\gamma_{A(k)}(m)$ (Proposition 3.1 / Eq. (19)),
the generating function Eq. (21) for $D_{n,k}$, the special values $\zeta_{A(k)}(-2m)$ ($m \ge 1$,
Corollary 3.3), and the Laurent expansions of $\zeta_{A(k)}(s)$ around its simple poles $s = 0$
(Corollary 3.4) and $s = 1 - 2j$ ($j \ge 1$, Corollary 3.5) from `C_H_Zeta.tex` (§3, L849–1135).

## Main declarations

- `hasSum_digamma_mul_riemannZeta_sub`, `hasSum_gammaZetaLogDeriv_sub`: local Laurent series
  expansions of $\psi(s)\zeta(s)$ and $\psi(s)\zeta(s) + \zeta'(s)$ around $s = 1$.
- `proposition_ev1`, `gammaA_one`: closed-form evaluation of $\gamma_{A(k)}(m)$ (Proposition 3.1 /
  Eq. (19)) and its $k = 1$ specialization.
- `hasSum_log_exp_sub_one_div`, `hasSum_bernoulliLogCoeff_generating`: generating functions for
  $\log((e^z - 1) / z)$ and $D_{n,k}$ (Eq. (21)).
- `tendsto_digamma_mul_riemannZeta_neg_two_mul`, `zetaA_neg_two_mul`: evaluation of
  $\zeta_{A(k)}(-2m) = \bigl(\frac{k^{2m-1}}{2} - \frac{1}{4m}\bigr) B_{2m}$ for $k, m \ge 1$
  (Corollary 3.3).
- `exists_analyticAt_zetaA_zero`, `tendsto_zetaA_sub_pole_zero`, `zetaA_laurent_zero_isBigO`:
  Laurent expansion $\zeta_{A(k)}(s) = \frac{1}{2s} + \frac{1}{2k} + \frac{\gamma}{2} + O(s)$
  at $s = 0$ (Corollary 3.4).
- `zetaALaurentConstNegOdd`, `exists_analyticAt_zetaA_one_sub_two_mul`,
  `tendsto_zetaA_sub_pole_one_sub_two_mul`, `zetaA_laurent_one_sub_two_mul_isBigO`: Laurent
  expansion of $\zeta_{A(k)}(s)$ at $s = 1 - 2j$ ($j \ge 1$, Corollary 3.5).

## Source correspondence (`C_H_Zeta.tex`)

- Laurent series of $\psi(s)\zeta(s)$ (L895–902) and Proposition 3.1 / Eq. (19) (L852–932):
  `hasSum_digamma_mul_riemannZeta_sub`, `hasSum_gammaZetaLogDeriv_sub`, `proposition_ev1`.
- Generating function Eq. (21) (L954–973) & Corollary 3.3 (L975–1019):
  `hasSum_log_exp_sub_one_div`, `hasSum_bernoulliLogCoeff_generating`,
  `tendsto_digamma_mul_riemannZeta_neg_two_mul`, `zetaA_neg_two_mul`.
- Corollary 3.4 (L1030–1068) and Corollary 3.5 (L1070–1135):
  `exists_analyticAt_zetaA_zero`, `tendsto_zetaA_sub_pole_zero`, `zetaA_laurent_zero_isBigO`,
  `zetaALaurentConstNegOdd`, `exists_analyticAt_zetaA_one_sub_two_mul`,
  `tendsto_zetaA_sub_pole_one_sub_two_mul`, `zetaA_laurent_one_sub_two_mul_isBigO`.

## Formalization notes

None in the $\zeta_{A(k)}$ and $\gamma_{A(k)}$ results formalized in this module
(`C_H_Zeta.tex`:849–932, 951–1135).
-/

public section

open Complex Real Filter MeasureTheory Finset
open scoped Topology

namespace Papers.arxiv_2403_07123

/-! ### Private Algebraic and Analytic Helpers -/

private lemma add_natCast_ne_zero_of_mem_ball_one {z : ℂ} (hz : z ∈ Metric.ball (1 : ℂ) 1)
    (n : ℕ) : z + (n : ℂ) ≠ 0 := by
  intro h
  have hnorm : ‖z - 1‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have h1 : z - 1 = -((n + 1 : ℕ) : ℂ) := by push_cast; linear_combination h
  rw [h1, norm_neg, Complex.norm_natCast] at hnorm
  have hle : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  linarith

private lemma ofReal_inv_cpow_eq_cpow_neg {k : ℕ} (hk : 1 ≤ k) (z : ℂ) :
    (((k : ℝ)⁻¹ : ℝ) : ℂ) ^ z = (k : ℂ) ^ (-z) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_pos.ne'
  have hpow_ne : (k : ℂ) ^ z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hk_ne)
  have hmul : (((k : ℝ)⁻¹ : ℝ) : ℂ) ^ z * (k : ℂ) ^ z = 1 := by
    rw [← Complex.ofReal_natCast,
      ← Complex.mul_cpow_ofReal_nonneg (inv_nonneg.mpr hk_pos.le) hk_pos.le z,
      ← Complex.ofReal_mul, inv_mul_cancel₀ hk_pos.ne', Complex.ofReal_one, Complex.one_cpow]
  rw [Complex.cpow_neg]
  exact mul_right_cancel₀ hpow_ne (hmul.trans (inv_mul_cancel₀ hpow_ne).symm)

private lemma ofReal_realBernoulliEval (m : ℕ) (u : ℝ) :
    (realBernoulliEval m u : ℂ) = Polynomial.aeval (u : ℂ) (Polynomial.bernoulli m) := by
  rw [realBernoulliEval_def, Polynomial.eval_map, Polynomial.aeval_def,
    ← Complex.ofRealHom_eq_coe, Polynomial.hom_eval₂, Complex.ofRealHom_eq_coe]
  rfl

private lemma iteratedDeriv_dslope_zero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (m : ℕ) :
    iteratedDeriv m (dslope f 0) 0 = iteratedDeriv (m + 1) f 0 / ((m : ℂ) + 1) := by
  have hd : AnalyticAt ℂ (dslope f 0) 0 := hf.dslope 0
  have hrel : (fun z : ℂ ↦ z * dslope f 0 z) = fun z : ℂ ↦ f z - f 0 := by
    ext z; simpa [sub_zero, smul_eq_mul] using sub_smul_dslope f 0 z
  have h1 : iteratedDeriv (m + 1) (fun z : ℂ ↦ z * dslope f 0 z) 0 =
      iteratedDeriv (m + 1) f 0 := by
    rw [hrel, iteratedDeriv_fun_sub hf.contDiffAt contDiffAt_const, iteratedDeriv_const]
    simp
  have hmul : iteratedDeriv (m + 1) (fun z : ℂ ↦ z * dslope f 0 z) 0 =
      ((m : ℂ) + 1) * iteratedDeriv m (dslope f 0) 0 := by
    rw [iteratedDeriv_fun_mul (f := fun z : ℂ ↦ z) contDiffAt_id hd.contDiffAt,
      Finset.sum_eq_single 1]
    · simp only [Nat.choose_one_right, iteratedDeriv_fun_id_zero, ↓reduceIte, mul_one,
        Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    · intro i _ hi; simp [iteratedDeriv_fun_id_zero, hi]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega : 1 < m + 1 + 1)) hnot
  have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  rw [hmul] at h1
  exact eq_div_of_mul_eq hm1 (by rw [mul_comm]; exact h1)

private noncomputable def expQuot (z : ℂ) : ℂ := dslope Complex.exp 0 z

private lemma expQuot_zero : expQuot 0 = 1 := by
  simp [expQuot, dslope_same, Complex.deriv_exp]

private lemma expQuot_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    expQuot z = (Complex.exp z - 1) / z := by
  simp [expQuot, dslope_of_ne _ hz, slope_def_field]

private lemma differentiable_expQuot : Differentiable ℂ expQuot := by
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr
    Complex.differentiable_exp.differentiableOn

private lemma expQuot_mem_slitPlane {z : ℂ} (hz : ‖z‖ < 1) :
    expQuot z ∈ Complex.slitPlane := by
  refine Complex.ball_one_subset_slitPlane ?_
  rw [Metric.mem_ball, dist_eq_norm]
  by_cases hz0 : z = 0
  · subst hz0; simp [expQuot_zero]
  · rw [expQuot_of_ne_zero hz0, div_sub_one hz0, norm_div]
    calc ‖Complex.exp z - 1 - z‖ / ‖z‖
        ≤ ‖z‖ ^ 2 / ‖z‖ := by gcongr; exact Complex.norm_exp_sub_one_sub_id_le hz.le
      _ = ‖z‖ := by rw [sq, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hz0)]
      _ < 1 := hz

private noncomputable def logExpQuot (z : ℂ) : ℂ := Complex.log (expQuot z)

private lemma logExpQuot_zero : logExpQuot 0 = 0 := by
  simp [logExpQuot, expQuot_zero]

private lemma analyticOnNhd_logExpQuot : AnalyticOnNhd ℂ logExpQuot (Metric.ball 0 1) :=
  AnalyticOnNhd.clog
    ((differentiable_expQuot.differentiableOn.analyticOnNhd isOpen_univ).mono (Set.subset_univ _))
    (fun _ hz ↦ expQuot_mem_slitPlane (by simpa using hz))

private lemma deriv_logExpQuot_eq_dslope_bernoulli {z : ℂ} (hz : ‖z‖ < 1) :
    deriv logExpQuot z = dslope (Bernoulli.bernoulliGenKernel 1) 0 z := by
  have hof_ne : ∀ {w : ℂ}, w ≠ 0 → ‖w‖ < 1 →
      deriv logExpQuot w = dslope (Bernoulli.bernoulliGenKernel 1) 0 w := by
    intro w hw0 hw1
    have hw2pi : ‖w‖ < 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hexp_ne : Complex.exp w - 1 ≠ 0 :=
      Bernoulli.exp_sub_one_ne_zero_of_norm_lt_two_pi hw0 hw2pi
    have hd_eq : HasDerivAt expQuot ((w * Complex.exp w - (Complex.exp w - 1)) / w ^ 2) w := by
      refine (((((Complex.hasDerivAt_exp w).sub_const 1).div (hasDerivAt_id' w)
        hw0).congr_deriv (by ring))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hw0] with u hu
      exact expQuot_of_ne_zero hu
    have hd_log : HasDerivAt logExpQuot
        (((w * Complex.exp w - (Complex.exp w - 1)) / w ^ 2) / expQuot w) w :=
      ((Complex.hasDerivAt_log (expQuot_mem_slitPlane hw1)).comp w hd_eq).congr_deriv (by ring)
    rw [hd_log.deriv, expQuot_of_ne_zero hw0, dslope_of_ne _ hw0, slope_def_field, sub_zero,
      Bernoulli.bernoulliGenKernel_zero, Bernoulli.bernoulliGenKernel_of_ne_zero 1 hw0, one_mul]
    field_simp [hw0, hexp_ne]
  by_cases hz0 : z = 0
  · subst hz0
    have hc1 : ContinuousAt (deriv logExpQuot) 0 :=
      (analyticOnNhd_logExpQuot.deriv 0 (by simp)).continuousAt
    have hc2 : ContinuousAt (dslope (Bernoulli.bernoulliGenKernel 1) 0) 0 :=
      ((Bernoulli.analyticOnNhd_bernoulliGenKernel 1).dslope 0 0
        (by simp [Real.pi_pos])).continuousAt
    let u : ℕ → ℂ := fun n ↦ ((n + 2 : ℕ) : ℂ)⁻¹
    have hu_lim : Tendsto u atTop (𝓝 (0 : ℂ)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2)))).congr
        fun n ↦ by simp [u]
    refine tendsto_nhds_unique (hc1.tendsto.comp hu_lim)
      ((hc2.tendsto.comp hu_lim).congr fun n ↦ ?_)
    have hn_ne : u n ≠ 0 := by simp only [u, ne_eq, inv_eq_zero, Nat.cast_eq_zero]; omega
    have hn_norm : ‖u n‖ < 1 := by
      simp only [u, norm_inv, Complex.norm_natCast, inv_lt_one_iff₀]
      exact Or.inr (by exact_mod_cast (by omega : 1 < n + 2))
    exact (hof_ne hn_ne hn_norm).symm
  · exact hof_ne hz0 hz

/-! ### 1. Laurent Expansions at $s = 1$ and Proposition 3.1 -/

/-- Local Laurent expansion of $\psi(s)\zeta(s)$ around $s = 1$ (`C_H_Zeta.tex`, L895–902):
for $0 < \|s - 1\| < 1$,
$$\psi(s)\zeta(s) - \frac{\psi(1)}{s - 1}
  = \sum_{n=0}^\infty \left(\frac{\psi^{(n+1)}(1)}{n + 1} +
    \sum_{v=0}^n \binom{n}{v}(-1)^{n-v}\gamma(n-v)\psi^{(v)}(1)\right)
    \frac{(s - 1)^n}{n!}.$$ -/
theorem hasSum_digamma_mul_riemannZeta_sub {s : ℂ} (hs0 : s ≠ 1) (hs1 : ‖s - 1‖ < 1) :
    HasSum
      (fun n : ℕ ↦
        (Complex.polygamma (n + 1) 1 / ((n : ℂ) + 1) +
          ∑ v ∈ Finset.range (n + 1),
            (n.choose v : ℂ) * (-1 : ℂ) ^ (n - v) * stieltjesConst (n - v) 1 *
              Complex.polygamma v 1) / (n.factorial : ℂ) * (s - 1) ^ n)
      (Complex.digamma s * riemannZeta s - Complex.digamma 1 / (s - 1)) := by
  let f : ℂ → ℂ := fun z ↦ dslope Complex.digamma 1 z + Complex.digamma z * riemannZeta₀ z
  have hdig_diff : DifferentiableOn ℂ Complex.digamma (Metric.ball (1 : ℂ) 1) :=
    fun z hz ↦ by
      have hd := Complex.differentiableAt_polygamma 0 (add_natCast_ne_zero_of_mem_ball_one hz)
      rw [show Complex.polygamma 0 = Complex.digamma from funext Complex.polygamma_zero] at hd
      exact hd.differentiableWithinAt
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (1 : ℂ) 1) :=
    ((Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds (by simp))).mpr hdig_diff).add
      (hdig_diff.mul (differentiable_riemannZeta₀.differentiableOn.mono (Set.subset_univ _)))
  have hf_an : AnalyticAt ℂ f 1 :=
    hf_diff.analyticOnNhd Metric.isOpen_ball 1 (by simp)
  have hf_eq : ∀ z : ℂ, z ≠ 1 →
      f z = Complex.digamma z * riemannZeta z - Complex.digamma 1 / (z - 1) := fun z hz1 ↦ by
    have hds :
        dslope Complex.digamma 1 z = (Complex.digamma z - Complex.digamma 1) / (z - 1) := by
      rw [dslope_of_ne _ hz1, slope_def_field, div_eq_mul_inv]
    dsimp only [f]; rw [riemannZeta_eq_inv_sub_add hz1, hds]; ring
  obtain ⟨h, hh_an, hev_h, hder_h⟩ := exists_analyticAt_digamma_mul_riemannZeta_one
  have hev_fh : f =ᶠ[𝓝[≠] (1 : ℂ)] h := by
    filter_upwards [hev_h, self_mem_nhdsWithin] with z hz (hz1 : z ≠ 1)
    rw [hf_eq z hz1, hz]
  have hf_one : f 1 = h 1 :=
    tendsto_nhds_unique
      (hf_an.continuousAt.continuousWithinAt.tendsto.congr' hev_fh)
      hh_an.continuousAt.continuousWithinAt.tendsto
  have hev_nhds : f =ᶠ[𝓝 (1 : ℂ)] h := by
    filter_upwards [eventually_nhdsWithin_iff.mp hev_fh] with z hz
    rcases eq_or_ne z 1 with rfl | hz1
    · exact hf_one
    · exact hz hz1
  have hs_mem : s ∈ Metric.ball (1 : ℂ) 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hs1
  have hts := Complex.hasSum_taylorSeries_on_ball hf_diff hs_mem
  rw [hf_eq s hs0] at hts
  refine hts.congr_fun fun n ↦ ?_
  rw [hev_nhds.iteratedDeriv_eq n, hder_h n, smul_eq_mul, smul_eq_mul, div_eq_mul_inv]
  ring

/-- Local Laurent expansion of `gammaZetaLogDeriv s = ψ(s)ζ(s) + ζ'(s)` around $s = 1$:
for $0 < \|s - 1\| < 1$,
$$\psi(s)\zeta(s) + \zeta'(s) + \frac{1}{(s - 1)^2} - \frac{\psi(1)}{s - 1}
  = \sum_{n=0}^\infty \left(\frac{\psi^{(n+1)}(1)}{n + 1} +
    \sum_{v=0}^n \binom{n}{v}(-1)^{n-v}\gamma(n-v)\psi^{(v)}(1) +
    (-1)^{n+1}\gamma(n+1)\right) \frac{(s - 1)^n}{n!}.$$ -/
theorem hasSum_gammaZetaLogDeriv_sub {s : ℂ} (hs0 : s ≠ 1) (hs1 : ‖s - 1‖ < 1) :
    HasSum
      (fun n : ℕ ↦
        (Complex.polygamma (n + 1) 1 / ((n : ℂ) + 1) +
          (∑ v ∈ Finset.range (n + 1),
            (n.choose v : ℂ) * (-1 : ℂ) ^ (n - v) * stieltjesConst (n - v) 1 *
              Complex.polygamma v 1) +
          (-1 : ℂ) ^ (n + 1) * stieltjesConst (n + 1) 1) / (n.factorial : ℂ) *
          (s - 1) ^ n)
      (gammaZetaLogDeriv s + (s - 1)⁻¹ ^ 2 - Complex.digamma 1 / (s - 1)) := by
  let g : ℂ → ℂ := fun z ↦
    dslope Complex.digamma 1 z + Complex.digamma z * riemannZeta₀ z + deriv riemannZeta₀ z
  have hdig_diff : DifferentiableOn ℂ Complex.digamma (Metric.ball (1 : ℂ) 1) :=
    fun z hz ↦ by
      have hd := Complex.differentiableAt_polygamma 0 (add_natCast_ne_zero_of_mem_ball_one hz)
      rw [show Complex.polygamma 0 = Complex.digamma from funext Complex.polygamma_zero] at hd
      exact hd.differentiableWithinAt
  have hzeta0_der : Differentiable ℂ (deriv riemannZeta₀) := fun z ↦
    (differentiable_riemannZeta₀.analyticAt z).deriv.differentiableAt
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (1 : ℂ) 1) :=
    (((Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds (by simp))).mpr
      hdig_diff).add
      (hdig_diff.mul (differentiable_riemannZeta₀.differentiableOn.mono (Set.subset_univ _)))).add
      (hzeta0_der.differentiableOn.mono (Set.subset_univ _))
  have hg_an : AnalyticAt ℂ g 1 := hg_diff.analyticOnNhd Metric.isOpen_ball 1 (by simp)
  have hg_eq : ∀ z ∈ Metric.ball (1 : ℂ) 1, z ≠ 1 →
      g z = gammaZetaLogDeriv z + (z - 1)⁻¹ ^ 2 - Complex.digamma 1 / (z - 1) := by
    intro z hz hz1
    have hneg : ∀ n : ℕ, z ≠ -(n : ℂ) := fun n hn ↦
      add_natCast_ne_zero_of_mem_ball_one hz n (by linear_combination hn)
    have hds :
        dslope Complex.digamma 1 z = (Complex.digamma z - Complex.digamma 1) / (z - 1) := by
      rw [dslope_of_ne _ hz1, slope_def_field, div_eq_mul_inv]
    rw [gammaZetaLogDeriv_eq hz1 hneg, deriv_riemannZeta_eq_neg_inv_sub_sq_add hz1]
    dsimp only [g]
    rw [riemannZeta_eq_inv_sub_add hz1, hds]
    ring
  obtain ⟨h, hh_an, hev_h, hder_h⟩ := exists_analyticAt_gammaZetaLogDeriv_one
  have hev_gh : g =ᶠ[𝓝[≠] (1 : ℂ)] h := by
    filter_upwards [hev_h, nhdsWithin_le_nhds (Metric.ball_mem_nhds (1 : ℂ) one_pos),
      self_mem_nhdsWithin] with z hz hz_ball (hz1 : z ≠ 1)
    rw [hg_eq z hz_ball hz1, hz]
  have hg_one : g 1 = h 1 :=
    tendsto_nhds_unique
      (hg_an.continuousAt.continuousWithinAt.tendsto.congr' hev_gh)
      hh_an.continuousAt.continuousWithinAt.tendsto
  have hev_nhds : g =ᶠ[𝓝 (1 : ℂ)] h := by
    filter_upwards [eventually_nhdsWithin_iff.mp hev_gh] with z hz
    rcases eq_or_ne z 1 with rfl | hz1
    · exact hg_one
    · exact hz hz1
  have hs_mem : s ∈ Metric.ball (1 : ℂ) 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hs1
  have hts := Complex.hasSum_taylorSeries_on_ball hg_diff hs_mem
  rw [hg_eq s hs_mem hs0] at hts
  refine hts.congr_fun fun n ↦ ?_
  rw [hev_nhds.iteratedDeriv_eq n, hder_h n, smul_eq_mul, smul_eq_mul, div_eq_mul_inv]
  ring

private lemma laurentCoeffAtOne_hankelMellinTerm_add_riemannZeta {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    laurentCoeffAtOne (fun z : ℂ ↦ hankelMellinTerm k z + riemannZeta (z + 1)) 0 0 m =
      (-1 : ℂ) ^ m * iteratedDeriv m riemannZeta 2 +
        (-1 : ℂ) ^ m * ∑ v ∈ Finset.range (m + 1),
          (m.choose v : ℂ) * invGammaDerivAtOne (m - v) * zetaAI v k := by
  have h1 : AnalyticAt ℂ (hankelMellinTerm k) 1 :=
    analyticOnNhd_hankelMellinTerm hk 1 (Set.mem_univ _)
  have h2 : AnalyticAt ℂ (fun z : ℂ ↦ riemannZeta (z + 1)) 1 :=
    (analyticOn_riemannZeta 2 (by norm_num)).fun_comp_of_eq (by fun_prop) (by norm_num)
  have hev : (fun z : ℂ ↦ (hankelMellinTerm k z + riemannZeta (z + 1)) -
      (0 : ℂ) / (z - 1) ^ 2 - (0 : ℂ) / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)]
      fun z : ℂ ↦ hankelMellinTerm k z + riemannZeta (z + 1) := by
    filter_upwards with z; simp
  rw [laurentCoeffAtOne_eq_of_analyticAt m (h1.add h2) hev,
    iteratedDeriv_add h1.contDiffAt h2.contDiffAt,
    iteratedDeriv_hankelMellinTerm_one hk m,
    congrFun (iteratedDeriv_comp_add_const m riemannZeta 1) 1,
    show (1 : ℂ) + 1 = 2 by norm_num]
  ring

private lemma laurentCoeffAtOne_riemannZeta_mul_log (k m : ℕ) :
    laurentCoeffAtOne (fun z : ℂ ↦ riemannZeta z * Complex.log k) 0 (Complex.log k) m =
      stieltjesConst m 1 * Complex.log k := by
  have h_an : AnalyticAt ℂ (fun z : ℂ ↦ riemannZeta₀ z * Complex.log k) 1 :=
    (differentiable_riemannZeta₀.analyticAt 1).mul analyticAt_const
  have hev : (fun z : ℂ ↦ riemannZeta z * Complex.log k - (0 : ℂ) / (z - 1) ^ 2 -
      Complex.log k / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)]
      fun z : ℂ ↦ riemannZeta₀ z * Complex.log k := by
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 1)
    rw [riemannZeta_eq_inv_sub_add hz]; ring
  rw [laurentCoeffAtOne_eq_of_analyticAt m h_an hev,
    show (fun z : ℂ ↦ riemannZeta₀ z * Complex.log k) =
      fun z : ℂ ↦ Complex.log k * riemannZeta₀ z from funext fun z ↦ mul_comm _ _,
    iteratedDeriv_const_mul_field (Complex.log k),
    show riemannZeta₀ = hurwitzZetaReg 1 from (funext hurwitzZetaReg_one).symm,
    stieltjesConst_def]
  ring

private lemma ev1_alg_helper {k : ℕ} (hk : 1 ≤ k) (m : ℕ) {A : ℂ}
    (hL : (-1 : ℂ) ^ m * iteratedDeriv m riemannZeta 2 +
        (-1 : ℂ) ^ m * ∑ v ∈ Finset.range (m + 1),
          (m.choose v : ℂ) * invGammaDerivAtOne (m - v) * zetaAI v k = A) :
    A -
      ((-1 : ℂ) ^ m *
          ((k : ℂ)⁻¹ * (-1 : ℂ) * (-Complex.log k) ^ (m + 2) / (((m : ℂ) + 1) * ((m : ℂ) + 2)) +
            (k : ℂ)⁻¹ * (Complex.digamma 1 - Complex.log k) * (-Complex.log k) ^ (m + 1) /
              ((m : ℂ) + 1)) +
        (k : ℂ)⁻¹ * ∑ j ∈ Finset.range (m + 1),
          (m.choose j : ℂ) * (-1 : ℂ) ^ (m - j) * (-Complex.log k) ^ (m - j) *
            ((-1 : ℂ) ^ j *
                (Complex.polygamma (j + 1) 1 / ((j : ℂ) + 1) +
                  (∑ v ∈ Finset.range (j + 1),
                    (j.choose v : ℂ) * (-1 : ℂ) ^ (j - v) * stieltjesConst (j - v) 1 *
                      Complex.polygamma v 1) +
                  (-1 : ℂ) ^ (j + 1) * stieltjesConst (j + 1) 1) -
              stieltjesConst j 1 * Complex.log k)) =
      (-1 : ℂ) ^ m * iteratedDeriv m riemannZeta 2 -
        (k : ℂ)⁻¹ * ∑ v ∈ Finset.range (m + 1),
          ((m.choose v : ℂ) * Complex.polygamma (v + 1) 1 / ((v : ℂ) + 1) *
            (-1 : ℂ) ^ v * (Complex.log k) ^ (m - v)) +
        (-1 : ℂ) ^ m * ∑ v ∈ Finset.range (m + 1),
          ((m.choose v : ℂ) * invGammaDerivAtOne (m - v) * zetaAI v k) +
        (Complex.digamma 1 - ((m : ℂ) + 1) / ((m : ℂ) + 2) * Complex.log k) *
          (Complex.log k) ^ (m + 1) / ((k : ℂ) * ((m : ℂ) + 1)) +
        (k : ℂ)⁻¹ * ∑ v ∈ Finset.range (m + 1),
          ((m.choose v : ℂ) * (stieltjesConst v 1 * Complex.log k +
            stieltjesConst (v + 1) 1) * (Complex.log k) ^ (m - v)) -
        (k : ℂ)⁻¹ * ∑ j ∈ Finset.range (m + 1),
          ((m.choose j : ℂ) * (-1 : ℂ) ^ j * (Complex.log k) ^ (m - j) *
            ∑ v ∈ Finset.range (j + 1),
              ((j.choose v : ℂ) * (-1 : ℂ) ^ v * Complex.polygamma (j - v) 1 *
                stieltjesConst v 1)) := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hm2 : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : m + 2 ≠ 0)
  have hneg_sq : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hpow1 : (-Complex.log k) ^ (m + 1) = (-1 : ℂ) ^ m * -(Complex.log k ^ (m + 1)) := by
    rw [neg_eq_neg_one_mul, mul_pow, pow_succ', neg_one_mul]
    ring
  have hpow2 : (-Complex.log k) ^ (m + 2) = (-1 : ℂ) ^ m * (Complex.log k) ^ (m + 2) := by
    rw [neg_eq_neg_one_mul, mul_pow, pow_add, pow_two, neg_one_mul, neg_neg, mul_one]
  have hpoly :
      -((-1 : ℂ) ^ m *
          ((k : ℂ)⁻¹ * (-1 : ℂ) * (-Complex.log k) ^ (m + 2) / (((m : ℂ) + 1) * ((m : ℂ) + 2)) +
            (k : ℂ)⁻¹ * (Complex.digamma 1 - Complex.log k) * (-Complex.log k) ^ (m + 1) /
              ((m : ℂ) + 1))) =
        (Complex.digamma 1 - ((m : ℂ) + 1) / ((m : ℂ) + 2) * Complex.log k) *
          (Complex.log k) ^ (m + 1) / ((k : ℂ) * ((m : ℂ) + 1)) := by
    rw [hpow1, hpow2]
    calc -((-1 : ℂ) ^ m *
            ((k : ℂ)⁻¹ * (-1 : ℂ) * ((-1 : ℂ) ^ m * Complex.log k ^ (m + 2)) /
                (((m : ℂ) + 1) * ((m : ℂ) + 2)) +
              (k : ℂ)⁻¹ * (Complex.digamma 1 - Complex.log k) *
                ((-1 : ℂ) ^ m * -(Complex.log k ^ (m + 1))) / ((m : ℂ) + 1)))
        = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) *
            ((k : ℂ)⁻¹ * Complex.log k ^ (m + 2) / (((m : ℂ) + 1) * ((m : ℂ) + 2)) +
              (k : ℂ)⁻¹ * (Complex.digamma 1 - Complex.log k) * Complex.log k ^ (m + 1) /
                ((m : ℂ) + 1)) := by ring
      _ = _ := by
          rw [hneg_sq, one_mul,
            show Complex.log k ^ (m + 2) = Complex.log k ^ (m + 1) * Complex.log k from
              pow_succ _ _]
          field_simp [hk0, hm1, hm2]
          ring
  have hsum_eq :
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℂ) * (-1 : ℂ) ^ (m - j) * (-Complex.log k) ^ (m - j) *
          ((-1 : ℂ) ^ j *
              (Complex.polygamma (j + 1) 1 / ((j : ℂ) + 1) +
                (∑ v ∈ Finset.range (j + 1),
                  (j.choose v : ℂ) * (-1 : ℂ) ^ (j - v) * stieltjesConst (j - v) 1 *
                    Complex.polygamma v 1) +
                (-1 : ℂ) ^ (j + 1) * stieltjesConst (j + 1) 1) -
            stieltjesConst j 1 * Complex.log k) =
        (∑ v ∈ Finset.range (m + 1),
            ((m.choose v : ℂ) * Complex.polygamma (v + 1) 1 / ((v : ℂ) + 1) *
              (-1 : ℂ) ^ v * (Complex.log k) ^ (m - v))) -
          (∑ v ∈ Finset.range (m + 1),
            ((m.choose v : ℂ) * (stieltjesConst v 1 * Complex.log k +
              stieltjesConst (v + 1) 1) * (Complex.log k) ^ (m - v))) +
          (∑ j ∈ Finset.range (m + 1),
            ((m.choose j : ℂ) * (-1 : ℂ) ^ j * (Complex.log k) ^ (m - j) *
              ∑ v ∈ Finset.range (j + 1),
                ((j.choose v : ℂ) * (-1 : ℂ) ^ v * Complex.polygamma (j - v) 1 *
                  stieltjesConst v 1))) := by
    have hsplit : ∀ j ∈ Finset.range (m + 1),
        (m.choose j : ℂ) * (-1 : ℂ) ^ (m - j) * (-Complex.log k) ^ (m - j) *
          ((-1 : ℂ) ^ j *
              (Complex.polygamma (j + 1) 1 / ((j : ℂ) + 1) +
                (∑ v ∈ Finset.range (j + 1),
                  (j.choose v : ℂ) * (-1 : ℂ) ^ (j - v) * stieltjesConst (j - v) 1 *
                    Complex.polygamma v 1) +
                (-1 : ℂ) ^ (j + 1) * stieltjesConst (j + 1) 1) -
            stieltjesConst j 1 * Complex.log k) =
          ((m.choose j : ℂ) * Complex.polygamma (j + 1) 1 / ((j : ℂ) + 1) *
            (-1 : ℂ) ^ j * (Complex.log k) ^ (m - j)) -
          ((m.choose j : ℂ) * (stieltjesConst j 1 * Complex.log k +
            stieltjesConst (j + 1) 1) * (Complex.log k) ^ (m - j)) +
          ((m.choose j : ℂ) * (-1 : ℂ) ^ j * (Complex.log k) ^ (m - j) *
            ∑ v ∈ Finset.range (j + 1),
              ((j.choose v : ℂ) * (-1 : ℂ) ^ v * Complex.polygamma (j - v) 1 *
                stieltjesConst v 1)) := by
      intro j _
      have hlog_mj : (-1 : ℂ) ^ (m - j) * (-Complex.log k) ^ (m - j) =
          (Complex.log k) ^ (m - j) := by
        rw [← mul_pow, neg_one_mul, neg_neg]
      have hneg_j : (-1 : ℂ) ^ j * (-1 : ℂ) ^ (j + 1) = -1 := by
        rw [pow_succ, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
      have hreflect :
          ∑ v ∈ Finset.range (j + 1),
            (j.choose v : ℂ) * (-1 : ℂ) ^ (j - v) * stieltjesConst (j - v) 1 *
              Complex.polygamma v 1 =
          ∑ v ∈ Finset.range (j + 1),
            (j.choose v : ℂ) * (-1 : ℂ) ^ v * Complex.polygamma (j - v) 1 *
              stieltjesConst v 1 := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hvj : v ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
        rw [Nat.add_sub_cancel, Nat.sub_sub_self hvj, Nat.choose_symm hvj]
        ring
      rw [mul_assoc (m.choose j : ℂ), hlog_mj, hreflect]
      calc (m.choose j : ℂ) * (Complex.log k) ^ (m - j) *
            ((-1 : ℂ) ^ j *
                (Complex.polygamma (j + 1) 1 / ((j : ℂ) + 1) +
                  (∑ v ∈ Finset.range (j + 1),
                    (j.choose v : ℂ) * (-1 : ℂ) ^ v * Complex.polygamma (j - v) 1 *
                      stieltjesConst v 1) +
                  (-1 : ℂ) ^ (j + 1) * stieltjesConst (j + 1) 1) -
              stieltjesConst j 1 * Complex.log k)
          = ((m.choose j : ℂ) * Complex.polygamma (j + 1) 1 / ((j : ℂ) + 1) *
              (-1 : ℂ) ^ j * (Complex.log k) ^ (m - j)) -
            ((m.choose j : ℂ) * (stieltjesConst j 1 * Complex.log k -
              ((-1 : ℂ) ^ j * (-1 : ℂ) ^ (j + 1)) * stieltjesConst (j + 1) 1) *
              (Complex.log k) ^ (m - j)) +
            ((m.choose j : ℂ) * (-1 : ℂ) ^ j * (Complex.log k) ^ (m - j) *
              ∑ v ∈ Finset.range (j + 1),
                ((j.choose v : ℂ) * (-1 : ℂ) ^ v * Complex.polygamma (j - v) 1 *
                  stieltjesConst v 1)) := by ring
        _ = _ := by rw [hneg_j, neg_one_mul, sub_neg_eq_add]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← hL, hsum_eq]
  linear_combination hpoly

/-- Proposition 3.1 (`C_H_Zeta.tex`, Eq. (19), L852–874): explicit formula for the Stieltjes
constants $\gamma_{A(k)}(m)$ of $\zeta_{A(k)}(s)$ around $s = 1$ for all $k \ge 1$ and
$m \in \mathbb{N}$. -/
theorem proposition_ev1 {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    gammaA k m =
      (-1 : ℂ) ^ m * iteratedDeriv m riemannZeta 2 -
        (k : ℂ)⁻¹ * ∑ v ∈ Finset.range (m + 1),
          ((m.choose v : ℂ) * Complex.polygamma (v + 1) 1 / ((v : ℂ) + 1) *
            (-1 : ℂ) ^ v * (Complex.log k) ^ (m - v)) +
        (-1 : ℂ) ^ m * ∑ v ∈ Finset.range (m + 1),
          ((m.choose v : ℂ) * invGammaDerivAtOne (m - v) * zetaAI v k) +
        (Complex.digamma 1 - ((m : ℂ) + 1) / ((m : ℂ) + 2) * Complex.log k) *
          (Complex.log k) ^ (m + 1) / ((k : ℂ) * ((m : ℂ) + 1)) +
        (k : ℂ)⁻¹ * ∑ v ∈ Finset.range (m + 1),
          ((m.choose v : ℂ) * (stieltjesConst v 1 * Complex.log k + stieltjesConst (v + 1) 1) *
            (Complex.log k) ^ (m - v)) -
        (k : ℂ)⁻¹ * ∑ j ∈ Finset.range (m + 1),
          ((m.choose j : ℂ) * (-1 : ℂ) ^ j * (Complex.log k) ^ (m - j) *
            ∑ v ∈ Finset.range (j + 1),
              ((j.choose v : ℂ) * (-1 : ℂ) ^ v * Complex.polygamma (j - v) 1 *
                stieltjesConst v 1)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  let b : ℝ := (k : ℝ)⁻¹
  have hb_pos : 0 < b := inv_pos.mpr hk_pos
  have hb_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_pos.ne'
  have hlog_b : (Real.log b : ℂ) = -Complex.log k := by
    rw [show b = (k : ℝ)⁻¹ from rfl, Real.log_inv, Complex.ofReal_neg,
      Complex.ofReal_log hk_pos.le, Complex.ofReal_natCast]
  let L : ℂ → ℂ := fun z ↦ hankelMellinTerm k z + riemannZeta (z + 1)
  let R : ℂ → ℂ := fun z ↦ (b : ℂ) ^ z * (gammaZetaLogDeriv z - riemannZeta z * Complex.log k)
  have hL_reg : ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun z ↦ L z - (0 : ℂ) / (z - 1) ^ 2 - (0 : ℂ) / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] h := by
    refine ⟨L, (analyticOnNhd_hankelMellinTerm hk 1 (Set.mem_univ _)).add
      ((analyticOn_riemannZeta 2 (by norm_num)).fun_comp_of_eq (by fun_prop) (by norm_num)), ?_⟩
    filter_upwards with z; simp
  have hg_reg : ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun z ↦ gammaZetaLogDeriv z - (-1 : ℂ) / (z - 1) ^ 2 -
        Complex.digamma 1 / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] h := by
    obtain ⟨h, hh_an, hev, _⟩ := exists_analyticAt_gammaZetaLogDeriv_one
    refine ⟨h, hh_an, ?_⟩
    filter_upwards [hev] with z hz
    rw [← hz, inv_pow]; ring
  have hzlog_reg : ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun z ↦ riemannZeta z * Complex.log k - (0 : ℂ) / (z - 1) ^ 2 -
        Complex.log k / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] h := by
    refine ⟨fun z ↦ riemannZeta₀ z * Complex.log k,
      (differentiable_riemannZeta₀.analyticAt 1).mul analyticAt_const, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 1)
    rw [riemannZeta_eq_inv_sub_add hz]; ring
  have hf_reg := exists_analyticAt_laurent_sub hg_reg hzlog_reg
  have hR_reg := exists_analyticAt_laurent_cpow_mul hb_ne hf_reg
  have hc2 : (b : ℂ) * (-1 - 0) = -(k : ℂ)⁻¹ := by dsimp [b]; push_cast; ring
  have hc1 : (b : ℂ) * (Complex.digamma 1 - Complex.log k + (-1 - 0) * Complex.log (b : ℂ)) =
      -((Real.eulerMascheroniConstant : ℂ) / k) := by
    rw [← Complex.ofReal_log hb_pos.le, hlog_b, Complex.digamma_one]
    dsimp [b]; push_cast; ring
  have hR_reg' : ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun z ↦ R z - (-(k : ℂ)⁻¹) / (z - 1) ^ 2 -
        (-((Real.eulerMascheroniConstant : ℂ) / k)) / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] h := by
    obtain ⟨h, hh_an, hev⟩ := hR_reg
    exact ⟨h, hh_an, by simpa only [hc2, hc1] using hev⟩
  have hzeta_eq : zetaA k = fun z ↦ L z - R z := by
    ext z; dsimp only [L, R, b]; rw [zetaA_def, ofReal_inv_cpow_eq_cpow_neg hk z]
  have hsub := laurentCoeffAtOne_sub m hL_reg hR_reg'
  have hsub_c2 : (0 : ℂ) - -(k : ℂ)⁻¹ = (k : ℂ)⁻¹ := by ring
  have hsub_c1 : (0 : ℂ) - -((Real.eulerMascheroniConstant : ℂ) / k) =
      (Real.eulerMascheroniConstant : ℂ) / k := by ring
  rw [hsub_c2, hsub_c1, ← hzeta_eq, ← gammaA_def] at hsub
  have hR_coeff := laurentCoeffAtOne_ofReal_cpow_mul hb_pos m hf_reg
  have hc1' : (b : ℂ) * (Complex.digamma 1 - Complex.log k + (-1 - 0) * (Real.log b : ℂ)) =
      -((Real.eulerMascheroniConstant : ℂ) / k) := by
    rw [hlog_b, Complex.digamma_one]; dsimp [b]; push_cast; ring
  rw [hc2, hc1'] at hR_coeff
  rw [hsub, hR_coeff, hlog_b]
  have hterm : ∀ j : ℕ,
      laurentCoeffAtOne (fun z ↦ gammaZetaLogDeriv z - riemannZeta z * Complex.log k)
          (-1 - 0) (Complex.digamma 1 - Complex.log k) j =
        (-1 : ℂ) ^ j *
            (Complex.polygamma (j + 1) 1 / ((j : ℂ) + 1) +
              (∑ v ∈ Finset.range (j + 1),
                (j.choose v : ℂ) * (-1 : ℂ) ^ (j - v) * stieltjesConst (j - v) 1 *
                  Complex.polygamma v 1) +
              (-1 : ℂ) ^ (j + 1) * stieltjesConst (j + 1) 1) -
          stieltjesConst j 1 * Complex.log k := fun j ↦ by
    have hs := laurentCoeffAtOne_sub j hg_reg hzlog_reg
    rw [laurentCoeffAtOne_gammaZetaLogDeriv j, laurentCoeffAtOne_riemannZeta_mul_log k j] at hs
    exact hs
  simp_rw [hterm]
  rw [show -(k : ℂ)⁻¹ = (k : ℂ)⁻¹ * (-1 : ℂ) by ring,
    show (b : ℂ) = (k : ℂ)⁻¹ by dsimp [b]; push_cast; rfl]
  exact ev1_alg_helper hk m (laurentCoeffAtOne_hankelMellinTerm_add_riemannZeta hk m).symm

/-- Specialization of `proposition_ev1` at $k = 1$:
$$\gamma_{A(1)}(m) = (-1)^m \zeta^{(m)}(2) + \gamma(m + 1) -
  (-1)^m \frac{\psi^{(m+1)}(1)}{m + 1} +
  (-1)^m \sum_{v=0}^m \binom{m}{v}\bigl(g_{m-v} i_{v,1} -
    (-1)^v \psi^{(m-v)}(1) \gamma(v)\bigr).$$ -/
theorem gammaA_one (m : ℕ) :
    gammaA 1 m =
      (-1 : ℂ) ^ m * iteratedDeriv m riemannZeta 2 + stieltjesConst (m + 1) 1 -
        (-1 : ℂ) ^ m * Complex.polygamma (m + 1) 1 / ((m : ℂ) + 1) +
        (-1 : ℂ) ^ m * ∑ v ∈ Finset.range (m + 1),
          (m.choose v : ℂ) * (invGammaDerivAtOne (m - v) * zetaAI v 1 -
            (-1 : ℂ) ^ v * Complex.polygamma (m - v) 1 * stieltjesConst v 1) := by
  have hev := proposition_ev1 (k := 1) le_rfl m
  have hlog : Complex.log ((1 : ℕ) : ℂ) = 0 := by simp
  rw [hlog] at hev
  have hzero_pow : (0 : ℂ) ^ (m + 1) = 0 := zero_pow (Nat.succ_ne_zero m)
  have hsum1 : ∑ v ∈ Finset.range (m + 1),
      ((m.choose v : ℂ) * Complex.polygamma (v + 1) 1 / ((v : ℂ) + 1) *
        (-1 : ℂ) ^ v * (0 : ℂ) ^ (m - v)) =
      Complex.polygamma (m + 1) 1 / ((m : ℂ) + 1) * (-1 : ℂ) ^ m := by
    rw [Finset.sum_eq_single m]
    · simp
    · intro v hv hne
      have hvm : v < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)) hne
      simp [zero_pow (by omega : m - v ≠ 0)]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hnot
  have hsum2 : ∑ v ∈ Finset.range (m + 1),
      ((m.choose v : ℂ) * (stieltjesConst v 1 * 0 + stieltjesConst (v + 1) 1) *
        (0 : ℂ) ^ (m - v)) =
      stieltjesConst (m + 1) 1 := by
    rw [Finset.sum_eq_single m]
    · simp
    · intro v hv hne
      have hvm : v < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)) hne
      simp [zero_pow (by omega : m - v ≠ 0)]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hnot
  have hsum3 : ∑ j ∈ Finset.range (m + 1),
      ((m.choose j : ℂ) * (-1 : ℂ) ^ j * (0 : ℂ) ^ (m - j) *
        ∑ v ∈ Finset.range (j + 1),
          ((j.choose v : ℂ) * (-1 : ℂ) ^ v * Complex.polygamma (j - v) 1 *
            stieltjesConst v 1)) =
      (-1 : ℂ) ^ m * ∑ v ∈ Finset.range (m + 1),
        ((m.choose v : ℂ) * (-1 : ℂ) ^ v * Complex.polygamma (m - v) 1 *
          stieltjesConst v 1) := by
    rw [Finset.sum_eq_single m]
    · simp [mul_assoc]
    · intro j hj hne
      have hjm : j < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hne
      simp [zero_pow (by omega : m - j ≠ 0)]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hnot
  rw [hzero_pow, hsum1, hsum2, hsum3] at hev
  rw [hev]
  simp only [Nat.cast_one, inv_one, one_mul, mul_zero, zero_div, add_zero,
    mul_sub, Finset.sum_sub_distrib, mul_assoc]
  ring

/-! ### 2. Generating Function Eq. (21) and Special Values $\zeta_{A(k)}(-2m)$ -/

/-- Power series expansion of $\log\bigl((e^z - 1)/z\bigr)$ on $\|z\| < 1$
(`C_H_Zeta.tex`, L958–961):
$$\log\left(\frac{e^z - 1}{z}\right) = \sum_{n=1}^\infty \frac{B_n(1)}{n!\,n} z^n.$$ -/
theorem hasSum_log_exp_sub_one_div {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum
      (fun n : ℕ ↦
        ((realBernoulliEval (n + 1) 1 : ℂ) /
          (((n + 1).factorial : ℂ) * ((n + 1 : ℕ) : ℂ))) * z ^ (n + 1))
      (Complex.log ((Complex.exp z - 1) / z)) := by
  have hdiff : DifferentiableOn ℂ logExpQuot (Metric.ball 0 1) :=
    analyticOnNhd_logExpQuot.differentiableOn
  have hz_mem : z ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hts := Complex.hasSum_taylorSeries_on_ball hdiff hz_mem
  have hshift := (hasSum_nat_add_iff' 1).mpr hts
  rw [Finset.sum_range_one, sub_zero, pow_zero, one_smul, iteratedDeriv_zero, logExpQuot_zero,
    smul_zero, sub_zero] at hshift
  have hval : logExpQuot z = Complex.log ((Complex.exp z - 1) / z) := by
    by_cases hz0 : z = 0
    · subst hz0; simp [logExpQuot_zero]
    · rw [logExpQuot, expQuot_of_ne_zero hz0]
  rw [hval] at hshift
  refine hshift.congr_fun fun n ↦ ?_
  have hderiv : iteratedDeriv (n + 1) logExpQuot 0 =
      (realBernoulliEval (n + 1) 1 : ℂ) / ((n : ℂ) + 1) := by
    have hev : deriv logExpQuot =ᶠ[𝓝 (0 : ℂ)] dslope (Bernoulli.bernoulliGenKernel 1) 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with w hw
      exact deriv_logExpQuot_eq_dslope_bernoulli
        (by simpa [Metric.mem_ball, dist_zero_right] using hw)
    have hg_an : AnalyticAt ℂ (Bernoulli.bernoulliGenKernel 1) 0 :=
      Bernoulli.analyticAt_bernoulliGenKernel 1 (by simp [Real.pi_pos])
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq n, iteratedDeriv_dslope_zero hg_an n,
      Bernoulli.iteratedDeriv_bernoulliGenKernel_zero 1 (n + 1),
      ← Complex.ofReal_one, ← ofReal_realBernoulliEval (n + 1) 1]
  have hfn : ((n + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [smul_eq_mul, smul_eq_mul, hderiv]
  push_cast
  field_simp [hfn, hn1]

/-- Exponential generating function Eq. (21) for $D_{n,k}$ (`C_H_Zeta.tex`, L954–956): for
$k \ge 1$, $z \ne 0$, and $\|z\| < \min(1, 2\pi / k)$,
$$\sum_{n=1}^\infty D_{n,k} z^n
  = \frac{z e^{kz}}{e^{kz} - 1} \log\left(\frac{e^z - 1}{z}\right).$$ -/
theorem hasSum_bernoulliLogCoeff_generating {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz0 : z ≠ 0)
    (hz : ‖z‖ < min 1 (2 * Real.pi / k)) :
    HasSum (fun n : ℕ ↦ bernoulliLogCoeff (n + 1) k * z ^ (n + 1))
      (z * Complex.exp ((k : ℂ) * z) / (Complex.exp ((k : ℂ) * z) - 1) *
        Complex.log ((Complex.exp z - 1) / z)) := by
  have hdiff : DifferentiableOn ℂ (hankelKernel k) (Metric.ball 0 (min 1 (2 * Real.pi / k))) :=
    (analyticOnNhd_hankelKernel_ball_min hk).differentiableOn
  have hz_mem : z ∈ Metric.ball (0 : ℂ) (min 1 (2 * Real.pi / k)) := by
    simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hts := (Complex.hasSum_taylorSeries_on_ball hdiff hz_mem).mul_left z
  have hcoeff : ∀ n : ℕ,
      (n.factorial : ℂ)⁻¹ * iteratedDeriv n (hankelKernel k) 0 = bernoulliLogCoeff (n + 1) k := by
    intro n
    have hfac := (hasFPowerSeriesOnBall_hankelKernel hk).factorial_smul 1 n
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul,
      nsmul_eq_mul] at hfac
    have hval : (FormalMultilinearSeries.ofScalars ℂ
          fun m ↦ bernoulliLogCoeff (m + 1) k) n (fun _ ↦ (1 : ℂ)) =
        bernoulliLogCoeff (n + 1) k := by
      simp [FormalMultilinearSeries.ofScalars]
    rw [hval] at hfac
    have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [← hfac, inv_mul_cancel_left₀ hfn]
  have hrhs : z * hankelKernel k z =
      z * Complex.exp ((k : ℂ) * z) / (Complex.exp ((k : ℂ) * z) - 1) *
        Complex.log ((Complex.exp z - 1) / z) := by
    rw [hankelKernel_def, ite_eq_right hz0]; ring
  rw [hrhs] at hts
  refine hts.congr_fun fun n ↦ ?_
  rw [sub_zero, smul_eq_mul, smul_eq_mul, ← hcoeff n, pow_succ]
  ring

/-- Limit evaluation at negative even integers (`C_H_Zeta.tex`, L1003–1012):
$$\lim_{s \to -2m} \psi(s)\zeta(s) = -\zeta'(-2m) \qquad (m \ge 1).$$ -/
theorem tendsto_digamma_mul_riemannZeta_neg_two_mul {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun s : ℂ ↦ Complex.digamma s * riemannZeta s) (𝓝[≠] (-2 * (m : ℂ)))
      (𝓝 (-deriv riemannZeta (-2 * (m : ℂ)))) := by
  let s₀ : ℂ := -2 * (m : ℂ)
  have hs1 : s₀ ≠ 1 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp only [s₀, Complex.mul_re, Complex.neg_re, Complex.re_ofNat,
      Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero, Complex.one_re] at hre
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hs0 : s₀ ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp only [s₀, Complex.mul_re, Complex.neg_re, Complex.re_ofNat,
      Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero, Complex.zero_re] at hre
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hsodd : ∀ j : ℕ, s₀ ≠ -((2 * j + 1 : ℕ) : ℂ) := fun j hj ↦ by
    have hre := congrArg Complex.re hj
    simp only [s₀, Complex.mul_re, Complex.neg_re, Complex.re_ofNat,
      Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero] at hre
    push_cast at hre
    have heq : 2 * m = 2 * j + 1 := by exact_mod_cast (by linarith : 2 * (m : ℝ) = 2 * j + 1)
    omega
  have hg_lim : Tendsto gammaZetaLogDeriv (𝓝[≠] s₀) (𝓝 0) := by
    have hc : ContinuousWithinAt gammaZetaLogDeriv {s₀}ᶜ s₀ :=
      (analyticAt_gammaZetaLogDeriv hs1 hs0 hsodd).continuousAt.continuousWithinAt
    have h0 : gammaZetaLogDeriv s₀ = 0 := gammaZetaLogDeriv_neg_two_mul hm
    exact h0 ▸ hc.tendsto
  have hd_lim : Tendsto (deriv riemannZeta) (𝓝[≠] s₀) (𝓝 (deriv riemannZeta s₀)) :=
    (analyticOn_riemannZeta s₀ hs1).deriv.continuousAt.continuousWithinAt.tendsto
  have hsub := hg_lim.sub hd_lim
  rw [zero_sub] at hsub
  refine hsub.congr' ?_
  have hball : ∀ᶠ s in 𝓝[≠] s₀, s ∈ Metric.ball s₀ (1 / 2) \ {s₀} :=
    inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds s₀ (by norm_num))) self_mem_nhdsWithin
  filter_upwards [hball] with s ⟨hs_ball, hss₀⟩
  have hnorm : ‖s - s₀‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hs_ball
  have hs_1 : s ≠ 1 := fun h1 ↦ by
    have hre : ‖s - s₀‖ = 1 + 2 * (m : ℝ) := by
      rw [h1, show (1 : ℂ) - s₀ = (((1 + 2 * (m : ℝ) : ℝ) : ℂ)) by dsimp [s₀]; push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    linarith
  have hs_neg : ∀ n : ℕ, s ≠ -(n : ℂ) := fun n hn ↦ by
    have hne : n ≠ 2 * m := fun heq ↦
      hss₀ (Set.mem_singleton_iff.mpr (by dsimp [s₀]; rw [hn, heq]; push_cast; ring))
    have hdiff : ‖s - s₀‖ = |2 * (m : ℝ) - n| := by
      rw [hn, show -(n : ℂ) - s₀ = (((2 * (m : ℝ) - n : ℝ) : ℂ)) by
          dsimp [s₀]; push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]
    have habs : |2 * (m : ℝ) - n| < 1 / 2 := hdiff ▸ hnorm
    have hge1 : (1 : ℝ) ≤ |2 * (m : ℝ) - n| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (n : ℝ) + 1 ≤ 2 * (m : ℝ) := by exact_mod_cast hlt
        linarith [le_abs_self (2 * (m : ℝ) - n)]
      · have : 2 * (m : ℝ) + 1 ≤ n := by exact_mod_cast hgt
        linarith [neg_le_abs (2 * (m : ℝ) - n)]
    linarith
  rw [gammaZetaLogDeriv_eq hs_1 hs_neg]
  ring

/-- Special values of $\zeta_{A(k)}(s)$ at negative even integers (`C_H_Zeta.tex`, L975–982):
for $k \ge 1$ and $m \ge 1$,
$$\zeta_{A(k)}(-2m) = \left(\frac{k^{2m-1}}{2} - \frac{1}{4m}\right) B_{2m}.$$ -/
theorem zetaA_neg_two_mul {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    zetaA k (-(2 * (m : ℂ))) =
      ((k : ℂ) ^ (2 * m - 1) / 2 - 1 / (4 * (m : ℂ))) * ((bernoulli (2 * m) : ℚ) : ℂ) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hre : (-(2 * (m : ℂ))).re ≤ 0 := by simp
  rw [zetaA_eq_hankelIntegral_of_re_nonpos k hre]
  have hGamma : Complex.Gamma (1 - -(2 * (m : ℂ))) = ((2 * m).factorial : ℂ) := by
    rw [show 1 - -(2 * (m : ℂ)) = ((2 * m : ℕ) : ℂ) + 1 by push_cast; ring,
      Complex.Gamma_nat_eq_factorial]
  have hI : hankelIntegral k (-(2 * (m : ℂ))) = bernoulliLogCoeff (2 * m + 1) k := by
    rw [show -(2 * (m : ℂ)) = -((2 * m : ℕ) : ℂ) by push_cast; ring,
      hankelIntegral_neg_nat hk (2 * m)]
  have hzeta_odd :
      riemannZeta (-(2 * (m : ℂ)) + 1) = -((bernoulli (2 * m) : ℚ) : ℂ) / (2 * (m : ℂ)) := by
    have hneg := riemannZeta_neg_nat_eq_bernoulli (2 * m - 1)
    have harg : (-(2 * m - 1 : ℕ) : ℂ) = -(2 * (m : ℂ)) + 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]; push_cast; ring
    have hadd : 2 * m - 1 + 1 = 2 * m := by omega
    have hpow : (-1 : ℂ) ^ (2 * m - 1) = -1 := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
      rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega, pow_add, pow_mul, neg_one_sq, one_pow,
        one_mul, pow_one]
    rw [harg, hadd, hpow, Nat.cast_sub (by omega : 1 ≤ 2 * m)] at hneg
    push_cast at hneg ⊢
    rw [hneg]; ring
  have hzeta_even : riemannZeta (-(2 * (m : ℂ))) = 0 := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [show -(2 * ((r + 1 : ℕ) : ℂ)) = -2 * ((r : ℂ) + 1) by push_cast; ring]
    exact riemannZeta_neg_two_mul_nat_add_one r
  have hgld : gammaZetaLogDeriv (-(2 * (m : ℂ))) = 0 := by
    rw [show -(2 * (m : ℂ)) = -2 * (m : ℂ) by ring]
    exact gammaZetaLogDeriv_neg_two_mul hm
  rw [hGamma, hI, bernoulliLogCoeff_two_mul_add_one hk hm, hzeta_odd, hzeta_even, hgld]
  have hfact : ((2 * m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hfact, hm0]
  ring

/-! ### 3. Laurent Expansion at $s = 0$ -/

/-- Regularity decomposition of $\zeta_{A(k)}(s)$ at $s = 0$ (`C_H_Zeta.tex`, L1030–1068):
$\zeta_{A(k)}(s) - \frac{1}{2s}$ agrees on `𝓝[≠] 0` with an analytic function at $0$ whose value
at $0$ is $\frac{1}{2k} + \frac{\gamma}{2}$. -/
theorem exists_analyticAt_zetaA_zero {k : ℕ} (hk : 1 ≤ k) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧
      h 0 = 1 / (2 * (k : ℂ)) + (Real.eulerMascheroniConstant : ℂ) / 2 ∧
      (fun s : ℂ ↦ zetaA k s - (1 / 2 : ℂ) / s) =ᶠ[𝓝[≠] (0 : ℂ)] h := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨hg, hg_an, hg_ev, hg_val⟩ := exists_analyticAt_gammaZetaLogDeriv_zero
  let powK : ℂ → ℂ := fun s ↦ (k : ℂ) ^ (-s)
  let φ : ℂ → ℂ := dslope powK 0
  have hpowK_an : AnalyticAt ℂ powK 0 :=
    (differentiable_id.neg.const_cpow (Or.inl hk0)).analyticAt 0
  have hφ_an : AnalyticAt ℂ φ 0 := hpowK_an.dslope 0
  have hφ_val : φ 0 = -Complex.log k := by
    have hd : HasDerivAt powK (-Complex.log k) 0 := by
      have hd1 := (Complex.hasStrictDerivAt_const_cpow (Or.inl hk0)).hasDerivAt.comp (0 : ℂ)
        (hasDerivAt_id' (0 : ℂ)).neg
      simpa [powK, Function.comp_def, Pi.neg_apply] using hd1
    rw [show φ = dslope powK 0 from rfl, dslope_same, hd.deriv]
  let h : ℂ → ℂ := fun s ↦
    hankelMellinTerm k s + riemannZeta₀ (s + 1) -
      (powK s * hg s + (1 / 2 : ℂ) * φ s - powK s * riemannZeta s * Complex.log k)
  have h_an : AnalyticAt ℂ h 0 := by
    have h1 : AnalyticAt ℂ (hankelMellinTerm k) 0 :=
      analyticOnNhd_hankelMellinTerm hk 0 (Set.mem_univ _)
    have h2 : AnalyticAt ℂ (fun s : ℂ ↦ riemannZeta₀ (s + 1)) 0 :=
      (differentiable_riemannZeta₀.analyticAt 1).fun_comp_of_eq (by fun_prop) (by norm_num)
    have h3 : AnalyticAt ℂ riemannZeta 0 :=
      analyticOn_riemannZeta 0 (Set.mem_compl_singleton_iff.mpr (by norm_num))
    exact (h1.add h2).sub (((hpowK_an.mul hg_an).add (analyticAt_const.mul hφ_an)).sub
      ((hpowK_an.mul h3).mul analyticAt_const))
  have hh_val : h 0 = 1 / (2 * (k : ℂ)) + (Real.eulerMascheroniConstant : ℂ) / 2 := by
    have hmellin0 : hankelMellinTerm k 0 = 1 / (2 * (k : ℂ)) := by
      rw [hankelMellinTerm_def, ite_eq_right (by simp : ¬ (0 : ℝ) < (0 : ℂ).re),
        sub_zero, Complex.Gamma_one, one_mul, show (0 : ℂ) = -((0 : ℕ) : ℂ) by simp,
        hankelIntegral_neg_nat hk 0, bernoulliLogCoeff_one hk, one_div]
    have hpowK0 : powK 0 = 1 := by simp [powK]
    dsimp only [h]
    rw [hmellin0, zero_add, riemannZeta₀_one, hpowK0, hg_val, hφ_val, riemannZeta_zero]
    ring
  have hev : (fun s : ℂ ↦ zetaA k s - (1 / 2 : ℂ) / s) =ᶠ[𝓝[≠] (0 : ℂ)] h := by
    filter_upwards [hg_ev, self_mem_nhdsWithin] with s hgz (hs0 : s ≠ 0)
    have hs1 : s + 1 ≠ 1 := fun h1 ↦ hs0 (by simpa using h1)
    have hds : s * φ s = powK s - 1 := by
      simpa [φ, powK, sub_zero, smul_eq_mul] using sub_smul_dslope powK 0 s
    have hpow_eq : powK s = 1 + s * φ s := by linear_combination -hds
    have hgz' : gammaZetaLogDeriv s = hg s + (1 / 2 : ℂ) / s := by linear_combination hgz
    rw [zetaA_def, riemannZeta_eq_inv_sub_add hs1, add_sub_cancel_right]
    dsimp only [h]
    change hankelMellinTerm k s + (s⁻¹ + riemannZeta₀ (s + 1)) -
      powK s * (gammaZetaLogDeriv s - riemannZeta s * Complex.log k) - (1 / 2 : ℂ) / s = _
    rw [hgz']
    calc hankelMellinTerm k s + (s⁻¹ + riemannZeta₀ (s + 1)) -
          powK s * (hg s + (1 / 2 : ℂ) / s - riemannZeta s * Complex.log k) - (1 / 2 : ℂ) / s
        = hankelMellinTerm k s + riemannZeta₀ (s + 1) -
            (powK s * hg s + powK s * ((1 / 2 : ℂ) / s) - (1 / 2 : ℂ) / s -
              powK s * riemannZeta s * Complex.log k) + (s⁻¹ - (1 : ℂ) / s) := by ring
      _ = hankelMellinTerm k s + riemannZeta₀ (s + 1) -
            (powK s * hg s + (1 + s * φ s) * ((1 / 2 : ℂ) / s) - (1 / 2 : ℂ) / s -
              powK s * riemannZeta s * Complex.log k) + (s⁻¹ - (1 : ℂ) / s) := by
          rw [← hpow_eq]
      _ = _ := by field_simp [hs0]; ring
  exact ⟨h, h_an, hh_val, hev⟩

/-- Punctured limit of the regular part of $\zeta_{A(k)}(s)$ at $s = 0$
(`C_H_Zeta.tex`, L1030–1042):
$$\lim_{s \to 0} \left(\zeta_{A(k)}(s) - \frac{1}{2s}\right)
  = \frac{1}{2k} + \frac{\gamma}{2}.$$ -/
theorem tendsto_zetaA_sub_pole_zero {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun s : ℂ ↦ zetaA k s - (1 / 2 : ℂ) / s) (𝓝[≠] (0 : ℂ))
      (𝓝 (1 / (2 * (k : ℂ)) + (Real.eulerMascheroniConstant : ℂ) / 2)) := by
  obtain ⟨h, hh_an, hh_val, hev⟩ := exists_analyticAt_zetaA_zero hk
  exact (hh_val ▸ hh_an.continuousAt.continuousWithinAt.tendsto).congr' hev.symm

/-- Big-O Laurent expansion of $\zeta_{A(k)}(s)$ at $s = 0$ (`C_H_Zeta.tex`, L1030–1042):
$$\zeta_{A(k)}(s) - \frac{1}{2s} - \left(\frac{1}{2k} + \frac{\gamma}{2}\right) = O(s)
  \qquad (s \to 0).$$ -/
theorem zetaA_laurent_zero_isBigO {k : ℕ} (hk : 1 ≤ k) :
    (fun s : ℂ ↦
      zetaA k s - (1 / 2 : ℂ) / s -
        (1 / (2 * (k : ℂ)) + (Real.eulerMascheroniConstant : ℂ) / 2)) =O[𝓝[≠] (0 : ℂ)]
      (fun s : ℂ ↦ s) := by
  obtain ⟨h, hh_an, hh_val, hev⟩ := exists_analyticAt_zetaA_zero hk
  have ho : (fun s : ℂ ↦ h s - h 0) =O[𝓝 (0 : ℂ)] (fun s : ℂ ↦ s) := by
    simpa [sub_zero] using hh_an.differentiableAt.isBigO_sub
  refine (ho.mono nhdsWithin_le_nhds).congr' ?_ EventuallyEq.rfl
  filter_upwards [hev] with s hs
  rw [hs, hh_val]

/-! ### 4. Laurent Expansion at $s = 1 - 2j$ ($j \ge 1$) -/

/-- Constant term $\gamma_{A(k), 1 - 2j}(0)$ in the Laurent expansion of $\zeta_{A(k)}(s)$
at $s = 1 - 2j$ ($j \ge 1$) (`C_H_Zeta.tex`, L1078–1090). -/
noncomputable def zetaALaurentConstNegOdd (k j : ℕ) : ℂ :=
  if j = 1 then
    (24 * (k : ℂ))⁻¹ - 1 / 4 - (k : ℂ) * Complex.digamma 2 * riemannZeta (-1)
  else
    (k : ℂ) ^ (2 * j - 1) / (4 * (j : ℂ)) *
      ∑ v ∈ Finset.Icc 1 j,
        ((2 * j).choose (2 * v) : ℂ) *
          (((bernoulli (2 * j - 2 * v) : ℚ) : ℂ) * ((bernoulli (2 * v) : ℚ) : ℂ)) /
          ((v : ℂ) * (k : ℂ) ^ (2 * v)) -
      (k : ℂ) ^ (2 * j - 1) * Complex.digamma (2 * j) * riemannZeta (1 - 2 * (j : ℂ))

/-- Definitional unfolding of `zetaALaurentConstNegOdd`. -/
lemma zetaALaurentConstNegOdd_def (k j : ℕ) :
    zetaALaurentConstNegOdd k j =
      if j = 1 then
        (24 * (k : ℂ))⁻¹ - 1 / 4 - (k : ℂ) * Complex.digamma 2 * riemannZeta (-1)
      else
        (k : ℂ) ^ (2 * j - 1) / (4 * (j : ℂ)) *
          ∑ v ∈ Finset.Icc 1 j,
            ((2 * j).choose (2 * v) : ℂ) *
              (((bernoulli (2 * j - 2 * v) : ℚ) : ℂ) * ((bernoulli (2 * v) : ℚ) : ℂ)) /
              ((v : ℂ) * (k : ℂ) ^ (2 * v)) -
          (k : ℂ) ^ (2 * j - 1) * Complex.digamma (2 * j) * riemannZeta (1 - 2 * (j : ℂ)) := by
  rfl

/-- Evaluation of `zetaALaurentConstNegOdd` at $j = 1$. -/
@[simp]
lemma zetaALaurentConstNegOdd_one (k : ℕ) :
    zetaALaurentConstNegOdd k 1 =
      (24 * (k : ℂ))⁻¹ - 1 / 4 - (k : ℂ) * Complex.digamma 2 * riemannZeta (-1) := by
  simp [zetaALaurentConstNegOdd_def]

/-- Evaluation of `zetaALaurentConstNegOdd` for $j > 1$. -/
lemma zetaALaurentConstNegOdd_of_one_lt {k j : ℕ} (hj : 1 < j) :
    zetaALaurentConstNegOdd k j =
      (k : ℂ) ^ (2 * j - 1) / (4 * (j : ℂ)) *
        ∑ v ∈ Finset.Icc 1 j,
          ((2 * j).choose (2 * v) : ℂ) *
            (((bernoulli (2 * j - 2 * v) : ℚ) : ℂ) * ((bernoulli (2 * v) : ℚ) : ℂ)) /
            ((v : ℂ) * (k : ℂ) ^ (2 * v)) -
        (k : ℂ) ^ (2 * j - 1) * Complex.digamma (2 * j) * riemannZeta (1 - 2 * (j : ℂ)) := by
  rw [zetaALaurentConstNegOdd_def, ite_eq_right (by omega)]

private lemma hankelMellinTerm_add_riemannZeta_one_sub_two_mul {k j : ℕ} (hk : 1 ≤ k)
    (hj : 1 ≤ j) :
    hankelMellinTerm k (1 - 2 * (j : ℂ)) + riemannZeta (1 - 2 * (j : ℂ) + 1) =
      if j = 1 then (24 * (k : ℂ))⁻¹ - 1 / 4
      else (k : ℂ) ^ (2 * j - 1) / (4 * (j : ℂ)) *
        ∑ v ∈ Finset.Icc 1 j,
          ((2 * j).choose (2 * v) : ℂ) *
            (((bernoulli (2 * j - 2 * v) : ℚ) : ℂ) * ((bernoulli (2 * v) : ℚ) : ℂ)) /
            ((v : ℂ) * (k : ℂ) ^ (2 * v)) := by
  let s₀ : ℂ := 1 - 2 * (j : ℂ)
  have hs₀_re : ¬ (0 : ℝ) < s₀.re := by
    simp only [s₀, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero, not_lt]
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  have hs₀_neg : s₀ = -((2 * j - 1 : ℕ) : ℂ) := by
    dsimp only [s₀]; rw [Nat.cast_sub (by omega : 1 ≤ 2 * j)]; push_cast; ring
  have h1s₀ : 1 - s₀ = ((2 * j - 1 : ℕ) : ℂ) + 1 := by
    rw [hs₀_neg, sub_neg_eq_add, Nat.cast_sub (by omega : 1 ≤ 2 * j)]
    push_cast; ring
  have hmellin :
      hankelMellinTerm k s₀ = ((2 * j - 1).factorial : ℂ) * bernoulliLogCoeff (2 * j) k := by
    rw [hankelMellinTerm_def, ite_eq_right hs₀_re, h1s₀, Complex.Gamma_nat_eq_factorial, hs₀_neg,
      hankelIntegral_neg_nat hk (2 * j - 1), show 2 * j - 1 + 1 = 2 * j by omega]
  rw [show 1 - 2 * (j : ℂ) = s₀ from rfl, hmellin]
  rcases eq_or_lt_of_le hj with rfl | hj1
  · simp only [↓reduceIte, Nat.mul_one, Nat.reduceSub, Nat.factorial_one, Nat.cast_one, one_mul,
      s₀]
    rw [bernoulliLogCoeff_two hk, show (1 - 2 * (1 : ℂ) + 1 : ℂ) = 0 by norm_num,
      riemannZeta_zero]
    ring
  · rw [ite_eq_right (by omega)]
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hj0 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfact_ne : ((2 * j - 1).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hzeta_even : riemannZeta (s₀ + 1) = 0 := by
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ j - 1)
      have h2j : s₀ + 1 = -2 * ((r : ℂ) + 1) := by
        dsimp only [s₀]
        have hj_eq : j = r + 2 := by omega
        rw [hj_eq]; push_cast; ring
      rw [h2j, riemannZeta_neg_two_mul_nat_add_one r]
    rw [hzeta_even, add_zero, bernoulliLogCoeff_two_mul hk hj1]
    have h2j_fact : ((2 * j).factorial : ℂ) = (2 * (j : ℂ)) * ((2 * j - 1).factorial : ℂ) := by
      have hnat : (2 * j).factorial = (2 * j) * (2 * j - 1).factorial := by
        rw [show 2 * j = (2 * j - 1) + 1 by omega, Nat.factorial_succ,
          show 2 * j - 1 + 1 = 2 * j by omega]
      exact_mod_cast hnat
    rw [h2j_fact, ← mul_assoc, Finset.mul_sum]
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hv_mem := Finset.mem_Icc.mp hv
    have hv0 : (v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkv0 : (k : ℂ) ^ (2 * v) ≠ 0 := pow_ne_zero _ hk0
    have hzpow : (k : ℂ) ^ ((2 * j : ℤ) - 1 - 2 * (v : ℤ)) =
        (k : ℂ) ^ (2 * j - 1) / (k : ℂ) ^ (2 * v) := by
      rw [show (2 * j : ℤ) - 1 - 2 * (v : ℤ) = ((2 * j - 1 : ℕ) : ℤ) - ((2 * v : ℕ) : ℤ) by
          rw [Nat.cast_sub (by omega : 1 ≤ 2 * j)]; push_cast; ring,
        zpow_sub₀ hk0, zpow_natCast, zpow_natCast]
    rw [hzpow]
    field_simp [hk0, hj0, hfact_ne, hv0, hkv0]
    ring

/-- Regularity decomposition of $\zeta_{A(k)}(s)$ at $s = 1 - 2j$ ($j \ge 1$)
(`C_H_Zeta.tex`, L1070–1135): $\zeta_{A(k)}(s) - \frac{k^{2j-1}\zeta(1 - 2j)}{s + 2j - 1}$
agrees on `𝓝[≠] (1 - 2j)` with an analytic function at $1 - 2j$ whose value there is
`zetaALaurentConstNegOdd k j`. -/
theorem exists_analyticAt_zetaA_one_sub_two_mul {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h (1 - 2 * (j : ℂ)) ∧
      h (1 - 2 * (j : ℂ)) = zetaALaurentConstNegOdd k j ∧
      (fun s : ℂ ↦
        zetaA k s -
          (k : ℂ) ^ (2 * j - 1) * riemannZeta (1 - 2 * (j : ℂ)) /
            (s + 2 * (j : ℂ) - 1)) =ᶠ[𝓝[≠] (1 - 2 * (j : ℂ))] h := by
  let s₀ : ℂ := 1 - 2 * (j : ℂ)
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs₀1 : s₀ ≠ 1 := fun h1 ↦ by
    have hre := congrArg Complex.re h1
    simp only [s₀, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero] at hre
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  have hs₀_add1 : s₀ + 1 ≠ 1 := fun h1 ↦ by
    have hre := congrArg Complex.re h1
    simp only [s₀, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.mul_re,
      Complex.re_ofNat, Complex.im_ofNat, Complex.natCast_re, Complex.natCast_im, mul_zero,
      sub_zero] at hre
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  obtain ⟨hg, hg_an, hg_ev, hg_val⟩ := exists_analyticAt_gammaZetaLogDeriv_one_sub_two_mul hj
  let powK : ℂ → ℂ := fun s ↦ (k : ℂ) ^ (-s)
  let φ : ℂ → ℂ := dslope powK s₀
  have hpowK_an : AnalyticAt ℂ powK s₀ :=
    (differentiable_id.neg.const_cpow (Or.inl hk0)).analyticAt s₀
  have hφ_an : AnalyticAt ℂ φ s₀ := hpowK_an.dslope s₀
  have hpow_s₀ : powK s₀ = (k : ℂ) ^ (2 * j - 1) := by
    have hexp : -s₀ = ((2 * j - 1 : ℕ) : ℂ) := by
      dsimp only [s₀]; rw [Nat.cast_sub (by omega : 1 ≤ 2 * j)]; push_cast; ring
    dsimp only [powK]; rw [hexp, Complex.cpow_natCast]
  have hφ_val : φ s₀ = -(k : ℂ) ^ (2 * j - 1) * Complex.log k := by
    have hd : HasDerivAt powK (-powK s₀ * Complex.log k) s₀ := by
      have hd1 := (Complex.hasStrictDerivAt_const_cpow (Or.inl hk0)).hasDerivAt.comp s₀
        (hasDerivAt_id' s₀).neg
      simpa [powK, Function.comp_def, Pi.neg_apply, mul_comm, mul_assoc, mul_left_comm]
        using hd1
    rw [show φ = dslope powK s₀ from rfl, dslope_same, hd.deriv, hpow_s₀]
  let h : ℂ → ℂ := fun s ↦
    hankelMellinTerm k s + riemannZeta (s + 1) -
      powK s * hg s + φ s * riemannZeta s₀ + powK s * riemannZeta s * Complex.log k
  have h_an : AnalyticAt ℂ h s₀ := by
    have h1 : AnalyticAt ℂ (hankelMellinTerm k) s₀ :=
      analyticOnNhd_hankelMellinTerm hk s₀ (Set.mem_univ _)
    have h2 : AnalyticAt ℂ (fun s : ℂ ↦ riemannZeta (s + 1)) s₀ :=
      (analyticOn_riemannZeta (s₀ + 1) hs₀_add1).fun_comp_of_eq (by fun_prop) rfl
    have h3 : AnalyticAt ℂ riemannZeta s₀ :=
      analyticOn_riemannZeta s₀ (Set.mem_compl_singleton_iff.mpr hs₀1)
    exact (((h1.add h2).sub (hpowK_an.mul hg_an)).add
      (hφ_an.mul analyticAt_const)).add ((hpowK_an.mul h3).mul analyticAt_const)
  have hh_val : h s₀ = zetaALaurentConstNegOdd k j := by
    dsimp only [h]
    rw [hpow_s₀, hg_val, hφ_val]
    have hm_add := hankelMellinTerm_add_riemannZeta_one_sub_two_mul hk hj
    change hankelMellinTerm k s₀ + riemannZeta (s₀ + 1) -
        (k : ℂ) ^ (2 * j - 1) * (Complex.digamma (2 * j) * riemannZeta s₀) +
        -(k : ℂ) ^ (2 * j - 1) * Complex.log k * riemannZeta s₀ +
        (k : ℂ) ^ (2 * j - 1) * riemannZeta s₀ * Complex.log k = _
    rw [show hankelMellinTerm k s₀ + riemannZeta (s₀ + 1) =
        hankelMellinTerm k (1 - 2 * (j : ℂ)) + riemannZeta (1 - 2 * (j : ℂ) + 1) from rfl,
      hm_add, zetaALaurentConstNegOdd_def]
    split_ifs with hj1
    · subst hj1; dsimp only [s₀]; norm_num; ring
    · dsimp only [s₀]; ring
  have hev : (fun s : ℂ ↦
      zetaA k s - (k : ℂ) ^ (2 * j - 1) * riemannZeta (1 - 2 * (j : ℂ)) /
        (s + 2 * (j : ℂ) - 1)) =ᶠ[𝓝[≠] s₀] h := by
    filter_upwards [hg_ev, self_mem_nhdsWithin] with s hgz (hss₀ : s ≠ s₀)
    have hsub_ne : s - s₀ ≠ 0 := sub_ne_zero.mpr hss₀
    have hds : (s - s₀) * φ s = powK s - powK s₀ := by
      simpa [φ, smul_eq_mul] using sub_smul_dslope powK s₀ s
    have hpow_eq : powK s = (k : ℂ) ^ (2 * j - 1) + (s - s₀) * φ s := by
      rw [← hpow_s₀]; linear_combination -hds
    have hgz' : gammaZetaLogDeriv s = hg s - riemannZeta s₀ / (s - s₀) := by
      linear_combination hgz
    have hden : s + 2 * (j : ℂ) - 1 = s - s₀ := by dsimp only [s₀]; ring
    rw [zetaA_def, hden]
    change hankelMellinTerm k s + riemannZeta (s + 1) -
        powK s * (gammaZetaLogDeriv s - riemannZeta s * Complex.log k) -
        (k : ℂ) ^ (2 * j - 1) * riemannZeta s₀ / (s - s₀) = _
    rw [hgz']
    calc hankelMellinTerm k s + riemannZeta (s + 1) -
          powK s * (hg s - riemannZeta s₀ / (s - s₀) - riemannZeta s * Complex.log k) -
          (k : ℂ) ^ (2 * j - 1) * riemannZeta s₀ / (s - s₀)
        = hankelMellinTerm k s + riemannZeta (s + 1) - powK s * hg s +
            powK s * (riemannZeta s₀ / (s - s₀)) + powK s * riemannZeta s * Complex.log k -
            (k : ℂ) ^ (2 * j - 1) * riemannZeta s₀ / (s - s₀) := by ring
      _ = hankelMellinTerm k s + riemannZeta (s + 1) - powK s * hg s +
            ((k : ℂ) ^ (2 * j - 1) + (s - s₀) * φ s) * (riemannZeta s₀ / (s - s₀)) +
            powK s * riemannZeta s * Complex.log k -
            (k : ℂ) ^ (2 * j - 1) * riemannZeta s₀ / (s - s₀) := by rw [← hpow_eq]
      _ = h s := by dsimp only [h]; field_simp [hsub_ne]; ring
  exact ⟨h, h_an, hh_val, hev⟩

/-- Punctured limit of the regular part of $\zeta_{A(k)}(s)$ at $s = 1 - 2j$ ($j \ge 1$)
(`C_H_Zeta.tex`, L1070–1093):
$$\lim_{s \to 1 - 2j} \left(\zeta_{A(k)}(s) - \frac{k^{2j-1} \zeta(1 - 2j)}{s + 2j - 1}\right)
  = \gamma_{A(k), 1 - 2j}(0).$$ -/
theorem tendsto_zetaA_sub_pole_one_sub_two_mul {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) :
    Tendsto
      (fun s : ℂ ↦
        zetaA k s -
          (k : ℂ) ^ (2 * j - 1) * riemannZeta (1 - 2 * (j : ℂ)) /
            (s + 2 * (j : ℂ) - 1))
      (𝓝[≠] (1 - 2 * (j : ℂ))) (𝓝 (zetaALaurentConstNegOdd k j)) := by
  obtain ⟨h, hh_an, hh_val, hev⟩ := exists_analyticAt_zetaA_one_sub_two_mul hk hj
  exact (hh_val ▸ hh_an.continuousAt.continuousWithinAt.tendsto).congr' hev.symm

/-- Big-O Laurent expansion of $\zeta_{A(k)}(s)$ at $s = 1 - 2j$ ($j \ge 1$)
(`C_H_Zeta.tex`, L1070–1093):
$$\zeta_{A(k)}(s) - \frac{k^{2j-1} \zeta(1 - 2j)}{s + 2j - 1} - \gamma_{A(k), 1 - 2j}(0)
  = O(s + 2j - 1) \qquad (s \to 1 - 2j).$$ -/
theorem zetaA_laurent_one_sub_two_mul_isBigO {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) :
    (fun s : ℂ ↦
      zetaA k s -
        (k : ℂ) ^ (2 * j - 1) * riemannZeta (1 - 2 * (j : ℂ)) /
          (s + 2 * (j : ℂ) - 1) -
        zetaALaurentConstNegOdd k j) =O[𝓝[≠] (1 - 2 * (j : ℂ))]
      (fun s : ℂ ↦ s + 2 * (j : ℂ) - 1) := by
  obtain ⟨h, hh_an, hh_val, hev⟩ := exists_analyticAt_zetaA_one_sub_two_mul hk hj
  have ho : (fun s : ℂ ↦ h s - h (1 - 2 * (j : ℂ))) =O[𝓝 (1 - 2 * (j : ℂ))]
      (fun s : ℂ ↦ s + 2 * (j : ℂ) - 1) := by
    simpa [show ∀ s : ℂ, s - (1 - 2 * (j : ℂ)) = s + 2 * (j : ℂ) - 1 from fun _ ↦ by ring] using
      hh_an.differentiableAt.isBigO_sub
  refine (ho.mono nhdsWithin_le_nhds).congr' ?_ EventuallyEq.rfl
  filter_upwards [hev] with s hs
  rw [hs, hh_val]

/-- Big-O Laurent expansion at $s = -1$ ($j = 1$) (`C_H_Zeta.tex`, L1078–1081). -/
theorem zetaA_laurent_neg_one_isBigO {k : ℕ} (hk : 1 ≤ k) :
    (fun s : ℂ ↦
      zetaA k s - (k : ℂ) * riemannZeta (-1) / (s + 1) -
        ((24 * (k : ℂ))⁻¹ - 1 / 4 - (k : ℂ) * Complex.digamma 2 * riemannZeta (-1)))
      =O[𝓝[≠] (-1 : ℂ)] (fun s : ℂ ↦ s + 1) := by
  have h := zetaA_laurent_one_sub_two_mul_isBigO (k := k) (j := 1) hk le_rfl
  rw [zetaALaurentConstNegOdd_one] at h
  have h1 : (1 : ℂ) - 2 * ((1 : ℕ) : ℂ) = -1 := by norm_num
  have h2 : ∀ s : ℂ, s + 2 * ((1 : ℕ) : ℂ) - 1 = s + 1 := fun _ ↦ by norm_num; ring
  have h3 : 2 * 1 - 1 = 1 := rfl
  simp_rw [h1, h2, h3, pow_one] at h
  exact h

/-- Big-O Laurent expansion at $s = 1 - 2j$ for $j > 1$ (`C_H_Zeta.tex`, L1082–1088). -/
theorem zetaA_laurent_one_sub_two_mul_isBigO_of_one_lt {k j : ℕ} (hk : 1 ≤ k) (hj : 1 < j) :
    (fun s : ℂ ↦
      zetaA k s -
        (k : ℂ) ^ (2 * j - 1) * riemannZeta (1 - 2 * (j : ℂ)) /
          (s + 2 * (j : ℂ) - 1) -
        ((k : ℂ) ^ (2 * j - 1) / (4 * (j : ℂ)) *
          ∑ v ∈ Finset.Icc 1 j,
            ((2 * j).choose (2 * v) : ℂ) *
              (((bernoulli (2 * j - 2 * v) : ℚ) : ℂ) * ((bernoulli (2 * v) : ℚ) : ℂ)) /
              ((v : ℂ) * (k : ℂ) ^ (2 * v)) -
          (k : ℂ) ^ (2 * j - 1) * Complex.digamma (2 * j) * riemannZeta (1 - 2 * (j : ℂ))))
      =O[𝓝[≠] (1 - 2 * (j : ℂ))] (fun s : ℂ ↦ s + 2 * (j : ℂ) - 1) := by
  simpa [zetaALaurentConstNegOdd_of_one_lt hj] using
    zetaA_laurent_one_sub_two_mul_isBigO hk hj.le

end Papers.arxiv_2403_07123
