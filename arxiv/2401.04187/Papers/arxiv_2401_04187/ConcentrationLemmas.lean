module

/- Source paper attribution (adapted work):
   Adapted from: Harvey Diamond, Mark Kon, and Louise Raphael,
   "Asymptotics of the Minimal Feedback Arc Set in Erdős-Rényi Graphs",
   arXiv:2401.04187 (v1), https://arxiv.org/abs/2401.04187.
   Copyright (c) 2024 Harvey Diamond, Mark Kon, Louise Raphael.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5 of CC BY 4.0).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import PaperLib.Probability.Concentration.Bennett
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Concentration Inequalities and Chernoff–Taylor Estimates

This module formalizes the concentration inequalities and analytic cumulant bounds used in
Harvey Diamond, Mark Kon, and Louise Raphael, *Asymptotics of the Minimal Feedback Arc Set in
Erdős–Rényi Graphs* (`arXiv:2401.04187v1`):

- **Hoeffding inequality for independent bounded sums**
  (`Papers.arxiv_2401_04187.hoeffding_inequality_sum`):
  sum-level deviation bound via Mathlib's sub-Gaussian MGF lemma on closed intervals.
- **Unit-upper-bound Bennett inequality** (`Papers.arxiv_2401_04187.bennett_inequality_one`):
  variance-parameterized `b = 1` Bennett tail bound on probability spaces, handling both positive
  and zero total variance.
- **Chernoff–Taylor cumulant bound** (`Papers.arxiv_2401_04187.chernoffLogMGF`,
  `Papers.arxiv_2401_04187.chernoffQuadApprox`, `Papers.arxiv_2401_04187.chernoffOptT`,
  `Papers.arxiv_2401_04187.chernoffQuadApprox_optT`,
  `Papers.arxiv_2401_04187.chernoffLogMGF_optT_le`):
  pure real-analysis proof via second-order monotonicity that the quadratic Taylor approximation at
  the optimal tilt majorizes the exact log-MGF for `0 ≤ p ≤ 1 / 2` and `1 ≤ r`.

## Main declarations

- `Papers.arxiv_2401_04187.hoeffding_inequality_sum`: Hoeffding's upper-tail inequality for sums of
  independent bounded random variables.
- `Papers.arxiv_2401_04187.bennett_inequality_one`: Bennett's `b = 1` upper-tail inequality in
  terms of individual variances `Var[X i; μ]`.
- `Papers.arxiv_2401_04187.chernoffLogMGF`, `Papers.arxiv_2401_04187.chernoffQuadApprox`,
  `Papers.arxiv_2401_04187.chernoffOptT`: exact log-MGF, its quadratic Taylor approximation at `0`,
  and the optimal quadratic tilt `t_min`.
- `Papers.arxiv_2401_04187.chernoffQuadApprox_optT`: evaluation of the quadratic approximation at
  the optimal tilt.
- `Papers.arxiv_2401_04187.chernoffLogMGF_optT_le`: analytic upper bound
  `chernoffLogMGF p r (chernoffOptT p r) ≤ -(p / (2 * (1 - p))) * ((r - 1) ^ 2 / (1 + r ^ 2))`
  for `0 ≤ p ≤ 1 / 2` and `1 ≤ r`.

## Source correspondence

- `feedback_arc_set_arxiv.tex` (`arXiv:2401.04187v1`):
  - Section 2, Hoeffding (1963) inequality: `Papers.arxiv_2401_04187.hoeffding_inequality_sum`.
  - Section 3, Bennett (1962) inequality (`b = 1`):
    `Papers.arxiv_2401_04187.bennett_inequality_one`.
  - Section 4, Chernoff log-MGF quadratic Taylor bound:
    `Papers.arxiv_2401_04187.chernoffLogMGF`, `Papers.arxiv_2401_04187.chernoffQuadApprox`,
    `Papers.arxiv_2401_04187.chernoffOptT`, `Papers.arxiv_2401_04187.chernoffQuadApprox_optT`,
    `Papers.arxiv_2401_04187.chernoffLogMGF_optT_le`.
-/

@[expose] public section

namespace Papers.arxiv_2401_04187

open MeasureTheory Real ProbabilityTheory
open scoped NNReal

/-! ### Hoeffding and unit-bound Bennett inequalities -/

section ConcentrationInequalities

/-- **Hoeffding's inequality** for finite sums of independent bounded random variables: if `(X i)`
is a mutually independent family on a measure space `(Ω, μ)` and for each `i ∈ s`, `X i` is a.e.
measurable and takes values in `[a i, b i]` almost surely, then for every `t ≥ 0`,
`μ.real {ω | t ≤ ∑ i ∈ s, X i ω - ∑ i ∈ s, μ[X i]} ≤
  Real.exp (-2 * t ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2)`. -/
theorem hoeffding_inequality_sum {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ι → Ω → ℝ} {a b : ι → ℝ} {s : Finset ι} {t : ℝ}
    (h_indep : iIndepFun X μ) (h_meas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i)) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ∑ i ∈ s, X i ω - ∑ i ∈ s, μ[X i]} ≤
      Real.exp (-2 * t ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  let c : ι → ℝ≥0 := fun i ↦ (‖b i - a i‖₊ / 2) ^ 2
  have hY_indep : iIndepFun (fun i ω ↦ X i ω - μ[X i]) μ := by
    simpa [Function.comp_def] using
      h_indep.comp (fun i (x : ℝ) ↦ x - μ[X i]) (fun i ↦ measurable_id.sub_const _)
  have hY_subG : ∀ i ∈ s, HasSubgaussianMGF (fun ω ↦ X i ω - μ[X i]) (c i) μ :=
    fun i hi ↦ hasSubgaussianMGF_of_mem_Icc (h_meas i hi) (h_bdd i hi)
  have hbound := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY_indep hY_subG ht
  have hset : {ω | t ≤ ∑ i ∈ s, (X i ω - μ[X i])} =
      {ω | t ≤ ∑ i ∈ s, X i ω - ∑ i ∈ s, μ[X i]} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.sum_sub_distrib]
  have hsum : (∑ i ∈ s, (c i : ℝ)) = (∑ i ∈ s, (b i - a i) ^ 2) / 4 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _hi ↦ ?_
    simp only [c, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm,
      Real.norm_eq_abs, div_pow, sq_abs]
    norm_num
  have hexp : -t ^ 2 / (2 * ∑ i ∈ s, (c i : ℝ)) =
      -2 * t ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2 := by
    rw [hsum]
    have hhalf : 2 * ((∑ i ∈ s, (b i - a i) ^ 2) / 4) =
        (∑ i ∈ s, (b i - a i) ^ 2) / 2 := by ring
    rw [hhalf, div_div_eq_mul_div]
    ring
  rw [hset, NNReal.coe_sum, hexp] at hbound
  exact hbound

/-- **Bennett's inequality** (`b = 1` case) for finite sums of independent mean-zero
square-integrable random variables bounded above by `1` almost surely: for every `t > 0`,
`μ.real {ω | t ≤ ∑ i ∈ s, X i ω} ≤
  Real.exp (-(∑ i ∈ s, Var[X i; μ]) * bennettRate (t / ∑ i ∈ s, Var[X i; μ]))`. -/
theorem bennett_inequality_one {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ι → Ω → ℝ} {s : Finset ι} {t : ℝ}
    (h_indep : iIndepFun X μ) (hX : ∀ i ∈ s, MemLp (X i) 2 μ)
    (hmean : ∀ i ∈ s, μ[X i] = 0) (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ≤ 1)
    (ht : 0 < t) :
    μ.real {ω | t ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-(∑ i ∈ s, Var[X i; μ]) *
        bennettRate (t / ∑ i ∈ s, Var[X i; μ])) := by
  have hvar_eq : ∑ i ∈ s, Var[X i; μ] = ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [variance_eq_integral (hX i hi).aemeasurable]
    simp [hmean i hi]
  have hv_nonneg : 0 ≤ ∑ i ∈ s, Var[X i; μ] :=
    Finset.sum_nonneg fun i _hi ↦ variance_nonneg (X i) μ
  rcases hv_nonneg.eq_or_lt with hv0 | hv_pos
  · have hsum_zero : ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ = 0 := hvar_eq.symm.trans hv0.symm
    rw [h_indep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero hX hsum_zero ht]
    exact (Real.exp_pos _).le
  · have hsum_pos : 0 < ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ := hvar_eq ▸ hv_pos
    have hben := h_indep.measureReal_sum_ge_le_exp_bennettRate
      (b := 1) (ε := t) hX hmean hb zero_lt_one hsum_pos ht.le
    simpa [← hvar_eq, one_pow, div_one, one_mul] using hben

end ConcentrationInequalities

/-! ### Chernoff–Taylor log-MGF inequality -/

section ChernoffTaylor

/-- Cumulant-generating function of `x - r * y` for independent `Bernoulli(p)` variables `x, y`:
`chernoffLogMGF p r t = log ((1 - p + p * exp t) * (1 - p + p * exp (-r * t)))`. -/
noncomputable def chernoffLogMGF (p r t : ℝ) : ℝ :=
  Real.log ((1 - p + p * Real.exp t) * (1 - p + p * Real.exp (-r * t)))

/-- Definitional unfolding of `chernoffLogMGF`. -/
theorem chernoffLogMGF_def (p r t : ℝ) :
    chernoffLogMGF p r t =
      Real.log ((1 - p + p * Real.exp t) * (1 - p + p * Real.exp (-r * t))) :=
  rfl

/-- `chernoffLogMGF` vanishes at `t = 0`. -/
@[simp, grind =]
theorem chernoffLogMGF_zero_right (p r : ℝ) : chernoffLogMGF p r 0 = 0 := by
  simp [chernoffLogMGF_def]

/-- `chernoffLogMGF` vanishes at `p = 0`. -/
@[simp, grind =]
theorem chernoffLogMGF_zero_left (r t : ℝ) : chernoffLogMGF 0 r t = 0 := by
  simp [chernoffLogMGF_def]

/-- Second-order Taylor polynomial of `t ↦ chernoffLogMGF p r t` around `t = 0`:
`chernoffQuadApprox p r t = -(p * (r - 1)) * t + (1 / 2) * p * (1 - p) * (1 + r ^ 2) * t ^ 2`. -/
noncomputable def chernoffQuadApprox (p r t : ℝ) : ℝ :=
  -(p * (r - 1)) * t + (1 / 2) * p * (1 - p) * (1 + r ^ 2) * t ^ 2

/-- Definitional unfolding of `chernoffQuadApprox`. -/
theorem chernoffQuadApprox_def (p r t : ℝ) :
    chernoffQuadApprox p r t =
      -(p * (r - 1)) * t + (1 / 2) * p * (1 - p) * (1 + r ^ 2) * t ^ 2 :=
  rfl

/-- `chernoffQuadApprox` vanishes at `t = 0`. -/
@[simp, grind =]
theorem chernoffQuadApprox_zero_right (p r : ℝ) : chernoffQuadApprox p r 0 = 0 := by
  simp [chernoffQuadApprox_def]

/-- `chernoffQuadApprox` vanishes at `p = 0`. -/
@[simp, grind =]
theorem chernoffQuadApprox_zero_left (r t : ℝ) : chernoffQuadApprox 0 r t = 0 := by
  simp [chernoffQuadApprox_def]

/-- Minimizer of the quadratic Taylor approximation `t ↦ chernoffQuadApprox p r t`:
`chernoffOptT p r = (r - 1) / ((1 - p) * (1 + r ^ 2))`. -/
noncomputable def chernoffOptT (p r : ℝ) : ℝ :=
  (r - 1) / ((1 - p) * (1 + r ^ 2))

/-- Definitional unfolding of `chernoffOptT`. -/
theorem chernoffOptT_def (p r : ℝ) :
    chernoffOptT p r = (r - 1) / ((1 - p) * (1 + r ^ 2)) :=
  rfl

/-- `chernoffOptT` vanishes at `r = 1`. -/
@[simp, grind =]
theorem chernoffOptT_one (p : ℝ) : chernoffOptT p 1 = 0 := by
  simp [chernoffOptT_def]

/-- Evaluation of the quadratic Taylor approximation at its minimizer `chernoffOptT p r`:
for `p ≠ 1`,
`chernoffQuadApprox p r (chernoffOptT p r) = -(p / (2 * (1 - p))) * ((r - 1) ^ 2 / (1 + r ^ 2))`. -/
theorem chernoffQuadApprox_optT {p : ℝ} (hp : p ≠ 1) (r : ℝ) :
    chernoffQuadApprox p r (chernoffOptT p r) =
      -(p / (2 * (1 - p))) * ((r - 1) ^ 2 / (1 + r ^ 2)) := by
  have hq : 1 - p ≠ 0 := sub_ne_zero.mpr hp.symm
  have hr : 1 + r ^ 2 ≠ 0 := by positivity
  rw [chernoffQuadApprox_def, chernoffOptT_def]
  field_simp [hq, hr]
  ring

private lemma two_mul_sub_one_div_one_add_sq_lt_half (r : ℝ) :
    2 * (r - 1) / (1 + r ^ 2) < 1 / 2 := by
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg (r - 2)]

private lemma chernoffOptT_nonneg {p r : ℝ} (hp1 : p < 1) (hr : 1 ≤ r) :
    0 ≤ chernoffOptT p r := by
  rw [chernoffOptT_def]
  exact div_nonneg (sub_nonneg.mpr hr) (mul_nonneg (sub_pos.mpr hp1).le (by positivity))

private lemma chernoffOptT_le_two_mul {p r : ℝ} (hp1 : p ≤ 1 / 2) (hr : 1 ≤ r) :
    chernoffOptT p r ≤ 2 * (r - 1) / (1 + r ^ 2) := by
  rw [chernoffOptT_def]
  have h1p : (1 / 2 : ℝ) ≤ 1 - p := by linarith
  have hden : 0 < (1 / 2 : ℝ) * (1 + r ^ 2) := by positivity
  calc
    (r - 1) / ((1 - p) * (1 + r ^ 2))
      ≤ (r - 1) / ((1 / 2 : ℝ) * (1 + r ^ 2)) :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr hr) hden
          (mul_le_mul_of_nonneg_right h1p (by positivity))
    _ = 2 * (r - 1) / (1 + r ^ 2) := by
        have h1r : 1 + r ^ 2 ≠ 0 := by positivity
        field_simp [h1r]

private lemma exp_sub_one_le_r_sq_mul_one_sub_exp_neg {r t : ℝ} (hr : 1 ≤ r) (ht0 : 0 ≤ t)
    (ht : t ≤ 2 * (r - 1) / (1 + r ^ 2)) :
    Real.exp t - 1 ≤ r ^ 2 * (1 - Real.exp (-r * t)) := by
  have ht_lt : t < 1 / 2 := ht.trans_lt (two_mul_sub_one_div_one_add_sq_lt_half r)
  have h1t : 0 < 1 - t := by linarith
  have h1rt : 0 < 1 + r * t := by positivity
  have hexp_t : Real.exp t - 1 ≤ t / (1 - t) := by
    have hle_inv : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
    have hmul : (1 - t) * Real.exp t ≤ 1 := by
      calc
        (1 - t) * Real.exp t ≤ Real.exp (-t) * Real.exp t :=
          mul_le_mul_of_nonneg_right hle_inv (Real.exp_pos t).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hdiv : Real.exp t ≤ 1 / (1 - t) := (le_div_iff₀' h1t).mpr hmul
    have hdiff : 1 / (1 - t) - 1 = t / (1 - t) := by
      field_simp [h1t.ne']
      ring
    linarith
  have hexp_rt : r ^ 3 * t / (1 + r * t) ≤ r ^ 2 * (1 - Real.exp (-r * t)) := by
    have hle_exp : 1 + r * t ≤ Real.exp (r * t) := by linarith [Real.add_one_le_exp (r * t)]
    have hmul : Real.exp (-r * t) * (1 + r * t) ≤ 1 := by
      calc
        Real.exp (-r * t) * (1 + r * t) ≤ Real.exp (-r * t) * Real.exp (r * t) :=
          mul_le_mul_of_nonneg_left hle_exp (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    have hdiv : Real.exp (-r * t) ≤ 1 / (1 + r * t) := (le_div_iff₀ h1rt).mpr hmul
    have hdiff : 1 - 1 / (1 + r * t) = r * t / (1 + r * t) := by
      field_simp [h1rt.ne']
      ring
    have hstep : r * t / (1 + r * t) ≤ 1 - Real.exp (-r * t) := by linarith
    have hr2 : r ^ 2 * (r * t / (1 + r * t)) = r ^ 3 * t / (1 + r * t) := by ring
    simpa [hr2] using mul_le_mul_of_nonneg_left hstep (sq_nonneg r)
  have hrat : t / (1 - t) ≤ r ^ 3 * t / (1 + r * t) := by
    have hden : (0 : ℝ) < 1 + r ^ 2 := by positivity
    have hmul_t : r * (1 + r ^ 2) * t ≤ 2 * r * (r - 1) := by
      calc
        r * (1 + r ^ 2) * t ≤ r * (1 + r ^ 2) * (2 * (r - 1) / (1 + r ^ 2)) :=
          mul_le_mul_of_nonneg_left ht (by positivity)
        _ = 2 * r * (r - 1) := by field_simp [hden.ne']
    have hpoly : 0 ≤ (r - 1) * (r ^ 2 - r + 1) :=
      mul_nonneg (sub_nonneg.mpr hr) (by nlinarith)
    have hcoef : 0 ≤ r ^ 3 - 1 - r * (1 + r ^ 2) * t := by
      have hid : r ^ 3 - 1 - 2 * r * (r - 1) = (r - 1) * (r ^ 2 - r + 1) := by ring
      linarith
    have hprod : 0 ≤ t * (r ^ 3 - 1 - r * (1 + r ^ 2) * t) := mul_nonneg ht0 hcoef
    have hid2 : t * (r ^ 3 - 1 - r * (1 + r ^ 2) * t) =
        r ^ 3 * t * (1 - t) - t * (1 + r * t) := by ring
    exact (div_le_div_iff₀ h1t h1rt).mpr (by linarith)
  exact hexp_t.trans (hrat.trans hexp_rt)

private noncomputable def chernoffDiffDeriv (p r t : ℝ) : ℝ :=
  -(p * (r - 1)) + p * (1 - p) * (1 + r ^ 2) * t -
    (p * Real.exp t / (1 - p + p * Real.exp t) -
      r * p * Real.exp (-r * t) / (1 - p + p * Real.exp (-r * t)))

private noncomputable def chernoffDiffSecondDeriv (p r t : ℝ) : ℝ :=
  p * (1 - p) *
    (((1 - Real.exp t) * ((1 - p) ^ 2 - p ^ 2 * Real.exp t)) /
        (1 - p + p * Real.exp t) ^ 2 +
      r ^ 2 * ((1 - Real.exp (-r * t)) * ((1 - p) ^ 2 - p ^ 2 * Real.exp (-r * t))) /
        (1 - p + p * Real.exp (-r * t)) ^ 2)

private lemma one_sub_add_mul_exp_pos {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (u : ℝ) :
    0 < 1 - p + p * Real.exp u := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hpu : 0 ≤ p * Real.exp u := mul_nonneg hp0 (Real.exp_pos u).le
  linarith

private lemma hasDerivAt_chernoffDiff {p r : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (t : ℝ) :
    HasDerivAt (fun x ↦ chernoffQuadApprox p r x - chernoffLogMGF p r x)
      (chernoffDiffDeriv p r t) t := by
  have hquad : HasDerivAt (fun x ↦ chernoffQuadApprox p r x)
      (-(p * (r - 1)) + p * (1 - p) * (1 + r ^ 2) * t) t := by
    have hfn : (fun x ↦ chernoffQuadApprox p r x) =
        fun x ↦ -(p * (r - 1)) * x + (1 / 2) * p * (1 - p) * (1 + r ^ 2) * x ^ 2 :=
      funext (chernoffQuadApprox_def p r)
    rw [hfn]
    have h1 := (hasDerivAt_id' t).const_mul (-(p * (r - 1)))
    have h2 := ((hasDerivAt_id' t).pow 2).const_mul ((1 / 2) * p * (1 - p) * (1 + r ^ 2))
    exact (h1.fun_add h2).congr_deriv (by ring)
  have hlog : HasDerivAt (fun x ↦ chernoffLogMGF p r x)
      (p * Real.exp t / (1 - p + p * Real.exp t) -
        r * p * Real.exp (-r * t) / (1 - p + p * Real.exp (-r * t))) t := by
    have hfn : (fun x ↦ chernoffLogMGF p r x) = fun x ↦
        Real.log (1 - p + p * Real.exp x) + Real.log (1 - p + p * Real.exp (-r * x)) := by
      ext x
      rw [chernoffLogMGF_def,
        Real.log_mul (one_sub_add_mul_exp_pos hp0 hp1 x).ne'
          (one_sub_add_mul_exp_pos hp0 hp1 (-r * x)).ne']
    rw [hfn]
    have hd1 : HasDerivAt (fun x ↦ 1 - p + p * Real.exp x) (p * Real.exp t) t := by
      simpa using ((Real.hasDerivAt_exp t).const_mul p).const_add (1 - p)
    have hl1 : HasDerivAt (fun x ↦ Real.log (1 - p + p * Real.exp x))
        (p * Real.exp t / (1 - p + p * Real.exp t)) t :=
      hd1.log (one_sub_add_mul_exp_pos hp0 hp1 t).ne'
    have hexp : HasDerivAt (fun x ↦ Real.exp (-r * x)) (-r * Real.exp (-r * t)) t := by
      have h0 := (((hasDerivAt_id' t).const_mul r).neg).exp
      simpa [Function.comp_def, neg_mul, mul_comm] using h0
    have hd2 : HasDerivAt (fun x ↦ 1 - p + p * Real.exp (-r * x))
        (p * (-r * Real.exp (-r * t))) t := by
      simpa using (hexp.const_mul p).const_add (1 - p)
    have hl2 : HasDerivAt (fun x ↦ Real.log (1 - p + p * Real.exp (-r * x)))
        (p * (-r * Real.exp (-r * t)) / (1 - p + p * Real.exp (-r * t))) t :=
      hd2.log (one_sub_add_mul_exp_pos hp0 hp1 (-r * t)).ne'
    exact (hl1.fun_add hl2).congr_deriv (by ring)
  exact hquad.fun_sub hlog

private lemma hasDerivAt_chernoffDiffDeriv {p r : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (t : ℝ) :
    HasDerivAt (chernoffDiffDeriv p r) (chernoffDiffSecondDeriv p r t) t := by
  have hd1_pos : 0 < 1 - p + p * Real.exp t := one_sub_add_mul_exp_pos hp0 hp1 t
  have hd2_pos : 0 < 1 - p + p * Real.exp (-r * t) := one_sub_add_mul_exp_pos hp0 hp1 (-r * t)
  have hlin : HasDerivAt (fun x ↦ -(p * (r - 1)) + p * (1 - p) * (1 + r ^ 2) * x)
      (p * (1 - p) * (1 + r ^ 2)) t := by
    simpa using ((hasDerivAt_id' t).const_mul (p * (1 - p) * (1 + r ^ 2))).const_add
      (-(p * (r - 1)))
  have hnum1 : HasDerivAt (fun x ↦ p * Real.exp x) (p * Real.exp t) t :=
    (Real.hasDerivAt_exp t).const_mul p
  have hden1 : HasDerivAt (fun x ↦ 1 - p + p * Real.exp x) (p * Real.exp t) t := by
    simpa using hnum1.const_add (1 - p)
  have hq1 := hnum1.fun_div hden1 hd1_pos.ne'
  have hexp2 : HasDerivAt (fun x ↦ Real.exp (-r * x)) (-r * Real.exp (-r * t)) t := by
    have h0 := (((hasDerivAt_id' t).const_mul r).neg).exp
    simpa [Function.comp_def, neg_mul, mul_comm] using h0
  have hnum2 : HasDerivAt (fun x ↦ r * p * Real.exp (-r * x))
      (r * p * (-r * Real.exp (-r * t))) t :=
    hexp2.const_mul (r * p)
  have hden2 : HasDerivAt (fun x ↦ 1 - p + p * Real.exp (-r * x))
      (p * (-r * Real.exp (-r * t))) t := by
    simpa using (hexp2.const_mul p).const_add (1 - p)
  have hq2 := hnum2.fun_div hden2 hd2_pos.ne'
  have hfn : chernoffDiffDeriv p r = fun x ↦
      (-(p * (r - 1)) + p * (1 - p) * (1 + r ^ 2) * x) -
        (p * Real.exp x / (1 - p + p * Real.exp x) -
          r * p * Real.exp (-r * x) / (1 - p + p * Real.exp (-r * x))) := rfl
  rw [hfn]
  refine (hlin.fun_sub (hq1.fun_sub hq2)).congr_deriv ?_
  rw [chernoffDiffSecondDeriv]
  field_simp [hd1_pos.ne', hd2_pos.ne']
  ring

private lemma chernoffDiffSecondDeriv_nonneg {p r t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (hr : 1 ≤ r) (ht0 : 0 ≤ t) (ht : t ≤ 2 * (r - 1) / (1 + r ^ 2)) :
    0 ≤ chernoffDiffSecondDeriv p r t := by
  have hp_lt : p < 1 := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp_lt
  have hd1_pos : 0 < 1 - p + p * Real.exp t := one_sub_add_mul_exp_pos hp0 hp_lt t
  have hd2_pos : 0 < 1 - p + p * Real.exp (-r * t) := one_sub_add_mul_exp_pos hp0 hp_lt (-r * t)
  have hrt_nonpos : -r * t ≤ 0 := by nlinarith
  have hexp_le : Real.exp (-r * t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
  have hexp_neg_le_one : Real.exp (-r * t) ≤ 1 := Real.exp_le_one_iff.mpr hrt_nonpos
  have hone_le_exp : 1 ≤ Real.exp t := Real.one_le_exp ht0
  have hp2_le_q2 : p ^ 2 ≤ (1 - p) ^ 2 := by nlinarith
  have hq2_neg_nonneg : 0 ≤ (1 - p) ^ 2 - p ^ 2 * Real.exp (-r * t) := by
    have hmul : p ^ 2 * Real.exp (-r * t) ≤ p ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hexp_neg_le_one (sq_nonneg p)
    linarith
  have hterm2_nonneg : 0 ≤ r ^ 2 *
      ((1 - Real.exp (-r * t)) * ((1 - p) ^ 2 - p ^ 2 * Real.exp (-r * t))) /
        (1 - p + p * Real.exp (-r * t)) ^ 2 := by
    have h1 : 0 ≤ 1 - Real.exp (-r * t) := sub_nonneg.mpr hexp_neg_le_one
    positivity
  rw [chernoffDiffSecondDeriv]
  refine mul_nonneg (mul_nonneg hp0 h1p.le) ?_
  by_cases hsign : (1 - p) ^ 2 - p ^ 2 * Real.exp t ≤ 0
  · have hterm1_nonneg : 0 ≤ ((1 - Real.exp t) * ((1 - p) ^ 2 - p ^ 2 * Real.exp t)) /
        (1 - p + p * Real.exp t) ^ 2 := by
      have h1 : 1 - Real.exp t ≤ 0 := sub_nonpos.mpr hone_le_exp
      have hnum : 0 ≤ (1 - Real.exp t) * ((1 - p) ^ 2 - p ^ 2 * Real.exp t) :=
        mul_nonneg_of_nonpos_of_nonpos h1 hsign
      exact div_nonneg hnum (sq_nonneg _)
    exact add_nonneg hterm1_nonneg hterm2_nonneg
  · push Not at hsign
    have hexp_cmp := exp_sub_one_le_r_sq_mul_one_sub_exp_neg hr ht0 ht
    have hnum_cmp : (Real.exp t - 1) * ((1 - p) ^ 2 - p ^ 2 * Real.exp t) ≤
        r ^ 2 * ((1 - Real.exp (-r * t)) * ((1 - p) ^ 2 - p ^ 2 * Real.exp (-r * t))) := by
      have hq2_le : (1 - p) ^ 2 - p ^ 2 * Real.exp t ≤
          (1 - p) ^ 2 - p ^ 2 * Real.exp (-r * t) := by
        have hmul : p ^ 2 * Real.exp (-r * t) ≤ p ^ 2 * Real.exp t :=
          mul_le_mul_of_nonneg_left hexp_le (sq_nonneg p)
        linarith
      calc
        (Real.exp t - 1) * ((1 - p) ^ 2 - p ^ 2 * Real.exp t)
          ≤ (r ^ 2 * (1 - Real.exp (-r * t))) * ((1 - p) ^ 2 - p ^ 2 * Real.exp (-r * t)) :=
            mul_le_mul hexp_cmp hq2_le hsign.le (by positivity)
        _ = r ^ 2 * ((1 - Real.exp (-r * t)) * ((1 - p) ^ 2 - p ^ 2 * Real.exp (-r * t))) := by
            ring
    have hden_le : (1 - p + p * Real.exp (-r * t)) ^ 2 ≤ (1 - p + p * Real.exp t) ^ 2 := by
      have hd_le : 1 - p + p * Real.exp (-r * t) ≤ 1 - p + p * Real.exp t := by
        gcongr
      exact sq_le_sq' (by linarith) hd_le
    have hdiv_cmp : ((Real.exp t - 1) * ((1 - p) ^ 2 - p ^ 2 * Real.exp t)) /
        (1 - p + p * Real.exp t) ^ 2 ≤
        r ^ 2 * ((1 - Real.exp (-r * t)) * ((1 - p) ^ 2 - p ^ 2 * Real.exp (-r * t))) /
          (1 - p + p * Real.exp (-r * t)) ^ 2 := by
      calc
        ((Real.exp t - 1) * ((1 - p) ^ 2 - p ^ 2 * Real.exp t)) /
            (1 - p + p * Real.exp t) ^ 2
          ≤ r ^ 2 * ((1 - Real.exp (-r * t)) * ((1 - p) ^ 2 - p ^ 2 * Real.exp (-r * t))) /
              (1 - p + p * Real.exp t) ^ 2 :=
            div_le_div_of_nonneg_right hnum_cmp (sq_nonneg _)
        _ ≤ r ^ 2 * ((1 - Real.exp (-r * t)) * ((1 - p) ^ 2 - p ^ 2 * Real.exp (-r * t))) /
              (1 - p + p * Real.exp (-r * t)) ^ 2 :=
            div_le_div_of_nonneg_left
              (mul_nonneg (sq_nonneg r)
                (mul_nonneg (sub_nonneg.mpr hexp_neg_le_one) hq2_neg_nonneg))
              (sq_pos_of_pos hd2_pos) hden_le
    have hneg_num : ((1 - Real.exp t) * ((1 - p) ^ 2 - p ^ 2 * Real.exp t)) /
        (1 - p + p * Real.exp t) ^ 2 =
        -(((Real.exp t - 1) * ((1 - p) ^ 2 - p ^ 2 * Real.exp t)) /
          (1 - p + p * Real.exp t) ^ 2) := by
      ring
    linarith

/-- **Chernoff–Taylor analytic inequality**: for `0 ≤ p ≤ 1 / 2` and `1 ≤ r`, the log-MGF at the
optimal quadratic tilt `chernoffOptT p r` is bounded above by the quadratic Taylor optimum:
`chernoffLogMGF p r (chernoffOptT p r) ≤ -(p / (2 * (1 - p))) * ((r - 1) ^ 2 / (1 + r ^ 2))`. -/
theorem chernoffLogMGF_optT_le {p r : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (hr : 1 ≤ r) :
    chernoffLogMGF p r (chernoffOptT p r) ≤
      -(p / (2 * (1 - p))) * ((r - 1) ^ 2 / (1 + r ^ 2)) := by
  have hp_lt : p < 1 := by linarith
  set T : ℝ := chernoffOptT p r
  have hT_nonneg : 0 ≤ T := chernoffOptT_nonneg hp_lt hr
  have hT_le : T ≤ 2 * (r - 1) / (1 + r ^ 2) := chernoffOptT_le_two_mul hp1 hr
  have hH'_mono : MonotoneOn (chernoffDiffDeriv p r) (Set.Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T) ?_ ?_ ?_
    · exact fun x _hx ↦ (hasDerivAt_chernoffDiffDeriv hp0 hp_lt x).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun x _hx ↦
        (hasDerivAt_chernoffDiffDeriv hp0 hp_lt x).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hasDerivAt_chernoffDiffDeriv hp0 hp_lt x).deriv]
      exact chernoffDiffSecondDeriv_nonneg hp0 hp1 hr hx.1.le (hx.2.le.trans hT_le)
  have hH'_zero : chernoffDiffDeriv p r 0 = 0 := by
    simp only [chernoffDiffDeriv, mul_zero, add_zero, Real.exp_zero, mul_one,
      sub_add_cancel, div_one]
    ring
  have hH'_nonneg : ∀ x ∈ Set.Icc 0 T, 0 ≤ chernoffDiffDeriv p r x := fun x hx ↦ by
    have hle := hH'_mono ⟨le_rfl, hT_nonneg⟩ hx hx.1
    rwa [hH'_zero] at hle
  let H : ℝ → ℝ := fun x ↦ chernoffQuadApprox p r x - chernoffLogMGF p r x
  have hH_mono : MonotoneOn H (Set.Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T) ?_ ?_ ?_
    · exact fun x _hx ↦ (hasDerivAt_chernoffDiff hp0 hp_lt x).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun x _hx ↦
        (hasDerivAt_chernoffDiff hp0 hp_lt x).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hasDerivAt_chernoffDiff hp0 hp_lt x).deriv]
      exact hH'_nonneg x (Set.Ioo_subset_Icc_self hx)
  have hH_zero : H 0 = 0 := by
    simp [H]
  have hH_nonneg : 0 ≤ H T := by
    have hle := hH_mono ⟨le_rfl, hT_nonneg⟩ ⟨hT_nonneg, le_rfl⟩ hT_nonneg
    rwa [hH_zero] at hle
  have hquad : chernoffQuadApprox p r T = -(p / (2 * (1 - p))) * ((r - 1) ^ 2 / (1 + r ^ 2)) :=
    chernoffQuadApprox_optT hp_lt.ne r
  dsimp only [H] at hH_nonneg
  linarith

end ChernoffTaylor

end Papers.arxiv_2401_04187
