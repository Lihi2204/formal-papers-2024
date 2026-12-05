module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Di Crescenzo, Paola Paraggio,
   "Modelling the random spreading of fake news through a two-dimensional time-inhomogeneous
   birth-death process", arXiv:2405.06123v1, https://arxiv.org/abs/2405.06123. Original paper
   copyright (c) 2024 the author(s); accepted in Mathematical Methods in the Applied Sciences,
   copyright John Wiley & Sons Ltd., licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06123.ConstantMoments

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Constant-Intensity Covariance, Correlation, and Correlation Index (`arXiv:2405.06123v1`, §5.3)

This module formalizes Section 5.3 of Di Crescenzo and Paraggio (`arXiv:2405.06123v1`) under
standard Lean axioms: mixed moment `mixedMoment_const`, covariance `covXY_const`, Pearson
correlation `corrXY_const` (with independence of `j ≥ 1`), correlation index `corrIndex_const`
(`\label{rCostanti}`), all `t → 0⁺`, `t → +∞`, and `j → +∞` limits, the right-derivative of
`covXY` at `t = 0`, the unique sign-change instant `tStar > 0` where `corrIndex P X Y tStar = 1`,
and canonical `canonicalMeasure` counterexamples and sharp repairs for Errata #5–#7 and L859.

## Source correspondence

* `Paper-MMAS-arXiv.tex`, Section 5.3 (L810–L912):
  `mixedMoment_const`, `covXY_const`, `corrConstAlpha1`, `corrConstAlpha2`, `corrXY_const`,
  `corrXY_const_indep_j`, `hasDerivWithinAt_covXY_const_zero`, `corrIndex_const`
  (`\label{rCostanti}`), `corrIndex_const_one_ne`, `corrIndex_const_one_eq`,
  `strictMonoOn_corrIndex_const`, `existsUnique_corrIndex_const_eq_one`,
  `corrIndex_const_sign_dichotomy`, and asymptotic limits.

## Formalization notes

* **Erratum #5 (L826–L827)**: for `lam ≠ mu`, `Cov` has `λ + μ + 2λ(λ - μ)t`, not
  `(λ + μ + 2λ(λ - μ))t`; for `lam = mu`, `Cov(t; j) = j μ t (μ t - 1)`, not `j μ (μ t - 1)`.
* **Erratum #6 (L836)**: `Corr` for `lam ≠ mu` has `- 2 λ (λ - μ) t`, not `- 2 (λ - μ) t`.
* **L859**: `lim_{t → +∞} Corr(t; j) = √3 / 2` when `lam = mu`, not `√3 / 3`.
* **Erratum #7 (L869)**: `derivWithin (covXY P X Y) (Set.Ici 0) 0 = -(j : ℝ) * mu < 0`
  unconditionally for all `lam > 0`, `mu > 0`, and `j ≥ 1` (never `> 0`).
-/

public section

open MeasureTheory Filter Topology
open scoped MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2405_06123

section Auxiliary

private lemma exp_sq_eq' (a t : ℝ) : Real.exp (a * t) ^ 2 = Real.exp (2 * a * t) := by
  rw [← Real.exp_nat_mul]; congr 1; ring

private lemma exp_cube_eq (a t : ℝ) : Real.exp (a * t) ^ 3 = Real.exp (3 * a * t) := by
  rw [← Real.exp_nat_mul]; congr 1; ring

private lemma exp_sub_one_ne_zero {a t : ℝ} (ha : a ≠ 0) (ht : 0 < t) :
    Real.exp (a * t) - 1 ≠ 0 :=
  sub_ne_zero.mpr (mt (Real.exp_eq_one_iff _).mp (mul_ne_zero ha ht.ne'))

private lemma tendsto_div_of_hasDerivAt_zero {f : ℝ → ℝ} {d : ℝ}
    (hf : HasDerivAt f d 0) (hf0 : f 0 = 0) :
    Tendsto (fun t : ℝ ↦ f t / t) (𝓝[>] 0) (𝓝 d) := by
  have h1 : Tendsto (slope f 0) (𝓝[>] 0) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope.mp hf).mono_left
      (nhdsWithin_mono 0 fun _ (ht : 0 < _) ↦ ht.ne')
  refine h1.congr fun t ↦ ?_
  simp only [slope_def_field, hf0, sub_zero]

private lemma tendsto_exp_mul_atTop_of_pos {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ Real.exp (c * t)) atTop atTop :=
  Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc)

private lemma tendsto_exp_mul_atTop_of_neg {c : ℝ} (hc : c < 0) :
    Tendsto (fun t : ℝ ↦ Real.exp (c * t)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hc)

private lemma tendsto_mul_exp_mul_atTop_of_neg {c : ℝ} (hc : c < 0) :
    Tendsto (fun t : ℝ ↦ t * Real.exp (c * t)) atTop (𝓝 0) := by
  have h1 := ((by simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1 :
    Tendsto (fun x : ℝ ↦ x * Real.exp (-x)) atTop (𝓝 0)).comp
      (tendsto_id.const_mul_atTop (neg_pos.mpr hc))).const_mul (-c)⁻¹
  simp only [mul_zero] at h1
  refine h1.congr fun t ↦ ?_
  simp only [Function.comp_apply, id_eq, show -(-c * t) = c * t by ring]; field_simp [hc.ne]

end Auxiliary

/-! ### 1. Mixed moment, covariance, and Erratum #5 -/

section MixedMomentAndCovariance

variable {Ω : Type*} [MeasurableSpace Ω]

theorem mixedMoment_const_ne (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hne : lam ≠ mu)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 ≤ t) :
    mixedMoment P X Y t = (j : ℝ) * mu * ((Real.exp ((lam - mu) * t) / (mu - lam)) *
      (2 * lam * t - (Real.exp ((lam - mu) * t) - 1) *
        (lam + (j : ℝ) * lam + mu - (j : ℝ) * mu) / (lam - mu))) := by
  rw [mixedMoment_eq P X Y continuousOn_const continuousOn_const
      (fun _ _ ↦ hlam.le) (fun _ _ ↦ hmu.le) j ht,
    meanX_const P X Y hlam hmu j ht, gammaFun_const_ne hne]
  ring

theorem mixedMoment_const_eq (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (heq : lam = mu)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 ≤ t) :
    mixedMoment P X Y t = (j : ℝ) * mu * (t * ((j : ℝ) + mu * t - 1)) := by
  rw [mixedMoment_eq P X Y continuousOn_const continuousOn_const
      (fun _ _ ↦ hlam.le) (fun _ _ ↦ hmu.le) j ht,
    meanX_const P X Y hlam hmu j ht, gammaFun_const_eq heq, heq]
  simp [sub_self, zero_mul, Real.exp_zero]; ring

theorem mixedMoment_const (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 ≤ t) :
    mixedMoment P X Y t = if lam ≠ mu then
      (j : ℝ) * mu * ((Real.exp ((lam - mu) * t) / (mu - lam)) *
        (2 * lam * t - (Real.exp ((lam - mu) * t) - 1) *
          (lam + (j : ℝ) * lam + mu - (j : ℝ) * mu) / (lam - mu)))
    else (j : ℝ) * mu * (t * ((j : ℝ) + mu * t - 1)) := by
  split_ifs with h
  exacts [mixedMoment_const_ne P X Y hlam hmu h j ht,
    mixedMoment_const_eq P X Y hlam hmu (not_ne_iff.mp h) j ht]

/-- **Erratum #5 sharp repair (`λ ≠ μ`)**: exact conditional covariance of `X(t)` and `Y(t)`
with `λ + μ + 2λ(λ - μ)t` inside the numerator instead of `(λ + μ + 2λ(λ - μ))t`. -/
theorem covXY_const_ne (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hne : lam ≠ mu)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 ≤ t) :
    covXY P X Y t = (j : ℝ) * mu * (Real.exp ((lam - mu) * t) *
      (Real.exp ((lam - mu) * t) * (lam + mu) - (lam + mu + 2 * lam * (lam - mu) * t)) /
      (lam - mu) ^ 2) := by
  rw [covXY_eq P X Y continuousOn_const continuousOn_const
      (fun _ _ ↦ hlam.le) (fun _ _ ↦ hmu.le) j ht,
    mixedMoment_const_ne P X Y hlam hmu hne j ht,
    meanX_const P X Y hlam hmu j ht, meanY_const_ne P X Y hlam hmu hne j ht]
  have hd : lam - mu ≠ 0 := sub_ne_zero.mpr hne
  have hd' : mu - lam ≠ 0 := sub_ne_zero.mpr hne.symm
  field_simp; ring

/-- **Erratum #5 sharp repair (`λ = μ`)**: exact conditional covariance `j μ t (μ t - 1)`. -/
theorem covXY_const_eq (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (heq : lam = mu)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 ≤ t) :
    covXY P X Y t = (j : ℝ) * mu * (t * (mu * t - 1)) := by
  rw [covXY_eq P X Y continuousOn_const continuousOn_const
      (fun _ _ ↦ hlam.le) (fun _ _ ↦ hmu.le) j ht,
    mixedMoment_const_eq P X Y hlam hmu heq j ht,
    meanX_const P X Y hlam hmu j ht, meanY_const_eq P X Y hlam hmu heq j ht, heq]
  simp [sub_self, zero_mul, Real.exp_zero]; ring

theorem covXY_const (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 ≤ t) :
    covXY P X Y t = if lam ≠ mu then (j : ℝ) * mu * (Real.exp ((lam - mu) * t) *
      (Real.exp ((lam - mu) * t) * (lam + mu) - (lam + mu + 2 * lam * (lam - mu) * t)) /
      (lam - mu) ^ 2) else (j : ℝ) * mu * (t * (mu * t - 1)) := by
  split_ifs with h
  exacts [covXY_const_ne P X Y hlam hmu h j ht,
    covXY_const_eq P X Y hlam hmu (not_ne_iff.mp h) j ht]

theorem covXY_const_zero (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] :
    covXY P X Y 0 = 0 := by rw [covXY_const P X Y hlam hmu j le_rfl]; split_ifs <;> simp

/-- **Erratum #5 counterexample (`λ ≠ μ`)**: at `λ = 2, μ = 1, j = 1, t = 2`, the true
covariance differs from the paper's L826 expression `(λ + μ + 2λ(λ - μ))t`. -/
theorem erratum5_covXY_ne_counterexample :
    let P₀ := canonicalMeasure (fun _ ↦ (2 : ℝ)) (fun _ ↦ (1 : ℝ))
      continuousOn_const continuousOn_const (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) 1
    covXY P₀ canonicalSpreaders canonicalInactives 2 ≠
      (1 : ℝ) * 1 * (Real.exp ((2 - 1) * 2) *
        (Real.exp ((2 - 1) * 2) * (2 + 1) - (2 + 1 + 2 * 2 * (2 - 1)) * 2) / (2 - 1) ^ 2) := by
  intro P₀ h
  rw [covXY_const_ne P₀ canonicalSpreaders canonicalInactives
    (lam := 2) (mu := 1) (by norm_num) zero_lt_one (by norm_num) 1 (by norm_num)] at h
  norm_num at h

/-- **Erratum #5 counterexample (`λ = μ`)**: at `λ = μ = 1, j = 1, t = 2`, the true covariance
is `2`, refuting the paper's L827 expression `j μ (μ t - 1) = 1`. -/
theorem erratum5_covXY_eq_counterexample :
    let P₀ := canonicalMeasure (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
      continuousOn_const continuousOn_const (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) 1
    covXY P₀ canonicalSpreaders canonicalInactives 2 = 2 ∧
      covXY P₀ canonicalSpreaders canonicalInactives 2 ≠ (1 : ℝ) * 1 * (1 * 2 - 1) := by
  intro P₀
  have hval : covXY P₀ canonicalSpreaders canonicalInactives 2 = 2 := by
    rw [covXY_const_eq P₀ canonicalSpreaders canonicalInactives
      (lam := 1) (mu := 1) zero_lt_one zero_lt_one rfl 1 (by norm_num)]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

private lemma hasDerivAt_covXY_model (lam mu : ℝ) (j : ℕ) :
    HasDerivAt (fun t : ℝ ↦ if lam ≠ mu then (j : ℝ) * mu * (Real.exp ((lam - mu) * t) *
        (Real.exp ((lam - mu) * t) * (lam + mu) - (lam + mu + 2 * lam * (lam - mu) * t)) /
        (lam - mu) ^ 2)
      else (j : ℝ) * mu * (t * (mu * t - 1))) (-(j : ℝ) * mu) 0 := by
  split_ifs with hne
  · have hd : lam - mu ≠ 0 := sub_ne_zero.mpr hne
    have he := ((hasDerivAt_id (0 : ℝ)).const_mul (lam - mu)).exp
    have hin := (he.mul_const (lam + mu)).sub
      (((hasDerivAt_id (0 : ℝ)).const_mul (2 * lam * (lam - mu))).const_add (lam + mu))
    refine (((he.mul hin).div_const ((lam - mu) ^ 2)).const_mul ((j : ℝ) * mu)).congr_deriv ?_
    dsimp only [Pi.sub_apply]
    simp only [id_eq, mul_zero, Real.exp_zero, mul_one]
    field_simp; ring
  · refine (((hasDerivAt_id (0 : ℝ)).mul
      (((hasDerivAt_id (0 : ℝ)).const_mul mu).sub_const 1)).const_mul
      ((j : ℝ) * mu)).congr_deriv ?_
    simp only [id_eq, mul_zero, zero_sub, one_mul, mul_one]; ring

theorem tendsto_covXY_const_nhdsWithin_zero (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] :
    Tendsto (covXY P X Y) (𝓝[>] 0) (𝓝 0) := by
  have hm := (hasDerivAt_covXY_model lam mu j).continuousAt.continuousWithinAt.tendsto.mono_left
    (nhdsWithin_mono 0 (s := Set.Ioi 0) (Set.subset_univ _))
  have h0 : (if lam ≠ mu then (j : ℝ) * mu * (Real.exp ((lam - mu) * 0) *
      (Real.exp ((lam - mu) * 0) * (lam + mu) - (lam + mu + 2 * lam * (lam - mu) * 0)) /
      (lam - mu) ^ 2) else (j : ℝ) * mu * (0 * (mu * 0 - 1))) = 0 := by
    split_ifs <;> simp
  rw [h0] at hm
  refine hm.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (covXY_const P X Y hlam hmu j ht.le).symm

theorem tendsto_covXY_const_atTop_of_lt (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] :
    Tendsto (covXY P X Y) atTop (𝓝 0) := by
  have h1 := tendsto_exp_mul_atTop_of_neg (by linarith : 2 * (lam - mu) < 0)
  have h2 := tendsto_exp_mul_atTop_of_neg (sub_neg.mpr hlt)
  have h3 := tendsto_mul_exp_mul_atTop_of_neg (sub_neg.mpr hlt)
  have hlim := (((h1.const_mul (lam + mu)).sub (h2.const_mul (lam + mu))).sub
    (h3.const_mul (2 * lam * (lam - mu)))).const_mul ((j : ℝ) * mu / (lam - mu) ^ 2)
  simp only [mul_zero, sub_self] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [covXY_const_ne P X Y hlam hmu hlt.ne j ht, ← exp_sq_eq']; ring

theorem tendsto_covXY_const_atTop_of_ge (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hle : mu ≤ lam)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] :
    Tendsto (covXY P X Y) atTop atTop := by
  have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  rcases eq_or_lt_of_le hle with heq | hlt
  · have hlin := (tendsto_id.const_mul_atTop (by positivity : 0 < (j : ℝ) * mu ^ 2)).atTop_add
      (tendsto_const_nhds (x := -((j : ℝ) * mu)))
    refine (tendsto_id.atTop_mul_atTop₀ hlin).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [covXY_const_eq P X Y hlam hmu heq.symm j ht]; simp only [id_eq]; ring
  · have hd : 0 < lam - mu := sub_pos.mpr hlt
    have he1 := tendsto_exp_mul_atTop_of_neg (by linarith : -(lam - mu) < 0)
    have ht1 := tendsto_mul_exp_mul_atTop_of_neg (by linarith : -(lam - mu) < 0)
    have hfac := ((tendsto_const_nhds (x := lam + mu)).sub (he1.const_mul (lam + mu))).sub
      (ht1.const_mul (2 * lam * (lam - mu)))
    simp only [mul_zero, sub_zero] at hfac
    have hmain := ((tendsto_exp_mul_atTop_of_pos (by linarith : 0 < 2 * (lam - mu))).atTop_mul_pos
      (add_pos hlam hmu) hfac).const_mul_atTop (div_pos (mul_pos hj0 hmu) (pow_pos hd 2))
    refine hmain.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [covXY_const_ne P X Y hlam hmu hlt.ne' j ht, ← exp_sq_eq']
    have he := Real.exp_ne_zero ((lam - mu) * t)
    rw [show -(lam - mu) * t = -((lam - mu) * t) by ring, Real.exp_neg]
    field_simp; ring

end MixedMomentAndCovariance

/-! ### 2. Pearson correlation `corrXY`, independence of `j`, limits, and Erratum #6 / L859 -/

section PearsonCorrelation

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Denominator polynomial `α₁(t)` in the constant-rate correlation formula (`\label{Section5}`). -/
noncomputable def corrConstAlpha1 (lam mu t : ℝ) : ℝ :=
  lam * (lam + mu) + Real.exp (3 * (lam - mu) * t) * mu * (lam + mu) +
    Real.exp (2 * (lam - mu) * t) *
      (lam ^ 2 - lam * mu - 2 * mu ^ 2 + 4 * lam * mu * (mu - lam) * t)

theorem corrConstAlpha1_def :
    corrConstAlpha1 = fun lam mu t ↦
      lam * (lam + mu) + Real.exp (3 * (lam - mu) * t) * mu * (lam + mu) +
        Real.exp (2 * (lam - mu) * t) *
          (lam ^ 2 - lam * mu - 2 * mu ^ 2 + 4 * lam * mu * (mu - lam) * t) := by rfl

@[simp, grind =]
theorem corrConstAlpha1_apply (lam mu t : ℝ) :
    corrConstAlpha1 lam mu t =
      lam * (lam + mu) + Real.exp (3 * (lam - mu) * t) * mu * (lam + mu) +
        Real.exp (2 * (lam - mu) * t) *
          (lam ^ 2 - lam * mu - 2 * mu ^ 2 + 4 * lam * mu * (mu - lam) * t) := by rfl

/-- Denominator polynomial `α₂(t)` in the constant-rate correlation formula. -/
noncomputable def corrConstAlpha2 (lam mu t : ℝ) : ℝ :=
  Real.exp ((lam - mu) * t) *
    (mu ^ 2 + lam ^ 2 * (4 * mu * t - 2) - lam * mu * (1 + 4 * mu * t))

theorem corrConstAlpha2_def :
    corrConstAlpha2 = fun lam mu t ↦
      Real.exp ((lam - mu) * t) *
        (mu ^ 2 + lam ^ 2 * (4 * mu * t - 2) - lam * mu * (1 + 4 * mu * t)) := by rfl

@[simp, grind =]
theorem corrConstAlpha2_apply (lam mu t : ℝ) :
    corrConstAlpha2 lam mu t =
      Real.exp ((lam - mu) * t) *
        (mu ^ 2 + lam ^ 2 * (4 * mu * t - 2) - lam * mu * (1 + 4 * mu * t)) := by rfl

private lemma varX_mul_varY_const_ne (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hne : lam ≠ mu)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 ≤ t) :
    varX P X t * varY P Y t =
      ((j : ℝ) ^ 2 * mu * (lam + mu) / (lam - mu) ^ 4) * Real.exp ((lam - mu) * t) *
        (corrConstAlpha1 lam mu t + corrConstAlpha2 lam mu t) := by
  rw [varX_const_ne P X Y hlam hmu hne j ht, varY_const_ne P X Y hlam hmu hne j ht,
    corrConstAlpha1_apply, corrConstAlpha2_apply, ← exp_sq_eq', ← exp_cube_eq]
  have hd : lam - mu ≠ 0 := sub_ne_zero.mpr hne
  field_simp; ring

theorem corrConstAlpha_add_pos {lam mu t : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hne : lam ≠ mu)
    (ht : 0 < t) :
    0 < corrConstAlpha1 lam mu t + corrConstAlpha2 lam mu t := by
  let P₀ := canonicalMeasure (fun _ ↦ lam) (fun _ ↦ mu) continuousOn_const continuousOn_const
    (fun _ _ ↦ hlam.le) (fun _ _ ↦ hmu.le) 1
  have hpos : 0 < varX P₀ canonicalSpreaders t * varY P₀ canonicalInactives t :=
    mul_pos (varX_const_pos P₀ canonicalSpreaders canonicalInactives hlam hmu (j := 1) le_rfl ht)
      (varY_const_pos P₀ canonicalSpreaders canonicalInactives hlam hmu (j := 1) le_rfl ht)
  rw [varX_mul_varY_const_ne P₀ canonicalSpreaders canonicalInactives hlam hmu hne 1 ht.le,
    Nat.cast_one, one_pow, one_mul] at hpos
  have hd : lam - mu ≠ 0 := sub_ne_zero.mpr hne
  have hc : 0 < mu * (lam + mu) / (lam - mu) ^ 4 * Real.exp ((lam - mu) * t) := by positivity
  exact (mul_pos_iff_of_pos_left hc).mp hpos

/-- **Erratum #6 sharp repair (`λ ≠ μ`)**: exact Pearson correlation of `X(t)` and `Y(t)`
for `1 ≤ j` and `t > 0`, restoring the missing `λ` factor in `-2 λ (λ - μ) t`. -/
theorem corrXY_const_ne (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hne : lam ≠ mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 < t) :
    corrXY P X Y t = ((lam + mu) * (Real.exp ((lam - mu) * t) - 1) - 2 * lam * (lam - mu) * t) *
      Real.sqrt (mu * Real.exp ((lam - mu) * t) /
        ((lam + mu) * (corrConstAlpha1 lam mu t + corrConstAlpha2 lam mu t))) := by
  have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hd : lam - mu ≠ 0 := sub_ne_zero.mpr hne
  have hα : 0 < corrConstAlpha1 lam mu t + corrConstAlpha2 lam mu t :=
    corrConstAlpha_add_pos hlam hmu hne ht
  have hvX := (varX_const_pos P X Y hlam hmu hj ht).le
  have hvY := (varY_const_pos P X Y hlam hmu hj ht).le
  rw [corrXY_def, ProbabilityTheory.pearsonCorr_def, ← covXY_def, ← varX_def, ← varY_def,
    ← Real.sqrt_mul hvX,
    varX_mul_varY_const_ne P X Y hlam hmu hne j ht.le,
    show ((j : ℝ) ^ 2 * mu * (lam + mu) / (lam - mu) ^ 4) * Real.exp ((lam - mu) * t) *
        (corrConstAlpha1 lam mu t + corrConstAlpha2 lam mu t) =
      ((j : ℝ) / (lam - mu) ^ 2) ^ 2 *
        ((mu * Real.exp ((lam - mu) * t)) *
          ((lam + mu) * (corrConstAlpha1 lam mu t + corrConstAlpha2 lam mu t))) by field_simp,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
    covXY_const_ne P X Y hlam hmu hne j ht.le]
  have hs1 : Real.sqrt (mu * Real.exp ((lam - mu) * t)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos hmu (Real.exp_pos _))).ne'
  have hs2 : Real.sqrt ((lam + mu) * (corrConstAlpha1 lam mu t + corrConstAlpha2 lam mu t)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (add_pos hlam hmu) hα)).ne'
  have hsq : Real.sqrt (mu * Real.exp ((lam - mu) * t)) *
      Real.sqrt (mu * Real.exp ((lam - mu) * t)) = mu * Real.exp ((lam - mu) * t) :=
    Real.mul_self_sqrt (by positivity)
  have hdiv : (j : ℝ) / (lam - mu) ^ 2 ≠ 0 := by positivity
  calc
    _ = ((j : ℝ) / (lam - mu) ^ 2) * (Real.sqrt (mu * Real.exp ((lam - mu) * t)) *
          Real.sqrt (mu * Real.exp ((lam - mu) * t))) *
          ((lam + mu) * (Real.exp ((lam - mu) * t) - 1) - 2 * lam * (lam - mu) * t) /
        (((j : ℝ) / (lam - mu) ^ 2) * (Real.sqrt (mu * Real.exp ((lam - mu) * t)) *
          Real.sqrt ((lam + mu) * (corrConstAlpha1 lam mu t + corrConstAlpha2 lam mu t)))) := by
      rw [hsq]; ring
    _ = _ := by field_simp

theorem corrXY_const_eq (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (heq : lam = mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 < t) :
    corrXY P X Y t =
      Real.sqrt 3 * (mu * t - 1) / Real.sqrt (6 - 6 * mu * t + 4 * mu ^ 2 * t ^ 2) := by
  have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hpoly : 0 < 3 - 3 * mu * t + 2 * mu ^ 2 * t ^ 2 := by
    nlinarith [sq_nonneg (2 * mu * t - 3 / 2)]
  have hden : 0 < 6 - 6 * mu * t + 4 * mu ^ 2 * t ^ 2 := by linarith
  rw [corrXY_def, ProbabilityTheory.pearsonCorr_def, ← covXY_def, ← varX_def, ← varY_def,
    ← Real.sqrt_mul (varX_const_pos P X Y hlam hmu hj ht).le,
    covXY_const_eq P X Y hlam hmu heq j ht.le,
    varX_const_eq P X Y hlam hmu heq j ht.le, varY_const_eq P X Y hlam hmu heq j ht.le,
    show 2 * (j : ℝ) * mu * t * ((j : ℝ) * mu * t / 3 * (3 - 3 * mu * t + 2 * mu ^ 2 * t ^ 2)) =
      ((j : ℝ) * mu * t) ^ 2 * ((6 - 6 * mu * t + 4 * mu ^ 2 * t ^ 2) / 3) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
    Real.sqrt_div hden.le]
  have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsden : Real.sqrt (6 - 6 * mu * t + 4 * mu ^ 2 * t ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr hden).ne'
  field_simp

theorem corrXY_const (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 < t) :
    corrXY P X Y t = if lam ≠ mu then
      ((lam + mu) * (Real.exp ((lam - mu) * t) - 1) - 2 * lam * (lam - mu) * t) *
        Real.sqrt (mu * Real.exp ((lam - mu) * t) /
          ((lam + mu) * (corrConstAlpha1 lam mu t + corrConstAlpha2 lam mu t)))
    else Real.sqrt 3 * (mu * t - 1) / Real.sqrt (6 - 6 * mu * t + 4 * mu ^ 2 * t ^ 2) := by
  split_ifs with h
  exacts [corrXY_const_ne P X Y hlam hmu h hj ht,
    corrXY_const_eq P X Y hlam hmu (not_ne_iff.mp h) hj ht]

/-- `Corr(t; j)` is independent of the initial spreader count `j ≥ 1`. -/
theorem corrXY_const_indep_j {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    (X₁ Y₁ : ℝ → Ω₁ → ℕ) (X₂ Y₂ : ℝ → Ω₂ → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) {j₁ j₂ : ℕ} (hj₁ : 1 ≤ j₁) (hj₂ : 1 ≤ j₂)
    [IsTwoDimBirthDeathProcess P₁ X₁ Y₁ (fun _ ↦ lam) (fun _ ↦ mu) j₁]
    [IsTwoDimBirthDeathProcess P₂ X₂ Y₂ (fun _ ↦ lam) (fun _ ↦ mu) j₂]
    {t : ℝ} (ht : 0 < t) :
    corrXY P₁ X₁ Y₁ t = corrXY P₂ X₂ Y₂ t := by
  rw [corrXY_const P₁ X₁ Y₁ hlam hmu hj₁ ht, corrXY_const P₂ X₂ Y₂ hlam hmu hj₂ ht]

/-- **Erratum #6 counterexample**: at `λ = 2, μ = 1, j = 1, t = 1`, the missing `λ` factor in
L836 strictly inflates the expression above `corrXY` (in fact above `1`). -/
theorem erratum6_corrXY_counterexample :
    let P₀ := canonicalMeasure (fun _ ↦ (2 : ℝ)) (fun _ ↦ (1 : ℝ))
      continuousOn_const continuousOn_const (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) 1
    let paperExpr : ℝ :=
      ((2 + 1) * (Real.exp ((2 - 1) * 1) - 1) - 2 * (2 - 1) * 1) *
        Real.sqrt (1 * Real.exp ((2 - 1) * 1) /
          ((2 + 1) * (corrConstAlpha1 2 1 1 + corrConstAlpha2 2 1 1)))
    corrXY P₀ canonicalSpreaders canonicalInactives 1 < paperExpr ∧
      1 < paperExpr := by
  intro P₀ paperExpr
  have hα := corrConstAlpha_add_pos (lam := 2) (mu := 1) (t := 1)
    (by norm_num) zero_lt_one (by norm_num) zero_lt_one
  have hs : 0 < Real.sqrt (1 * Real.exp ((2 - 1) * 1) /
      ((2 + 1) * (corrConstAlpha1 2 1 1 + corrConstAlpha2 2 1 1))) :=
    Real.sqrt_pos.mpr (div_pos (by positivity) (mul_pos (by norm_num) hα))
  have hlt : corrXY P₀ canonicalSpreaders canonicalInactives 1 < paperExpr := by
    rw [corrXY_const_ne P₀ canonicalSpreaders canonicalInactives
      (lam := 2) (mu := 1) (by norm_num) zero_lt_one (by norm_num) (j := 1) le_rfl zero_lt_one]
    exact mul_lt_mul_of_pos_right (by linarith) hs
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he3 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hgt1 : 1 < paperExpr := by
    dsimp only [paperExpr]
    have hfac_pos : 0 < (2 + 1 : ℝ) * (Real.exp ((2 - 1) * 1) - 1) - 2 * (2 - 1) * 1 := by
      norm_num; linarith
    rw [← Real.sqrt_sq hfac_pos.le, ← Real.sqrt_mul (sq_nonneg _), Real.lt_sqrt zero_le_one,
      one_pow, ← mul_div_assoc, lt_div_iff₀ (mul_pos (by norm_num) hα)]
    simp only [corrConstAlpha1_apply, corrConstAlpha2_apply]
    norm_num
    have h2 : Real.exp (2 : ℝ) = Real.exp 1 ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    have h3 : Real.exp (3 : ℝ) = Real.exp 1 ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    rw [h2, h3]
    have hpos : 0 < 6 * Real.exp 1 * (3 - Real.exp 1) + 10 * Real.exp 1 - 18 := by nlinarith
    have hid : (3 * (Real.exp 1 - 1) - 2) ^ 2 * Real.exp 1 -
        3 * (6 + Real.exp 1 ^ 3 * 3 + -(Real.exp 1 ^ 2 * 8) + -Real.exp 1) =
        6 * Real.exp 1 * (3 - Real.exp 1) + 10 * Real.exp 1 - 18 := by ring
    linarith
  exact ⟨hlt, hgt1⟩

private lemma hasDerivAt_varX_model (lam mu : ℝ) (j : ℕ) :
    HasDerivAt (fun t : ℝ ↦ if lam ≠ mu then
        ((j : ℝ) * (mu + lam) / (lam - mu)) * Real.exp ((lam - mu) * t) *
          (Real.exp ((lam - mu) * t) - 1)
      else 2 * (j : ℝ) * mu * t) ((j : ℝ) * (lam + mu)) 0 := by
  split_ifs with hne
  · have hd : lam - mu ≠ 0 := sub_ne_zero.mpr hne
    have he := ((hasDerivAt_id (0 : ℝ)).const_mul (lam - mu)).exp
    refine (((he.const_mul ((j : ℝ) * (mu + lam) / (lam - mu))).mul
      (he.sub_const 1))).congr_deriv ?_
    simp only [id_eq, mul_zero, Real.exp_zero, mul_one]
    field_simp; ring
  · have heq : lam = mu := not_ne_iff.mp hne
    refine ((hasDerivAt_id (0 : ℝ)).const_mul (2 * (j : ℝ) * mu)).congr_deriv ?_
    rw [heq]; simp only [mul_one]; ring

private lemma hasDerivAt_varY_model (lam mu : ℝ) (j : ℕ) :
    HasDerivAt (fun t : ℝ ↦ if lam ≠ mu then
        ((j : ℝ) * mu / (lam - mu) ^ 3) *
          (-lam * (lam + mu) + Real.exp (2 * (lam - mu) * t) * mu * (lam + mu) +
            Real.exp ((lam - mu) * t) * (mu - lam) * (-mu + lam * (4 * mu * t - 1)))
      else ((j : ℝ) * mu * t / 3) * (3 - 3 * mu * t + 2 * mu ^ 2 * t ^ 2))
      ((j : ℝ) * mu) 0 := by
  split_ifs with hne
  · have hd : lam - mu ≠ 0 := sub_ne_zero.mpr hne
    have he2 := (((hasDerivAt_id (0 : ℝ)).const_mul (2 * (lam - mu))).exp.mul_const mu).mul_const
      (lam + mu)
    have he1 := ((hasDerivAt_id (0 : ℝ)).const_mul (lam - mu)).exp.mul_const (mu - lam)
    have hp := ((((hasDerivAt_id (0 : ℝ)).const_mul (4 * mu)).sub_const 1).const_mul
      lam).const_add (-mu)
    refine ((((he2.const_add _).add (he1.mul hp)).const_mul
      ((j : ℝ) * mu / (lam - mu) ^ 3))).congr_deriv ?_
    simp only [id_eq, mul_zero, Real.exp_zero, mul_one, zero_sub]
    have hid : (j : ℝ) * mu / (lam - mu) ^ 3 *
        (2 * (lam - mu) * mu * (lam + mu) +
          ((lam - mu) * (mu - lam) * (-mu + -lam) + (mu - lam) * (lam * (4 * mu)))) =
        (j : ℝ) * mu := by field_simp; ring
    simpa [mul_assoc] using hid
  · have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul ((j : ℝ) * mu)).div_const 3
    have h2 := ((hasDerivAt_const (0 : ℝ) (3 : ℝ)).sub
      ((hasDerivAt_id (0 : ℝ)).const_mul (3 * mu))).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (2 * mu ^ 2))
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [Pi.add_apply, Pi.sub_apply, id_eq]
    simp only [mul_zero, Nat.cast_ofNat, mul_one]; ring

theorem tendsto_corrXY_const_nhdsWithin_zero (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] :
    Tendsto (corrXY P X Y) (𝓝[>] 0) (𝓝 (-Real.sqrt (mu / (lam + mu)))) := by
  have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hcov0 : Tendsto (fun t ↦ covXY P X Y t / t) (𝓝[>] 0) (𝓝 (-(j : ℝ) * mu)) := by
    have h0 : (if lam ≠ mu then (j : ℝ) * mu * (Real.exp ((lam - mu) * 0) *
        (Real.exp ((lam - mu) * 0) * (lam + mu) - (lam + mu + 2 * lam * (lam - mu) * 0)) /
        (lam - mu) ^ 2) else (j : ℝ) * mu * (0 * (mu * 0 - 1))) = 0 := by split_ifs <;> simp
    refine (tendsto_div_of_hasDerivAt_zero (hasDerivAt_covXY_model lam mu j) h0).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [covXY_const P X Y hlam hmu j ht.le]
  have hvX0 : Tendsto (fun t ↦ varX P X t / t) (𝓝[>] 0) (𝓝 ((j : ℝ) * (lam + mu))) := by
    have h0 : (if lam ≠ mu then ((j : ℝ) * (mu + lam) / (lam - mu)) * Real.exp ((lam - mu) * 0) *
        (Real.exp ((lam - mu) * 0) - 1) else 2 * (j : ℝ) * mu * 0) = 0 := by
      split_ifs <;> simp
    refine (tendsto_div_of_hasDerivAt_zero (hasDerivAt_varX_model lam mu j) h0).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [varX_const P X Y hlam hmu j ht.le]
  have hvY0 : Tendsto (fun t ↦ varY P Y t / t) (𝓝[>] 0) (𝓝 ((j : ℝ) * mu)) := by
    have h0 : (if lam ≠ mu then ((j : ℝ) * mu / (lam - mu) ^ 3) *
        (-lam * (lam + mu) + Real.exp (2 * (lam - mu) * 0) * mu * (lam + mu) +
          Real.exp ((lam - mu) * 0) * (mu - lam) * (-mu + lam * (4 * mu * 0 - 1)))
        else ((j : ℝ) * mu * 0 / 3) * (3 - 3 * mu * 0 + 2 * mu ^ 2 * 0 ^ 2)) = 0 := by
      split_ifs
      · simp only [mul_zero, Real.exp_zero, one_mul, zero_sub]; ring
      · simp only [mul_zero, zero_div, zero_mul]
    refine (tendsto_div_of_hasDerivAt_zero (hasDerivAt_varY_model lam mu j) h0).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [varY_const P X Y hlam hmu j ht.le]
  have hden : Tendsto (fun t ↦ Real.sqrt ((varX P X t / t) * (varY P Y t / t))) (𝓝[>] 0)
      (𝓝 (Real.sqrt (((j : ℝ) * (lam + mu)) * ((j : ℝ) * mu)))) :=
    (hvX0.mul hvY0).sqrt
  have hrat := hcov0.div hden (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [show (-(j : ℝ) * mu) / Real.sqrt (((j : ℝ) * (lam + mu)) * ((j : ℝ) * mu)) =
      -Real.sqrt (mu / (lam + mu)) by
    rw [show ((j : ℝ) * (lam + mu)) * ((j : ℝ) * mu) =
      (j : ℝ) ^ 2 * (mu * (lam + mu)) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hj0.le, Real.sqrt_mul hmu.le,
      Real.sqrt_div hmu.le]
    have hsμ : Real.sqrt mu ≠ 0 := (Real.sqrt_pos.mpr hmu).ne'
    have hslm : Real.sqrt (lam + mu) ≠ 0 := (Real.sqrt_pos.mpr (add_pos hlam hmu)).ne'
    have hjne := hj0.ne'
    field_simp
    rw [Real.sq_sqrt hmu.le]] at hrat
  refine hrat.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  dsimp only [Pi.div_apply]
  have ht0 : t ≠ 0 := ht.ne'
  rw [corrXY_def, ProbabilityTheory.pearsonCorr_def, ← covXY_def, ← varX_def, ← varY_def,
    ← Real.sqrt_mul (varX_const_pos P X Y hlam hmu hj ht).le,
    show (varX P X t / t) * (varY P Y t / t) = (t⁻¹) ^ 2 * (varX P X t * varY P Y t) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr ht.le)]
  field_simp

theorem tendsto_corrXY_const_atTop_of_lt (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] :
    Tendsto (corrXY P X Y) atTop (𝓝 0) := by
  have hd : lam - mu < 0 := sub_neg.mpr hlt
  have hhalf : (lam - mu) / 2 < 0 := by linarith
  have he1 := tendsto_exp_mul_atTop_of_neg hd
  have heh := tendsto_exp_mul_atTop_of_neg hhalf
  have hteh := tendsto_mul_exp_mul_atTop_of_neg hhalf
  have h2 := tendsto_exp_mul_atTop_of_neg (by linarith : 2 * (lam - mu) < 0)
  have h3 := tendsto_exp_mul_atTop_of_neg (by linarith : 3 * (lam - mu) < 0)
  have ht1 := tendsto_mul_exp_mul_atTop_of_neg hd
  have hα1 : Tendsto (corrConstAlpha1 lam mu) atTop (𝓝 (lam * (lam + mu))) := by
    have ha := ((tendsto_const_nhds (x := lam * (lam + mu))).add
      ((h3.mul_const mu).mul_const (lam + mu))).add
      ((h2.const_mul (lam ^ 2 - lam * mu - 2 * mu ^ 2)).add
        ((he1.mul ht1).const_mul (4 * lam * mu * (mu - lam))))
    simp only [mul_zero, zero_mul, add_zero] at ha
    refine ha.congr fun t ↦ ?_
    rw [corrConstAlpha1_apply,
      show Real.exp (2 * (lam - mu) * t) =
        Real.exp ((lam - mu) * t) * Real.exp ((lam - mu) * t) by
        rw [← Real.exp_add]; congr 1; ring]
    ring
  have hα2 : Tendsto (corrConstAlpha2 lam mu) atTop (𝓝 0) := by
    have ha := (he1.const_mul (mu ^ 2 - 2 * lam ^ 2 - lam * mu)).add
      (ht1.const_mul (4 * lam * mu * (lam - mu)))
    simp only [mul_zero, add_zero] at ha
    refine ha.congr fun t ↦ ?_
    rw [corrConstAlpha2_apply]; ring
  have hα : Tendsto (fun t ↦ corrConstAlpha1 lam mu t + corrConstAlpha2 lam mu t)
      atTop (𝓝 (lam * (lam + mu))) := by
    simpa using hα1.add hα2
  have hfac : Tendsto (fun t ↦
      ((lam + mu) * (Real.exp ((lam - mu) * t) - 1) - 2 * lam * (lam - mu) * t) *
        Real.exp ((lam - mu) / 2 * t)) atTop (𝓝 0) := by
    have h1 := (((he1.sub_const 1).const_mul (lam + mu)).mul heh).sub
      (hteh.const_mul (2 * lam * (lam - mu)))
    simp only [zero_sub, mul_zero, sub_self] at h1
    refine h1.congr fun t ↦ ?_; ring
  have hsq : Tendsto (fun t ↦ Real.sqrt (mu /
      ((lam + mu) * (corrConstAlpha1 lam mu t + corrConstAlpha2 lam mu t)))) atTop
      (𝓝 (Real.sqrt (mu / ((lam + mu) * (lam * (lam + mu)))))) :=
    (tendsto_const_nhds.div (hα.const_mul (lam + mu)) (by positivity)).sqrt
  have hlim := hfac.mul hsq
  simp only [zero_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [corrXY_const_ne P X Y hlam hmu hlt.ne hj ht]
  have heh_eq : Real.exp ((lam - mu) * t) = Real.exp ((lam - mu) / 2 * t) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [heh_eq, mul_comm mu (Real.exp ((lam - mu) / 2 * t) ^ 2), mul_div_assoc,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
  ring

theorem tendsto_corrXY_const_atTop_of_eq (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (heq : lam = mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] :
    Tendsto (corrXY P X Y) atTop (𝓝 (Real.sqrt 3 / 2)) := by
  have hnum : Tendsto (fun t : ℝ ↦ Real.sqrt 3 * (mu - t⁻¹)) atTop (𝓝 (Real.sqrt 3 * mu)) := by
    simpa using (tendsto_const_nhds (x := mu).sub tendsto_inv_atTop_zero).const_mul (Real.sqrt 3)
  have hden : Tendsto (fun t : ℝ ↦ Real.sqrt (6 * (t⁻¹) ^ 2 - 6 * mu * t⁻¹ + 4 * mu ^ 2))
      atTop (𝓝 (2 * mu)) := by
    have hin : Tendsto (fun t : ℝ ↦ 6 * (t⁻¹) ^ 2 - 6 * mu * t⁻¹ + 4 * mu ^ 2)
        atTop (𝓝 (4 * mu ^ 2)) := by
      have h := (((tendsto_inv_atTop_zero.pow 2).const_mul 6).sub
        (tendsto_inv_atTop_zero.const_mul (6 * mu))).add (tendsto_const_nhds (x := 4 * mu ^ 2))
      simpa using h
    rw [show 2 * mu = Real.sqrt (4 * mu ^ 2) by
      rw [show 4 * mu ^ 2 = (2 * mu) ^ 2 by ring, Real.sqrt_sq (by positivity)]]
    exact hin.sqrt
  have hrat := hnum.div hden (by positivity)
  rw [show Real.sqrt 3 * mu / (2 * mu) = Real.sqrt 3 / 2 by field_simp [hmu.ne']] at hrat
  refine hrat.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  dsimp only [Pi.div_apply]
  rw [corrXY_const_eq P X Y hlam hmu heq hj ht]
  have ht0 := ht.ne'
  have hquad : 0 < 6 * (t⁻¹) ^ 2 - 6 * mu * t⁻¹ + 4 * mu ^ 2 := by
    have : 0 < (t⁻¹) ^ 2 := sq_pos_of_pos (inv_pos.mpr ht)
    nlinarith [sq_nonneg (2 * mu - 3 / 2 * t⁻¹)]
  rw [show 6 - 6 * mu * t + 4 * mu ^ 2 * t ^ 2 =
      t ^ 2 * (6 * (t⁻¹) ^ 2 - 6 * mu * t⁻¹ + 4 * mu ^ 2) by field_simp,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht.le]
  have hsr : Real.sqrt (6 * (t⁻¹) ^ 2 - 6 * mu * t⁻¹ + 4 * mu ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr hquad).ne'
  field_simp

/-- **L859 counterexample**: when `λ = μ = 1` and `j = 1`, `corrXY` converges to `√3 / 2`,
refuting the paper's L859 value `√3 / 3`. -/
theorem erratum_corrXY_limit_eq_counterexample :
    let P₀ := canonicalMeasure (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
      continuousOn_const continuousOn_const (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) 1
    Tendsto (corrXY P₀ canonicalSpreaders canonicalInactives) atTop (𝓝 (Real.sqrt 3 / 2)) ∧
      ¬ Tendsto (corrXY P₀ canonicalSpreaders canonicalInactives) atTop
        (𝓝 (Real.sqrt 3 / 3)) := by
  intro P₀
  have hlim := tendsto_corrXY_const_atTop_of_eq P₀ canonicalSpreaders canonicalInactives
    (lam := 1) (mu := 1) zero_lt_one zero_lt_one rfl (j := 1) le_rfl
  refine ⟨hlim, fun hbad ↦ ?_⟩
  have heq := tendsto_nhds_unique hlim hbad
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

theorem tendsto_corrXY_const_atTop_of_gt (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hlt : mu < lam)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] :
    Tendsto (corrXY P X Y) atTop (𝓝 1) := by
  have hd : 0 < lam - mu := sub_pos.mpr hlt
  have he1 := tendsto_exp_mul_atTop_of_neg (by linarith : -(lam - mu) < 0)
  have he2 := tendsto_exp_mul_atTop_of_neg (by linarith : -2 * (lam - mu) < 0)
  have he3 := tendsto_exp_mul_atTop_of_neg (by linarith : -3 * (lam - mu) < 0)
  have ht1 := tendsto_mul_exp_mul_atTop_of_neg (by linarith : -(lam - mu) < 0)
  have hF : Tendsto (fun t : ℝ ↦
      (lam + mu) * (1 - Real.exp (-(lam - mu) * t)) -
        2 * lam * (lam - mu) * (t * Real.exp (-(lam - mu) * t))) atTop (𝓝 (lam + mu)) := by
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub he1).const_mul (lam + mu)).sub
      (ht1.const_mul (2 * lam * (lam - mu)))
    simpa using h
  have hD : Tendsto (fun t : ℝ ↦
      Real.exp (-3 * (lam - mu) * t) * (corrConstAlpha1 lam mu t + corrConstAlpha2 lam mu t))
      atTop (𝓝 (mu * (lam + mu))) := by
    have h := (((((he3.const_mul (lam * (lam + mu))).add
      (tendsto_const_nhds (x := mu * (lam + mu)))).add
      (he1.const_mul (lam ^ 2 - lam * mu - 2 * mu ^ 2))).add
      (ht1.const_mul (4 * lam * mu * (mu - lam)))).add
      (he2.const_mul (mu ^ 2 - 2 * lam ^ 2 - lam * mu))).add
      ((he1.mul ht1).const_mul (4 * lam * mu * (lam - mu)))
    simp only [mul_zero, zero_add, add_zero] at h
    refine h.congr fun t ↦ ?_
    simp only [corrConstAlpha1_apply, corrConstAlpha2_apply]
    have h3 : Real.exp (-3 * (lam - mu) * t) = (Real.exp ((lam - mu) * t) ^ 3)⁻¹ := by
      rw [show -3 * (lam - mu) * t = -(3 * (lam - mu) * t) by ring, Real.exp_neg, exp_cube_eq]
    have h2 : Real.exp (-2 * (lam - mu) * t) = (Real.exp ((lam - mu) * t) ^ 2)⁻¹ := by
      rw [show -2 * (lam - mu) * t = -(2 * (lam - mu) * t) by ring, Real.exp_neg, exp_sq_eq']
    have h1 : Real.exp (-(lam - mu) * t) = (Real.exp ((lam - mu) * t))⁻¹ := by
      rw [neg_mul, Real.exp_neg]
    have hex : Real.exp ((lam - mu) * t) ≠ 0 := Real.exp_ne_zero _
    rw [h3, h2, h1, ← exp_sq_eq', ← exp_cube_eq]
    field_simp; ring
  have hsq : Tendsto (fun t : ℝ ↦ Real.sqrt (mu / ((lam + mu) *
      (Real.exp (-3 * (lam - mu) * t) * (corrConstAlpha1 lam mu t + corrConstAlpha2 lam mu t)))))
      atTop (𝓝 (1 / (lam + mu))) := by
    have hs := ((tendsto_const_nhds (x := mu)).div
      (hD.const_mul (lam + mu)) (by positivity)).sqrt
    rw [show mu / ((lam + mu) * (mu * (lam + mu))) = (1 / (lam + mu)) ^ 2 by
        field_simp [hmu.ne', (add_pos hlam hmu).ne'],
      Real.sqrt_sq (by positivity)] at hs
    exact hs
  have hlim := hF.mul hsq
  rw [mul_one_div_cancel (add_pos hlam hmu).ne'] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [corrXY_const_ne P X Y hlam hmu hlt.ne' hj ht]
  have he1p : Real.exp (-(lam - mu) * t) = (Real.exp ((lam - mu) * t))⁻¹ := by
    rw [neg_mul, Real.exp_neg]
  have he3p : Real.exp (-3 * (lam - mu) * t) = (Real.exp ((lam - mu) * t) ^ 3)⁻¹ := by
    rw [show -3 * (lam - mu) * t = -(3 * (lam - mu) * t) by ring, Real.exp_neg, exp_cube_eq]
  have hex : Real.exp ((lam - mu) * t) ≠ 0 := Real.exp_ne_zero _
  have hid : mu * Real.exp ((lam - mu) * t) /
      ((lam + mu) * (corrConstAlpha1 lam mu t + corrConstAlpha2 lam mu t)) =
      (Real.exp (-(lam - mu) * t)) ^ 2 * (mu / ((lam + mu) *
        (Real.exp (-3 * (lam - mu) * t) *
          (corrConstAlpha1 lam mu t + corrConstAlpha2 lam mu t)))) := by
    rw [he1p, he3p]; field_simp
  rw [hid, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le, he1p]
  field_simp

/-- **Erratum #7 sharp repair**: the right derivative of `covXY P X Y` at `t = 0` is
unconditionally `-(j : ℝ) * mu`. -/
theorem hasDerivWithinAt_covXY_const_zero (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] :
    HasDerivWithinAt (covXY P X Y) (-(j : ℝ) * mu) (Set.Ici 0) 0 := by
  refine (hasDerivAt_covXY_model lam mu j).hasDerivWithinAt.congr ?_ ?_
  · intro t ht; exact covXY_const P X Y hlam hmu j ht
  · rw [covXY_const_zero P X Y hlam hmu j]; split_ifs <;> simp

theorem derivWithin_covXY_const_zero (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] :
    derivWithin (covXY P X Y) (Set.Ici 0) 0 = -(j : ℝ) * mu :=
  (hasDerivWithinAt_covXY_const_zero P X Y hlam hmu j).derivWithin
    (uniqueDiffWithinAt_Ici (0 : ℝ))

theorem derivWithin_covXY_const_zero_neg (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] :
    derivWithin (covXY P X Y) (Set.Ici 0) 0 < 0 := by
  rw [derivWithin_covXY_const_zero P X Y hlam hmu j]
  have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  linarith [mul_pos hj0 hmu]

/-- **Erratum #7 counterexample**: for `μ = 1 > 1/2`, `λ = 4 ≥ μ(2μ + 1)/(2μ - 1) = 3`, and
`j = 1`, the paper (L869) claims `d/dt Cov(t; j)|_{t → 0} > 0`, whereas it equals `-1 < 0`. -/
theorem erratum7_covXY_deriv_zero_counterexample :
    let P₀ := canonicalMeasure (fun _ ↦ (4 : ℝ)) (fun _ ↦ (1 : ℝ))
      continuousOn_const continuousOn_const (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) 1
    (1 / 2 : ℝ) < 1 ∧ (1 : ℝ) * (2 * 1 + 1) / (2 * 1 - 1) ≤ 4 ∧
      derivWithin (covXY P₀ canonicalSpreaders canonicalInactives) (Set.Ici 0) 0 = -1 ∧
      ¬ 0 < derivWithin (covXY P₀ canonicalSpreaders canonicalInactives) (Set.Ici 0) 0 := by
  intro P₀
  have hd := derivWithin_covXY_const_zero P₀ canonicalSpreaders canonicalInactives
    (lam := 4) (mu := 1) (by norm_num) zero_lt_one 1
  norm_num at hd
  exact ⟨by norm_num, by norm_num, hd, by linarith⟩

end PearsonCorrelation

/-! ### 3. Correlation index `r(t; j)` (`\label{rCostanti}`), limits, and unique sign change -/

section CorrelationIndex

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Eq. `\label{rCostanti}` (`λ ≠ μ`)**: `r(t; j)` for `1 ≤ j` and `t > 0`. -/
theorem corrIndex_const_ne (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hne : lam ≠ mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 < t) :
    corrIndex P X Y t = 1 + (1 / (j : ℝ)) *
      ((lam + mu) / (lam - mu) - 2 * lam * t / (Real.exp ((lam - mu) * t) - 1)) := by
  rw [corrIndex_eq_gammaFun_div P X Y continuousOn_const continuousOn_const
      (fun _ _ ↦ hlam.le) (fun _ _ ↦ hmu.le) hj ht.le,
    gammaFun_const_ne hne j t, meanY_const_ne P X Y hlam hmu hne j ht.le]
  set e := Real.exp ((lam - mu) * t)
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd : lam - mu ≠ 0 := sub_ne_zero.mpr hne
  have hd' : mu - lam ≠ 0 := sub_ne_zero.mpr hne.symm
  have he : e - 1 ≠ 0 := exp_sub_one_ne_zero hd ht
  have hmu0 : mu ≠ 0 := hmu.ne'
  field_simp; ring

/-- **Eq. `\label{rCostanti}` (`λ = μ`)**: `r(t; j) = 1 + (μ t - 1) / j` for `1 ≤ j`, `t > 0`. -/
theorem corrIndex_const_eq (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (heq : lam = mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 < t) :
    corrIndex P X Y t = 1 + (mu * t - 1) / (j : ℝ) := by
  rw [corrIndex_eq_gammaFun_div P X Y continuousOn_const continuousOn_const
      (fun _ _ ↦ hlam.le) (fun _ _ ↦ hmu.le) hj ht.le,
    gammaFun_const_eq heq j t, meanY_const_eq P X Y hlam hmu heq j ht.le]
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmu0 : mu ≠ 0 := hmu.ne'
  have ht0 : t ≠ 0 := ht.ne'
  field_simp; ring

theorem corrIndex_const (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 < t) :
    corrIndex P X Y t = if lam ≠ mu then
      1 + (1 / (j : ℝ)) *
        ((lam + mu) / (lam - mu) - 2 * lam * t / (Real.exp ((lam - mu) * t) - 1))
    else 1 + (mu * t - 1) / (j : ℝ) := by
  split_ifs with h
  exacts [corrIndex_const_ne P X Y hlam hmu h hj ht,
    corrIndex_const_eq P X Y hlam hmu (not_ne_iff.mp h) hj ht]

theorem corrIndex_const_one_ne (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hne : lam ≠ mu)
    [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) 1]
    {t : ℝ} (ht : 0 < t) :
    corrIndex P X Y t = 2 * lam * (1 / (lam - mu) - t / (Real.exp ((lam - mu) * t) - 1)) := by
  rw [corrIndex_const_ne P X Y hlam hmu hne le_rfl ht]
  have hd : lam - mu ≠ 0 := sub_ne_zero.mpr hne
  have he : Real.exp ((lam - mu) * t) - 1 ≠ 0 := exp_sub_one_ne_zero hd ht
  simp only [Nat.cast_one, div_one, one_mul]; field_simp; ring

theorem corrIndex_const_one_eq (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (heq : lam = mu)
    [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) 1]
    {t : ℝ} (ht : 0 < t) :
    corrIndex P X Y t = mu * t := by
  rw [corrIndex_const_eq P X Y hlam hmu heq le_rfl ht]
  simp only [Nat.cast_one, div_one]; ring

private lemma exp_mul_one_sub_lt_one {x : ℝ} (hx : x ≠ 0) : Real.exp x * (1 - x) < 1 := by
  have h := Real.add_one_lt_exp (neg_ne_zero.mpr hx)
  calc Real.exp x * (1 - x) = Real.exp x * (-x + 1) := by ring
    _ < Real.exp x * Real.exp (-x) := mul_lt_mul_of_pos_left h (Real.exp_pos x)
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma strictAntiOn_t_div_exp_sub_one {a : ℝ} (ha : a ≠ 0) :
    StrictAntiOn (fun t : ℝ ↦ t / (Real.exp (a * t) - 1)) (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ)) ?_ ?_
  · exact continuousOn_id.div
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
        continuous_const).continuousOn
      fun t ht ↦ exp_sub_one_ne_zero ha ht
  · intro t ht
    rw [interior_Ioi] at ht
    have hne : Real.exp (a * t) - 1 ≠ 0 := exp_sub_one_ne_zero ha ht
    have hd := (hasDerivAt_id t).div ((((hasDerivAt_id t).const_mul a).exp).sub_const 1) hne
    change deriv (id / fun x ↦ Real.exp (a * id x) - 1) t < 0
    rw [hd.deriv]
    have hnum : (1 * (Real.exp (a * id t) - 1) - id t * (Real.exp (a * id t) * (a * 1))) =
        Real.exp (a * t) * (1 - a * t) - 1 := by simp only [id_eq]; ring
    rw [hnum]
    exact div_neg_of_neg_of_pos (sub_neg.mpr (exp_mul_one_sub_lt_one (mul_ne_zero ha ht.ne')))
      (sq_pos_of_ne_zero hne)

theorem strictMonoOn_corrIndex_const (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] :
    StrictMonoOn (corrIndex P X Y) (Set.Ioi 0) := by
  have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  intro x hx y hy hxy
  rcases eq_or_ne lam mu with heq | hne
  · rw [corrIndex_const_eq P X Y hlam hmu heq hj hx, corrIndex_const_eq P X Y hlam hmu heq hj hy]
    gcongr
  · rw [corrIndex_const_ne P X Y hlam hmu hne hj hx, corrIndex_const_ne P X Y hlam hmu hne hj hy]
    have hanti := strictAntiOn_t_div_exp_sub_one (sub_ne_zero.mpr hne) hx hy hxy
    have hmul : 2 * lam * y / (Real.exp ((lam - mu) * y) - 1) <
        2 * lam * x / (Real.exp ((lam - mu) * x) - 1) := by
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_lt_mul_of_pos_left hanti (by positivity)
    linarith [mul_lt_mul_of_pos_left (sub_lt_sub_left hmul ((lam + mu) / (lam - mu)))
      (one_div_pos.mpr hj0)]

theorem tendsto_corrIndex_const_nhdsWithin_zero (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] :
    Tendsto (corrIndex P X Y) (𝓝[>] 0) (𝓝 (1 - 1 / (j : ℝ))) := by
  rcases eq_or_ne lam mu with heq | hne
  · have hlim : Tendsto (fun t : ℝ ↦ 1 + (mu * t - 1) / (j : ℝ)) (𝓝[>] 0)
        (𝓝 (1 - 1 / (j : ℝ))) := by
      have h : Tendsto (fun t : ℝ ↦ 1 + (mu * t - 1) / (j : ℝ)) (𝓝[>] 0)
          (𝓝 (1 + (mu * 0 - 1) / (j : ℝ))) :=
        (tendsto_const_nhds (x := (1 : ℝ))).add
          ((((tendsto_id.const_mul mu).sub_const 1).div_const (j : ℝ)).mono_left
            (nhdsWithin_le_nhds))
      simpa [sub_eq_add_neg, neg_div] using h
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (corrIndex_const_eq P X Y hlam hmu heq hj ht).symm
  · have hd : lam - mu ≠ 0 := sub_ne_zero.mpr hne
    have hderiv : HasDerivAt (fun t : ℝ ↦ Real.exp ((lam - mu) * t) - 1) (lam - mu) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (lam - mu)).exp).sub_const 1
    have hdiv := tendsto_div_of_hasDerivAt_zero hderiv (by simp)
    have hinv : Tendsto (fun t : ℝ ↦ t / (Real.exp ((lam - mu) * t) - 1)) (𝓝[>] 0)
        (𝓝 (lam - mu)⁻¹) := by
      refine (hdiv.inv₀ hd).congr fun t ↦ ?_
      rw [inv_div]
    have hlim := (tendsto_const_nhds (x := (1 : ℝ))).add
      (((tendsto_const_nhds (x := (lam + mu) / (lam - mu))).sub
        (hinv.const_mul (2 * lam))).const_mul (1 / (j : ℝ)))
    rw [show 1 + 1 / (j : ℝ) * ((lam + mu) / (lam - mu) - 2 * lam * (lam - mu)⁻¹) =
        1 - 1 / (j : ℝ) by field_simp; ring] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [corrIndex_const_ne P X Y hlam hmu hne hj ht, mul_div_assoc]

theorem tendsto_corrIndex_const_atTop_of_gt (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hlt : mu < lam)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] :
    Tendsto (corrIndex P X Y) atTop (𝓝 (1 + (lam + mu) / ((j : ℝ) * (lam - mu)))) := by
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd : 0 < lam - mu := sub_pos.mpr hlt
  have he := tendsto_exp_mul_atTop_of_neg (by linarith : -(lam - mu) < 0)
  have hte := tendsto_mul_exp_mul_atTop_of_neg (by linarith : -(lam - mu) < 0)
  have hq : Tendsto (fun t : ℝ ↦ t / (Real.exp ((lam - mu) * t) - 1)) atTop (𝓝 0) := by
    have h := hte.div ((tendsto_const_nhds (x := (1 : ℝ))).sub he)
      (by norm_num : (1 : ℝ) - 0 ≠ 0)
    rw [sub_zero, zero_div] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
    dsimp only [Pi.div_apply]
    rw [neg_mul, Real.exp_neg]
    have hex := Real.exp_ne_zero ((lam - mu) * t)
    field_simp
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).add
    (((tendsto_const_nhds (x := (lam + mu) / (lam - mu))).sub
      (hq.const_mul (2 * lam))).const_mul (1 / (j : ℝ)))
  rw [show 1 + 1 / (j : ℝ) * ((lam + mu) / (lam - mu) - 2 * lam * 0) =
      1 + (lam + mu) / ((j : ℝ) * (lam - mu)) by field_simp [hj0, hd.ne']; ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [corrIndex_const_ne P X Y hlam hmu hlt.ne' hj ht, mul_div_assoc]

theorem tendsto_corrIndex_const_atTop_of_le (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hle : lam ≤ mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] :
    Tendsto (corrIndex P X Y) atTop atTop := by
  have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  rcases eq_or_lt_of_le hle with heq | hlt
  · have hlin := (tendsto_id.const_mul_atTop (div_pos hmu hj0)).atTop_add
      (tendsto_const_nhds (x := 1 - 1 / (j : ℝ)))
    refine hlin.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [corrIndex_const_eq P X Y hlam hmu heq hj ht]; simp only [id_eq]; ring
  · have he := tendsto_exp_mul_atTop_of_neg (sub_neg.mpr hlt)
    have hden : Tendsto (fun t : ℝ ↦ (1 - Real.exp ((lam - mu) * t))⁻¹) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub he).inv₀
        (by norm_num : (1 : ℝ) - 0 ≠ 0)
    have hq : Tendsto (fun t : ℝ ↦ t * (1 - Real.exp ((lam - mu) * t))⁻¹) atTop atTop :=
      tendsto_id.atTop_mul_pos zero_lt_one hden
    have hmain := (hq.const_mul_atTop (by positivity : 0 < 2 * lam / (j : ℝ))).atTop_add
      (tendsto_const_nhds (x := 1 + (lam + mu) / ((j : ℝ) * (lam - mu))))
    refine hmain.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [corrIndex_const_ne P X Y hlam hmu hlt.ne hj ht]
    set e := Real.exp ((lam - mu) * t)
    have hd : lam - mu ≠ 0 := sub_ne_zero.mpr hlt.ne
    have he1 : e - 1 ≠ 0 := exp_sub_one_ne_zero hd ht
    have h1e : 1 - e ≠ 0 := by intro h0; exact he1 (by linarith)
    field_simp [hj0.ne', hd]; ring

theorem tendsto_corrIndex_const_atTop_j (P : ℕ → Measure Ω) [∀ j, IsProbabilityMeasure (P j)]
    (X Y : ℕ → ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    [∀ j, IsTwoDimBirthDeathProcess (P j) (X j) (Y j) (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun j : ℕ ↦ corrIndex (P j) (X j) (Y j) t) atTop (𝓝 1) := by
  let C : ℝ := if lam ≠ mu then
      (lam + mu) / (lam - mu) - 2 * lam * t / (Real.exp ((lam - mu) * t) - 1)
    else mu * t - 1
  have hinv : Tendsto (fun j : ℕ ↦ (j : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).add (hinv.const_mul C)
  simp only [mul_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with j hj
  rw [corrIndex_const (P j) (X j) (Y j) hlam hmu hj ht]
  dsimp only [C]
  split_ifs
  · simp only [div_eq_mul_inv]; ring
  · simp only [div_eq_mul_inv]

theorem corrIndex_const_eq_one_iff_corrXY_zero (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {t : ℝ} (ht : 0 < t) :
    corrIndex P X Y t = 1 ↔ corrXY P X Y t = 0 :=
  corrIndex_eq_one_iff_corrXY_zero P X Y continuousOn_const continuousOn_const
    (fun _ _ ↦ hlam.le) (fun _ _ ↦ hmu.le) j ht.le
    (meanX_const_pos P X Y hlam hmu hj ht.le) (meanY_const_pos P X Y hlam hmu hj ht)
    (varX_const_pos P X Y hlam hmu hj ht) (varY_const_pos P X Y hlam hmu hj ht)

/-- For all `λ > 0`, `μ > 0`, and `j ≥ 1`, there exists a unique time `tStar > 0` where
`corrIndex P X Y tStar = 1` (equivalently `corrXY P X Y tStar = 0`). -/
theorem existsUnique_corrIndex_const_eq_one (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j] :
    ∃! tStar : ℝ, 0 < tStar ∧ corrIndex P X Y tStar = 1 := by
  have hmono := strictMonoOn_corrIndex_const P X Y hlam hmu hj
  rcases eq_or_ne lam mu with heq | hne
  · refine ⟨1 / mu, ⟨div_pos zero_lt_one hmu, ?_⟩, ?_⟩
    · rw [corrIndex_const_eq P X Y hlam hmu heq hj (div_pos zero_lt_one hmu),
        mul_div_cancel₀ _ hmu.ne', sub_self, zero_div, add_zero]
    · intro t ⟨ht, hct⟩
      refine hmono.injOn ht (div_pos zero_lt_one hmu) ?_
      rw [hct, corrIndex_const_eq P X Y hlam hmu heq hj (div_pos zero_lt_one hmu),
        mul_div_cancel₀ _ hmu.ne', sub_self, zero_div, add_zero]
  · have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
    have hlt1 : 1 - 1 / (j : ℝ) < 1 := by linarith [one_div_pos.mpr hj0]
    have ha_ex := (((tendsto_corrIndex_const_nhdsWithin_zero P X Y hlam hmu hj).eventually
      (Iio_mem_nhds hlt1)).and self_mem_nhdsWithin).exists
    rcases ha_ex with ⟨a, ha_lt, ha_pos⟩
    have hb_ev : ∀ᶠ t in atTop, 1 < corrIndex P X Y t := by
      rcases lt_or_ge mu lam with hgt | hle
      · have hgt1 : 1 < 1 + (lam + mu) / ((j : ℝ) * (lam - mu)) := by
          have : 0 < (lam + mu) / ((j : ℝ) * (lam - mu)) :=
            div_pos (add_pos hlam hmu) (mul_pos hj0 (sub_pos.mpr hgt))
          linarith
        exact (tendsto_corrIndex_const_atTop_of_gt P X Y hlam hmu hgt hj).eventually
          (Ioi_mem_nhds hgt1)
      · exact (tendsto_corrIndex_const_atTop_of_le P X Y hlam hmu hle hj).eventually_gt_atTop 1
    rcases (hb_ev.and (eventually_gt_atTop a)).exists with ⟨b, hb_gt, hab⟩
    have hcont_Ioi : ContinuousOn (corrIndex P X Y) (Set.Ioi 0) := by
      have hg : ContinuousOn (fun t : ℝ ↦ 1 + (1 / (j : ℝ)) *
          ((lam + mu) / (lam - mu) - 2 * lam * t / (Real.exp ((lam - mu) * t) - 1)))
          (Set.Ioi 0) :=
        continuousOn_const.add (continuousOn_const.mul (continuousOn_const.sub
          ((continuous_const.mul continuous_id).continuousOn.div
            ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
              continuous_const).continuousOn
            fun t ht ↦ exp_sub_one_ne_zero (sub_ne_zero.mpr hne) ht)))
      exact hg.congr fun t ht ↦ corrIndex_const_ne P X Y hlam hmu hne hj ht
    have hcont : ContinuousOn (corrIndex P X Y) (Set.Icc a b) :=
      hcont_Ioi.mono fun t ht ↦ lt_of_lt_of_le ha_pos ht.1
    rcases intermediate_value_Ioo hab.le hcont ⟨ha_lt, hb_gt⟩ with ⟨tStar, htStar, hval⟩
    exact ⟨tStar, ⟨ha_pos.trans htStar.1, hval⟩,
      fun t ⟨ht, hct⟩ ↦ hmono.injOn ht (ha_pos.trans htStar.1) (hct.trans hval.symm)⟩

/-- Sign-change dichotomy across `tStar`: negative correlation on `(0, tStar)` and positive
correlation on `(tStar, ∞)`. -/
theorem corrIndex_const_sign_dichotomy (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {j : ℕ} (hj : 1 ≤ j) [IsTwoDimBirthDeathProcess P X Y (fun _ ↦ lam) (fun _ ↦ mu) j]
    {tStar : ℝ} (htStar : 0 < tStar) (hcStar : corrIndex P X Y tStar = 1) :
    (∀ t ∈ Set.Ioo 0 tStar, corrIndex P X Y t < 1 ∧ covXY P X Y t < 0 ∧ corrXY P X Y t < 0) ∧
      (corrIndex P X Y tStar = 1 ∧ covXY P X Y tStar = 0 ∧ corrXY P X Y tStar = 0) ∧
      (∀ t > tStar, 1 < corrIndex P X Y t ∧ 0 < covXY P X Y t ∧ 0 < corrXY P X Y t) := by
  have hmono := strictMonoOn_corrIndex_const P X Y hlam hmu hj
  refine ⟨fun t ⟨ht0, htt⟩ ↦ ?_, ?_, fun t htt ↦ ?_⟩
  · have hlt : corrIndex P X Y t < 1 := hcStar ▸ hmono ht0 htStar htt
    have hcov := (corrIndex_lt_one_iff_covXY_neg P X Y continuousOn_const continuousOn_const
      (fun _ _ ↦ hlam.le) (fun _ _ ↦ hmu.le) j ht0.le
      (meanX_const_pos P X Y hlam hmu hj ht0.le)
      (meanY_const_pos P X Y hlam hmu hj ht0)).mp hlt
    have hcorr := (corrIndex_lt_one_iff_corrXY_neg P X Y continuousOn_const continuousOn_const
      (fun _ _ ↦ hlam.le) (fun _ _ ↦ hmu.le) j ht0.le
      (meanX_const_pos P X Y hlam hmu hj ht0.le) (meanY_const_pos P X Y hlam hmu hj ht0)
      (varX_const_pos P X Y hlam hmu hj ht0) (varY_const_pos P X Y hlam hmu hj ht0)).mp hlt
    exact ⟨hlt, hcov, hcorr⟩
  · have hcov := (corrIndex_eq_one_iff_covXY_zero P X Y continuousOn_const continuousOn_const
      (fun _ _ ↦ hlam.le) (fun _ _ ↦ hmu.le) j htStar.le
      (meanX_const_pos P X Y hlam hmu hj htStar.le)
      (meanY_const_pos P X Y hlam hmu hj htStar)).mp hcStar
    have hcorr := (corrIndex_const_eq_one_iff_corrXY_zero P X Y hlam hmu hj htStar).mp hcStar
    exact ⟨hcStar, hcov, hcorr⟩
  · have ht0 : 0 < t := htStar.trans htt
    have hgt : 1 < corrIndex P X Y t := hcStar ▸ hmono htStar ht0 htt
    have hcov := (one_lt_corrIndex_iff_covXY_pos P X Y continuousOn_const continuousOn_const
      (fun _ _ ↦ hlam.le) (fun _ _ ↦ hmu.le) j ht0.le
      (meanX_const_pos P X Y hlam hmu hj ht0.le)
      (meanY_const_pos P X Y hlam hmu hj ht0)).mp hgt
    have hcorr := (one_lt_corrIndex_iff_corrXY_pos P X Y continuousOn_const continuousOn_const
      (fun _ _ ↦ hlam.le) (fun _ _ ↦ hmu.le) j ht0.le
      (meanX_const_pos P X Y hlam hmu hj ht0.le) (meanY_const_pos P X Y hlam hmu hj ht0)
      (varX_const_pos P X Y hlam hmu hj ht0) (varY_const_pos P X Y hlam hmu hj ht0)).mp hgt
    exact ⟨hgt, hcov, hcorr⟩

end CorrelationIndex

end Papers.arxiv_2405_06123
