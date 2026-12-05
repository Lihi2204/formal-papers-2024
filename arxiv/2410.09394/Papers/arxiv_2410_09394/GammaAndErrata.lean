module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Probabilistic
   degenerate derangement polynomials", arXiv:2410.09394, https://arxiv.org/abs/2410.09394.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09394.ProbabilisticDefs
public import Mathlib.Probability.Distributions.Gamma

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# $\Gamma(1, 1)$ Moment Identity, Divergence Analysis, and Counterexamples

This module establishes the repaired $\Gamma(1, 1)$ shifted degenerate rising-factorial moment
identity, proves the non-summability and unconditional divergence of the alternating Bell--Euler
series identity from the source, verifies joint satisfiability of the standing moment hypotheses,
and provides concrete counterexamples to the three literal typographic errors in the source.

## Main declarations

- `Papers.arxiv_2410_09394.integrableExpSet_eq_Iio_of_hasLaw_gammaMeasure`,
  `Papers.arxiv_2410_09394.zero_mem_interior_integrableExpSet_of_hasLaw_gammaMeasure`,
  `Papers.arxiv_2410_09394.mgf_of_hasLaw_gammaMeasure`: exponential moment domain and MGF
  for any random variable distributed as $\Gamma(1, 1)$.
- `Papers.arxiv_2410_09394.theorem_2_13`,
  `Papers.arxiv_2410_09394.theorem_2_13_gammaMeasure`: repaired $\Gamma(1, 1)$ moment identity
  using `classicDerangementPoly`.
- `Papers.arxiv_2410_09394.not_summable_theorem_2_6_rhs_zero`,
  `Papers.arxiv_2410_09394.theorem_2_6_zero_ne`,
  `Papers.arxiv_2410_09394.theorem_2_6_literal_false`,
  `Papers.arxiv_2410_09394.exists_standingHypotheses_witness`,
  `Papers.arxiv_2410_09394.not_summable_theorem_2_6_rhs_const_one`,
  `Papers.arxiv_2410_09394.not_summable_theorem_2_6_rhs_of_hasLaw_gammaMeasure_zero`,
  `Papers.arxiv_2410_09394.not_summable_theorem_2_6_rhs_gammaMeasure_zero`,
  `Papers.arxiv_2410_09394.hasSum_theorem_2_6_abel_zero`,
  `Papers.arxiv_2410_09394.tendsto_theorem_2_6_abel_zero`: divergence, literal refutation,
  standing-hypothesis witness, and Abel regularization at $n = 0$.
- `Papers.arxiv_2410_09394.theorem_2_1_literal_counterexample`,
  `Papers.arxiv_2410_09394.theorem_2_11_literal_counterexample`,
  `Papers.arxiv_2410_09394.theorem_2_11_literal_counterexample_lam_zero`,
  `Papers.arxiv_2410_09394.theorem_2_13_literal_counterexample`: literal counterexamples to
  the three source typos.

## Source correspondence

- `main.tex`:
  - Eqs. (42)–(43): `theorem_2_13`
  - Eqs. (29)–(30): `theorem_2_6_literal_false`,
    `hasSum_theorem_2_6_abel_zero`, `tendsto_theorem_2_6_abel_zero`

## Notes on source discrepancies

- Theorem 2.6 (Eqs. (29)–(30)) diverges at $n = 0$ (and for all
  $n \in \mathbb{N}$ on $Y = 1$ and on $Y \sim \Gamma(1, 1)$ at $\lambda = 0$) because substituting
  $-E[e_\lambda^Y(t)]$ into Eq. (6) evaluates at $-1$ on the boundary of convergence.
- Theorem 2.1 omits $\lambda$ on $d_{n-1,\lambda}^Y(x)$; Theorem 2.11 writes $(-1)^j$ instead of
  $(-1)^l$; Theorem 2.13 writes $d_{k,\lambda}(x)$ instead of $d_k(x)$.
-/

public section

namespace Papers.arxiv_2410_09394

open Filter Finset Function MeasureTheory ProbabilityTheory Topology
open scoped PowerSeries

/-! ### $\Gamma(1, 1)$ exponential moments and repaired moment identity -/

section GammaIdentity

/-- For any random variable $Y$ with law $\Gamma(1, 1)$ under $\mu$, the exponential
integrability set is $(-\infty, 1)$. -/
theorem integrableExpSet_eq_Iio_of_hasLaw_gammaMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : Ω → ℝ} (hYlaw : HasLaw Y (gammaMeasure 1 1) μ) :
    integrableExpSet Y μ = Set.Iio 1 := by
  ext t
  simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_Iio]
  have hint : Integrable (fun x : ℝ ↦ Real.exp (t * x)) (gammaMeasure 1 1) ↔
      Integrable (fun ω ↦ Real.exp (t * Y ω)) μ := by
    rw [← hYlaw.map_eq]
    exact integrable_map_measure (measurable_const_mul t).exp.aestronglyMeasurable
      hYlaw.aemeasurable
  rw [← hint]
  simpa [integrableExpSet] using congrArg (t ∈ ·)
    (TauCeti.Probability.integrableExpSet_id_gammaMeasure zero_lt_one zero_lt_one)

/-- Any random variable $Y$ with law $\Gamma(1, 1)$ under $\mu$ satisfies the standing
exponential-moment condition $0 \in \mathrm{int}(\mathrm{integrableExpSet}\; Y\; \mu)$. -/
theorem zero_mem_interior_integrableExpSet_of_hasLaw_gammaMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : Ω → ℝ} (hYlaw : HasLaw Y (gammaMeasure 1 1) μ) :
    (0 : ℝ) ∈ interior (integrableExpSet Y μ) := by
  rw [integrableExpSet_eq_Iio_of_hasLaw_gammaMeasure hYlaw, interior_Iio]
  exact zero_lt_one

/-- For any random variable $Y$ with law $\Gamma(1, 1)$ under $\mu$ and any $t < 1$, the
moment generating function satisfies $E[e^{tY}] = (1 - t)^{-1}$. -/
theorem mgf_of_hasLaw_gammaMeasure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → ℝ} (hYlaw : HasLaw Y (gammaMeasure 1 1) μ) {t : ℝ} (ht : t < 1) :
    mgf Y μ t = (1 - t)⁻¹ := by
  have hmgf := congrFun (mgf_id_map hYlaw.aemeasurable) t
  rw [← hmgf, hYlaw.map_eq, TauCeti.Probability.mgf_id_gammaMeasure zero_lt_one zero_lt_one ht]
  simp [Real.rpow_neg_one]

private lemma analyticAt_degenerateExp_neg_one (lam : ℝ) :
    AnalyticAt ℝ (fun t : ℝ ↦ Real.degenerateExp lam (-1) t) 0 := by
  have h1 : (0 : ℝ) ∈ interior (integrableExpSet (fun _ : Unit ↦ (-1 : ℝ)) (Measure.dirac ())) := by
    simp [integrableExpSet]
  simpa using analyticAt_integral_degenerateExp h1 lam

private lemma taylorSeries_degenerateExp_neg_one (lam : ℝ) :
    TauCeti.taylorSeries (fun t : ℝ ↦ Real.degenerateExp lam (-1) t) 0 =
      PowerSeries.mk fun m : ℕ ↦ (m.factorial : ℝ)⁻¹ * degenerateDescFactorial lam (-1) m := by
  have h1 : (0 : ℝ) ∈ interior (integrableExpSet (fun _ : Unit ↦ (-1 : ℝ)) (Measure.dirac ())) := by
    simp [integrableExpSet]
  simpa using taylorSeries_integral_degenerateExp h1 lam

private lemma coeff_subst_neg_degLog (lam : ℝ) (a : ℕ → ℝ) (j : ℕ) :
    PowerSeries.coeff j
        ((PowerSeries.mk fun k ↦ (k.factorial : ℝ)⁻¹ * a k).subst (-PowerSeries.degLog lam)) =
      (j.factorial : ℝ)⁻¹ * ∑ k ∈ Finset.range (j + 1),
        degenerateStirlingFirst lam j k * ((-1 : ℝ) ^ k * a k) := by
  have hsub : PowerSeries.HasSubst (-PowerSeries.degLog lam) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  rw [PowerSeries.coeff_subst' hsub]
  have hfin : (fun k : ℕ ↦ PowerSeries.coeff k (PowerSeries.mk fun m ↦
      (m.factorial : ℝ)⁻¹ * a m) •
      PowerSeries.coeff j ((-PowerSeries.degLog lam) ^ k)).support ⊆
      (Finset.range (j + 1) : Set ℕ) := by
    intro k hk
    rw [Function.mem_support] at hk
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hnot; apply hk
    have hord := PowerSeries.le_order_pow_of_constantCoeff_eq_zero k (by simp :
      PowerSeries.constantCoeff (-PowerSeries.degLog lam) = 0)
    rw [PowerSeries.coeff_of_lt_order j
      (lt_of_lt_of_le (by exact_mod_cast Nat.le_of_not_lt hnot) hord), smul_zero]
  rw [finsum_eq_sum_of_support_subset _ hfin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.coeff_mk, smul_eq_mul,
    show (-PowerSeries.degLog lam : ℝ⟦X⟧) = PowerSeries.C (-1 : ℝ) * PowerSeries.degLog lam by
      simp, mul_pow, ← map_pow, PowerSeries.coeff_C_mul]
  have hid := congrArg (PowerSeries.coeff j) (inv_factorial_smul_degLog_pow lam k)
  rw [PowerSeries.coeff_smul (R := ℝ) (S := ℝ) j, smul_eq_mul, PowerSeries.coeff_mk, map_div₀,
    map_one, map_natCast, one_div] at hid
  rw [show (k.factorial : ℝ)⁻¹ * a k * ((-1 : ℝ) ^ k * PowerSeries.coeff j
      (PowerSeries.degLog lam ^ k)) = ((-1 : ℝ) ^ k * a k) *
      ((k.factorial : ℝ)⁻¹ * PowerSeries.coeff j (PowerSeries.degLog lam ^ k)) by ring,
    hid, degenerateStirlingFirst_def]
  simp only [one_div, map_inv₀, map_natCast]; ring

/-- For any random variable $Y$ with law $\Gamma(1, 1)$ under $\mu$ and any
$\lambda, x \in \mathbb{R}$, $n \in \mathbb{N}$, the shifted degenerate rising-factorial moment
satisfies $E[\langle x + Y \rangle_{n, \lambda}] =
\sum_{j=0}^{n} \sum_{k=0}^{j} \binom{n}{j} (-1)^{n - k} \lambda^{j - k}
S_1(j, k) (-1)_{n - j, \lambda} d_k(x)$, using the classical derangement polynomials $d_k(x)$. -/
theorem theorem_2_13 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → ℝ}
    (hYlaw : HasLaw Y (gammaMeasure 1 1) μ) (lam x : ℝ) (n : ℕ) :
    ∫ ω, Combinatorics.degenerateAscFactorial lam (x + Y ω) n ∂μ =
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (j + 1),
        (n.choose j : ℝ) * (-1 : ℝ) ^ (n - k) * lam ^ (j - k) *
          (Nat.signedStirlingFirst j k : ℝ) * degenerateDescFactorial lam (-1) (n - j) *
          classicDerangementPoly x k := by
  have : IsProbabilityMeasure (gammaMeasure 1 1) :=
    isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
  have : IsProbabilityMeasure μ := hYlaw.isProbabilityMeasure
  have hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ) :=
    zero_mem_interior_integrableExpSet_of_hasLaw_gammaMeasure hYlaw
  have hXY : (0 : ℝ) ∈ interior (integrableExpSet (fun ω ↦ x + Y ω) μ) :=
    zero_mem_interior_integrableExpSet_const_add hY x
  have hlog_lt : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), -degLogParam lam t < 1 :=
    (analyticAt_degLogParam lam).neg.continuousAt.tendsto.eventually (Iio_mem_nhds (by simp))
  let f₁ : ℝ → ℝ := fun u ↦ (1 - u)⁻¹ * Real.exp ((x - 1) * u)
  let g : ℝ → ℝ := fun t ↦ -degLogParam lam t
  let f₂ : ℝ → ℝ := fun t ↦ Real.degenerateExp lam (-1) t
  have hev : (fun t : ℝ ↦ ∫ ω, Real.degenerateExp lam (-(x + Y ω)) t ∂μ) =ᶠ[𝓝 0]
      (f₁ ∘ g) * f₂ := by
    filter_upwards [eventually_abs_mul_lt_one lam, hlog_lt] with t ht hlt
    have hpos : 0 < 1 + lam * t := by linarith [(abs_lt.mp ht).1]
    have hL : ∫ ω, Real.degenerateExp lam (-(x + Y ω)) t ∂μ =
        Real.exp ((-x) * degLogParam lam t) * mgf Y μ (-degLogParam lam t) := by
      simpa only [neg_add, ← sub_eq_add_neg] using
        integral_degenerateExp_const_sub_eq (μ := μ) Y lam (-x) t ht
    rw [hL, mgf_of_hasLaw_gammaMeasure hYlaw hlt]
    dsimp [f₁, g, f₂]
    rw [degenerateExp_eq_exp_degLogParam (-1) t hpos,
      show Real.exp (-x * degLogParam lam t) = Real.exp ((x - 1) * -degLogParam lam t) *
        Real.exp (degLogParam lam t * -1) by rw [← Real.exp_add]; congr 1; ring]
    ring
  have hf₁ : AnalyticAt ℝ f₁ 0 := analyticAt_classicDerangementEGF x
  have hg : AnalyticAt ℝ g 0 := (analyticAt_degLogParam lam).neg
  have hf₂ : AnalyticAt ℝ f₂ 0 := analyticAt_degenerateExp_neg_one lam
  have hts_g : TauCeti.taylorSeries g 0 = -PowerSeries.degLog lam := by
    have hg_smul : g = (-1 : ℝ) • degLogParam lam := funext fun t ↦ by simp [g]
    rw [hg_smul, TauCeti.taylorSeries_smul, taylorSeries_degLogParam, neg_one_smul]
  have hts_lhs := taylorSeries_integral_degenerateExp_neg hXY lam
  rw [TauCeti.taylorSeries_congr hev, TauCeti.taylorSeries_mul (hf₁.comp_of_eq hg (by simp [g]))
    hf₂, taylorSeries_comp_zero hf₁ hg (by simp [g]), taylorSeries_classicDerangementEGF x,
    hts_g, taylorSeries_degenerateExp_neg_one lam] at hts_lhs
  have hc := congrArg (fun s ↦ (-1 : ℝ) ^ n * (n.factorial : ℝ) * PowerSeries.coeff n s) hts_lhs
  rw [PowerSeries.coeff_mk] at hc
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hLHS : (-1 : ℝ) ^ n * (n.factorial : ℝ) * ((n.factorial : ℝ)⁻¹ *
      ((-1 : ℝ) ^ n * ∫ ω, Combinatorics.degenerateAscFactorial lam (x + Y ω) n ∂μ)) =
      ∫ ω, Combinatorics.degenerateAscFactorial lam (x + Y ω) n ∂μ := by
    field_simp [hn0]; rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
  rw [hLHS] at hc
  rw [← hc, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  dsimp only
  rw [coeff_subst_neg_degLog, PowerSeries.coeff_mk]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hjn
  have hpow : (-1 : ℝ) ^ n * (-1 : ℝ) ^ k = (-1 : ℝ) ^ (n - k) := by
    rw [← Nat.sub_add_cancel hkn, pow_add, mul_assoc, ← mul_pow]; simp
  have hfac : (n.factorial : ℝ) * (j.factorial : ℝ)⁻¹ * ((n - j).factorial : ℝ)⁻¹ =
      (n.choose j : ℝ) := by
    have hmul : (n.choose j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ) =
        (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]; linarith [hmul]
  rw [degenerateStirlingFirst_def]
  linear_combination (lam ^ (j - k) * (Nat.signedStirlingFirst j k : ℝ) *
    degenerateDescFactorial lam (-1) (n - j) * classicDerangementPoly x k) *
    ((n.choose j : ℝ) * hpow + (-1 : ℝ) ^ n * (-1 : ℝ) ^ k * hfac)

/-- Specialization of the $\Gamma(1, 1)$ degenerate rising-factorial moment identity to the
canonical coordinate random variable $\mathrm{id}$ on `gammaMeasure 1 1`. -/
theorem theorem_2_13_gammaMeasure (lam x : ℝ) (n : ℕ) :
    ∫ y, Combinatorics.degenerateAscFactorial lam (x + y) n ∂(gammaMeasure 1 1) =
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (j + 1),
        (n.choose j : ℝ) * (-1 : ℝ) ^ (n - k) * lam ^ (j - k) *
          (Nat.signedStirlingFirst j k : ℝ) * degenerateDescFactorial lam (-1) (n - j) *
          classicDerangementPoly x k :=
  theorem_2_13 HasLaw.id lam x n

end GammaIdentity

/-! ### Divergence, non-vacuity, and Abel regularization -/

section Theorem26Disproof

private lemma inv_factorial_mul_classicDerangementPoly_eq_sum (x : ℝ) (m : ℕ) :
    (m.factorial : ℝ)⁻¹ * classicDerangementPoly x m =
      ∑ k ∈ Finset.range (m + 1), (x - 1) ^ k / (k.factorial : ℝ) := by
  rw [classicDerangementPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hmul : ((m.choose k * (m - k).factorial : ℕ) : ℝ) * (k.factorial : ℝ) =
      (m.factorial : ℝ) := by
    exact_mod_cast (by rw [Nat.mul_right_comm, Nat.choose_mul_factorial_mul_factorial hkm])
  field_simp [hm0, hk0]
  linear_combination (x - 1) ^ k * hmul

private lemma tendsto_inv_factorial_mul_classicDerangementPoly (x : ℝ) :
    Tendsto (fun m : ℕ ↦ (m.factorial : ℝ)⁻¹ * classicDerangementPoly x m)
      atTop (𝓝 (Real.exp (x - 1))) := by
  have hexp := NormedSpace.expSeries_div_hasSum_exp (x - 1)
  rw [← Real.exp_eq_exp_ℝ] at hexp
  exact ((tendsto_add_atTop_iff_nat 1).mpr hexp.tendsto_sum_nat).congr fun m ↦
    (inv_factorial_mul_classicDerangementPoly_eq_sum x m).symm

private lemma not_summable_of_eventually_one_le {c : ℕ → ℝ} {x : ℝ}
    (hc : ∀ᶠ m : ℕ in atTop, 1 ≤ |c m|) :
    ¬ Summable fun m : ℕ ↦
      (-1 : ℝ) ^ m / (m.factorial : ℝ) * classicDerangementPoly x m * c m := by
  intro hs
  have h0 : Tendsto (fun m : ℕ ↦ ‖(-1 : ℝ) ^ m / (m.factorial : ℝ) *
      classicDerangementPoly x m * c m‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hs.tendsto_atTop_zero.norm
  have hlim : Tendsto (fun m : ℕ ↦ |(m.factorial : ℝ)⁻¹ * classicDerangementPoly x m|)
      atTop (𝓝 (Real.exp (x - 1))) := by
    simpa only [Real.abs_exp] using (tendsto_inv_factorial_mul_classicDerangementPoly x).abs
  have hle : ∀ᶠ m : ℕ in atTop, |(m.factorial : ℝ)⁻¹ * classicDerangementPoly x m| ≤
      ‖(-1 : ℝ) ^ m / (m.factorial : ℝ) * classicDerangementPoly x m * c m‖ := by
    filter_upwards [hc] with m hm
    rw [Real.norm_eq_abs]; conv_rhs => rw [abs_mul]
    have habs : |(-1 : ℝ) ^ m / (m.factorial : ℝ) * classicDerangementPoly x m| =
        |(m.factorial : ℝ)⁻¹ * classicDerangementPoly x m| := by
      rw [div_eq_mul_inv, mul_assoc, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [← habs]; exact le_mul_of_one_le_right (abs_nonneg _) hm
  exact absurd (le_of_tendsto_of_tendsto hlim h0 hle) (not_le_of_gt (Real.exp_pos (x - 1)))

/-- For every probability space $(\Omega, \mu)$, random variable $Y$, and parameters
$\lambda, x \in \mathbb{R}$, the $n = 0$ infinite series
$\sum_{m=0}^{\infty} \frac{(-1)^m}{m!} d_m(x) E[(S_m)_{0, \lambda}]$ diverges. -/
theorem not_summable_theorem_2_6_rhs_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : Ω → ℝ) (lam x : ℝ) :
    ¬ Summable fun m : ℕ ↦
      (-1 : ℝ) ^ m / (m.factorial : ℝ) * classicDerangementPoly x m *
        ∫ ω, degenerateDescFactorial lam (partialSum Y m ω) 0
          ∂(Measure.infinitePi fun _ : ℕ ↦ μ) :=
  not_summable_of_eventually_one_le (Eventually.of_forall fun _ ↦ by simp)

/-- Under all standing hypotheses on $(\Omega, \mu, Y)$, at $n = 0$ the finite sum
$\sum_{m=0}^0 \binom{0}{m} \phi_{m, \lambda}^Y(1 - x) \mathcal{E}_{0 - m, \lambda}^Y = 1$
strictly differs from the totalized divergent series $0$ for every $\lambda, x \in \mathbb{R}$. -/
theorem theorem_2_6_zero_ne {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ))
    (lam x : ℝ) :
    ∑ m ∈ Finset.range (0 + 1),
        ((0 : ℕ).choose m : ℝ) * probDegBellPoly Y μ lam (1 - x) m *
          probDegEulerNum Y μ lam (0 - m) ≠
      2 * Real.exp (x - 1) * ∑' m : ℕ,
        (-1 : ℝ) ^ m / (m.factorial : ℝ) * classicDerangementPoly x m *
          ∫ ω, degenerateDescFactorial lam (partialSum Y m ω) 0
            ∂(Measure.infinitePi fun _ : ℕ ↦ μ) := by
  have hbell0 : probDegBellPoly Y μ lam (1 - x) 0 = 1 := by
    have hc := congrArg (PowerSeries.coeff 0) (taylorSeries_probDegBellEGF hY lam (1 - x))
    rw [PowerSeries.coeff_mk, TauCeti.coeff_taylorSeries] at hc
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iterate_zero, id_eq,
      Real.degenerateExp_zero_arg, integral_const, probReal_univ, smul_eq_mul, sub_self,
      mul_zero, Real.exp_zero] at hc
    exact hc.symm
  have hlhs : ∑ m ∈ Finset.range (0 + 1), ((0 : ℕ).choose m : ℝ) *
      probDegBellPoly Y μ lam (1 - x) m * probDegEulerNum Y μ lam (0 - m) = 1 := by simp [hbell0]
  rw [hlhs, tsum_eq_zero_of_not_summable (not_summable_theorem_2_6_rhs_zero μ Y lam x), mul_zero]
  exact one_ne_zero

section UniverseRefutation

universe u

/-- Explicit negation of the universal alternating Bell--Euler series identity across all
probability spaces in universe `u`, all random variables satisfying the standing MGF condition,
and all nonzero parameters $\lambda \neq 0$. -/
theorem theorem_2_6_literal_false :
    ¬ (∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (Y : Ω → ℝ), (0 : ℝ) ∈ interior (integrableExpSet Y μ) →
      ∀ (lam x : ℝ), lam ≠ 0 → ∀ (n : ℕ),
        ∑ m ∈ Finset.range (n + 1),
          (n.choose m : ℝ) * probDegBellPoly Y μ lam (1 - x) m *
            probDegEulerNum Y μ lam (n - m) =
          2 * Real.exp (x - 1) * ∑' m : ℕ,
            (-1 : ℝ) ^ m / (m.factorial : ℝ) * classicDerangementPoly x m *
              ∫ ω, degenerateDescFactorial lam (partialSum Y m ω) n
                ∂(Measure.infinitePi fun _ : ℕ ↦ μ)) := by
  intro hall
  let mΩ : MeasurableSpace PUnit.{u + 1} := ⊤
  let μ : Measure PUnit.{u + 1} := @Measure.dirac PUnit.{u + 1} mΩ PUnit.unit
  have hprob : @IsProbabilityMeasure PUnit.{u + 1} mΩ μ :=
    @Measure.dirac.isProbabilityMeasure PUnit.{u + 1} mΩ PUnit.unit
  let Y : PUnit.{u + 1} → ℝ := fun _ ↦ 1
  have hY : (0 : ℝ) ∈ interior (@integrableExpSet PUnit.{u + 1} mΩ Y μ) := by
    simp [integrableExpSet]
  exact @theorem_2_6_zero_ne PUnit.{u + 1} mΩ μ hprob Y hY 1 0
    (@hall PUnit.{u + 1} mΩ μ hprob Y hY 1 0 one_ne_zero 0)

end UniverseRefutation

/-- Non-vacuity witness showing that all standing hypotheses (`IsProbabilityMeasure μ`,
`0 ∈ interior (integrableExpSet Y μ)`, and `lam ≠ 0`) are jointly inhabited on both a genuine
continuous distribution ($\Gamma(1, 1)$) and a discrete Dirac point mass. -/
theorem exists_standingHypotheses_witness :
    (IsProbabilityMeasure (gammaMeasure 1 1) ∧
      (0 : ℝ) ∈ interior (integrableExpSet (id : ℝ → ℝ) (gammaMeasure 1 1)) ∧
      (1 : ℝ) ≠ 0) ∧
    (IsProbabilityMeasure (Measure.dirac ()) ∧
      (0 : ℝ) ∈ interior (integrableExpSet (fun _ : Unit ↦ (1 : ℝ)) (Measure.dirac ())) ∧
      (1 : ℝ) ≠ 0) := by
  refine ⟨⟨isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one,
    zero_mem_interior_integrableExpSet_of_hasLaw_gammaMeasure HasLaw.id, one_ne_zero⟩,
    ⟨inferInstance, ?_, one_ne_zero⟩⟩
  simp [integrableExpSet]

private lemma one_le_abs_degenerateDescFactorial {lam x : ℝ} {n : ℕ}
    (h : ∀ k : ℕ, k < n → 1 ≤ |x - (k : ℝ) * lam|) :
    1 ≤ |degenerateDescFactorial lam x n| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degenerateDescFactorial_succ, abs_mul]
    exact one_le_mul_of_one_le_of_one_le
      (ih fun k hk ↦ h k (Nat.lt_succ_of_lt hk)) (h n (Nat.lt_succ_self n))

/-- For the deterministic unit random variable $Y = 1$, the infinite series
$\sum_{m=0}^\infty \frac{(-1)^m}{m!} d_m(x) (m)_{n, \lambda}$ diverges for every
$\lambda, x \in \mathbb{R}$ and every $n \in \mathbb{N}$ (including $\lambda \neq 0$). -/
theorem not_summable_theorem_2_6_rhs_const_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (lam x : ℝ) (n : ℕ) :
    ¬ Summable fun m : ℕ ↦
      (-1 : ℝ) ^ m / (m.factorial : ℝ) * classicDerangementPoly x m *
        ∫ ω, degenerateDescFactorial lam (partialSum (fun _ : Ω ↦ (1 : ℝ)) m ω) n
          ∂(Measure.infinitePi fun _ : ℕ ↦ μ) := by
  obtain ⟨M, hM⟩ := exists_nat_ge ((n : ℝ) * |lam| + 1)
  refine not_summable_of_eventually_one_le (eventually_atTop.mpr ⟨M, fun m hm ↦ ?_⟩)
  rw [integral_degenerateDescFactorial_partialSum_const_one]
  refine one_le_abs_degenerateDescFactorial fun k hk ↦ ?_
  have h1 : (k : ℝ) * |lam| ≤ (n : ℝ) * |lam| :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) (abs_nonneg lam)
  have hm' : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsub : (1 : ℝ) ≤ |(m : ℝ)| - |(k : ℝ) * lam| := by
    rw [abs_of_nonneg (Nat.cast_nonneg m), abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    linarith
  exact hsub.trans (abs_sub_abs_le_abs_sub _ _)

/-- For any random variable $Y$ with law $\Gamma(1, 1)$ under $\mu$ and $\lambda = 0$, the
infinite series $\sum_{m=0}^\infty \frac{(-1)^m}{m!} d_m(x) E[S_m^n]$ diverges for every
$x \in \mathbb{R}$ and every $n \in \mathbb{N}$. -/
theorem not_summable_theorem_2_6_rhs_of_hasLaw_gammaMeasure_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : Ω → ℝ} (hYlaw : HasLaw Y (gammaMeasure 1 1) μ) (x : ℝ) (n : ℕ) :
    ¬ Summable fun m : ℕ ↦
      (-1 : ℝ) ^ m / (m.factorial : ℝ) * classicDerangementPoly x m *
        ∫ ω, degenerateDescFactorial 0 (partialSum Y m ω) n
          ∂(Measure.infinitePi fun _ : ℕ ↦ μ) := by
  have : IsProbabilityMeasure (gammaMeasure 1 1) :=
    isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
  have : IsProbabilityMeasure μ := hYlaw.isProbabilityMeasure
  have hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ) :=
    zero_mem_interior_integrableExpSet_of_hasLaw_gammaMeasure hYlaw
  let ν : Measure (ℕ → Ω) := Measure.infinitePi fun _ : ℕ ↦ μ
  have hY_pos : ∀ᵐ ω ∂μ, 0 < Y ω := by
    change ∀ᵐ ω ∂μ, (fun y : ℝ ↦ 0 < y) (Y ω)
    rw [hYlaw.ae_iff (p := fun y : ℝ ↦ 0 < y) (measurable_const.lt measurable_id)]
    exact TauCeti.Probability.ae_pos_gammaMeasure 1 1
  have hmp := measurePreserving_eval_infinitePi_const (μ := μ) 0
  have hall_pos : ∀ᵐ x : ℕ → Ω ∂ν, ∀ i : ℕ, 0 < Y (x i) := ae_all_iff.mpr fun i ↦
    (measurePreserving_eval_infinitePi_const (μ := μ) i).quasiMeasurePreserving.ae hY_pos
  have hintY : Integrable (fun ω ↦ Y ω ^ n) μ :=
    integrable_pow_of_mem_interior_integrableExpSet hY n
  have hY0_int : Integrable (fun x : ℕ → Ω ↦ Y (x 0) ^ n) ν :=
    (hmp.integrable_comp_of_integrable hintY).congr (Eventually.of_forall fun _ ↦ rfl)
  have hY0_eq : ∫ x : ℕ → Ω, Y (x 0) ^ n ∂ν = (n.factorial : ℝ) := by
    have h1 : ∫ x : ℕ → Ω, Y (x 0) ^ n ∂ν = ∫ ω, Y ω ^ n ∂μ := by
      rw [← hmp.map_eq, integral_map (measurable_pi_apply 0).aemeasurable
        (by rw [hmp.map_eq]; exact hintY.aestronglyMeasurable)]
    rw [h1, show (fun ω ↦ Y ω ^ n) = (fun y : ℝ ↦ y ^ n) ∘ Y from rfl,
      hYlaw.integral_comp (by fun_prop),
      TauCeti.Probability.integral_pow_gammaMeasure zero_lt_one zero_lt_one n,
      add_comm 1 (n : ℝ), Real.Gamma_nat_eq_factorial, Real.Gamma_one, one_pow, mul_one, div_one]
  refine not_summable_of_eventually_one_le (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
  have hS_int : Integrable (fun x : ℕ → Ω ↦ partialSum Y m x ^ n) ν :=
    integrable_pow_of_mem_interior_integrableExpSet
      (zero_mem_interior_integrableExpSet_partialSum hY m) n
  have hae_le : ∀ᵐ x : ℕ → Ω ∂ν, Y (x 0) ^ n ≤ partialSum Y m x ^ n := by
    filter_upwards [hall_pos] with ω hω
    rw [partialSum_def]
    exact pow_le_pow_left₀ (hω 0).le
      (Finset.single_le_sum (fun i _ ↦ (hω i).le) (Finset.mem_range.mpr hm)) n
  have h1_le : 1 ≤ ∫ x : ℕ → Ω, degenerateDescFactorial 0 (partialSum Y m x) n ∂ν := by
    have hfac1 : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    simpa [degenerateDescFactorial_zero_left] using
      hfac1.trans (hY0_eq ▸ integral_mono_ae hY0_int hS_int hae_le)
  rwa [abs_of_nonneg (zero_le_one.trans h1_le)]

/-- Specialization of the $\Gamma(1, 1)$ divergence result at $\lambda = 0$ to `id` on
`gammaMeasure 1 1`. -/
theorem not_summable_theorem_2_6_rhs_gammaMeasure_zero (x : ℝ) (n : ℕ) :
    ¬ Summable fun m : ℕ ↦
      (-1 : ℝ) ^ m / (m.factorial : ℝ) * classicDerangementPoly x m *
        ∫ ω, degenerateDescFactorial 0 (partialSum (id : ℝ → ℝ) m ω) n
          ∂(Measure.infinitePi fun _ : ℕ ↦ gammaMeasure 1 1) :=
  not_summable_theorem_2_6_rhs_of_hasLaw_gammaMeasure_zero HasLaw.id x n

/-- Abel regularization of the divergent $n = 0$ series for $|r| < 1$:
$2 e^{x - 1} \sum_{m=0}^\infty \frac{(-1)^m}{m!} d_m(x) E[(S_m)_{0, \lambda}] r^m =
\frac{2}{1 + r} e^{(x - 1)(1 - r)}$. -/
theorem hasSum_theorem_2_6_abel_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : Ω → ℝ) (lam x : ℝ) {r : ℝ} (hr : |r| < 1) :
    HasSum (fun m : ℕ ↦
        2 * Real.exp (x - 1) * (((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
          classicDerangementPoly x m *
          ∫ ω, degenerateDescFactorial lam (partialSum Y m ω) 0
            ∂(Measure.infinitePi fun _ : ℕ ↦ μ)) * r ^ m)
      (2 / (1 + r) * Real.exp ((x - 1) * (1 - r))) := by
  have hder := (hasSum_classicDerangementPoly x (t := -r) (by simpa using hr)).mul_left
    (2 * Real.exp (x - 1))
  have hlim_eq : 2 * Real.exp (x - 1) * ((1 - -r)⁻¹ * Real.exp ((x - 1) * -r)) =
      2 / (1 + r) * Real.exp ((x - 1) * (1 - r)) := by
    rw [sub_neg_eq_add, div_eq_mul_inv,
      show 2 * Real.exp (x - 1) * ((1 + r)⁻¹ * Real.exp ((x - 1) * -r)) =
        2 * (1 + r)⁻¹ * (Real.exp (x - 1) * Real.exp ((x - 1) * -r)) by ring, ← Real.exp_add]
    congr 2; ring
  rw [← hlim_eq]
  refine hder.congr_fun fun m ↦ ?_
  have hint1 : ∫ ω, degenerateDescFactorial lam (partialSum Y m ω) 0
      ∂(Measure.infinitePi fun _ : ℕ ↦ μ) = 1 := by simp [degenerateDescFactorial_zero]
  rw [hint1, mul_one, neg_eq_neg_one_mul r, mul_pow]; ring

/-- The Abel-regularized $n = 0$ sum converges as $r \to 1^-$ to the $n = 0$ left-hand side. -/
theorem tendsto_theorem_2_6_abel_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : Ω → ℝ) (lam x : ℝ) :
    Tendsto (fun r : ℝ ↦ ∑' m : ℕ,
        2 * Real.exp (x - 1) * (((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
          classicDerangementPoly x m *
          ∫ ω, degenerateDescFactorial lam (partialSum Y m ω) 0
            ∂(Measure.infinitePi fun _ : ℕ ↦ μ)) * r ^ m)
      (𝓝[<] (1 : ℝ))
      (𝓝 (∑ m ∈ Finset.range (0 + 1),
        ((0 : ℕ).choose m : ℝ) * probDegBellPoly Y μ lam (1 - x) m *
          probDegEulerNum Y μ lam (0 - m))) := by
  have hlhs : ∑ m ∈ Finset.range (0 + 1), ((0 : ℕ).choose m : ℝ) *
      probDegBellPoly Y μ lam (1 - x) m * probDegEulerNum Y μ lam (0 - m) = 1 := by simp
  rw [hlhs]
  have hev : (fun r : ℝ ↦ ∑' m : ℕ,
      2 * Real.exp (x - 1) * (((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
        classicDerangementPoly x m *
        ∫ ω, degenerateDescFactorial lam (partialSum Y m ω) 0
          ∂(Measure.infinitePi fun _ : ℕ ↦ μ)) * r ^ m) =ᶠ[𝓝[<] (1 : ℝ)]
      fun r : ℝ ↦ 2 / (1 + r) * Real.exp ((x - 1) * (1 - r)) := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with r hr
    exact (hasSum_theorem_2_6_abel_zero μ Y lam x (abs_lt.mpr hr)).tsum_eq
  refine Tendsto.congr' hev.symm ?_
  have hcont : ContinuousAt (fun r : ℝ ↦ 2 / (1 + r) * Real.exp ((x - 1) * (1 - r))) 1 :=
    (continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num)).mul
      (Real.continuous_exp.continuousAt.comp
        (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)))
  simpa [show (2 : ℝ) / (1 + 1) = 1 by norm_num] using hcont.tendsto.mono_left nhdsWithin_le_nhds

end Theorem26Disproof

/-! ### Literal counterexamples -/

section LiteralCounterexamples

/-- Literal counterexample to the unsubscripted second term $n d_{n-1}^Y(x)$ in the recurrence
identity at $n = 3$, $x = 0$, $\lambda = 1$, and $Y = 1$: the left-hand side equals $-6$ while the
literal right-hand side equals $-3$. -/
theorem theorem_2_1_literal_counterexample :
    (∫ ω, degenerateDescFactorial (1 : ℝ) (0 - (fun _ : Unit ↦ (1 : ℝ)) ω) 3
        ∂(Measure.dirac ()) = -6) ∧
    (probDegDerangementPoly (fun _ : Unit ↦ (1 : ℝ)) (Measure.dirac ()) 1 0 3 -
        3 * probDegDerangementPoly (fun _ : Unit ↦ (1 : ℝ)) (Measure.dirac ()) 0 0 2 = -3) ∧
    (∫ ω, degenerateDescFactorial (1 : ℝ) (0 - (fun _ : Unit ↦ (1 : ℝ)) ω) 3
        ∂(Measure.dirac ()) ≠
      probDegDerangementPoly (fun _ : Unit ↦ (1 : ℝ)) (Measure.dirac ()) 1 0 3 -
        3 * probDegDerangementPoly (fun _ : Unit ↦ (1 : ℝ)) (Measure.dirac ()) 0 0 2) := by
  have hlhs : ∫ ω, degenerateDescFactorial (1 : ℝ) (0 - (fun _ : Unit ↦ (1 : ℝ)) ω) 3
      ∂(Measure.dirac ()) = -6 := by
    simp [degenerateDescFactorial_def, Finset.prod_range_succ]; norm_num
  have hd3 : degDerangementPoly (1 : ℝ) 0 3 = 0 := by
    simp [degDerangementPoly_def, degenerateDescFactorial_def, Finset.sum_range_succ,
      Finset.prod_range_succ]; norm_num
  have hrhs : probDegDerangementPoly (fun _ : Unit ↦ (1 : ℝ)) (Measure.dirac ()) 1 0 3 -
      3 * probDegDerangementPoly (fun _ : Unit ↦ (1 : ℝ)) (Measure.dirac ()) 0 0 2 = -3 := by
    rw [probDegDerangementPoly_const_one, probDegDerangementPoly_const_one, hd3]
    simp [degDerangementPoly_def, Finset.sum_range_succ]
  exact ⟨hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩

/-- Literal counterexample to the sign factor $(-1)^j$ (instead of $(-1)^l$) at $n = 2$, $x = 0$,
$\lambda = 2$, and $Y = 1$: the left-hand side equals $4$ while the literal right-hand side
equals $2$. -/
theorem theorem_2_11_literal_counterexample :
    (∑ m ∈ Finset.range 3,
        probDegDerangementSecondPoly (fun _ : Unit ↦ (1 : ℝ)) (Measure.dirac ()) 2 0 m *
          degenerateStirlingSecond (2 : ℝ) 2 m = 4) ∧
    (∑ j ∈ Finset.range 3, ∑ l ∈ Finset.range (j + 1),
        (-1 : ℝ) ^ j * ((2 : ℕ).choose j : ℝ) *
          (∫ ω, Combinatorics.degenerateAscFactorial (2 : ℝ) ((fun _ : Unit ↦ (1 : ℝ)) ω) l
            ∂(Measure.dirac ())) *
          degenerateStirlingSecond (2 : ℝ) j l * degenerateFubiniPoly (2 : ℝ) 0 (2 - j) = 2) ∧
    (∑ m ∈ Finset.range 3,
        probDegDerangementSecondPoly (fun _ : Unit ↦ (1 : ℝ)) (Measure.dirac ()) 2 0 m *
          degenerateStirlingSecond (2 : ℝ) 2 m ≠
      ∑ j ∈ Finset.range 3, ∑ l ∈ Finset.range (j + 1),
        (-1 : ℝ) ^ j * ((2 : ℕ).choose j : ℝ) *
          (∫ ω, Combinatorics.degenerateAscFactorial (2 : ℝ) ((fun _ : Unit ↦ (1 : ℝ)) ω) l
            ∂(Measure.dirac ())) *
          degenerateStirlingSecond (2 : ℝ) j l * degenerateFubiniPoly (2 : ℝ) 0 (2 - j)) := by
  have hlhs : ∑ m ∈ Finset.range 3,
      probDegDerangementSecondPoly (fun _ : Unit ↦ (1 : ℝ)) (Measure.dirac ()) 2 0 m *
        degenerateStirlingSecond (2 : ℝ) 2 m = 4 := by
    simp only [probDegDerangementSecondPoly_const_one, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add]
    simp [degDerangementSecondPoly_def, degenerateStirlingSecond_def, degenerateStirlingFirst_def,
      degenerateDescFactorial_def, Finset.sum_range_succ, Finset.prod_range_succ,
      Nat.stirlingSecond_succ_succ, Nat.signedStirlingFirst_succ_succ]; norm_num
  have hrhs : ∑ j ∈ Finset.range 3, ∑ l ∈ Finset.range (j + 1),
      (-1 : ℝ) ^ j * ((2 : ℕ).choose j : ℝ) *
        (∫ ω, Combinatorics.degenerateAscFactorial (2 : ℝ) ((fun _ : Unit ↦ (1 : ℝ)) ω) l
          ∂(Measure.dirac ())) *
        degenerateStirlingSecond (2 : ℝ) j l * degenerateFubiniPoly (2 : ℝ) 0 (2 - j) = 2 := by
    simp [Finset.sum_range_succ, degenerateFubiniPoly_zero_right,
      Combinatorics.degenerateAscFactorial_def, degenerateStirlingSecond_def,
      degenerateStirlingFirst_def, Finset.prod_range_succ, Nat.stirlingSecond_succ_succ,
      Nat.signedStirlingFirst_succ_succ]; norm_num
  exact ⟨hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩

/-- Classical ($\lambda = 0$) literal counterexample to the sign factor $(-1)^j$ at $n = 2$,
$x = 0$, and $Y = 1$: the left-hand side equals $0$ while the literal right-hand side equals
$2$. -/
theorem theorem_2_11_literal_counterexample_lam_zero :
    (∑ m ∈ Finset.range 3,
        probDegDerangementSecondPoly (fun _ : Unit ↦ (1 : ℝ)) (Measure.dirac ()) 0 0 m *
          degenerateStirlingSecond (0 : ℝ) 2 m = 0) ∧
    (∑ j ∈ Finset.range 3, ∑ l ∈ Finset.range (j + 1),
        (-1 : ℝ) ^ j * ((2 : ℕ).choose j : ℝ) *
          (∫ ω, Combinatorics.degenerateAscFactorial (0 : ℝ) ((fun _ : Unit ↦ (1 : ℝ)) ω) l
            ∂(Measure.dirac ())) *
          degenerateStirlingSecond (0 : ℝ) j l * degenerateFubiniPoly (0 : ℝ) 0 (2 - j) = 2) ∧
    (∑ m ∈ Finset.range 3,
        probDegDerangementSecondPoly (fun _ : Unit ↦ (1 : ℝ)) (Measure.dirac ()) 0 0 m *
          degenerateStirlingSecond (0 : ℝ) 2 m ≠
      ∑ j ∈ Finset.range 3, ∑ l ∈ Finset.range (j + 1),
        (-1 : ℝ) ^ j * ((2 : ℕ).choose j : ℝ) *
          (∫ ω, Combinatorics.degenerateAscFactorial (0 : ℝ) ((fun _ : Unit ↦ (1 : ℝ)) ω) l
            ∂(Measure.dirac ())) *
          degenerateStirlingSecond (0 : ℝ) j l * degenerateFubiniPoly (0 : ℝ) 0 (2 - j)) := by
  have hlhs : ∑ m ∈ Finset.range 3,
      probDegDerangementSecondPoly (fun _ : Unit ↦ (1 : ℝ)) (Measure.dirac ()) 0 0 m *
        degenerateStirlingSecond (0 : ℝ) 2 m = 0 := by
    simp only [probDegDerangementSecondPoly_const_one, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add]
    simp [degDerangementSecondPoly_def, degenerateStirlingSecond_def, degenerateStirlingFirst_def,
      degenerateDescFactorial_def, Finset.sum_range_succ, Nat.stirlingSecond_succ_succ]
  have hrhs : ∑ j ∈ Finset.range 3, ∑ l ∈ Finset.range (j + 1),
      (-1 : ℝ) ^ j * ((2 : ℕ).choose j : ℝ) *
        (∫ ω, Combinatorics.degenerateAscFactorial (0 : ℝ) ((fun _ : Unit ↦ (1 : ℝ)) ω) l
          ∂(Measure.dirac ())) *
        degenerateStirlingSecond (0 : ℝ) j l * degenerateFubiniPoly (0 : ℝ) 0 (2 - j) = 2 := by
    simp [Finset.sum_range_succ, degenerateFubiniPoly_zero_right,
      Combinatorics.degenerateAscFactorial_def, degenerateStirlingSecond_def,
      degenerateStirlingFirst_def, Nat.stirlingSecond_succ_succ]
    norm_num
  exact ⟨hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩

/-- Literal counterexample to writing $d_{k, \lambda}(x)$ instead of $d_k(x)$ in the
$\Gamma(1, 1)$ moment identity at $n = 2$, $x = 0$, and $\lambda = 1$: the left-hand side equals
$3$ while the literal right-hand side equals $4$. -/
theorem theorem_2_13_literal_counterexample :
    (∫ y : ℝ, Combinatorics.degenerateAscFactorial (1 : ℝ) (0 + y) 2 ∂(gammaMeasure 1 1) = 3) ∧
    (∑ j ∈ Finset.range 3, ∑ k ∈ Finset.range (j + 1),
        ((2 : ℕ).choose j : ℝ) * (-1 : ℝ) ^ (2 - k) * (1 : ℝ) ^ (j - k) *
          (Nat.signedStirlingFirst j k : ℝ) * degenerateDescFactorial (1 : ℝ) (-1) (2 - j) *
          degDerangementPoly (1 : ℝ) 0 k = 4) ∧
    (∫ y : ℝ, Combinatorics.degenerateAscFactorial (1 : ℝ) (0 + y) 2 ∂(gammaMeasure 1 1) ≠
      ∑ j ∈ Finset.range 3, ∑ k ∈ Finset.range (j + 1),
        ((2 : ℕ).choose j : ℝ) * (-1 : ℝ) ^ (2 - k) * (1 : ℝ) ^ (j - k) *
          (Nat.signedStirlingFirst j k : ℝ) * degenerateDescFactorial (1 : ℝ) (-1) (2 - j) *
          degDerangementPoly (1 : ℝ) 0 k) := by
  have hlhs :
      ∫ y : ℝ, Combinatorics.degenerateAscFactorial (1 : ℝ) (0 + y) 2
          ∂(gammaMeasure 1 1) = 3 := by
    have heq : (fun y : ℝ ↦ Combinatorics.degenerateAscFactorial (1 : ℝ) (0 + y) 2) =
        fun y ↦ y ^ 2 + y := by
      ext y; simp [Combinatorics.degenerateAscFactorial_def, Finset.prod_range_succ]; ring
    have hpow := TauCeti.Probability.integrable_pow_gammaMeasure zero_lt_one zero_lt_one
    rw [heq, integral_add (hpow 2) (by simpa using hpow 1),
      TauCeti.Probability.integral_sq_gammaMeasure zero_lt_one zero_lt_one,
      TauCeti.Probability.integral_id_gammaMeasure zero_lt_one zero_lt_one]
    norm_num
  have hrhs : ∑ j ∈ Finset.range 3, ∑ k ∈ Finset.range (j + 1),
      ((2 : ℕ).choose j : ℝ) * (-1 : ℝ) ^ (2 - k) * (1 : ℝ) ^ (j - k) *
        (Nat.signedStirlingFirst j k : ℝ) * degenerateDescFactorial (1 : ℝ) (-1) (2 - j) *
        degDerangementPoly (1 : ℝ) 0 k = 4 := by
    simp [Finset.sum_range_succ, degDerangementPoly_def, degenerateDescFactorial_def,
      Finset.prod_range_succ]; norm_num
  exact ⟨hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩

end LiteralCounterexamples

end Papers.arxiv_2410_09394
