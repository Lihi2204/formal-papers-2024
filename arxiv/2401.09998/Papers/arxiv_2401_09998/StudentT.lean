module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze-Chun Hu, Renming Song, and Yuan Tan,
   "On the anti-concentration functions of some familiar families of distributions",
   arXiv:2401.09998 (2024-01-18), https://arxiv.org/abs/2401.09998.
   Original paper copyright (c) 2024 Ze-Chun Hu, Renming Song, and Yuan Tan, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Papers.arxiv_2401_09998.Basic
public import TauCeti.Probability.Distributions.StudentT.Basic

import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Distributions.StudentT.Cdf
import TauCeti.Probability.Distributions.StudentT.Moments

/-!
# Anti-Concentration Function of Student's t-Distributions

Explicit density/CDF formulas, symmetric interval probabilities, monotonicity thresholds, and the
anti-concentration function of the family of Student's $t$-distributions with $n \ge 3$ degrees of
freedom studied in Ze-Chun Hu, Renming Song, and Yuan Tan, *On the anti-concentration functions of
some familiar families of distributions* (`arXiv:2401.09998`, staged at
`main.tex`, dated `2024-01-18`).

## Main declarations

- `Papers.arxiv_2401_09998.studentTPDFReal_natCast_eq`,
  `Papers.arxiv_2401_09998.cdf_studentTMeasure_eq_half_add_integral`,
  `Papers.arxiv_2401_09998.cdf_studentTMeasure_eq_half_add_hypergeom`: Student's $t$ density,
  integral CDF representation, and hypergeometric power-series CDF representation on $x^2 < n$.
- `Papers.arxiv_2401_09998.antiConcProb_studentTMeasure`,
  `Papers.arxiv_2401_09998.HasLaw.antiConcProb_studentTMeasure`,
  `Papers.arxiv_2401_09998.studentTCentralProb`: standardized anti-concentration probability and
  symmetric central interval probability $J_n(y) = \mathbf{P}(|X_n| < y\sqrt{n/(n-2)})$.
- `Papers.arxiv_2401_09998.studentTThresholdSeq`, `Papers.arxiv_2401_09998.studentTThresholdIndex`:
  rational threshold sequence $(3n^2 - 14n + 16)/(2n^2 - 6n + 3)$ and cutoff index $n_0(y)$.
- `Papers.arxiv_2401_09998.studentTCentralProb_succ_succ_lt_iff`,
  `Papers.arxiv_2401_09998.studentTCentralProb_succ_succ_lt_of_sq_lt`,
  `Papers.arxiv_2401_09998.antiConcFun_studentTMeasure`,
  `Papers.arxiv_2401_09998.antiConcFun_studentT`: exact finite-maximum reduction of the Student $t$
  anti-concentration function for $0 < y < \sqrt{6}/2$.
- `Papers.arxiv_2401_09998.one_lt_mul_integral_studentT_ratio`,
  `Papers.arxiv_2401_09998.antiConcFun_studentTMeasure_of_le_one`,
  `Papers.arxiv_2401_09998.antiConcFun_studentT_of_le_one`: further reduction to $\max_{n=3,4}$ for
  $0 < y \le 1$.

## Source correspondence

- `main.tex`, Section 2.4 (`lines 215-350`):
  - Equations `(2.4-a)` and `(2.4-b)`: `studentTPDFReal_natCast_eq`,
    `cdf_studentTMeasure_eq_half_add_integral`, `cdf_studentTMeasure_eq_half_add_hypergeom`.
  - Theorem `\label{thmstu}` (`lines 230-321`): `studentTThresholdSeq`, `studentTThresholdIndex`,
    `studentTCentralProb_succ_succ_lt_iff`, `studentTCentralProb_succ_succ_lt_of_sq_lt`,
    `antiConcFun_studentTMeasure`, `antiConcFun_studentT`.
  - Remark (`lines 325-350`): `one_lt_mul_integral_studentT_ratio`,
    `antiConcFun_studentTMeasure_of_le_one`, `antiConcFun_studentT_of_le_one`.

## Scope notes

- Equation `(2.4-b)` and the intermediate hypergeometric step `(thmstu-b)`–`(thmstu-c)` in
  `main.tex` (`lines 225-274`) use the ordinary hypergeometric
  series `₂F₁(1/2, (n+1)/2; 3/2; z)`, whose power series converges on `|z| < 1` (`x^2 < n` in
  `(2.4-b)` and `y^2 < n - 2` in `(thmstu-c)`). Here `cdf_studentTMeasure_eq_half_add_hypergeom`
  carries the exact power-series domain `x ^ 2 < n` alongside the global integral CDF formula
  `cdf_studentTMeasure_eq_half_add_integral`, while `studentTCentralProb_succ_succ_lt_iff`
  (`thmstu-d`) and Theorem `\label{thmstu}` are proved directly via integration by parts for all
  `3 ≤ n` and `0 < y`.
- In the Remark (`lines 325-350`), the strict lower bound
  `n ∫_1^√(n/(n-2)) ((n+1)/(n+t^2))^((n+1)/2) dt > 1` is proved directly for all `3 ≤ n`
  (algebraically via `1 < studentTThresholdSeq n` for `6 ≤ n`, and by explicit elementary
  quadrature bounds for `n = 3, 4, 5`).

-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Nat Real Topology

namespace Papers.arxiv_2401_09998

/-! ### PDF and CDF Formulas -/

section PdfCdf

/-- The Student's t probability density function with `n > 0` degrees of freedom. -/
theorem studentTPDFReal_natCast_eq {n : ℕ} (hn : 0 < n) (x : ℝ) :
    studentTPDFReal n x =
      Real.Gamma (((n : ℝ) + 1) / 2) / (√((n : ℝ) * π) * Real.Gamma ((n : ℝ) / 2)) *
        (1 + x ^ 2 / n) ^ (-(((n : ℝ) + 1) / 2)) :=
  studentTPDFReal_of_pos (Nat.cast_pos.mpr hn) x

private lemma cdf_studentTMeasure_zero {ν : ℝ} (hν : 0 < ν) :
    cdf (studentTMeasure ν) 0 = 1 / 2 := by
  have harg : ν / (ν + (0 : ℝ) ^ 2) = 1 := by simp [hν.ne']
  rw [cdf_studentTMeasure_eq hν 0, ite_eq_right (not_lt.mpr le_rfl), harg,
    TauCeti.regularizedIncompleteBeta_eq_one_of_one_le (by positivity) (by positivity) le_rfl]
  norm_num

/-- Integral form of the Student's t cumulative distribution function centered at `1 / 2`. -/
theorem cdf_studentTMeasure_eq_half_add_integral {n : ℕ} (hn : 0 < n) (x : ℝ) :
    cdf (studentTMeasure n) x = 1 / 2 + ∫ t in (0 : ℝ)..x, studentTPDFReal n t := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hprob : IsProbabilityMeasure (studentTMeasure (n : ℝ)) :=
    isProbabilityMeasure_studentTMeasure hn_pos
  have hdef : studentTMeasure (n : ℝ) =
      volume.withDensity fun t ↦ ENNReal.ofReal (studentTPDFReal (n : ℝ) t) := by
    rw [studentTMeasure_def]
    congr 1
    funext t
    exact studentTPDF_eq_ofReal (n : ℝ) t
  have hsub := cdf_sub_cdf_eq_integral_of_eq_withDensity hdef
    (measurable_studentTPDFReal (n : ℝ)).aemeasurable
    (ae_of_all _ (studentTPDFReal_nonneg (n : ℝ))) 0 x
  rw [cdf_studentTMeasure_zero hn_pos] at hsub
  linarith

private lemma ascPochhammer_half_div_three_halves (j : ℕ) :
    (ascPochhammer ℝ j).eval (1 / 2 : ℝ) * ((ascPochhammer ℝ j).eval (3 / 2 : ℝ))⁻¹ =
      (2 * (j : ℝ) + 1)⁻¹ := by
  have hrec := ascPochhammer_eval_succ j (1 / 2 : ℝ)
  have hthree : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
  rw [hthree] at hrec
  have hpos : 0 < (ascPochhammer ℝ j).eval (1 / 2 : ℝ) := ascPochhammer_pos j (1 / 2) (by norm_num)
  have hval : (ascPochhammer ℝ j).eval (3 / 2 : ℝ) =
      (ascPochhammer ℝ j).eval (1 / 2 : ℝ) * (2 * (j : ℝ) + 1) := by
    linarith
  rw [hval, mul_inv, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

private lemma integral_one_add_sq_div_rpow_eq_hypergeom {ν : ℝ} (hν : 0 < ν) {x : ℝ}
    (hx : x ^ 2 < ν) :
    ∫ t in (0 : ℝ)..x, (1 + t ^ 2 / ν) ^ (-((ν + 1) / 2)) =
      x * ₂F₁ (1 / 2 : ℝ) ((ν + 1) / 2) (3 / 2 : ℝ) (-(x ^ 2 / ν)) := by
  set r : ℝ := (ν + 1) / 2
  have hr : 0 < r := by positivity
  have hq_lt : x ^ 2 / ν < 1 := (div_lt_one hν).mpr hx
  have hq_abs : |x ^ 2 / ν| < 1 := by
    rwa [abs_of_nonneg (div_nonneg (sq_nonneg x) hν.le)]
  have hmult_pos (j : ℕ) : 0 < Ring.multichoose r j := by
    have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer r j
    rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h
    exact pos_of_mul_pos_right (h ▸ ascPochhammer_pos j r hr) (by positivity)
  have hsum : Summable fun j : ℕ ↦ ‖Ring.multichoose r j‖ * (x ^ 2 / ν) ^ j := by
    have hs := (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := r) hq_abs).summable
    refine hs.congr fun j ↦ ?_
    rw [Real.norm_of_nonneg (hmult_pos j).le]
  have ht_sq_le {t : ℝ} (ht : t ∈ uIcc (0 : ℝ) x) : t ^ 2 ≤ x ^ 2 := by
    rcases le_total 0 x with hx0 | hx0
    · rw [uIcc_of_le hx0] at ht
      exact pow_le_pow_left₀ ht.1 ht.2 2
    · rw [uIcc_of_ge hx0] at ht
      have hneg : 0 ≤ -t ∧ -t ≤ -x := ⟨neg_nonneg.mpr ht.2, neg_le_neg ht.1⟩
      simpa only [neg_sq] using pow_le_pow_left₀ hneg.1 hneg.2 2
  have key := intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun j t ↦ Ring.multichoose r j * (-(t ^ 2 / ν)) ^ j)
    (f := fun t ↦ (1 + t ^ 2 / ν) ^ (-r)) (μ := volume) (a := 0) (b := x)
    (fun j _ ↦ ‖Ring.multichoose r j‖ * (x ^ 2 / ν) ^ j)
    (fun j ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
    (fun j ↦ ae_of_all _ fun t ht ↦ by
      have ht_le : t ^ 2 / ν ≤ x ^ 2 / ν :=
        div_le_div_of_nonneg_right (ht_sq_le (uIoc_subset_uIcc ht)) hν.le
      rw [norm_mul, norm_pow, Real.norm_eq_abs (Ring.multichoose r j),
        Real.norm_eq_abs (-(t ^ 2 / ν)), abs_neg,
        abs_of_nonneg (div_nonneg (sq_nonneg t) hν.le)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg (sq_nonneg t) hν.le) ht_le j) (abs_nonneg _))
    (ae_of_all _ fun _ _ ↦ hsum)
    intervalIntegrable_const
    (ae_of_all _ fun t ht ↦ by
      have ht_abs : |-(t ^ 2 / ν)| < 1 := by
        rw [abs_neg, abs_of_nonneg (div_nonneg (sq_nonneg t) hν.le)]
        exact (div_le_div_of_nonneg_right (ht_sq_le (uIoc_subset_uIcc ht)) hν.le).trans_lt hq_lt
      have h := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := r) ht_abs
      have h0 : 0 ≤ 1 - -(t ^ 2 / ν) := by
        have hpos : 0 ≤ t ^ 2 / ν := div_nonneg (sq_nonneg t) hν.le
        linarith
      rwa [one_div, ← Real.rpow_neg h0, sub_neg_eq_add] at h)
  rw [← key.tsum_eq, ordinaryHypergeometric_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  have hterm : (fun t : ℝ ↦ Ring.multichoose r j * (-(t ^ 2 / ν)) ^ j) =
      fun t : ℝ ↦ (Ring.multichoose r j * (-(1 / ν)) ^ j) * t ^ (2 * j) := by
    funext t
    rw [show -(t ^ 2 / ν) = -(1 / ν) * t ^ 2 by ring, mul_pow, ← pow_mul]
    ring
  have hint_pow : ∫ t in (0 : ℝ)..x, t ^ (2 * j) = x * (x ^ 2) ^ j / (2 * (j : ℝ) + 1) := by
    rw [integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, pow_succ, pow_mul]
    push_cast
    ring
  have hmc : Ring.multichoose r j = (j !⁻¹ : ℝ) * (ascPochhammer ℝ j).eval r := by
    have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer r j
    rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h
    have hfac : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    rw [← h]
    field_simp
  rw [hterm, intervalIntegral.integral_const_mul, hint_pow, smul_eq_mul,
    show -(x ^ 2 / ν) = -(1 / ν) * x ^ 2 by ring, mul_pow, hmc]
  have hpoch : (ascPochhammer ℝ j).eval (1 / 2 : ℝ) *
      ((ascPochhammer ℝ j).eval (3 / 2 : ℝ))⁻¹ = (2 * (j : ℝ) + 1)⁻¹ :=
    ascPochhammer_half_div_three_halves j
  calc (j !⁻¹ : ℝ) * (ascPochhammer ℝ j).eval r * (-(1 / ν)) ^ j *
          (x * (x ^ 2) ^ j / (2 * (j : ℝ) + 1))
      = x * ((j !⁻¹ : ℝ) * ((ascPochhammer ℝ j).eval (1 / 2 : ℝ) *
            ((ascPochhammer ℝ j).eval (3 / 2 : ℝ))⁻¹) * (ascPochhammer ℝ j).eval r *
          ((-(1 / ν)) ^ j * (x ^ 2) ^ j)) := by
          rw [hpoch]
          ring
    _ = x * ((j !⁻¹ : ℝ) * (ascPochhammer ℝ j).eval (1 / 2 : ℝ) *
          (ascPochhammer ℝ j).eval r * ((ascPochhammer ℝ j).eval (3 / 2 : ℝ))⁻¹ *
          ((-(1 / ν)) ^ j * (x ^ 2) ^ j)) := by
          ring

/-- Hypergeometric power-series formula for the Student's t cumulative distribution function when
`x ^ 2 < n`. -/
theorem cdf_studentTMeasure_eq_half_add_hypergeom {n : ℕ} (hn : 0 < n) {x : ℝ}
    (hx : x ^ 2 < n) :
    cdf (studentTMeasure n) x =
      1 / 2 +
        x * (Real.Gamma (((n : ℝ) + 1) / 2) / (√((n : ℝ) * π) * Real.Gamma ((n : ℝ) / 2))) *
          ₂F₁ (1 / 2 : ℝ) (((n : ℝ) + 1) / 2) (3 / 2 : ℝ) (-(x ^ 2 / n)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [cdf_studentTMeasure_eq_half_add_integral hn x]
  have hcongr : ∫ t in (0 : ℝ)..x, studentTPDFReal n t =
      (Real.Gamma (((n : ℝ) + 1) / 2) / (√((n : ℝ) * π) * Real.Gamma ((n : ℝ) / 2))) *
        ∫ t in (0 : ℝ)..x, (1 + t ^ 2 / n) ^ (-(((n : ℝ) + 1) / 2)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ studentTPDFReal_natCast_eq hn t
  rw [hcongr, integral_one_add_sq_div_rpow_eq_hypergeom hn_pos hx]
  ring

end PdfCdf

/-! ### Anti-Concentration Probability and Symmetric Central Interval Probability -/

section CentralProb

/-- Symmetric central interval probability
`J_n(y) = P(|X_n| < y * √(n / (n - 2)))` for Student's t distribution with `n` degrees of
freedom. -/
def studentTCentralProb (n : ℕ) (y : ℝ) : ℝ :=
  (studentTMeasure n).real
    (Ioo (-(y * √((n : ℝ) / (n - 2)))) (y * √((n : ℝ) / (n - 2))))

/-- Definitional unfolding of `Papers.arxiv_2401_09998.studentTCentralProb`. -/
theorem studentTCentralProb_def (n : ℕ) (y : ℝ) :
    studentTCentralProb n y =
      (studentTMeasure n).real
        (Ioo (-(y * √((n : ℝ) / (n - 2)))) (y * √((n : ℝ) / (n - 2)))) :=
  rfl

private lemma cdf_studentTMeasure_neg {ν : ℝ} (hν : 0 < ν) (r : ℝ) :
    cdf (studentTMeasure ν) (-r) = 1 - cdf (studentTMeasure ν) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [cdf_studentTMeasure_eq hν (-r), cdf_studentTMeasure_eq hν r,
      ite_eq_right (not_lt.mpr (neg_pos.mpr hr).le), ite_eq_left hr, neg_sq]
  · rw [neg_zero, cdf_studentTMeasure_zero hν]
    ring
  · rw [cdf_studentTMeasure_eq hν (-r), cdf_studentTMeasure_eq hν r,
      ite_eq_left (neg_lt_zero.mpr hr), ite_eq_right (not_lt.mpr hr.le), neg_sq]
    ring

/-- For `3 ≤ n`, `antiConcProb (studentTMeasure n) id y` equals `1 - studentTCentralProb n y`. -/
theorem antiConcProb_studentTMeasure_eq_one_sub_studentTCentralProb {n : ℕ} (hn : 3 ≤ n)
    (y : ℝ) :
    antiConcProb (studentTMeasure n) id y = 1 - studentTCentralProb n y := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hn2 : (2 : ℝ) < n := by exact_mod_cast (by omega : 2 < n)
  have hprob : IsProbabilityMeasure (studentTMeasure (n : ℝ)) :=
    isProbabilityMeasure_studentTMeasure hn0
  rw [antiConcProb_eq_one_sub_measureReal_Ioo (studentTMeasure (n : ℝ)) y,
    integral_id_studentTMeasure, variance_id_studentTMeasure hn2, zero_sub, zero_add,
    studentTCentralProb_def]

/-- For `3 ≤ n` and `0 ≤ y`, the standardized anti-concentration probability of Student's t law
with `n` degrees of freedom is `2 - 2 * F_n(y * √(n / (n - 2)))`. -/
theorem antiConcProb_studentTMeasure {n : ℕ} (hn : 3 ≤ n) {y : ℝ} (hy : 0 ≤ y) :
    antiConcProb (studentTMeasure n) id y =
      2 - 2 * cdf (studentTMeasure n) (y * √((n : ℝ) / (n - 2))) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hn2 : (2 : ℝ) < n := by exact_mod_cast (by omega : 2 < n)
  have hprob : IsProbabilityMeasure (studentTMeasure (n : ℝ)) :=
    isProbabilityMeasure_studentTMeasure hn0
  have hnull : NullSingletonClass (studentTMeasure (n : ℝ)) :=
    ⟨fun x ↦ studentTMeasure_absolutelyContinuous _ (measure_singleton x)⟩
  rw [antiConcProb_eq_cdf_add_one_sub_cdf (studentTMeasure (n : ℝ)) hy,
    integral_id_studentTMeasure, variance_id_studentTMeasure hn2, zero_sub, zero_add,
    cdf_studentTMeasure_neg hn0]
  ring

/-- Any random variable with a Student's t law of `n ≥ 3` degrees of freedom satisfies
`antiConcProb P X y = 2 - 2 * F_n(y * √(n / (n - 2)))` for `0 ≤ y`. -/
theorem HasLaw.antiConcProb_studentTMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {n : ℕ} (hX : HasLaw X (studentTMeasure n) P) (hn : 3 ≤ n)
    {y : ℝ} (hy : 0 ≤ y) :
    antiConcProb P X y = 2 - 2 * cdf (studentTMeasure n) (y * √((n : ℝ) / (n - 2))) := by
  rw [HasLaw.antiConcProb_eq hX y, Papers.arxiv_2401_09998.antiConcProb_studentTMeasure hn hy]

/-- Symmetric central interval probability `studentTCentralProb n y` in terms of the Student's t
CDF, for `3 ≤ n` and `0 ≤ y`. -/
theorem studentTCentralProb_eq_two_mul_cdf_sub_one {n : ℕ} (hn : 3 ≤ n) {y : ℝ} (hy : 0 ≤ y) :
    studentTCentralProb n y = 2 * cdf (studentTMeasure n) (y * √((n : ℝ) / (n - 2))) - 1 := by
  linarith [antiConcProb_studentTMeasure_eq_one_sub_studentTCentralProb hn y,
    antiConcProb_studentTMeasure hn hy]

/-- Integral representation of `studentTCentralProb n y` for `3 ≤ n` and `0 ≤ y`. -/
theorem studentTCentralProb_eq_integral {n : ℕ} (hn : 3 ≤ n) {y : ℝ} (hy : 0 ≤ y) :
    studentTCentralProb n y =
      2 * Real.Gamma (((n : ℝ) + 1) / 2) / (√π * Real.Gamma ((n : ℝ) / 2)) *
        ∫ u in (0 : ℝ)..(y / √((n : ℝ) - 2)), (1 + u ^ 2) ^ (-(((n : ℝ) + 1) / 2)) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have h1 : 0 < n := by omega
  rw [studentTCentralProb_eq_two_mul_cdf_sub_one hn hy,
    cdf_studentTMeasure_eq_half_add_integral h1]
  have hint_congr :
      ∫ t in (0 : ℝ)..(y * √((n : ℝ) / (n - 2))), studentTPDFReal n t =
        Real.Gamma (((n : ℝ) + 1) / 2) / (√((n : ℝ) * π) * Real.Gamma ((n : ℝ) / 2)) *
          ∫ t in (0 : ℝ)..(y * √((n : ℝ) / (n - 2))),
            (1 + t ^ 2 / n) ^ (-(((n : ℝ) + 1) / 2)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ studentTPDFReal_natCast_eq h1 t
  have hscale :
      √(n : ℝ) * ∫ u in (0 : ℝ)..(y / √((n : ℝ) - 2)), (1 + u ^ 2) ^ (-(((n : ℝ) + 1) / 2)) =
        ∫ t in (0 : ℝ)..(y * √((n : ℝ) / (n - 2))),
          (1 + t ^ 2 / n) ^ (-(((n : ℝ) + 1) / 2)) := by
    have hmul :
        √(n : ℝ) * ∫ u in (0 : ℝ)..(y / √((n : ℝ) - 2)),
            (1 + (√(n : ℝ) * u) ^ 2 / (n : ℝ)) ^ (-(((n : ℝ) + 1) / 2)) =
          ∫ t in (√(n : ℝ) * 0)..(√(n : ℝ) * (y / √((n : ℝ) - 2))),
            (1 + t ^ 2 / (n : ℝ)) ^ (-(((n : ℝ) + 1) / 2)) :=
      intervalIntegral.mul_integral_comp_mul_left √(n : ℝ)
        (f := fun t : ℝ ↦ (1 + t ^ 2 / (n : ℝ)) ^ (-(((n : ℝ) + 1) / 2)))
    have hlim : √(n : ℝ) * (y / √((n : ℝ) - 2)) = y * √((n : ℝ) / ((n : ℝ) - 2)) := by
      rw [Real.sqrt_div hn0.le]
      ring
    rw [mul_zero, hlim] at hmul
    rw [← hmul]
    congr 1
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt hn0.le, mul_div_cancel_left₀ _ hn0.ne']
  rw [hint_congr, ← hscale, Real.sqrt_mul hn0.le]
  have hsqrt_n : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
  have hsqrt_pi : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hG : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp
  ring

end CentralProb

/-! ### Threshold Sequence and Index `n₀(y)` -/

section Threshold

/-- Rational threshold sequence `(3n^2 - 14n + 16) / (2n^2 - 6n + 3)` governing pairwise comparison
`J_{n+2}(y) < J_n(y)` for Student's t distributions with `n ≥ 3`. -/
def studentTThresholdSeq (n : ℕ) : ℝ :=
  (3 * (n : ℝ) ^ 2 - 14 * n + 16) / (2 * (n : ℝ) ^ 2 - 6 * n + 3)

/-- Definitional unfolding of `Papers.arxiv_2401_09998.studentTThresholdSeq`. -/
theorem studentTThresholdSeq_def (n : ℕ) :
    studentTThresholdSeq n =
      (3 * (n : ℝ) ^ 2 - 14 * n + 16) / (2 * (n : ℝ) ^ 2 - 6 * n + 3) :=
  rfl

private lemma studentTThresholdSeq_denom_pos {n : ℕ} (hn : 3 ≤ n) :
    0 < 2 * (n : ℝ) ^ 2 - 6 * n + 3 := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

private lemma studentTThresholdSeq_num_pos {n : ℕ} (hn : 3 ≤ n) :
    0 < 3 * (n : ℝ) ^ 2 - 14 * n + 16 := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

/-- For `3 ≤ n`, `studentTThresholdSeq n` is positive. -/
theorem studentTThresholdSeq_pos {n : ℕ} (hn : 3 ≤ n) : 0 < studentTThresholdSeq n :=
  div_pos (studentTThresholdSeq_num_pos hn) (studentTThresholdSeq_denom_pos hn)

/-- For all `n ≥ 3`, `studentTThresholdSeq n < 3 / 2`. -/
theorem studentTThresholdSeq_lt_three_halves {n : ℕ} (hn : 3 ≤ n) :
    studentTThresholdSeq n < 3 / 2 := by
  rw [studentTThresholdSeq_def, div_lt_div_iff₀ (studentTThresholdSeq_denom_pos hn) zero_lt_two]
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

/-- `studentTThresholdSeq` is strictly increasing on `{n : ℕ | 3 ≤ n}`. -/
theorem strictMonoOn_studentTThresholdSeq :
    StrictMonoOn studentTThresholdSeq {n : ℕ | 3 ≤ n} := by
  intro m hm n hn hmn
  induction hmn with
  | refl =>
    rw [studentTThresholdSeq_def, studentTThresholdSeq_def,
      div_lt_div_iff₀ (studentTThresholdSeq_denom_pos hm)
        (studentTThresholdSeq_denom_pos (by omega))]
    push_cast
    have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith [sq_nonneg ((m : ℝ) - 3)]
  | @step k hk ih =>
    have hk3 : 3 ≤ k := hm.trans (Nat.le_of_lt hk)
    refine (ih hk3).trans ?_
    rw [studentTThresholdSeq_def, studentTThresholdSeq_def,
      div_lt_div_iff₀ (studentTThresholdSeq_denom_pos hk3)
        (studentTThresholdSeq_denom_pos (by omega))]
    push_cast
    have hk_real : (3 : ℝ) ≤ k := by exact_mod_cast hk3
    nlinarith [sq_nonneg ((k : ℝ) - 3)]

/-- As `n → ∞`, `studentTThresholdSeq n` converges to `3 / 2`. -/
theorem tendsto_studentTThresholdSeq_atTop :
    Tendsto studentTThresholdSeq atTop (𝓝 (3 / 2)) := by
  have hrew : Tendsto (fun n : ℕ ↦ (3 - 14 * (n : ℝ)⁻¹ + 16 * ((n : ℝ)⁻¹) ^ 2) /
      (2 - 6 * (n : ℝ)⁻¹ + 3 * ((n : ℝ)⁻¹) ^ 2)) atTop (𝓝 ((3 - 14 * 0 + 16 * 0 ^ 2) /
      (2 - 6 * 0 + 3 * 0 ^ 2))) := by
    refine Tendsto.div ?_ ?_ (by norm_num)
    · exact ((tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_atTop_nhds_zero_nat)).add
        (tendsto_const_nhds.mul (tendsto_inv_atTop_nhds_zero_nat.pow 2)))
    · exact ((tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_atTop_nhds_zero_nat)).add
        (tendsto_const_nhds.mul (tendsto_inv_atTop_nhds_zero_nat.pow 2)))
  norm_num at hrew
  refine hrew.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [studentTThresholdSeq_def]
  field_simp

/-- The threshold index `n₀(y) = min {n ≥ 3 | y ^ 2 < studentTThresholdSeq n}`. -/
def studentTThresholdIndex (y : ℝ) : ℕ :=
  sInf {n : ℕ | 3 ≤ n ∧ y ^ 2 < studentTThresholdSeq n}

/-- Definitional unfolding of `Papers.arxiv_2401_09998.studentTThresholdIndex`. -/
theorem studentTThresholdIndex_def (y : ℝ) :
    studentTThresholdIndex y = sInf {n : ℕ | 3 ≤ n ∧ y ^ 2 < studentTThresholdSeq n} :=
  rfl

private lemma nonempty_studentTThresholdSet {y : ℝ} (hy : y < √6 / 2) (hy0 : 0 ≤ y) :
    {n : ℕ | 3 ≤ n ∧ y ^ 2 < studentTThresholdSeq n}.Nonempty := by
  have hy_sq : y ^ 2 < 3 / 2 := by
    have h1 : y ^ 2 < (√6 / 2) ^ 2 := sq_lt_sq' (by linarith) hy
    have h2 : (√6 / 2) ^ 2 = 3 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    linarith
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (tendsto_studentTThresholdSeq_atTop.eventually (eventually_gt_nhds hy_sq))
  exact ⟨max N 3, le_max_right N 3, hN (max N 3) (le_max_left N 3)⟩

/-- When `0 ≤ y < √6 / 2`, `studentTThresholdIndex y ≥ 3` and
`y ^ 2 < studentTThresholdSeq (studentTThresholdIndex y)`. -/
theorem studentTThresholdIndex_spec {y : ℝ} (hy0 : 0 ≤ y) (hy : y < √6 / 2) :
    3 ≤ studentTThresholdIndex y ∧ y ^ 2 < studentTThresholdSeq (studentTThresholdIndex y) := by
  rw [studentTThresholdIndex_def]
  exact Nat.sInf_mem (nonempty_studentTThresholdSet hy hy0)

/-- When `0 ≤ y < √6 / 2`, `3 ≤ studentTThresholdIndex y`. -/
theorem three_le_studentTThresholdIndex {y : ℝ} (hy0 : 0 ≤ y) (hy : y < √6 / 2) :
    3 ≤ studentTThresholdIndex y :=
  (studentTThresholdIndex_spec hy0 hy).1

/-- For `0 ≤ y < √6 / 2` and every `n ≥ studentTThresholdIndex y`,
`y ^ 2 < studentTThresholdSeq n`. -/
theorem sq_lt_studentTThresholdSeq_of_le {y : ℝ} (hy0 : 0 ≤ y) (hy : y < √6 / 2)
    {n : ℕ} (hn : studentTThresholdIndex y ≤ n) :
    y ^ 2 < studentTThresholdSeq n := by
  have hspec := studentTThresholdIndex_spec hy0 hy
  exact hspec.2.trans_le (strictMonoOn_studentTThresholdSeq.monotoneOn hspec.1
    (hspec.1.trans hn) hn)

end Threshold

/-! ### Pairwise Step Comparison `J_{n+2}(y) < J_n(y)` and Theorem `thmstu` -/

section ThmStu

private lemma continuous_one_add_sq_rpow (r : ℝ) :
    Continuous (fun u : ℝ ↦ (1 + u ^ 2) ^ r) := by
  refine Continuous.rpow_const ?_ (fun u ↦ Or.inl ?_)
  · exact continuous_const.add (continuous_pow 2)
  · positivity

private lemma integral_one_add_sq_ibp (n : ℕ) (a : ℝ) :
    (n : ℝ) * ∫ u in (0 : ℝ)..a, (1 + u ^ 2) ^ (-(((n : ℝ) + 1) / 2)) =
      ((n : ℝ) + 1) * (∫ u in (0 : ℝ)..a, (1 + u ^ 2) ^ (-(((n : ℝ) + 3) / 2))) -
        a * (1 + a ^ 2) ^ (-(((n : ℝ) + 1) / 2)) := by
  let p : ℝ := -(((n : ℝ) + 1) / 2)
  let v : ℝ → ℝ := fun u ↦ (1 + u ^ 2) ^ p
  let v' : ℝ → ℝ := fun u ↦ (2 * p) * u * (1 + u ^ 2) ^ (p - 1)
  have hu : ∀ x ∈ uIcc (0 : ℝ) a, HasDerivAt (fun x : ℝ ↦ x) 1 x := fun x _ ↦ hasDerivAt_id x
  have hv : ∀ x ∈ uIcc (0 : ℝ) a, HasDerivAt v (v' x) x := by
    intro x _
    have hbase : 1 + x ^ 2 ≠ 0 := by positivity
    have hinner : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
      simpa using ((hasDerivAt_pow 2 x).const_add 1)
    convert hinner.rpow_const (Or.inl hbase) using 1
    simp only [v', p]
    ring
  have hv'_cont : Continuous v' :=
    (continuous_const.mul continuous_id).mul (continuous_one_add_sq_rpow (p - 1))
  have hv_cont : Continuous v := continuous_one_add_sq_rpow p
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    intervalIntegrable_const (hv'_cont.intervalIntegrable (μ := volume) 0 a)
  have hprod_eq : ∀ x : ℝ, x * v' x =
      -((n : ℝ) + 1) * ((1 + x ^ 2) ^ p - (1 + x ^ 2) ^ (p - 1)) := by
    intro x
    have hx_pos : 0 < 1 + x ^ 2 := by positivity
    have hpow : (1 + x ^ 2) ^ p = (1 + x ^ 2) * (1 + x ^ 2) ^ (p - 1) := by
      have hexp : p = 1 + (p - 1) := by ring
      calc (1 + x ^ 2) ^ p = (1 + x ^ 2) ^ (1 + (p - 1)) := by rw [← hexp]
        _ = (1 + x ^ 2) ^ (1 : ℝ) * (1 + x ^ 2) ^ (p - 1) := Real.rpow_add hx_pos 1 (p - 1)
        _ = (1 + x ^ 2) * (1 + x ^ 2) ^ (p - 1) := by rw [Real.rpow_one]
    dsimp only [v']
    calc x * (2 * p * x * (1 + x ^ 2) ^ (p - 1))
        = (2 * p) * (((1 + x ^ 2) - 1) * (1 + x ^ 2) ^ (p - 1)) := by ring
      _ = (2 * p) * ((1 + x ^ 2) * (1 + x ^ 2) ^ (p - 1) - (1 + x ^ 2) ^ (p - 1)) := by ring
      _ = -((n : ℝ) + 1) * ((1 + x ^ 2) ^ p - (1 + x ^ 2) ^ (p - 1)) := by
            rw [← hpow]
            dsimp only [p]
            ring
  have hsub_int :
      ∫ x in (0 : ℝ)..a, x * v' x =
        -((n : ℝ) + 1) * ((∫ x in (0 : ℝ)..a, v x) -
          ∫ x in (0 : ℝ)..a, (1 + x ^ 2) ^ (p - 1)) := by
    have hv1_cont : Continuous (fun x : ℝ ↦ (1 + x ^ 2) ^ (p - 1)) :=
      continuous_one_add_sq_rpow (p - 1)
    calc ∫ x in (0 : ℝ)..a, x * v' x
        = ∫ x in (0 : ℝ)..a, -((n : ℝ) + 1) * ((1 + x ^ 2) ^ p - (1 + x ^ 2) ^ (p - 1)) :=
          intervalIntegral.integral_congr fun x _ ↦ hprod_eq x
      _ = -((n : ℝ) + 1) * ∫ x in (0 : ℝ)..a, (v x - (1 + x ^ 2) ^ (p - 1)) := by
          rw [intervalIntegral.integral_const_mul]
      _ = -((n : ℝ) + 1) * ((∫ x in (0 : ℝ)..a, v x) -
            ∫ x in (0 : ℝ)..a, (1 + x ^ 2) ^ (p - 1)) := by
          rw [intervalIntegral.integral_sub (hv_cont.intervalIntegrable (μ := volume) 0 a)
            (hv1_cont.intervalIntegrable (μ := volume) 0 a)]
  have hp1 : p - 1 = -(((n : ℝ) + 3) / 2) := by
    dsimp only [p]
    ring
  rw [hsub_int] at hibp
  simp only [one_mul, zero_mul, sub_zero] at hibp
  have hv_def : ∫ x in (0 : ℝ)..a, v x = ∫ u in (0 : ℝ)..a, (1 + u ^ 2) ^ (-(((n : ℝ) + 1) / 2)) :=
    rfl
  have hv1_def : ∫ x in (0 : ℝ)..a, (1 + x ^ 2) ^ (p - 1) =
      ∫ u in (0 : ℝ)..a, (1 + u ^ 2) ^ (-(((n : ℝ) + 3) / 2)) := by
    simp only [hp1]
  rw [hv_def, hv1_def] at hibp
  have hva : v a = (1 + a ^ 2) ^ (-(((n : ℝ) + 1) / 2)) := rfl
  rw [hva] at hibp
  linarith [hibp]

/-- Direct integral comparison for consecutive Student's t parameters of the same parity
(`thmstu-d`), valid for all `3 ≤ n` and `0 < y` without any smallness condition on `y`. -/
theorem studentTCentralProb_succ_succ_lt_iff {n : ℕ} (hn : 3 ≤ n) {y : ℝ} (hy : 0 < y) :
    studentTCentralProb (n + 2) y < studentTCentralProb n y ↔
      1 < (n : ℝ) * ∫ t in (1 : ℝ)..√((n : ℝ) / ((n : ℝ) - 2)),
        (((n : ℝ) + y ^ 2) / ((n : ℝ) + y ^ 2 * t ^ 2)) ^ (((n : ℝ) + 1) / 2) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hG_half : Real.Gamma (((n : ℝ) + 2) / 2) = ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2) := by
    rw [show ((n : ℝ) + 2) / 2 = (n : ℝ) / 2 + 1 by ring, Real.Gamma_add_one (by positivity)]
  have hG_succ : Real.Gamma (((n : ℝ) + 3) / 2) =
      (((n : ℝ) + 1) / 2) * Real.Gamma (((n : ℝ) + 1) / 2) := by
    rw [show ((n : ℝ) + 3) / 2 = ((n : ℝ) + 1) / 2 + 1 by ring, Real.Gamma_add_one (by positivity)]
  have hJn :
      studentTCentralProb n y =
        2 * Real.Gamma (((n : ℝ) + 1) / 2) / (√π * Real.Gamma ((n : ℝ) / 2)) *
          ∫ u in (0 : ℝ)..(y / √((n : ℝ) - 2)), (1 + u ^ 2) ^ (-(((n : ℝ) + 1) / 2)) :=
    studentTCentralProb_eq_integral hn hy.le
  have hJn2 :
      studentTCentralProb (n + 2) y =
        2 * Real.Gamma (((n : ℝ) + 1) / 2) / (√π * Real.Gamma ((n : ℝ) / 2)) *
          ((((n : ℝ) + 1) / n) *
            ∫ u in (0 : ℝ)..(y / √(n : ℝ)), (1 + u ^ 2) ^ (-(((n : ℝ) + 3) / 2))) := by
    have h := studentTCentralProb_eq_integral (by omega : 3 ≤ n + 2) hy.le
    push_cast at h ⊢
    rw [h, show (n : ℝ) + 2 + 1 = (n : ℝ) + 3 by ring,
      show (n : ℝ) + 2 - 2 = (n : ℝ) by ring, hG_half, hG_succ]
    have hG1_ne : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hpi_ne : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp
  have hibp := integral_one_add_sq_ibp n (y / √(n : ℝ))
  have hJn2_ibp :
      studentTCentralProb (n + 2) y =
        2 * Real.Gamma (((n : ℝ) + 1) / 2) / (√π * Real.Gamma ((n : ℝ) / 2)) *
          ((∫ u in (0 : ℝ)..(y / √(n : ℝ)), (1 + u ^ 2) ^ (-(((n : ℝ) + 1) / 2))) +
            (y / (n * √(n : ℝ))) * (1 + (y / √(n : ℝ)) ^ 2) ^ (-(((n : ℝ) + 1) / 2))) := by
    rw [hJn2]
    congr 1
    set I1 : ℝ := ∫ u in (0 : ℝ)..(y / √(n : ℝ)), (1 + u ^ 2) ^ (-(((n : ℝ) + 1) / 2))
    set I2 : ℝ := ∫ u in (0 : ℝ)..(y / √(n : ℝ)), (1 + u ^ 2) ^ (-(((n : ℝ) + 3) / 2))
    have hibp_eq : ((n : ℝ) + 1) * I2 =
        (n : ℝ) * I1 + (y / √(n : ℝ)) * (1 + (y / √(n : ℝ)) ^ 2) ^ (-(((n : ℝ) + 1) / 2)) := by
      exact eq_add_of_sub_eq hibp.symm
    calc ((n : ℝ) + 1) / n * I2 = (((n : ℝ) + 1) * I2) / n := by ring
      _ = ((n : ℝ) * I1 + (y / √(n : ℝ)) * (1 + (y / √(n : ℝ)) ^ 2) ^ (-(((n : ℝ) + 1) / 2))) /
            n := by rw [hibp_eq]
      _ = I1 + (y / (n * √(n : ℝ))) * (1 + (y / √(n : ℝ)) ^ 2) ^ (-(((n : ℝ) + 1) / 2)) := by
            field_simp [hn0.ne']
  have hconst_pos :
      0 < 2 * Real.Gamma (((n : ℝ) + 1) / 2) / (√π * Real.Gamma ((n : ℝ) / 2)) := by
    refine div_pos ?_
      (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.Gamma_pos_of_pos (by positivity)))
    exact mul_pos two_pos (Real.Gamma_pos_of_pos (by positivity))
  have hsplit :
      ∫ u in (0 : ℝ)..(y / √((n : ℝ) - 2)), (1 + u ^ 2) ^ (-(((n : ℝ) + 1) / 2)) =
        (∫ u in (0 : ℝ)..(y / √(n : ℝ)), (1 + u ^ 2) ^ (-(((n : ℝ) + 1) / 2))) +
          ∫ u in (y / √(n : ℝ))..(y / √((n : ℝ) - 2)),
            (1 + u ^ 2) ^ (-(((n : ℝ) + 1) / 2)) := by
    have hcont : Continuous (fun u : ℝ ↦ (1 + u ^ 2) ^ (-(((n : ℝ) + 1) / 2))) :=
      continuous_one_add_sq_rpow (-(((n : ℝ) + 1) / 2))
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 (y / √(n : ℝ)))
      (hcont.intervalIntegrable (μ := volume) (y / √(n : ℝ)) (y / √((n : ℝ) - 2)))).symm
  have hbase_eq :
      1 + (y / √(n : ℝ)) ^ 2 = ((n : ℝ) + y ^ 2) / n := by
    rw [div_pow, Real.sq_sqrt hn0.le]
    field_simp
  have hpow_pos : 0 < (((n : ℝ) + y ^ 2) / n) ^ (((n : ℝ) + 1) / 2) := by positivity
  have h_rpow_eq :
      (1 + (y / √(n : ℝ)) ^ 2) ^ (-(((n : ℝ) + 1) / 2)) =
        ((((n : ℝ) + y ^ 2) / n) ^ (((n : ℝ) + 1) / 2))⁻¹ := by
    rw [hbase_eq, Real.rpow_neg (by positivity)]
  have hscale_t :
      (y / √(n : ℝ)) *
          ∫ t in (1 : ℝ)..√((n : ℝ) / ((n : ℝ) - 2)),
            (1 + (y / √(n : ℝ) * t) ^ 2) ^ (-(((n : ℝ) + 1) / 2)) =
        ∫ u in (y / √(n : ℝ))..(y / √((n : ℝ) - 2)),
          (1 + u ^ 2) ^ (-(((n : ℝ) + 1) / 2)) := by
    have hmul := intervalIntegral.mul_integral_comp_mul_left (y / √(n : ℝ))
      (f := fun u : ℝ ↦ (1 + u ^ 2) ^ (-(((n : ℝ) + 1) / 2)))
      (a := 1) (b := √((n : ℝ) / ((n : ℝ) - 2)))
    have hlim : y / √(n : ℝ) * √((n : ℝ) / ((n : ℝ) - 2)) = y / √((n : ℝ) - 2) := by
      rw [Real.sqrt_div hn0.le]
      have hsqrt_n : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
      field_simp
    simpa only [mul_one, hlim] using hmul
  have hintegrand_ratio :
      ∀ t : ℝ, ((((n : ℝ) + y ^ 2) / n) ^ (((n : ℝ) + 1) / 2)) *
          (1 + (y / √(n : ℝ) * t) ^ 2) ^ (-(((n : ℝ) + 1) / 2)) =
        (((n : ℝ) + y ^ 2) / ((n : ℝ) + y ^ 2 * t ^ 2)) ^ (((n : ℝ) + 1) / 2) := by
    intro t
    have h1 : 0 < ((n : ℝ) + y ^ 2) / n := by positivity
    have h2 : 0 < 1 + (y / √(n : ℝ) * t) ^ 2 := by positivity
    have hdiv :
        (((n : ℝ) + y ^ 2) / n) / (1 + (y / √(n : ℝ) * t) ^ 2) =
          ((n : ℝ) + y ^ 2) / ((n : ℝ) + y ^ 2 * t ^ 2) := by
      rw [mul_pow, div_pow, Real.sq_sqrt hn0.le]
      field_simp
    rw [Real.rpow_neg h2.le, ← div_eq_mul_inv, ← Real.div_rpow h1.le h2.le, hdiv]
  have hy_sqrt_pos : 0 < y / √(n : ℝ) := div_pos hy (Real.sqrt_pos.mpr hn0)
  rw [hJn2_ibp, hJn, hsplit, mul_lt_mul_iff_right₀ hconst_pos, add_lt_add_iff_left,
    h_rpow_eq, ← hscale_t]
  have hfactor :
      (n : ℝ) * ∫ t in (1 : ℝ)..√((n : ℝ) / ((n : ℝ) - 2)),
          (((n : ℝ) + y ^ 2) / ((n : ℝ) + y ^ 2 * t ^ 2)) ^ (((n : ℝ) + 1) / 2) =
        ((n : ℝ) * ((((n : ℝ) + y ^ 2) / n) ^ (((n : ℝ) + 1) / 2))) *
          ∫ t in (1 : ℝ)..√((n : ℝ) / ((n : ℝ) - 2)),
            (1 + (y / √(n : ℝ) * t) ^ 2) ^ (-(((n : ℝ) + 1) / 2)) := by
    rw [mul_assoc]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ (hintegrand_ratio t).symm
  rw [hfactor]
  have hpos_coef : 0 < (n : ℝ) * ((((n : ℝ) + y ^ 2) / n) ^ (((n : ℝ) + 1) / 2)) :=
    mul_pos hn0 hpow_pos
  have hLHS_id :
      (y / (n * √(n : ℝ))) * ((((n : ℝ) + y ^ 2) / n) ^ (((n : ℝ) + 1) / 2))⁻¹ =
        ((y / √(n : ℝ)) / ((n : ℝ) * ((((n : ℝ) + y ^ 2) / n) ^ (((n : ℝ) + 1) / 2)))) * 1 := by
    field_simp
  have hRHS_id :
      (y / √(n : ℝ)) * ∫ t in (1 : ℝ)..√((n : ℝ) / ((n : ℝ) - 2)),
          (1 + (y / √(n : ℝ) * t) ^ 2) ^ (-(((n : ℝ) + 1) / 2)) =
        ((y / √(n : ℝ)) / ((n : ℝ) * ((((n : ℝ) + y ^ 2) / n) ^ (((n : ℝ) + 1) / 2)))) *
          ((n : ℝ) * ((((n : ℝ) + y ^ 2) / n) ^ (((n : ℝ) + 1) / 2)) *
            ∫ t in (1 : ℝ)..√((n : ℝ) / ((n : ℝ) - 2)),
              (1 + (y / √(n : ℝ) * t) ^ 2) ^ (-(((n : ℝ) + 1) / 2))) := by
    field_simp [hpos_coef.ne']
  rw [hLHS_id, hRHS_id, mul_lt_mul_iff_right₀ (div_pos hy_sqrt_pos hpos_coef)]

/-- Quadratic lower bound `1 / (x - 1/2) < √((x+2)/x) - 1` (i.e. `√(1 + 2/x) - 1 > 1/x - 1/(2x^2)`
for `x = n - 2 ≥ 1`). -/
private lemma sub_one_div_sq_lt_sqrt_div_sub_one {n : ℕ} (hn : 3 ≤ n) :
    1 / ((n : ℝ) - 2) - 1 / (2 * ((n : ℝ) - 2) ^ 2) < √((n : ℝ) / ((n : ℝ) - 2)) - 1 := by
  have hx1 : (1 : ℝ) ≤ (n : ℝ) - 2 := by
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hx_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have h1 : 0 < 1 + 1 / ((n : ℝ) - 2) - 1 / (2 * ((n : ℝ) - 2) ^ 2) := by
    have hsq : 1 / (2 * ((n : ℝ) - 2) ^ 2) ≤ 1 / 2 := by
      have hge1 : 2 ≤ 2 * ((n : ℝ) - 2) ^ 2 := by nlinarith
      exact one_div_le_one_div_of_le (by norm_num) hge1
    have hpos_div : 0 < 1 / ((n : ℝ) - 2) := div_pos one_pos hx_pos
    linarith
  have hlt : 1 + 1 / ((n : ℝ) - 2) - 1 / (2 * ((n : ℝ) - 2) ^ 2) < √((n : ℝ) / ((n : ℝ) - 2)) := by
    rw [Real.lt_sqrt (by linarith)]
    rw [lt_div_iff₀ hx_pos]
    have hlhs : (1 + 1 / ((n : ℝ) - 2) - 1 / (2 * ((n : ℝ) - 2) ^ 2)) ^ 2 * ((n : ℝ) - 2) =
        (((2 * ((n : ℝ) - 2) ^ 2 + 2 * ((n : ℝ) - 2) - 1) ^ 2) / (4 * ((n : ℝ) - 2) ^ 3)) := by
      field_simp
      ring
    rw [hlhs, div_lt_iff₀ (by positivity)]
    have hdiff : (n : ℝ) * (4 * ((n : ℝ) - 2) ^ 3) -
        (2 * ((n : ℝ) - 2) ^ 2 + 2 * ((n : ℝ) - 2) - 1) ^ 2 =
        4 * ((n : ℝ) - 2) - 1 := by ring
    nlinarith
  linarith

/-- Elementary Bernoulli/quadratic lower bound for Theorem `thmstu`: if `3 ≤ n`, `0 < y`, and
`y ^ 2 < studentTThresholdSeq n`, then `studentTCentralProb (n + 2) y < studentTCentralProb n y`. -/
theorem studentTCentralProb_succ_succ_lt_of_sq_lt {n : ℕ} (hn : 3 ≤ n) {y : ℝ} (hy : 0 < y)
    (hysq : y ^ 2 < studentTThresholdSeq n) :
    studentTCentralProb (n + 2) y < studentTCentralProb n y := by
  rw [studentTCentralProb_succ_succ_lt_iff hn hy]
  have hn0 : (0 : ℝ) < n := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have h2 : (2 : ℝ) < n := by exact_mod_cast (by omega : 2 < n)
    linarith
  have hny2 : 0 < (n : ℝ) + y ^ 2 - 2 := by
    have h2 : (2 : ℝ) < n := by exact_mod_cast (by omega : 2 < n)
    have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
    linarith
  have hsqrt_gt : 1 < √((n : ℝ) / ((n : ℝ) - 2)) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by rw [one_lt_div hn2]; linarith)
  set b : ℝ := √((n : ℝ) / ((n : ℝ) - 2))
  have hmono : ∀ t ∈ Set.Icc (1 : ℝ) b,
      (((n : ℝ) + y ^ 2) * ((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) + y ^ 2 - 2))) ^
          (((n : ℝ) + 1) / 2) ≤
        (((n : ℝ) + y ^ 2) / ((n : ℝ) + y ^ 2 * t ^ 2)) ^ (((n : ℝ) + 1) / 2) := by
    intro t ht
    have htb : t ^ 2 ≤ (n : ℝ) / ((n : ℝ) - 2) := by
      calc t ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by linarith [ht.1]) ht.2 2
        _ = (n : ℝ) / ((n : ℝ) - 2) := Real.sq_sqrt (by positivity)
    have hden_pos : 0 < (n : ℝ) + y ^ 2 * t ^ 2 := by positivity
    have hden_le : (n : ℝ) + y ^ 2 * t ^ 2 ≤ (n : ℝ) * ((n : ℝ) + y ^ 2 - 2) / ((n : ℝ) - 2) := by
      have h1 : (n : ℝ) + y ^ 2 * t ^ 2 ≤ (n : ℝ) + y ^ 2 * ((n : ℝ) / ((n : ℝ) - 2)) := by
        gcongr
      calc (n : ℝ) + y ^ 2 * t ^ 2
          ≤ (n : ℝ) + y ^ 2 * ((n : ℝ) / ((n : ℝ) - 2)) := h1
        _ = (n : ℝ) * ((n : ℝ) + y ^ 2 - 2) / ((n : ℝ) - 2) := by
            field_simp
            ring
    have hfrac_le :
        ((n : ℝ) + y ^ 2) * ((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) + y ^ 2 - 2)) ≤
          ((n : ℝ) + y ^ 2) / ((n : ℝ) + y ^ 2 * t ^ 2) := by
      have hpos1 : 0 < (n : ℝ) * ((n : ℝ) + y ^ 2 - 2) := mul_pos hn0 hny2
      rw [div_le_div_iff₀ hpos1 hden_pos]
      calc ((n : ℝ) + y ^ 2) * ((n : ℝ) - 2) * ((n : ℝ) + y ^ 2 * t ^ 2)
          ≤ ((n : ℝ) + y ^ 2) * ((n : ℝ) - 2) *
              ((n : ℝ) * ((n : ℝ) + y ^ 2 - 2) / ((n : ℝ) - 2)) := by
            have hleft : 0 ≤ ((n : ℝ) + y ^ 2) * ((n : ℝ) - 2) := by positivity
            exact mul_le_mul_of_nonneg_left hden_le hleft
        _ = ((n : ℝ) + y ^ 2) * ((n : ℝ) * ((n : ℝ) + y ^ 2 - 2)) := by field_simp
    have hbase_nonneg :
        0 ≤ ((n : ℝ) + y ^ 2) * ((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) + y ^ 2 - 2)) := by
      positivity
    exact Real.rpow_le_rpow hbase_nonneg hfrac_le (by positivity)
  have hint_cont : ContinuousOn
      (fun t : ℝ ↦ (((n : ℝ) + y ^ 2) / ((n : ℝ) + y ^ 2 * t ^ 2)) ^ (((n : ℝ) + 1) / 2))
      (Set.Icc (1 : ℝ) b) := by
    refine ContinuousOn.rpow_const ?_ fun t _ ↦ Or.inl ?_
    · exact continuousOn_const.div
        (continuousOn_const.add (continuousOn_const.mul (continuousOn_pow 2)))
        fun t _ ↦ by positivity
    · positivity
  have hint_ge :
      (b - 1) *
          (((n : ℝ) + y ^ 2) * ((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) + y ^ 2 - 2))) ^
            (((n : ℝ) + 1) / 2) ≤
        ∫ t in (1 : ℝ)..b,
          (((n : ℝ) + y ^ 2) / ((n : ℝ) + y ^ 2 * t ^ 2)) ^ (((n : ℝ) + 1) / 2) := by
    have h := intervalIntegral.integral_mono_on hsqrt_gt.le
      (intervalIntegrable_const (μ := volume)) (hint_cont.intervalIntegrable_of_Icc hsqrt_gt.le)
      hmono
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using h
  have hs_ge : -1 ≤ -(2 * y ^ 2 / ((n : ℝ) * ((n : ℝ) + y ^ 2 - 2))) := by
    have hden_pos : 0 < (n : ℝ) * ((n : ℝ) + y ^ 2 - 2) := mul_pos hn0 hny2
    have h1 : 2 * y ^ 2 ≤ (n : ℝ) * ((n : ℝ) + y ^ 2 - 2) := by
      have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [sq_nonneg y]
    rw [neg_le_neg_iff]
    exact (div_le_one hden_pos).mpr h1
  have hbernoulli :
      1 - y ^ 2 * ((n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) + y ^ 2 - 2)) ≤
        (((n : ℝ) + y ^ 2) * ((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) + y ^ 2 - 2))) ^
          (((n : ℝ) + 1) / 2) := by
    have hrew :
        ((n : ℝ) + y ^ 2) * ((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) + y ^ 2 - 2)) =
          1 + -(2 * y ^ 2 / ((n : ℝ) * ((n : ℝ) + y ^ 2 - 2))) := by
      have hden_ne : (n : ℝ) * ((n : ℝ) + y ^ 2 - 2) ≠ 0 := (mul_pos hn0 hny2).ne'
      field_simp
      ring
    have hp : (1 : ℝ) ≤ ((n : ℝ) + 1) / 2 := by
      have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hb := one_add_mul_self_le_rpow_one_add hs_ge hp
    rw [← hrew] at hb
    calc 1 - y ^ 2 * ((n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) + y ^ 2 - 2))
        = 1 + ((n : ℝ) + 1) / 2 * -(2 * y ^ 2 / ((n : ℝ) * ((n : ℝ) + y ^ 2 - 2))) := by ring
      _ ≤ _ := hb
  have halg : 1 < (n : ℝ) * (1 / ((n : ℝ) - 2) - 1 / (2 * ((n : ℝ) - 2) ^ 2)) *
      (1 - y ^ 2 * ((n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) + y ^ 2 - 2))) := by
    have hden_pos : 0 < 2 * ((n : ℝ) - 2) ^ 2 * ((n : ℝ) + y ^ 2 - 2) := by positivity
    have hsimp :
        (n : ℝ) * (1 / ((n : ℝ) - 2) - 1 / (2 * ((n : ℝ) - 2) ^ 2)) *
            (1 - y ^ 2 * ((n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) + y ^ 2 - 2))) =
          (2 * (n : ℝ) - 5) * ((n : ℝ) ^ 2 - 2 * n - y ^ 2) /
            (2 * ((n : ℝ) - 2) ^ 2 * ((n : ℝ) + y ^ 2 - 2)) := by
      have h1 : (n : ℝ) ≠ 0 := hn0.ne'
      have h2 : (n : ℝ) - 2 ≠ 0 := hn2.ne'
      have h3 : (n : ℝ) + y ^ 2 - 2 ≠ 0 := hny2.ne'
      field_simp
      ring
    rw [hsimp, one_lt_div hden_pos]
    have hden_seq := studentTThresholdSeq_denom_pos hn
    rw [studentTThresholdSeq_def, lt_div_iff₀ hden_seq] at hysq
    nlinarith
  have hfactor_pos : 0 < (n : ℝ) * (1 / ((n : ℝ) - 2) - 1 / (2 * ((n : ℝ) - 2) ^ 2)) := by
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hnum : 0 < 2 * ((n : ℝ) - 2) - 1 := by linarith
    have hrewrite : (n : ℝ) * (1 / ((n : ℝ) - 2) - 1 / (2 * ((n : ℝ) - 2) ^ 2)) =
        (n : ℝ) * (2 * ((n : ℝ) - 2) - 1) / (2 * ((n : ℝ) - 2) ^ 2) := by
      field_simp
    rw [hrewrite]
    positivity
  have h1_nonneg : 0 ≤ 1 - y ^ 2 * ((n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) + y ^ 2 - 2)) := by
    nlinarith
  have hchain :
      (n : ℝ) * (1 / ((n : ℝ) - 2) - 1 / (2 * ((n : ℝ) - 2) ^ 2)) *
          (1 - y ^ 2 * ((n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) + y ^ 2 - 2))) <
        (n : ℝ) * (b - 1) *
          (((n : ℝ) + y ^ 2) * ((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) + y ^ 2 - 2))) ^
            (((n : ℝ) + 1) / 2) := by
    have hsq_lt := sub_one_div_sq_lt_sqrt_div_sub_one hn
    have hrpow_pos :
        0 < (((n : ℝ) + y ^ 2) * ((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) + y ^ 2 - 2))) ^
          (((n : ℝ) + 1) / 2) := by
      positivity
    calc (n : ℝ) * (1 / ((n : ℝ) - 2) - 1 / (2 * ((n : ℝ) - 2) ^ 2)) *
            (1 - y ^ 2 * ((n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) + y ^ 2 - 2)))
        ≤ (n : ℝ) * (1 / ((n : ℝ) - 2) - 1 / (2 * ((n : ℝ) - 2) ^ 2)) *
            (((n : ℝ) + y ^ 2) * ((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) + y ^ 2 - 2))) ^
              (((n : ℝ) + 1) / 2) :=
          mul_le_mul_of_nonneg_left hbernoulli hfactor_pos.le
      _ < (n : ℝ) * (b - 1) *
            (((n : ℝ) + y ^ 2) * ((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) + y ^ 2 - 2))) ^
              (((n : ℝ) + 1) / 2) := by
          gcongr
  calc 1 < (n : ℝ) * (b - 1) *
          (((n : ℝ) + y ^ 2) * ((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) + y ^ 2 - 2))) ^
            (((n : ℝ) + 1) / 2) := halg.trans hchain
    _ = (n : ℝ) * ((b - 1) *
          (((n : ℝ) + y ^ 2) * ((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) + y ^ 2 - 2))) ^
            (((n : ℝ) + 1) / 2)) := by ring
    _ ≤ (n : ℝ) * ∫ t in (1 : ℝ)..b,
          (((n : ℝ) + y ^ 2) / ((n : ℝ) + y ^ 2 * t ^ 2)) ^ (((n : ℝ) + 1) / 2) := by
          gcongr

private lemma studentTCentralProb_le_of_step {N : ℕ} {y : ℝ}
    (hstep : ∀ n : ℕ, N ≤ n → studentTCentralProb (n + 2) y ≤ studentTCentralProb n y) :
    ∀ n : ℕ, N ≤ n →
      studentTCentralProb n y ≤
        max (studentTCentralProb N y) (studentTCentralProb (N + 1) y) := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp
    · simp
    · have hk_lt : k < k + 2 := by omega
      have h1 : studentTCentralProb (N + (k + 2)) y ≤ studentTCentralProb (N + k) y := by
        simpa [add_assoc] using hstep (N + k) (by omega)
      exact h1.trans (ih k hk_lt (by omega))

private lemma antiConcFun_studentTMeasure_of_bound {y : ℝ} (hy : 0 ≤ y) {N : ℕ} (hN : 3 ≤ N)
    (hstep : ∀ n : ℕ, N ≤ n → studentTCentralProb (n + 2) y ≤ studentTCentralProb n y) :
    antiConcFun (fun n : {n : ℕ // 3 ≤ n} ↦ studentTMeasure n.1) (fun _ ↦ id) y =
      2 - 2 * (Finset.Icc 3 (N + 1)).sup' (Finset.nonempty_Icc.mpr (by omega))
        (fun n ↦ cdf (studentTMeasure n) (y * √((n : ℝ) / (n - 2)))) := by
  let S := Finset.Icc 3 (N + 1)
  have hS_ne : S.Nonempty := Finset.nonempty_Icc.mpr (by omega)
  have hmem (n : ℕ) (hn : 3 ≤ n) :
      studentTCentralProb n y ≤ S.sup' hS_ne (fun k ↦ studentTCentralProb k y) := by
    by_cases hle : n ≤ N + 1
    · exact Finset.le_sup' (fun k ↦ studentTCentralProb k y)
        (Finset.mem_Icc.mpr ⟨hn, hle⟩)
    · have hNn : N ≤ n := by omega
      have hmax := studentTCentralProb_le_of_step hstep n hNn
      have hN_mem : N ∈ S := Finset.mem_Icc.mpr ⟨hN, by omega⟩
      have hN1_mem : N + 1 ∈ S := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      exact hmax.trans (max_le
        (Finset.le_sup' (fun k ↦ studentTCentralProb k y) hN_mem)
        (Finset.le_sup' (fun k ↦ studentTCentralProb k y) hN1_mem))
  have hanti_eq (n : {n : ℕ // 3 ≤ n}) :
      antiConcProb (studentTMeasure n.1) id y = 1 - studentTCentralProb n.1 y :=
    antiConcProb_studentTMeasure_eq_one_sub_studentTCentralProb n.2 y
  have hinf_eq :
      antiConcFun (fun n : {n : ℕ // 3 ≤ n} ↦ studentTMeasure n.1) (fun _ ↦ id) y =
        1 - S.sup' hS_ne (fun k ↦ studentTCentralProb k y) := by
    rw [antiConcFun_def]
    simp_rw [hanti_eq]
    refine le_antisymm ?_ ?_
    · obtain ⟨k₀, hk₀_mem, hk₀_eq⟩ :=
        Finset.exists_mem_eq_sup' hS_ne (fun k ↦ studentTCentralProb k y)
      rw [hk₀_eq]
      have hk₀_ge : 3 ≤ k₀ := (Finset.mem_Icc.mp hk₀_mem).1
      have hbdd :
          BddBelow (Set.range fun n : {n : ℕ // 3 ≤ n} ↦ 1 - studentTCentralProb n.1 y) := by
        refine ⟨0, ?_⟩
        rintro x ⟨n, rfl⟩
        have hn_pos : (0 : ℝ) < n.1 := Nat.cast_pos.mpr (by omega)
        have hprob : IsProbabilityMeasure (studentTMeasure (n.1 : ℝ)) :=
          isProbabilityMeasure_studentTMeasure hn_pos
        exact sub_nonneg.mpr (by
          rw [studentTCentralProb_def]
          exact measureReal_le_one)
      exact ciInf_le hbdd ⟨k₀, hk₀_ge⟩
    · have hne : Nonempty {n : ℕ // 3 ≤ n} := ⟨⟨3, le_rfl⟩⟩
      refine le_ciInf fun n ↦ ?_
      exact sub_le_sub_left (hmem n.1 n.2) 1
  rw [hinf_eq]
  have hcongr :
      S.sup' hS_ne (fun k ↦ studentTCentralProb k y) =
        S.sup' hS_ne (fun k ↦ 2 * cdf (studentTMeasure k) (y * √((k : ℝ) / (k - 2))) - 1) := by
    refine Finset.sup'_congr hS_ne rfl fun k hk ↦ ?_
    exact studentTCentralProb_eq_two_mul_cdf_sub_one (Finset.mem_Icc.mp hk).1 hy
  have hmap_sup :
      S.sup' hS_ne (fun k ↦ 2 * cdf (studentTMeasure k) (y * √((k : ℝ) / (k - 2))) - 1) =
        2 * S.sup' hS_ne (fun k ↦ cdf (studentTMeasure k) (y * √((k : ℝ) / (k - 2)))) - 1 := by
    symm
    refine Finset.apply_sup'_eq_sup'_comp hS_ne (fun t : ℝ ↦ 2 * t - 1) fun a b ↦ ?_
    rcases le_total a b with hab | hab
    · simp [sup_eq_right.mpr hab, sup_eq_right.mpr (by linarith : 2 * a - 1 ≤ 2 * b - 1)]
    · simp [sup_eq_left.mpr hab, sup_eq_left.mpr (by linarith : 2 * b - 1 ≤ 2 * a - 1)]
  rw [hcongr, hmap_sup]
  ring

/-- **Theorem (`\label{thmstu}`)**: For `0 < y < √6 / 2`, the anti-concentration function of the
canonical family of Student's t measures with `n ≥ 3` degrees of freedom equals
`2 - 2 * max_{3 ≤ n ≤ n₀(y) + 1} F_n(y * √(n / (n - 2)))`. -/
theorem antiConcFun_studentTMeasure {y : ℝ} (hy0 : 0 < y) (hy : y < √6 / 2) :
    antiConcFun (fun n : {n : ℕ // 3 ≤ n} ↦ studentTMeasure n.1) (fun _ ↦ id) y =
      2 - 2 * (Finset.Icc 3 (studentTThresholdIndex y + 1)).sup'
        (Finset.nonempty_Icc.mpr (by
          have h := three_le_studentTThresholdIndex hy0.le hy
          omega))
        (fun n ↦ cdf (studentTMeasure n) (y * √((n : ℝ) / (n - 2)))) := by
  have hN := three_le_studentTThresholdIndex hy0.le hy
  refine antiConcFun_studentTMeasure_of_bound hy0.le hN fun n hn ↦ ?_
  have hn3 : 3 ≤ n := hN.trans hn
  have hsq : y ^ 2 < studentTThresholdSeq n := sq_lt_studentTThresholdSeq_of_le hy0.le hy hn
  exact (studentTCentralProb_succ_succ_lt_of_sq_lt hn3 hy0 hsq).le

/-- **Theorem (`\label{thmstu}`)**: For `0 < y < √6 / 2`, the anti-concentration function of any
family of Student's t random variables indexed by `{n : ℕ // 3 ≤ n}` equals
`2 - 2 * max_{3 ≤ n ≤ n₀(y) + 1} F_n(y * √(n / (n - 2)))`. -/
theorem antiConcFun_studentT {Ω : {n : ℕ // 3 ≤ n} → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → ℝ)
    (hX : ∀ n, HasLaw (X n) (studentTMeasure n.1) (P n))
    {y : ℝ} (hy0 : 0 < y) (hy : y < √6 / 2) :
    antiConcFun P X y =
      2 - 2 * (Finset.Icc 3 (studentTThresholdIndex y + 1)).sup'
        (Finset.nonempty_Icc.mpr (by
          have h := three_le_studentTThresholdIndex hy0.le hy
          omega))
        (fun n ↦ cdf (studentTMeasure n) (y * √((n : ℝ) / (n - 2)))) := by
  rw [antiConcFun_congr_law hX, antiConcFun_studentTMeasure hy0 hy]

end ThmStu

/-! ### Remark for `0 < y ≤ 1` -/

section Remark

private lemma continuous_studentT_ratio (n : ℕ) (hn : 0 < n) :
    Continuous (fun t : ℝ ↦ (((n : ℝ) + 1) / ((n : ℝ) + t ^ 2)) ^ (((n : ℝ) + 1) / 2)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine Continuous.rpow_const ?_ (fun t ↦ Or.inl ?_)
  · exact continuous_const.div (continuous_const.add (continuous_pow 2)) fun t ↦ by positivity
  · positivity

private lemma integral_studentT_ratio_lower_of_antitone {n : ℕ} (hn : 3 ≤ n) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    (b - a) * (((n : ℝ) + 1) / ((n : ℝ) + b ^ 2)) ^ (((n : ℝ) + 1) / 2) ≤
      ∫ t in a..b, (((n : ℝ) + 1) / ((n : ℝ) + t ^ 2)) ^ (((n : ℝ) + 1) / 2) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hmono : ∀ t ∈ Set.Icc a b,
      (((n : ℝ) + 1) / ((n : ℝ) + b ^ 2)) ^ (((n : ℝ) + 1) / 2) ≤
        (((n : ℝ) + 1) / ((n : ℝ) + t ^ 2)) ^ (((n : ℝ) + 1) / 2) := by
    intro t ht
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (add_le_add_right (pow_le_pow_left₀ (ha.trans ht.1) ht.2 2) _)
  have hle :
      ∫ _ in a..b, (((n : ℝ) + 1) / ((n : ℝ) + b ^ 2)) ^ (((n : ℝ) + 1) / 2) ≤
        ∫ t in a..b, (((n : ℝ) + 1) / ((n : ℝ) + t ^ 2)) ^ (((n : ℝ) + 1) / 2) :=
    intervalIntegral.integral_mono_on hab intervalIntegrable_const
      ((continuous_studentT_ratio n (by omega)).intervalIntegrable (μ := volume) a b) hmono
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using hle

private lemma one_lt_mul_integral_studentT_ratio_three :
    1 < (3 : ℝ) * ∫ t in (1 : ℝ)..√((3 : ℝ) / ((3 : ℝ) - 2)),
      (((3 : ℝ) + 1) / ((3 : ℝ) + t ^ 2)) ^ (((3 : ℝ) + 1) / 2) := by
  have hlim : √((3 : ℝ) / ((3 : ℝ) - 2)) = √3 := by norm_num
  rw [hlim]
  have h1_le : (1 : ℝ) ≤ 3 / 2 := by norm_num
  have h32_le : (3 / 2 : ℝ) ≤ √3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (a := (1 : ℝ)) (b := 3 / 2) (c := √3)
    ((continuous_studentT_ratio 3 (by omega)).intervalIntegrable (μ := volume) 1 (3 / 2))
    ((continuous_studentT_ratio 3 (by omega)).intervalIntegrable (μ := volume) (3 / 2) √3)
  have hint1 := integral_studentT_ratio_lower_of_antitone (n := 3) (by omega)
    zero_le_one h1_le
  have hint2 := integral_studentT_ratio_lower_of_antitone (n := 3) (by omega)
    (by norm_num) h32_le
  have hcast : ∀ a b : ℝ,
      ∫ t in a..b, (((3 : ℕ) + 1 : ℝ) / ((3 : ℕ) + t ^ 2)) ^ (((3 : ℕ) + 1 : ℝ) / 2) =
        ∫ t in a..b, (((3 : ℝ) + 1) / ((3 : ℝ) + t ^ 2)) ^ (((3 : ℝ) + 1) / 2) := fun a b ↦ by
    norm_num
  have h1 : (3 / 2 - 1 : ℝ) * (((3 : ℕ) + 1 : ℝ) / ((3 : ℕ) + (3 / 2 : ℝ) ^ 2)) ^
      (((3 : ℕ) + 1 : ℝ) / 2) = 128 / 441 := by norm_num
  have hsq3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : (√3 - 3 / 2) * (((3 : ℕ) + 1 : ℝ) / ((3 : ℕ) + (√3 : ℝ) ^ 2)) ^
      (((3 : ℕ) + 1 : ℝ) / 2) = (√3 - 3 / 2) * (4 / 9 : ℝ) := by
    rw [hsq3]
    norm_num
  rw [h1, hcast] at hint1
  rw [h2, hcast] at hint2
  have hsqrt3 : (313 : ℝ) / 196 < √3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsum :
      (∫ t in (1 : ℝ)..(3 / 2), (((3 : ℝ) + 1) / ((3 : ℝ) + t ^ 2)) ^ (((3 : ℝ) + 1) / 2)) +
        ∫ t in (3 / 2 : ℝ)..√3, (((3 : ℝ) + 1) / ((3 : ℝ) + t ^ 2)) ^ (((3 : ℝ) + 1) / 2) =
      ∫ t in (1 : ℝ)..√3, (((3 : ℝ) + 1) / ((3 : ℝ) + t ^ 2)) ^ (((3 : ℝ) + 1) / 2) := by
    simpa only [Nat.cast_ofNat] using hsplit
  rw [← hsum]
  linarith

private lemma one_lt_mul_integral_studentT_ratio_four :
    1 < (4 : ℝ) * ∫ t in (1 : ℝ)..√((4 : ℝ) / ((4 : ℝ) - 2)),
      (((4 : ℝ) + 1) / ((4 : ℝ) + t ^ 2)) ^ (((4 : ℝ) + 1) / 2) := by
  have hlim : √((4 : ℝ) / ((4 : ℝ) - 2)) = √2 := by norm_num
  rw [hlim]
  have h1_le : (1 : ℝ) ≤ √2 := by
    rw [Real.one_le_sqrt]
    norm_num
  have hint := integral_studentT_ratio_lower_of_antitone (n := 4) (by omega) zero_le_one h1_le
  have hint' : (√2 - 1) * (5 / 6 : ℝ) ^ (5 / 2 : ℝ) ≤
      ∫ t in (1 : ℝ)..√2, (((4 : ℝ) + 1) / ((4 : ℝ) + t ^ 2)) ^ (((4 : ℝ) + 1) / 2) := by
    simpa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), show ((4 : ℝ) + 1) / ((4 : ℝ) + 2) = 5 / 6 by
      norm_num, show ((4 : ℝ) + 1) / 2 = 5 / 2 by norm_num] using hint
  have hrpow56 : (5 / 6 : ℝ) ^ (5 / 2 : ℝ) = (25 / 216 : ℝ) * √30 := by
    have h1 : (5 / 6 : ℝ) ^ (5 / 2 : ℝ) = (5 / 6 : ℝ) ^ (2 + (1 / 2 : ℝ)) := by norm_num
    rw [h1, Real.rpow_add (by norm_num), Real.rpow_two, ← Real.sqrt_eq_rpow]
    have h2 : √(5 / 6 : ℝ) = √30 / 6 := by
      rw [show (5 / 6 : ℝ) = 30 / 6 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [h2]
    ring
  have hsqrt2 : (141 : ℝ) / 100 < √2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsqrt30 : (547 : ℝ) / 100 < √30 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hlow : (1 : ℝ) < 4 * ((√2 - 1) * (5 / 6 : ℝ) ^ (5 / 2 : ℝ)) := by
    rw [hrpow56]
    nlinarith
  exact hlow.trans_le (mul_le_mul_of_nonneg_left hint' (by norm_num))

private lemma one_lt_mul_integral_studentT_ratio_five :
    1 < (5 : ℝ) * ∫ t in (1 : ℝ)..√((5 : ℝ) / ((5 : ℝ) - 2)),
      (((5 : ℝ) + 1) / ((5 : ℝ) + t ^ 2)) ^ (((5 : ℝ) + 1) / 2) := by
  have hlim : √((5 : ℝ) / ((5 : ℝ) - 2)) = √(5 / 3) := by norm_num
  rw [hlim]
  have h1_le : (1 : ℝ) ≤ √(5 / 3) := by
    rw [Real.one_le_sqrt]
    norm_num
  have hint := integral_studentT_ratio_lower_of_antitone (n := 5) (by omega) zero_le_one h1_le
  have hint' : (√(5 / 3) - 1) * (9 / 10 : ℝ) ^ (3 : ℝ) ≤
      ∫ t in (1 : ℝ)..√(5 / 3), (((5 : ℝ) + 1) / ((5 : ℝ) + t ^ 2)) ^ (((5 : ℝ) + 1) / 2) := by
    have hsq : √(5 / 3 : ℝ) ^ 2 = 5 / 3 := Real.sq_sqrt (by norm_num)
    have h51 : (((5 : ℕ) + 1 : ℝ) / ((5 : ℕ) + (√(5 / 3 : ℝ)) ^ 2)) ^ (((5 : ℕ) + 1 : ℝ) / 2) =
        (9 / 10 : ℝ) ^ (3 : ℝ) := by
      rw [hsq]
      norm_num
    rw [← h51]
    simpa only [Nat.cast_ofNat] using hint
  have hsqrt53 : (929 : ℝ) / 729 < √(5 / 3) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hlow : (1 : ℝ) < 5 * ((√(5 / 3) - 1) * (9 / 10 : ℝ) ^ (3 : ℝ)) := by
    have hval : (9 / 10 : ℝ) ^ (3 : ℝ) = 729 / 1000 := by norm_num
    rw [hval]
    linarith
  exact hlow.trans_le (mul_le_mul_of_nonneg_left hint' (by norm_num))

/-- Integral lower bound from the Remark (`lines 325-350`), valid for all `n ≥ 3`:
`n * ∫_1^√(n/(n-2)) ((n+1)/(n+t^2))^((n+1)/2) dt > 1`. -/
theorem one_lt_mul_integral_studentT_ratio {n : ℕ} (hn : 3 ≤ n) :
    1 < (n : ℝ) * ∫ t in (1 : ℝ)..√((n : ℝ) / ((n : ℝ) - 2)),
      (((n : ℝ) + 1) / ((n : ℝ) + t ^ 2)) ^ (((n : ℝ) + 1) / 2) := by
  by_cases hn6 : 6 ≤ n
  · have hthresh : (1 : ℝ) ^ 2 < studentTThresholdSeq n := by
      rw [one_pow, studentTThresholdSeq_def, lt_div_iff₀ (studentTThresholdSeq_denom_pos hn)]
      have h6 : (6 : ℝ) ≤ n := by exact_mod_cast hn6
      nlinarith
    have hres := (studentTCentralProb_succ_succ_lt_iff hn one_pos).mp
      (studentTCentralProb_succ_succ_lt_of_sq_lt hn one_pos hthresh)
    simpa only [one_pow, one_mul] using hres
  · have hcase : n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases hcase with rfl | rfl | rfl
    · exact one_lt_mul_integral_studentT_ratio_three
    · exact one_lt_mul_integral_studentT_ratio_four
    · exact one_lt_mul_integral_studentT_ratio_five

/-- For `0 < y ≤ 1` and every `n ≥ 3`, `studentTCentralProb (n + 2) y < studentTCentralProb n y`. -/
theorem studentTCentralProb_succ_succ_lt_of_le_one {n : ℕ} (hn : 3 ≤ n) {y : ℝ}
    (hy0 : 0 < y) (hy1 : y ≤ 1) :
    studentTCentralProb (n + 2) y < studentTCentralProb n y := by
  rw [studentTCentralProb_succ_succ_lt_iff hn hy0]
  have hn0 : (0 : ℝ) < n := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have h2 : (2 : ℝ) < n := by exact_mod_cast (by omega : 2 < n)
    linarith
  have hb : (1 : ℝ) ≤ √((n : ℝ) / ((n : ℝ) - 2)) := by
    rw [Real.one_le_sqrt, one_le_div hn2]
    linarith
  have hmono : ∀ t ∈ Set.Icc (1 : ℝ) √((n : ℝ) / ((n : ℝ) - 2)),
      (((n : ℝ) + 1) / ((n : ℝ) + t ^ 2)) ^ (((n : ℝ) + 1) / 2) ≤
        (((n : ℝ) + y ^ 2) / ((n : ℝ) + y ^ 2 * t ^ 2)) ^ (((n : ℝ) + 1) / 2) := by
    intro t ht
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    have hd1 : 0 < (n : ℝ) + t ^ 2 := by positivity
    have hd2 : 0 < (n : ℝ) + y ^ 2 * t ^ 2 := by positivity
    rw [div_le_div_iff₀ hd1 hd2]
    have hy2 : y ^ 2 ≤ 1 := (sq_le_one_iff₀ hy0.le).mpr hy1
    have ht2 : 1 ≤ t ^ 2 := one_le_pow₀ ht.1
    nlinarith [mul_nonneg (sub_nonneg.mpr hy2) (sub_nonneg.mpr ht2)]
  have hcont2 : Continuous (fun t : ℝ ↦
      (((n : ℝ) + y ^ 2) / ((n : ℝ) + y ^ 2 * t ^ 2)) ^ (((n : ℝ) + 1) / 2)) := by
    refine Continuous.rpow_const ?_ (fun t ↦ Or.inl ?_)
    · exact continuous_const.div
        (continuous_const.add (continuous_const.mul (continuous_pow 2)))
        fun t ↦ by positivity
    · positivity
  have hint := intervalIntegral.integral_mono_on hb
    ((continuous_studentT_ratio n (by omega)).intervalIntegrable (μ := volume) 1 _)
    (hcont2.intervalIntegrable (μ := volume) 1 _) hmono
  calc (1 : ℝ) < (n : ℝ) * ∫ t in (1 : ℝ)..√((n : ℝ) / ((n : ℝ) - 2)),
          (((n : ℝ) + 1) / ((n : ℝ) + t ^ 2)) ^ (((n : ℝ) + 1) / 2) :=
        one_lt_mul_integral_studentT_ratio hn
    _ ≤ (n : ℝ) * ∫ t in (1 : ℝ)..√((n : ℝ) / ((n : ℝ) - 2)),
          (((n : ℝ) + y ^ 2) / ((n : ℝ) + y ^ 2 * t ^ 2)) ^ (((n : ℝ) + 1) / 2) := by
        gcongr

/-- For `0 < y ≤ 1`, the anti-concentration function of the canonical family of Student's t
measures with `n ≥ 3` degrees of freedom reduces to
`2 - 2 * max (F_3(y * √3)) (F_4(y * √2))`. -/
theorem antiConcFun_studentTMeasure_of_le_one {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    antiConcFun (fun n : {n : ℕ // 3 ≤ n} ↦ studentTMeasure n.1) (fun _ ↦ id) y =
      2 - 2 * max (cdf (studentTMeasure 3) (y * √3)) (cdf (studentTMeasure 4) (y * √2)) := by
  have hmain := antiConcFun_studentTMeasure_of_bound hy0.le (N := 3) le_rfl
    fun n hn ↦ (studentTCentralProb_succ_succ_lt_of_le_one hn hy0 hy1).le
  have hIcc : Finset.Icc (3 : ℕ) (3 + 1) = {3, 4} := by decide
  have h3 : ((3 : ℕ) : ℝ) / ((3 : ℕ) - 2) = 3 := by norm_num
  have h4 : ((4 : ℕ) : ℝ) / ((4 : ℕ) - 2) = 2 := by norm_num
  rw [hmain]
  have hsup :
      (Finset.Icc (3 : ℕ) (3 + 1)).sup' (Finset.nonempty_Icc.mpr (by omega))
          (fun n ↦ cdf (studentTMeasure n) (y * √((n : ℝ) / (n - 2)))) =
        max (cdf (studentTMeasure 3) (y * √3)) (cdf (studentTMeasure 4) (y * √2)) := by
    have hpair :
        (Finset.Icc (3 : ℕ) (3 + 1)).sup' (Finset.nonempty_Icc.mpr (by omega))
            (fun n ↦ cdf (studentTMeasure n) (y * √((n : ℝ) / (n - 2)))) =
          ({3, 4} : Finset ℕ).sup' (by decide)
            (fun n ↦ cdf (studentTMeasure n) (y * √((n : ℝ) / (n - 2)))) :=
      Finset.sup'_congr (Finset.nonempty_Icc.mpr (by omega)) hIcc fun _ _ ↦ rfl
    rw [hpair, Finset.sup'_insert (by decide), Finset.sup'_singleton, h3, h4]
    rfl
  rw [hsup]

/-- For `0 < y ≤ 1`, the anti-concentration function of any family of Student's t random variables
indexed by `{n : ℕ // 3 ≤ n}` reduces to `2 - 2 * max (F_3(y * √3)) (F_4(y * √2))`. -/
theorem antiConcFun_studentT_of_le_one {Ω : {n : ℕ // 3 ≤ n} → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → ℝ)
    (hX : ∀ n, HasLaw (X n) (studentTMeasure n.1) (P n))
    {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    antiConcFun P X y =
      2 - 2 * max (cdf (studentTMeasure 3) (y * √3)) (cdf (studentTMeasure 4) (y * √2)) := by
  rw [antiConcFun_congr_law hX, antiConcFun_studentTMeasure_of_le_one hy0 hy1]

end Remark

end Papers.arxiv_2401_09998

end
