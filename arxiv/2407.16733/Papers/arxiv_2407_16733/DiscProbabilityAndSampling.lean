module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Jacimovic, Marijan Markovic,
   "Conformally Natural Families of Probability Distributions on Hyperbolic Disc with a View on
   Geometric Deep Learning", arXiv:2407.16733 (v1), https://arxiv.org/abs/2407.16733. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Papers.arxiv_2407_16733.ConformallyNaturalFamily
public import TauCeti.MeasureTheory.Integral.PolarCoord

import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Disc Probabilities, Hypergeometric Integrals, Random Variate Generation, and the `α = 2` Subfamily

This module formalizes the second half of Section 3 (lines 232–281 and 345–410) of
`Conf-Nat.tex` (`arXiv:2407.16733v1`):
1. **Hypergeometric angular integral** (`\label{Gauss}`, Eq. 3.4, lines 241–248, Liu–Peng Lemma
   2.1): `(1 / (2 * π)) * ∫ t in 0..2 * π, 1 / ‖x - exp (t * I)‖ ^ (2 * α) = ₂F₁(α, α; 1; ‖x‖ ^ 2)`
   (`integral_inv_norm_sub_exp_rpow_eq_ordinaryHypergeometric`).
2. **Disc probability and Proposition 3.4** (`\label{prob_small}`, Eq. 3.3, lines 232–260):
   `confNatDiscProb α a b`, radial integral `confNatDiscProb_eq_radial_integral` (line 256), and
   the `s = r ^ 2` substitution. Line 258 of `Conf-Nat.tex` (`arXiv:2407.16733v1`) writes the
   upper limit of `s = r ^ 2` on `r ∈ [0, b]` as `√b` (`paperProbSmallFormula`) instead of `b ^ 2`
   (`confNatDiscProb_eq_hypergeom_integral`); both and
   `paperProbSmallFormula_eq_confNatDiscProb_rpow` are formalized via `confNatHypergeomIntegral`.
3. **Origin-centered disc probability, Corollary 3.5, and `α → ∞` limit**
   (`\label{prob_small_alpha}`, Eq. 3.5, lines 267–280): `confNatDiscProb_zero_eq`,
   `paperProbSmallFormula_zero_eq`, `confNatDiscProb_ne_paperProbSmallFormula_example` at
   `α = 2, a = 0, b = 1 / 2`, and `tendsto_confNatDiscProb_zero_atTop`.
4. **Random variate generation** (Subsection 3.1, lines 345–372): `paperSamplingRadius`
   (`paperSamplingRadius_iff`), `trueSamplingRadius` (`trueSamplingRadius_iff`,
   `volume_trueSamplingRadius_lt_eq_confNatDiscProb_zero`), `sampleConfNatZero`, `sampleConfNat`.
5. **The `α = 2` subfamily and ground state** (Subsection 3.2, Eqs. 3.6–3.7, lines 374–410):
`ordinaryHypergeometric_two_two_one`,
   `integral_two_two_one_rational`, `paperProbSmallFormula_two_eq`, `confNatDiscProb_two_eq`, and
   `confNatDensity_two_zero` (`confNatDensity_two_zero_mul_hyperbolicAreaDensity`).
-/

public section

namespace Papers.arxiv_2407_16733

open Complex Filter Function MeasureTheory Metric Polynomial Set
open scoped ComplexConjugate ENNReal Nat Real Topology

/-! ### 1. Hypergeometric Angular Integral Identity (Liu–Peng Lemma 2.1, Eq. 3.4) -/
private noncomputable abbrev negBinomCoeff (α : ℝ) (m : ℕ) : ℝ :=
  Real.Gamma (α + m) / (Real.Gamma α * (m ! : ℝ))
private theorem negBinomCoeff_nonneg {α : ℝ} (hα : 0 < α) (m : ℕ) : 0 ≤ negBinomCoeff α m :=
  div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
    (mul_nonneg (Real.Gamma_pos_of_pos hα).le (Nat.cast_nonneg _))
private theorem negBinomCoeff_sq_eq_ordinaryHypergeometricCoefficient {α : ℝ} (_hα : 0 < α)
    (m : ℕ) : negBinomCoeff α m ^ 2 = ordinaryHypergeometricCoefficient α α (1 : ℝ) m := by
  unfold negBinomCoeff ordinaryHypergeometricCoefficient
  have hpoch := Real.Gamma_add_nat_div_Gamma_eq (n := m) α
    fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  rw [ascPochhammer_eval_one, ← hpoch]; field_simp [hm_ne]
private theorem hasSum_negBinomCoeff_sq_mul_pow {α r : ℝ} (hα : 0 < α) (_hr0 : 0 ≤ r)
    (hr1 : r < 1) : HasSum (fun m : ℕ ↦ negBinomCoeff α m ^ 2 * (r ^ 2) ^ m)
      (ordinaryHypergeometric α α (1 : ℝ) (r ^ 2)) := by
  have hr2 : ‖r ^ 2‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]; nlinarith
  exact (hasSum_ordinaryHypergeometric α α (1 : ℝ) hr2).congr_fun fun m ↦ by
    rw [negBinomCoeff_sq_eq_ordinaryHypergeometricCoefficient hα m]
private theorem norm_one_sub_rpow_neg_two_mul_eq_norm_cpow_sq {α : ℝ} (hα : 0 < α) {z : ℂ}
    (hz : ‖z‖ < 1) : ‖1 - z‖ ^ (-2 * α) = ‖(1 - z) ^ (-(α : ℂ))‖ ^ 2 := by
  have h1 := Complex.hasSum_negBinom hα hz
  have h2 := Complex.hasSum_negBinom hα (z := star z) (by simpa using hz)
  have hstar : HasSum (fun m : ℕ ↦ ((negBinomCoeff α m : ℝ) : ℂ) * (star z) ^ m)
      (star ((1 - z) ^ (-(α : ℂ)))) :=
    ((Complex.conjCLE.toContinuousLinearMap).hasSum h1).congr_fun fun m ↦ by simp [negBinomCoeff]
  have hfac := Complex.norm_one_sub_rpow_neg_two_mul (a := α) hz
  rw [h2.unique hstar, show (1 - z) ^ (-(α : ℂ)) * star ((1 - z) ^ (-(α : ℂ))) =
    ((‖(1 - z) ^ (-(α : ℂ))‖ ^ 2 : ℝ) : ℂ) by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; rfl] at hfac
  exact Complex.ofReal_inj.mp hfac
private theorem integral_cos_sub_nat_mul_two_pi (m n : ℕ) :
    (∫ t in (0 : ℝ)..2 * Real.pi, Real.cos (((m : ℝ) - (n : ℝ)) * t)) =
      if m = n then 2 * Real.pi else 0 := by
  split_ifs with hmn
  · subst hmn; simp [sub_self, zero_mul, Real.cos_zero]
  · have hne : (m : ℝ) - (n : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hmn)
    rw [intervalIntegral.integral_comp_mul_left (fun t ↦ Real.cos t) hne, mul_zero,
      integral_cos, Real.sin_zero, sub_zero, smul_eq_mul]
    have hper := Real.sin_periodic.int_mul ((m : ℤ) - (n : ℤ)) 0
    rw [zero_add, Real.sin_zero] at hper
    rw [show ((m : ℝ) - (n : ℝ)) * (2 * Real.pi) =
      (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring, hper, mul_zero]
private noncomputable def negBinomTrigPartialSum (α r : ℝ) (N : ℕ) (t : ℝ) : ℂ :=
  ∑ m ∈ Finset.range N, ((negBinomCoeff α m : ℝ) : ℂ) * ((r : ℂ) * Complex.exp (t * Complex.I)) ^ m
private theorem norm_sq_negBinomTrigPartialSum (α r : ℝ) (N : ℕ) (t : ℝ) :
    ‖negBinomTrigPartialSum α r N t‖ ^ 2 = ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
      (negBinomCoeff α m * r ^ m) * (negBinomCoeff α n * r ^ n) *
        Real.cos (((m : ℝ) - (n : ℝ)) * t) := by
  have hnorm : ‖negBinomTrigPartialSum α r N t‖ ^ 2 =
      (negBinomTrigPartialSum α r N t * (starRingEnd ℂ) (negBinomTrigPartialSum α r N t)).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj, Complex.ofReal_re]
  rw [hnorm, negBinomTrigPartialSum, map_sum, Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum, Complex.re_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hexp_m : ((r : ℂ) * Complex.exp (t * Complex.I)) ^ m =
      ((r ^ m : ℝ) : ℂ) * Complex.exp (((m : ℝ) * t) * Complex.I) := by
    rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]; push_cast; ring_nf
  have hexp_n : (starRingEnd ℂ) (((r : ℂ) * Complex.exp (t * Complex.I)) ^ n) =
      ((r ^ n : ℝ) : ℂ) * Complex.exp ((-((n : ℝ) * t)) * Complex.I) := by
    rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul, map_mul, Complex.conj_ofReal,
      ← Complex.exp_conj, map_mul, map_mul, Complex.conj_natCast, Complex.conj_ofReal,
      Complex.conj_I]; push_cast; ring_nf
  rw [map_mul, hexp_m, hexp_n, Complex.conj_ofReal]
  have hexp_add : Complex.exp (((m : ℝ) * t) * Complex.I) *
      Complex.exp ((-((n : ℝ) * t)) * Complex.I) =
      Complex.exp ((((m : ℝ) - (n : ℝ)) * t) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hprod : ((negBinomCoeff α m : ℝ) : ℂ) *
        (((r ^ m : ℝ) : ℂ) * Complex.exp (((m : ℝ) * t) * Complex.I)) *
        (((negBinomCoeff α n : ℝ) : ℂ) *
          (((r ^ n : ℝ) : ℂ) * Complex.exp ((-((n : ℝ) * t)) * Complex.I))) =
      (((negBinomCoeff α m * r ^ m) * (negBinomCoeff α n * r ^ n) : ℝ) : ℂ) *
        Complex.exp ((((m : ℝ) - (n : ℝ)) * t) * Complex.I) := by
    rw [← hexp_add]; push_cast; ring
  rw [hprod, Complex.re_ofReal_mul]
  simpa using congrArg ((negBinomCoeff α m * r ^ m * (negBinomCoeff α n * r ^ n)) * ·)
    (Complex.exp_ofReal_mul_I_re (((m : ℝ) - (n : ℝ)) * t))
private theorem integral_norm_sq_negBinomTrigPartialSum (α r : ℝ) (N : ℕ) :
    (1 / (2 * Real.pi)) * (∫ t in (0 : ℝ)..2 * Real.pi, ‖negBinomTrigPartialSum α r N t‖ ^ 2) =
      ∑ m ∈ Finset.range N, negBinomCoeff α m ^ 2 * (r ^ 2) ^ m := by
  simp_rw [norm_sq_negBinomTrigPartialSum]; rw [intervalIntegral.integral_finsetSum
    (fun m _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hinner : ∀ m ∈ Finset.range N, (∫ t in (0 : ℝ)..2 * Real.pi, ∑ n ∈ Finset.range N,
      (negBinomCoeff α m * r ^ m) * (negBinomCoeff α n * r ^ n) *
        Real.cos (((m : ℝ) - (n : ℝ)) * t)) =
      (2 * Real.pi) * (negBinomCoeff α m ^ 2 * (r ^ 2) ^ m) := fun m hm ↦ by
    rw [intervalIntegral.integral_finsetSum
      (fun n _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hterm : ∀ n ∈ Finset.range N, (∫ t in (0 : ℝ)..2 * Real.pi,
        (negBinomCoeff α m * r ^ m) * (negBinomCoeff α n * r ^ n) *
          Real.cos (((m : ℝ) - (n : ℝ)) * t)) =
        if m = n then (2 * Real.pi) * (negBinomCoeff α m ^ 2 * (r ^ 2) ^ m) else 0 := fun n _ ↦ by
      rw [intervalIntegral.integral_const_mul, integral_cos_sub_nat_mul_two_pi]
      split_ifs with hmn <;> [subst hmn; skip] <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]; simp [hm]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  field_simp [hpi]
private theorem norm_sq_negBinom_sub_partialSum_le {α r : ℝ} (hα : 0 < α) (hr0 : 0 ≤ r)
    (hr1 : r < 1) (N : ℕ) (t : ℝ) : ‖‖1 - (r : ℂ) * Complex.exp (t * Complex.I)‖ ^ (-2 * α) -
        ‖negBinomTrigPartialSum α r N t‖ ^ 2‖ ≤
      2 * (1 - r) ^ (-α) * ((1 - r) ^ (-α) - ∑ m ∈ Finset.range N, negBinomCoeff α m * r ^ m) := by
  let z : ℂ := (r : ℂ) * Complex.exp (t * Complex.I)
  have hz : ‖z‖ = r := by
    dsimp only [z]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hz_lt : ‖z‖ < 1 := hz.symm ▸ hr1; have hsum_u := Real.hasSum_negBinom hα hr0 hr1
  have hu_nn : ∀ m : ℕ, 0 ≤ negBinomCoeff α m * r ^ m := fun m ↦
    mul_nonneg (negBinomCoeff_nonneg hα m) (pow_nonneg hr0 m)
  have hsum_z := Complex.hasSum_negBinom hα hz_lt
  have hnorm_term : ∀ m : ℕ, ‖((negBinomCoeff α m : ℝ) : ℂ) * z ^ m‖ =
      negBinomCoeff α m * r ^ m := fun m ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (negBinomCoeff_nonneg hα m), norm_pow, hz]
  have hdiff_le : ‖(1 - z) ^ (-(α : ℂ)) - negBinomTrigPartialSum α r N t‖ ≤
      (1 - r) ^ (-α) - ∑ m ∈ Finset.range N, negBinomCoeff α m * r ^ m := by
    rw [← hsum_z.tsum_eq, negBinomTrigPartialSum, ← hsum_z.summable.sum_add_tsum_nat_add N,
      add_sub_cancel_left, ← hsum_u.tsum_eq, ← hsum_u.summable.sum_add_tsum_nat_add N,
      add_sub_cancel_left]
    have hshift : Summable (fun m : ℕ ↦ negBinomCoeff α (m + N) * r ^ (m + N)) :=
      (summable_nat_add_iff N).mpr hsum_u.summable
    refine (norm_tsum_le_tsum_norm ?_).trans_eq (tsum_congr fun m ↦ hnorm_term (m + N))
    simpa only [hnorm_term] using hshift
  have hS_le : ‖negBinomTrigPartialSum α r N t‖ ≤ (1 - r) ^ (-α) := by
    rw [negBinomTrigPartialSum]; refine (norm_sum_le _ _).trans ?_
    simp_rw [show ((r : ℂ) * Complex.exp (t * Complex.I)) = z from rfl, hnorm_term,
      ← hsum_u.tsum_eq]
    exact hsum_u.summable.sum_le_tsum (Finset.range N) fun m _ ↦ hu_nn m
  have hf_le : ‖(1 - z) ^ (-(α : ℂ))‖ ≤ (1 - r) ^ (-α) := by
    rw [← hsum_z.tsum_eq, ← hsum_u.tsum_eq]
    refine (norm_tsum_le_tsum_norm ?_).trans_eq (tsum_congr hnorm_term)
    simpa only [hnorm_term] using hsum_u.summable
  rw [norm_one_sub_rpow_neg_two_mul_eq_norm_cpow_sq hα hz_lt, Real.norm_eq_abs, sq_sub_sq, abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
    mul_comm (‖(1 - z) ^ (-(α : ℂ))‖ + _), mul_comm (2 * (1 - r) ^ (-α))]
  exact mul_le_mul ((abs_norm_sub_norm_le _ _).trans hdiff_le) (by linarith)
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) ((norm_nonneg _).trans hdiff_le)
private theorem integral_norm_one_sub_real_mul_exp_rpow_neg_two_mul {α r : ℝ} (hα : 0 < α)
    (hr0 : 0 ≤ r) (hr1 : r < 1) : (1 / (2 * Real.pi)) * (∫ t in (0 : ℝ)..2 * Real.pi,
        ‖1 - (r : ℂ) * Complex.exp (t * Complex.I)‖ ^ (-2 * α)) =
      ordinaryHypergeometric α α (1 : ℝ) (r ^ 2) := by
  let g : ℝ → ℝ := fun t ↦ ‖1 - (r : ℂ) * Complex.exp (t * Complex.I)‖ ^ (-2 * α)
  let gN : ℕ → ℝ → ℝ := fun N t ↦ ‖negBinomTrigPartialSum α r N t‖ ^ 2
  have hg_cont : Continuous g := by
    refine Continuous.rpow_const (by fun_prop) fun t ↦ Or.inl ?_
    have h1 : ‖(r : ℂ) * Complex.exp (t * Complex.I)‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have h2 := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * Complex.exp (t * Complex.I))
    rw [norm_one, h1] at h2; linarith
  have hgN_cont : ∀ N : ℕ, Continuous (gN N) := fun N ↦ by
    dsimp only [gN, negBinomTrigPartialSum]; fun_prop
  have hsum_u := Real.hasSum_negBinom hα hr0 hr1
  have hB_tendsto : Tendsto (fun N : ℕ ↦ (2 * (1 - r) ^ (-α) *
      ((1 - r) ^ (-α) - ∑ m ∈ Finset.range N, negBinomCoeff α m * r ^ m)) * |2 * Real.pi - 0|)
      atTop (𝓝 0) := by
    have hsub : Tendsto
        (fun N : ℕ ↦ (1 - r) ^ (-α) - ∑ m ∈ Finset.range N, negBinomCoeff α m * r ^ m)
        atTop (𝓝 0) := by
      simpa only [sub_self] using
        (tendsto_const_nhds (x := (1 - r) ^ (-α))).sub hsum_u.tendsto_sum_nat
    simpa only [mul_zero, zero_mul] using
      (hsub.const_mul (2 * (1 - r) ^ (-α))).mul_const |2 * Real.pi - 0|
  have hint_tendsto : Tendsto (fun N : ℕ ↦ ∫ t in (0 : ℝ)..2 * Real.pi, gN N t)
      atTop (𝓝 (∫ t in (0 : ℝ)..2 * Real.pi, g t)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hB_tendsto
    rw [← intervalIntegral.integral_sub ((hgN_cont N).intervalIntegrable 0 (2 * Real.pi))
      (hg_cont.intervalIntegrable 0 (2 * Real.pi))]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ ?_
    rw [norm_sub_rev]; exact norm_sq_negBinom_sub_partialSum_le hα hr0 hr1 N t
  have hseries_tendsto : Tendsto
      (fun N : ℕ ↦ (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..2 * Real.pi, gN N t)
      atTop (𝓝 (ordinaryHypergeometric α α (1 : ℝ) (r ^ 2))) := by
    simp_rw [gN, integral_norm_sq_negBinomTrigPartialSum]
    exact (hasSum_negBinomCoeff_sq_mul_pow hα hr0 hr1).tendsto_sum_nat
  exact tendsto_nhds_unique (hint_tendsto.const_mul (1 / (2 * Real.pi))) hseries_tendsto
private theorem periodic_exp_mul_I (f : ℂ → ℝ) :
    Periodic (fun t : ℝ ↦ f (Complex.exp (t * Complex.I))) (2 * Real.pi) := fun t ↦ by
  dsimp only; congr 1; push_cast; rw [add_mul]; exact Complex.exp_periodic _
private theorem norm_sub_exp_mul_I_eq_norm_one_sub_norm_mul_exp (x : ℂ) (t : ℝ) :
    ‖x - Complex.exp (t * Complex.I)‖ =
      ‖1 - (‖x‖ : ℂ) * Complex.exp ((t - Complex.arg x) * Complex.I)‖ := by
  have hx_polar : (‖x‖ : ℂ) * Complex.exp (Complex.arg x * Complex.I) = x :=
    Complex.norm_mul_exp_arg_mul_I x
  have hfac : x - Complex.exp (t * Complex.I) = -Complex.exp (t * Complex.I) *
      (1 - (‖x‖ : ℂ) * Complex.exp ((Complex.arg x - t) * Complex.I)) := by
    calc x - Complex.exp (t * Complex.I)
        = (‖x‖ : ℂ) * (Complex.exp (t * Complex.I) *
            Complex.exp ((Complex.arg x - t) * Complex.I)) - Complex.exp (t * Complex.I) := by
          rw [← Complex.exp_add, show (t : ℂ) * Complex.I + (Complex.arg x - t) * Complex.I =
            Complex.arg x * Complex.I by ring, hx_polar]
      _ = -Complex.exp (t * Complex.I) *
            (1 - (‖x‖ : ℂ) * Complex.exp ((Complex.arg x - t) * Complex.I)) := by ring
  have hconj : star (1 - (‖x‖ : ℂ) * Complex.exp ((Complex.arg x - t) * Complex.I)) =
      1 - (‖x‖ : ℂ) * Complex.exp ((t - Complex.arg x) * Complex.I) := by
    rw [Complex.star_def, map_sub, map_one, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
      map_mul, map_sub, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]; ring_nf
  rw [hfac, norm_mul, norm_neg, Complex.norm_exp_ofReal_mul_I, one_mul, ← norm_star, hconj]

/-- **Angular integral representation of `₂F₁(α, α; 1; ‖x‖ ^ 2)`.** For `0 < α` and `‖x‖ < 1`, `(1 /
(2 * π)) * ∫ t in 0..2 * π, 1 / ‖x - exp (t * I)‖ ^ (2 * α) = ₂F₁(α, α; 1; ‖x‖ ^ 2)`. -/
theorem integral_inv_norm_sub_exp_rpow_eq_ordinaryHypergeometric {α : ℝ} (hα : 0 < α)
    {x : ℂ} (hx : ‖x‖ < 1) : (1 / (2 * Real.pi)) *
        (∫ t in (0 : ℝ)..2 * Real.pi, 1 / ‖x - Complex.exp (t * Complex.I)‖ ^ (2 * α)) =
      ordinaryHypergeometric α α (1 : ℝ) (‖x‖ ^ 2) := by
  let g : ℝ → ℝ := fun t ↦ 1 / ‖1 - (‖x‖ : ℂ) * Complex.exp (t * Complex.I)‖ ^ (2 * α)
  have hper : Periodic g (2 * Real.pi) :=
    periodic_exp_mul_I fun w ↦ 1 / ‖1 - (‖x‖ : ℂ) * w‖ ^ (2 * α)
  have hcongr : (∫ t in (0 : ℝ)..2 * Real.pi, 1 / ‖x - Complex.exp (t * Complex.I)‖ ^ (2 * α)) =
      ∫ t in (0 : ℝ)..2 * Real.pi, g (t - Complex.arg x) :=
    intervalIntegral.integral_congr fun t _ ↦ by
      dsimp only [g]; rw [norm_sub_exp_mul_I_eq_norm_one_sub_norm_mul_exp]; push_cast; rfl
  rw [hcongr, intervalIntegral.integral_comp_sub_right,
    show 2 * Real.pi - Complex.arg x = (0 - Complex.arg x) + 2 * Real.pi by ring,
    hper.intervalIntegral_add_eq (0 - Complex.arg x) 0, zero_add]
  have hrpow : (∫ t in (0 : ℝ)..2 * Real.pi, g t) =
      ∫ t in (0 : ℝ)..2 * Real.pi, ‖1 - (‖x‖ : ℂ) * Complex.exp (t * Complex.I)‖ ^ (-2 * α) :=
    intervalIntegral.integral_congr fun t _ ↦ by
      dsimp only [g]; rw [one_div, neg_mul, Real.rpow_neg (norm_nonneg _)]
  rw [hrpow]; exact integral_norm_one_sub_real_mul_exp_rpow_neg_two_mul hα (norm_nonneg x) hx
private theorem norm_one_sub_conj_mul_circleMap (a : ℂ) (r θ : ℝ) :
    ‖1 - starRingEnd ℂ a * circleMap 0 r θ‖ = ‖a * (r : ℂ) - Complex.exp (θ * Complex.I)‖ := by
  have h1 : star (a * (r : ℂ) - Complex.exp (θ * Complex.I)) * Complex.exp (θ * Complex.I) =
      -(1 - starRingEnd ℂ a * circleMap 0 r θ) := by
    rw [Complex.star_def, map_sub, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I, circleMap, zero_add, sub_mul, ← Complex.exp_add,
      show (θ : ℂ) * -Complex.I + (θ : ℂ) * Complex.I = 0 by ring, Complex.exp_zero]; ring
  have h2 := congrArg norm h1
  rw [norm_mul, norm_star, Complex.norm_exp_ofReal_mul_I, mul_one, norm_neg] at h2; exact h2.symm
private theorem integral_circleMap_inv_norm_one_sub_conj_mul_rpow {α : ℝ} (hα : 0 < α)
    {a : ℂ} (ha : ‖a‖ < 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∫ θ in -Real.pi..Real.pi, 1 / ‖1 - starRingEnd ℂ a * circleMap 0 r θ‖ ^ (2 * α)) =
      (2 * Real.pi) * ordinaryHypergeometric α α (1 : ℝ) (‖a‖ ^ 2 * r ^ 2) := by
  simp_rw [norm_one_sub_conj_mul_circleMap]
  have hper := (periodic_exp_mul_I fun w ↦ 1 / ‖a * (r : ℂ) - w‖ ^ (2 * α)).intervalIntegral_add_eq
    (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hper; rw [hper]
  have hx : ‖a * (r : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
    exact (mul_le_mul_of_nonneg_right ha.le hr0).trans_lt (by linarith)
  have hmain := integral_inv_norm_sub_exp_rpow_eq_ordinaryHypergeometric hα hx
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, mul_pow] at hmain
  calc (∫ θ in (0 : ℝ)..2 * Real.pi, 1 / ‖a * (r : ℂ) - Complex.exp (θ * Complex.I)‖ ^ (2 * α))
      = (2 * Real.pi) * ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..2 * Real.pi,
          1 / ‖a * (r : ℂ) - Complex.exp (θ * Complex.I)‖ ^ (2 * α)) := by
        rw [← mul_assoc, mul_one_div_cancel (by positivity : 2 * Real.pi ≠ 0), one_mul]
    _ = (2 * Real.pi) * ordinaryHypergeometric α α (1 : ℝ) (‖a‖ ^ 2 * r ^ 2) := by rw [hmain]

/-! ### 2. Disc Probability Integral and Repaired Proposition 3.4 -/

/-- The probability `ℙ(|Z| < b) = ∫ z in ball 0 b, confNatDensity α a z * hyperbolicAreaDensity z`
that a random variable `Z` distributed according to `confNatDensity α a` lies in `ball 0 b`. -/
noncomputable def confNatDiscProb (α : ℝ) (a : ℂ) (b : ℝ) : ℝ :=
  ∫ z in ball (0 : ℂ) b, confNatDensity α a z * hyperbolicAreaDensity z
/-- Defining formula for `confNatDiscProb`. -/
theorem confNatDiscProb_def (α : ℝ) (a : ℂ) (b : ℝ) : confNatDiscProb α a b =
      ∫ z in ball (0 : ℂ) b, confNatDensity α a z * hyperbolicAreaDensity z := by rfl

/-- For `1 < α`, `‖a‖ < 1`, and `b ≤ 1`, `confNatDiscProb α a b` equals the real measure
`(confNatMeasure α a (ball (0 : ℂ) b)).toReal`. -/
theorem confNatDiscProb_eq_confNatMeasure_toReal {α : ℝ} (hα : 1 < α) {a : ℂ} (ha : ‖a‖ < 1)
    {b : ℝ} (hb1 : b ≤ 1) :
    confNatDiscProb α a b = (confNatMeasure α a (ball (0 : ℂ) b)).toReal := by
  rw [confNatDiscProb_def, confNatMeasure_apply α a measurableSet_ball]
  have hEq : EqOn
      (fun z : ℂ ↦ (ball (0 : ℂ) b).indicator (fun _ ↦ (1 : ℝ≥0∞)) z *
        ENNReal.ofReal (confNatDensity α a z) * ENNReal.ofReal (hyperbolicAreaDensity z))
      ((ball (0 : ℂ) b).indicator
        (fun z : ℂ ↦ ENNReal.ofReal (confNatDensity α a z * hyperbolicAreaDensity z)))
      (ball (0 : ℂ) 1) := fun z hz ↦ by
    dsimp only
    by_cases hzb : z ∈ ball (0 : ℂ) b
    · rw [indicator_of_mem hzb, indicator_of_mem hzb, one_mul,
        ← ENNReal.ofReal_mul (confNatDensity_pos hα ha (mem_ball_zero_iff.mp hz)).le]
    · rw [indicator_of_notMem hzb, indicator_of_notMem hzb, zero_mul, zero_mul]
  rw [setLIntegral_congr_fun measurableSet_ball hEq, setLIntegral_indicator measurableSet_ball,
    inter_eq_self_of_subset_left (ball_subset_ball hb1), integral_eq_lintegral_of_nonneg_ae]
  · exact ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦
      mul_nonneg (confNatDensity_pos hα ha (lt_of_lt_of_le (mem_ball_zero_iff.mp hz) hb1)).le
        (hyperbolicAreaDensity_nonneg z)
  · fun_prop

/-- The hypergeometric integral functional `(α - 1) * (1 - ‖a‖ ^ 2) ^ α * ∫ s in 0..c, (1 - s) ^ (α
- 2) * ₂F₁(α, α; 1; ‖a‖ ^ 2 * s)`. -/
noncomputable def confNatHypergeomIntegral (α : ℝ) (a : ℂ) (c : ℝ) : ℝ :=
  (α - 1) * (1 - ‖a‖ ^ 2) ^ α *
    ∫ s in (0 : ℝ)..c, (1 - s) ^ (α - 2) * ordinaryHypergeometric α α (1 : ℝ) (‖a‖ ^ 2 * s)
/-- Defining formula for `confNatHypergeomIntegral`. -/
theorem confNatHypergeomIntegral_def (α : ℝ) (a : ℂ) (c : ℝ) :
    confNatHypergeomIntegral α a c = (α - 1) * (1 - ‖a‖ ^ 2) ^ α *
      ∫ s in (0 : ℝ)..c, (1 - s) ^ (α - 2) * ordinaryHypergeometric α α (1 : ℝ) (‖a‖ ^ 2 * s) :=
  by rfl

/-- The hypergeometric integral `confNatHypergeomIntegral α a (√b)` with upper limit `√b`. -/
noncomputable def paperProbSmallFormula (α : ℝ) (a : ℂ) (b : ℝ) : ℝ :=
  confNatHypergeomIntegral α a (Real.sqrt b)
/-- Defining formula for `paperProbSmallFormula`. -/
theorem paperProbSmallFormula_def (α : ℝ) (a : ℂ) (b : ℝ) :
    paperProbSmallFormula α a b = confNatHypergeomIntegral α a (Real.sqrt b) := by rfl
private theorem integral_ball_zero_eq_integral_annulus {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (f : ℂ → W) (b : ℝ) :
    (∫ z in ball (0 : ℂ) b, f z) = ∫ z in {z : ℂ | (0 : ℝ) ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ b}, f z := by
  have hset : {z : ℂ | (0 : ℝ) ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ b} = closedBall (0 : ℂ) b := by
    ext z; simp [Metric.mem_closedBall, dist_zero_right]
  rw [hset]; refine setIntegral_congr_set (ae_eq_set.mpr ⟨?_, ?_⟩)
  · rw [sdiff_eq_empty.mpr ball_subset_closedBall, measure_empty]
  · rw [closedBall_sdiff_ball, Measure.addHaar_sphere]
private theorem confNatDensity_mul_hyperbolicAreaDensity_eq {α : ℝ} {a z : ℂ} (hz : ‖z‖ < 1) :
    confNatDensity α a z * hyperbolicAreaDensity z =
      ((α - 1) / Real.pi) * (1 - ‖a‖ ^ 2) ^ α * (1 - ‖z‖ ^ 2) ^ (α - 2) *
        (1 / ‖1 - starRingEnd ℂ a * z‖ ^ (2 * α)) := by
  have hz_pos : 0 < 1 - ‖z‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz
  rw [confNatDensity_def, Real.div_rpow hz_pos.le (sq_nonneg _),
    ← Real.rpow_natCast ‖1 - starRingEnd ℂ a * z‖ 2, ← Real.rpow_mul (norm_nonneg _),
    show ((2 : ℕ) : ℝ) * α = 2 * α by norm_num]
  have h1 := one_sub_norm_sq_rpow_mul_hyperbolicAreaDensity hz α
  calc (α - 1) / Real.pi * (1 - ‖a‖ ^ 2) ^ α *
        ((1 - ‖z‖ ^ 2) ^ α / ‖1 - starRingEnd ℂ a * z‖ ^ (2 * α)) * hyperbolicAreaDensity z
      = (α - 1) / Real.pi * (1 - ‖a‖ ^ 2) ^ α * ((1 - ‖z‖ ^ 2) ^ α * hyperbolicAreaDensity z) *
          (1 / ‖1 - starRingEnd ℂ a * z‖ ^ (2 * α)) := by ring
    _ = (α - 1) / Real.pi * (1 - ‖a‖ ^ 2) ^ α * (1 - ‖z‖ ^ 2) ^ (α - 2) *
          (1 / ‖1 - starRingEnd ℂ a * z‖ ^ (2 * α)) := by rw [h1]

/-- **Radial integral representation of `confNatDiscProb α a b`.** For `1 < α`, `‖a‖ < 1`, and `0 ≤
b < 1`, `confNatDiscProb α a b = 2 * (α - 1) * (1 - ‖a‖ ^ 2) ^ α` `* ∫ r in 0..b, r * (1 - r ^ 2) ^
(α - 2) * ₂F₁(α, α; 1; ‖a‖ ^ 2 * r ^ 2)`. -/
theorem confNatDiscProb_eq_radial_integral {α : ℝ} (hα : 1 < α) {a : ℂ} (ha : ‖a‖ < 1)
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) : confNatDiscProb α a b = 2 * (α - 1) * (1 - ‖a‖ ^ 2) ^ α *
      ∫ r in (0 : ℝ)..b, r * (1 - r ^ 2) ^ (α - 2) *
        ordinaryHypergeometric α α (1 : ℝ) (‖a‖ ^ 2 * r ^ 2) := by
  let f : ℂ → ℝ := fun z ↦ confNatDensity α a z * hyperbolicAreaDensity z
  have hf_cont : ContinuousOn f {z : ℂ | (0 : ℝ) ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ b} := by
    refine ContinuousOn.mul ?_ ?_
    · rw [show confNatDensity α a = fun z : ℂ ↦ ((α - 1) / Real.pi) * (1 - ‖a‖ ^ 2) ^ α *
          ((1 - ‖z‖ ^ 2) / ‖1 - starRingEnd ℂ a * z‖ ^ 2) ^ α by
        ext z; exact confNatDensity_def α a z]
      refine continuousOn_const.mul (ContinuousOn.rpow_const ?_ fun _ _ ↦
        Or.inr (zero_lt_one.trans hα).le)
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz ↦ ?_
      have hzb : ‖z‖ ≤ 1 := by have h := hz.2; rw [sub_zero] at h; exact h.trans hb1.le
      exact pow_ne_zero 2
        (TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hzb ha).ne'
    · rw [show hyperbolicAreaDensity = fun z : ℂ ↦ 1 / (1 - ‖z‖ ^ 2) ^ 2 by
        ext z; exact hyperbolicAreaDensity_def z]
      refine continuousOn_const.div (by fun_prop) fun z hz ↦ ?_
      have hzb : ‖z‖ < 1 := by have h := hz.2; rw [sub_zero] at h; exact lt_of_le_of_lt h hb1
      exact pow_ne_zero 2 (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hzb).ne'
  rw [confNatDiscProb_def, integral_ball_zero_eq_integral_annulus f b,
    TauCeti.integral_annulus_eq_integral_circleMap le_rfl hb0 hf_cont]
  have hslice : ∀ r ∈ uIcc (0 : ℝ) b, r • (∫ θ in -Real.pi..Real.pi, f (circleMap 0 r θ)) =
      (2 * (α - 1) * (1 - ‖a‖ ^ 2) ^ α) * (r * (1 - r ^ 2) ^ (α - 2) *
        ordinaryHypergeometric α α (1 : ℝ) (‖a‖ ^ 2 * r ^ 2)) := fun r hr ↦ by
    rw [uIcc_of_le hb0] at hr; have hr0 : 0 ≤ r := hr.1; have hr1 : r < 1 := lt_of_le_of_lt hr.2 hb1
    have hEq : (∫ θ in -Real.pi..Real.pi, f (circleMap 0 r θ)) =
        (((α - 1) / Real.pi) * (1 - ‖a‖ ^ 2) ^ α * (1 - r ^ 2) ^ (α - 2)) *
          ∫ θ in -Real.pi..Real.pi, 1 / ‖1 - starRingEnd ℂ a * circleMap 0 r θ‖ ^ (2 * α) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hnorm : ‖circleMap 0 r θ‖ = r := by rw [norm_circleMap_zero, abs_of_nonneg hr0]
      have hz : ‖circleMap 0 r θ‖ < 1 := hnorm.symm ▸ hr1
      dsimp only [f]; rw [confNatDensity_mul_hyperbolicAreaDensity_eq hz, hnorm]
    rw [hEq, integral_circleMap_inv_norm_one_sub_conj_mul_rpow (zero_lt_one.trans hα) ha hr0 hr1,
      smul_eq_mul]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp [hpi]
  rw [intervalIntegral.integral_congr hslice, intervalIntegral.integral_const_mul]

/-- **Hypergeometric integral representation of `confNatDiscProb α a b` (functional form).** Under
the substitution `s = r ^ 2` on `[0, b]`, the radial integral equals `confNatHypergeomIntegral α a
(b ^ 2)` with upper limit `b ^ 2`. -/
theorem confNatDiscProb_eq_confNatHypergeomIntegral {α : ℝ} (hα : 1 < α) {a : ℂ} (ha : ‖a‖ < 1)
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    confNatDiscProb α a b = confNatHypergeomIntegral α a (b ^ 2) := by
  rw [confNatDiscProb_eq_radial_integral hα ha hb0 hb1, confNatHypergeomIntegral_def]
  let g : ℝ → ℝ := fun s ↦ (1 - s) ^ (α - 2) * ordinaryHypergeometric α α (1 : ℝ) (‖a‖ ^ 2 * s)
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0 : ℝ)) (b := b) (f := fun r : ℝ ↦ r ^ 2) (f' := fun r : ℝ ↦ 2 * r) (g := g)
    (continuous_pow 2).continuousOn (fun r _ ↦ by simpa using hasDerivAt_pow 2 r)
    (fun r hr ↦ by rw [min_eq_left hb0] at hr; linarith [hr.1])
  rw [zero_pow two_ne_zero, show (∫ r in (0 : ℝ)..b, (g ∘ fun r : ℝ ↦ r ^ 2) r * (2 * r)) =
      2 * ∫ r in (0 : ℝ)..b,
        r * (1 - r ^ 2) ^ (α - 2) * ordinaryHypergeometric α α (1 : ℝ) (‖a‖ ^ 2 * r ^ 2) by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun r _ ↦ by dsimp only [g, Function.comp_apply]; ring]
    at hsub
  calc 2 * (α - 1) * (1 - ‖a‖ ^ 2) ^ α * ∫ r in (0 : ℝ)..b,
        r * (1 - r ^ 2) ^ (α - 2) * ordinaryHypergeometric α α (1 : ℝ) (‖a‖ ^ 2 * r ^ 2)
      = (α - 1) * (1 - ‖a‖ ^ 2) ^ α * (2 * ∫ r in (0 : ℝ)..b,
          r * (1 - r ^ 2) ^ (α - 2) * ordinaryHypergeometric α α (1 : ℝ) (‖a‖ ^ 2 * r ^ 2)) := by
        ring
    _ = (α - 1) * (1 - ‖a‖ ^ 2) ^ α * ∫ s in (0 : ℝ)..b ^ 2, g s := by rw [hsub]

/-- **Hypergeometric integral representation of `confNatDiscProb α a b` (expanded form).** For `1 <
α`, `‖a‖ < 1`, and `0 ≤ b < 1`, `confNatDiscProb α a b = (α - 1) * (1 - ‖a‖ ^ 2) ^ α` `* ∫ s in 0..b
^ 2, (1 - s) ^ (α - 2) * ₂F₁(α, α; 1; ‖a‖ ^ 2 * s)`. -/
theorem confNatDiscProb_eq_hypergeom_integral {α : ℝ} (hα : 1 < α) {a : ℂ} (ha : ‖a‖ < 1)
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    confNatDiscProb α a b = (α - 1) * (1 - ‖a‖ ^ 2) ^ α * ∫ s in (0 : ℝ)..b ^ 2,
        (1 - s) ^ (α - 2) * ordinaryHypergeometric α α (1 : ℝ) (‖a‖ ^ 2 * s) :=
  confNatDiscProb_eq_confNatHypergeomIntegral hα ha hb0 hb1

/-- **Exponent relationship between `paperProbSmallFormula` (`√b` upper limit) and `confNatDiscProb`
(`b ^ 2` upper limit).** For `1 < α`, `‖a‖ < 1`, and `0 ≤ b < 1`, `paperProbSmallFormula α a b =
confNatDiscProb α a (b ^ (1 / 4))` and `confNatDiscProb α a b = paperProbSmallFormula α a (b ^ 4)`.
-/
theorem paperProbSmallFormula_eq_confNatDiscProb_rpow {α : ℝ} (hα : 1 < α) {a : ℂ} (ha : ‖a‖ < 1)
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    paperProbSmallFormula α a b = confNatDiscProb α a (b ^ (1 / 4 : ℝ)) ∧
      confNatDiscProb α a b = paperProbSmallFormula α a (b ^ 4) := by
  have hb4_nonneg : 0 ≤ b ^ (1 / 4 : ℝ) := Real.rpow_nonneg hb0 _
  have hb4_lt : b ^ (1 / 4 : ℝ) < 1 := Real.rpow_lt_one hb0 hb1 (by norm_num)
  constructor
  · rw [confNatDiscProb_eq_confNatHypergeomIntegral hα ha hb4_nonneg hb4_lt,
      paperProbSmallFormula_def, Real.sqrt_eq_rpow, ← Real.rpow_natCast (b ^ (1 / 4 : ℝ)) 2,
      ← Real.rpow_mul hb0]; norm_num
  · rw [confNatDiscProb_eq_confNatHypergeomIntegral hα ha hb0 hb1, paperProbSmallFormula_def,
      show b ^ 4 = (b ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg b)]

/-! ### 3. Origin-Centered Disc Probability (Corollary 3.5), Counterexample, and `α → ∞` Limit -/

/-- At `a = 0`, `confNatDensity α 0 z = ((α - 1) / π) * (1 - ‖z‖ ^ 2) ^ α`. -/
@[simp]
theorem confNatDensity_zero_left (α : ℝ) (z : ℂ) :
    confNatDensity α 0 z = ((α - 1) / Real.pi) * (1 - ‖z‖ ^ 2) ^ α := by simp [confNatDensity_def]
/-- At `a = 0`, `confNatHypergeomIntegral α 0 c = 1 - (1 - c) ^ (α - 1)` for `1 < α` and `c ∈ [0,
1]`. -/
theorem confNatHypergeomIntegral_zero_eq {α : ℝ} (hα : 1 < α) {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) : confNatHypergeomIntegral α 0 c = 1 - (1 - c) ^ (α - 1) := by
  rw [confNatHypergeomIntegral_def]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    Real.one_rpow, mul_one, zero_mul, ordinaryHypergeometric_zero]
  have hα1 : α - 1 ≠ 0 := (sub_pos.mpr hα).ne'
  have hcont : ContinuousOn (fun s : ℝ ↦ -(1 - s) ^ (α - 1) / (α - 1)) (Icc 0 c) :=
    (Continuous.div_const (Continuous.neg ((continuous_const.sub continuous_id).rpow_const
      fun _ ↦ Or.inr (sub_pos.mpr hα).le)) _).continuousOn
  have hderiv : ∀ s ∈ Ioo 0 c,
      HasDerivAt (fun x : ℝ ↦ -(1 - x) ^ (α - 1) / (α - 1)) ((1 - s) ^ (α - 2)) s := fun s hs ↦ by
    have h1s : 0 < 1 - s := by linarith [hs.2]
    have hd_inner : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub (1 : ℝ)
    convert ((hd_inner.rpow_const (p := α - 1) (Or.inl h1s.ne')).neg).div_const (α - 1) using 1
    rw [show α - 1 - 1 = α - 2 by ring]; field_simp [hα1]
  have hftc := TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg
    hc0 hcont hderiv (fun s hs ↦ Real.rpow_nonneg (by linarith [hs.2]) _)
  rw [hftc, sub_zero, Real.one_rpow]; field_simp [hα1]; ring
/-- **Closed-form disc probability centered at the origin (`a = 0`).** For `1 < α` and `0 ≤ b < 1`,
`confNatDiscProb α 0 b = 1 - (1 - b ^ 2) ^ (α - 1)`. -/
theorem confNatDiscProb_zero_eq {α : ℝ} (hα : 1 < α) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    confNatDiscProb α 0 b = 1 - (1 - b ^ 2) ^ (α - 1) := by
  rw [confNatDiscProb_eq_confNatHypergeomIntegral hα (by simp) hb0 hb1]
  exact confNatHypergeomIntegral_zero_eq hα (sq_nonneg b) (by nlinarith)
/-- **Evaluation of `paperProbSmallFormula` at `a = 0`.** For `1 < α` and `b ≤ 1`,
`paperProbSmallFormula α 0 b = 1 - (1 - √b) ^ (α - 1)`. -/
theorem paperProbSmallFormula_zero_eq {α : ℝ} (hα : 1 < α) {b : ℝ} (hb1 : b ≤ 1) :
    paperProbSmallFormula α 0 b = 1 - (1 - Real.sqrt b) ^ (α - 1) := by
  rw [paperProbSmallFormula_def]
  exact confNatHypergeomIntegral_zero_eq hα (Real.sqrt_nonneg b) (Real.sqrt_le_one.mpr hb1)
/-- At `α = 2`, `a = 0`, `b = 1 / 2`, the true disc probability is `1 / 4`. -/
theorem confNatDiscProb_two_zero_half : confNatDiscProb 2 0 (1 / 2) = 1 / 4 := by
  rw [confNatDiscProb_zero_eq one_lt_two (by norm_num) (by norm_num)]; norm_num
/-- At `α = 2`, `a = 0`, `b = 1 / 2`, the `√b` upper-limit formula evaluates to `√(1 / 2)`. -/
theorem paperProbSmallFormula_two_zero_half :
    paperProbSmallFormula 2 0 (1 / 2) = Real.sqrt (1 / 2) := by
  rw [paperProbSmallFormula_zero_eq one_lt_two (by norm_num)]; norm_num
/-- **Counterexample witness at `α = 2, a = 0, b = 1 / 2` distinguishing `confNatDiscProb` from
`paperProbSmallFormula`.** All standing hypotheses `1 < α`, `‖a‖ < 1`, and `0 < b < 1` hold, while
`confNatDiscProb 2 0 (1 / 2) = 1 / 4 ≠ √(1 / 2) = paperProbSmallFormula 2 0 (1 / 2)`. -/
theorem confNatDiscProb_ne_paperProbSmallFormula_example :
    confNatDiscProb 2 0 (1 / 2) ≠ paperProbSmallFormula 2 0 (1 / 2) := by
  rw [confNatDiscProb_two_zero_half, paperProbSmallFormula_two_zero_half]; intro h
  have hsq := congrArg (fun x : ℝ ↦ x ^ 2) h
  rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq
/-- **Concentration limit at the origin as `α → ∞`.** For every radius `0 < b < 1`, the disc
probability `confNatDiscProb α 0 b = 1 - (1 - b ^ 2) ^ (α - 1)` converges to `1` as `α → ∞`. -/
theorem tendsto_confNatDiscProb_zero_atTop {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    Tendsto (fun α : ℝ ↦ confNatDiscProb α 0 b) atTop (𝓝 1) := by
  let q : ℝ := 1 - b ^ 2
  have hq0 : 0 < q := by dsimp only [q]; nlinarith
  have hq1 : q < 1 := by dsimp only [q]; nlinarith
  have hq_tendsto : Tendsto (fun α : ℝ ↦ q ^ (α - 1)) atTop (𝓝 0) := by
    rw [show (fun α : ℝ ↦ q ^ (α - 1)) = fun α : ℝ ↦ Real.exp (Real.log q * (α - 1)) by
      ext α; rw [Real.rpow_def_of_pos hq0]]
    exact Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (Real.log_neg hq0 hq1)
      (tendsto_atTop_add_const_right atTop (-1) tendsto_id))
  have hlim : Tendsto (fun α : ℝ ↦ 1 - q ^ (α - 1)) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hq_tendsto
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
  exact (confNatDiscProb_zero_eq hα hb0.le hb1).symm

/-! ### 4. Subsection 3.1: Random Variate Generation in the Hyperbolic Disc -/
/-- The radial inverse formula `(1 - (1 - u₂) ^ (1 / (α - 1))) ^ 2` obtained by solving `1 - (1 -
√ρ) ^ (α - 1) = u₂` for `ρ`. -/
noncomputable def paperSamplingRadius (α u₂ : ℝ) : ℝ := (1 - (1 - u₂) ^ (1 / (α - 1))) ^ 2
/-- Defining formula for `paperSamplingRadius`. -/
theorem paperSamplingRadius_def (α u₂ : ℝ) :
    paperSamplingRadius α u₂ = (1 - (1 - u₂) ^ (1 / (α - 1))) ^ 2 := by rfl
/-- For `1 < α`, `0 ≤ ρ ≤ 1`, and `0 ≤ u₂ < 1`, `1 - (1 - √ρ) ^ (α - 1) = u₂` holds iff `ρ =
paperSamplingRadius α u₂`. -/
theorem paperSamplingRadius_iff {α ρ u₂ : ℝ} (hα : 1 < α) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hu0 : 0 ≤ u₂) (hu1 : u₂ < 1) :
    1 - (1 - Real.sqrt ρ) ^ (α - 1) = u₂ ↔ ρ = paperSamplingRadius α u₂ := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα; have h1u : 0 < 1 - u₂ := sub_pos.mpr hu1
  have h1ρ : 0 ≤ 1 - Real.sqrt ρ := sub_nonneg.mpr (Real.sqrt_le_one.mpr hρ1)
  have hrpow_le : (1 - u₂) ^ (1 / (α - 1)) ≤ 1 :=
    Real.rpow_le_one h1u.le (by linarith) (by positivity)
  rw [paperSamplingRadius_def]; constructor
  · intro h
    have hinv := congrArg (fun x : ℝ ↦ x ^ (1 / (α - 1)))
      (show (1 - Real.sqrt ρ) ^ (α - 1) = 1 - u₂ by linarith)
    rw [← Real.rpow_mul h1ρ, mul_one_div_cancel hα1.ne', Real.rpow_one] at hinv
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2)
      (show Real.sqrt ρ = 1 - (1 - u₂) ^ (1 / (α - 1)) by linarith)
    rwa [Real.sq_sqrt hρ0] at hsq
  · intro h
    have hsqrt : Real.sqrt ρ = 1 - (1 - u₂) ^ (1 / (α - 1)) := by
      rw [h, Real.sqrt_sq (sub_nonneg.mpr hrpow_le)]
    rw [show 1 - Real.sqrt ρ = (1 - u₂) ^ (1 / (α - 1)) by linarith,
      ← Real.rpow_mul h1u.le, one_div_mul_cancel hα1.ne', Real.rpow_one]; ring
/-- The exact radial-CDF inverse `√(1 - (1 - u₂) ^ (1 / (α - 1)))` obtained by solving
`confNatDiscProb α 0 ρ = 1 - (1 - ρ ^ 2) ^ (α - 1) = u₂` for `ρ ∈ [0, 1)`. -/
noncomputable def trueSamplingRadius (α u₂ : ℝ) : ℝ := Real.sqrt (1 - (1 - u₂) ^ (1 / (α - 1)))
/-- Defining formula for `trueSamplingRadius`. -/
theorem trueSamplingRadius_def (α u₂ : ℝ) :
    trueSamplingRadius α u₂ = Real.sqrt (1 - (1 - u₂) ^ (1 / (α - 1))) := by rfl
/-- The sampling radius `trueSamplingRadius α u₂` is always nonnegative. -/
theorem trueSamplingRadius_nonneg (α u₂ : ℝ) : 0 ≤ trueSamplingRadius α u₂ := Real.sqrt_nonneg _
/-- For `1 < α` and `0 ≤ u₂ < 1`, `trueSamplingRadius α u₂ ^ 2 = 1 - (1 - u₂) ^ (1 / (α - 1))`. -/
theorem sq_trueSamplingRadius {α u₂ : ℝ} (hα : 1 < α) (hu0 : 0 ≤ u₂) (hu1 : u₂ < 1) :
    trueSamplingRadius α u₂ ^ 2 = 1 - (1 - u₂) ^ (1 / (α - 1)) := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα; have h1u : 0 < 1 - u₂ := sub_pos.mpr hu1
  have hrpow_le : (1 - u₂) ^ (1 / (α - 1)) ≤ 1 :=
    Real.rpow_le_one h1u.le (by linarith) (by positivity)
  rw [trueSamplingRadius_def, Real.sq_sqrt (sub_nonneg.mpr hrpow_le)]
/-- For `u₂ < 1`, `trueSamplingRadius α u₂ < 1`. -/
theorem trueSamplingRadius_lt_one {α u₂ : ℝ} (hu1 : u₂ < 1) : trueSamplingRadius α u₂ < 1 := by
  have hrpow_pos : 0 < (1 - u₂) ^ (1 / (α - 1)) := Real.rpow_pos_of_pos (sub_pos.mpr hu1) _
  rw [trueSamplingRadius_def, Real.sqrt_lt' zero_lt_one]; linarith
/-- For `1 < α`, `0 ≤ ρ ≤ 1`, and `0 ≤ u₂ < 1`, `1 - (1 - ρ ^ 2) ^ (α - 1) = u₂` holds iff `ρ =
trueSamplingRadius α u₂`. -/
theorem trueSamplingRadius_iff {α ρ u₂ : ℝ} (hα : 1 < α) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hu0 : 0 ≤ u₂) (hu1 : u₂ < 1) :
    1 - (1 - ρ ^ 2) ^ (α - 1) = u₂ ↔ ρ = trueSamplingRadius α u₂ := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα; have h1u : 0 < 1 - u₂ := sub_pos.mpr hu1
  have h1ρ : 0 ≤ 1 - ρ ^ 2 := by nlinarith
  constructor
  · intro h
    have hinv := congrArg (fun x : ℝ ↦ x ^ (1 / (α - 1)))
      (show (1 - ρ ^ 2) ^ (α - 1) = 1 - u₂ by linarith)
    rw [← Real.rpow_mul h1ρ, mul_one_div_cancel hα1.ne', Real.rpow_one] at hinv
    have hsqrt := congrArg Real.sqrt (show ρ ^ 2 = 1 - (1 - u₂) ^ (1 / (α - 1)) by linarith)
    rwa [Real.sqrt_sq hρ0, ← trueSamplingRadius_def] at hsqrt
  · intro h
    rw [h, sq_trueSamplingRadius hα hu0 hu1, sub_sub_cancel,
      ← Real.rpow_mul h1u.le, one_div_mul_cancel hα1.ne', Real.rpow_one, sub_sub_cancel]
/-- **Cumulative distribution characterization of `trueSamplingRadius`.** For `1 < α`, `0 < b < 1`,
and `u₂ < 1`, `trueSamplingRadius α u₂ < b ↔ u₂ < 1 - (1 - b ^ 2) ^ (α - 1)`. -/
theorem trueSamplingRadius_lt_iff {α b u₂ : ℝ} (hα : 1 < α) (hb0 : 0 < b) (hb1 : b < 1)
    (hu1 : u₂ < 1) : trueSamplingRadius α u₂ < b ↔ u₂ < 1 - (1 - b ^ 2) ^ (α - 1) := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα; have h1u : 0 < 1 - u₂ := sub_pos.mpr hu1
  have h1b : 0 < 1 - b ^ 2 := by nlinarith
  rw [trueSamplingRadius_def, Real.sqrt_lt' hb0, sub_lt_comm]; constructor
  · intro h
    have hr := Real.rpow_lt_rpow h1b.le h hα1
    rw [← Real.rpow_mul h1u.le, one_div_mul_cancel hα1.ne', Real.rpow_one] at hr; linarith
  · intro h
    have hr := Real.rpow_lt_rpow (by positivity) (show (1 - b ^ 2) ^ (α - 1) < 1 - u₂ by linarith)
      (one_div_pos.mpr hα1)
    rwa [← Real.rpow_mul h1b.le, mul_one_div_cancel hα1.ne', Real.rpow_one] at hr
/-- **Exact radial distribution law under uniform sampling on `[0, 1)`.** For `1 < α` and `0 < b <
1`, `volume {u₂ ∈ Ico 0 1 | trueSamplingRadius α u₂ < b} = ofReal (confNatDiscProb α 0 b)`. -/
theorem volume_trueSamplingRadius_lt_eq_confNatDiscProb_zero {α b : ℝ} (hα : 1 < α)
    (hb0 : 0 < b) (hb1 : b < 1) : volume {u₂ ∈ Ico (0 : ℝ) 1 | trueSamplingRadius α u₂ < b} =
      ENNReal.ofReal (confNatDiscProb α 0 b) := by
  have h1b0 : 0 < 1 - b ^ 2 := by nlinarith
  have hset : {u₂ ∈ Ico (0 : ℝ) 1 | trueSamplingRadius α u₂ < b} =
      Ico (0 : ℝ) (1 - (1 - b ^ 2) ^ (α - 1)) := by
    ext u₂; simp only [Set.mem_Ico]
    refine ⟨fun ⟨⟨hu0, hu1⟩, hlt⟩ ↦ ⟨hu0, (trueSamplingRadius_lt_iff hα hb0 hb1 hu1).mp hlt⟩,
      fun ⟨hu0, hlt⟩ ↦ ?_⟩
    have hu1 : u₂ < 1 := lt_trans hlt (by linarith [Real.rpow_pos_of_pos h1b0 (α - 1)])
    exact ⟨⟨hu0, hu1⟩, (trueSamplingRadius_lt_iff hα hb0 hb1 hu1).mpr hlt⟩
  rw [hset, Real.volume_Ico, sub_zero, confNatDiscProb_zero_eq hα hb0.le hb1]
/-- Origin-centered random variate generator `z = ρ e^{2 π i u₁}` with `ρ = trueSamplingRadius α
u₂`. -/
noncomputable def sampleConfNatZero (α u₁ u₂ : ℝ) : ℂ :=
  circleMap 0 (trueSamplingRadius α u₂) (2 * Real.pi * u₁)
/-- Defining formula for `sampleConfNatZero`. -/
theorem sampleConfNatZero_def (α u₁ u₂ : ℝ) :
    sampleConfNatZero α u₁ u₂ = circleMap 0 (trueSamplingRadius α u₂) (2 * Real.pi * u₁) := by rfl
/-- The norm of `sampleConfNatZero α u₁ u₂` is `trueSamplingRadius α u₂`. -/
@[simp]
theorem norm_sampleConfNatZero (α u₁ u₂ : ℝ) :
    ‖sampleConfNatZero α u₁ u₂‖ = trueSamplingRadius α u₂ := by
  rw [sampleConfNatZero_def, norm_circleMap_zero, abs_of_nonneg (trueSamplingRadius_nonneg α u₂)]

/-- For `u₂ < 1`, the generated point `sampleConfNatZero α u₁ u₂` lies in `ball (0 : ℂ) 1`. -/
theorem sampleConfNatZero_mem_ball {α u₁ u₂ : ℝ} (hu1 : u₂ < 1) :
    sampleConfNatZero α u₁ u₂ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_sampleConfNatZero]; exact trueSamplingRadius_lt_one hu1

/-- Two-stage random variate generator `ζ = g_a(sampleConfNatZero α u₁ u₂)` transporting the
origin-centered sample to parameter `a` via `involutiveMoebius a`. -/
noncomputable def sampleConfNat (α : ℝ) (a : ℂ) (u₁ u₂ : ℝ) : ℂ :=
  involutiveMoebius a (sampleConfNatZero α u₁ u₂)
/-- Defining formula for `sampleConfNat`. -/
theorem sampleConfNat_def (α : ℝ) (a : ℂ) (u₁ u₂ : ℝ) :
    sampleConfNat α a u₁ u₂ = involutiveMoebius a (sampleConfNatZero α u₁ u₂) := by rfl

/-- For `‖a‖ < 1` and `u₂ < 1`, `sampleConfNat α a u₁ u₂` lies in `ball (0 : ℂ) 1`. -/
theorem sampleConfNat_mem_ball {α : ℝ} {a : ℂ} (ha : ‖a‖ < 1) {u₁ u₂ : ℝ} (hu1 : u₂ < 1) :
    sampleConfNat α a u₁ u₂ ∈ ball (0 : ℂ) 1 :=
  mapsTo_ball_involutiveMoebius ha (sampleConfNatZero_mem_ball hu1)

/-! ### 5. Subsection 3.2: The Special Case `α = 2` and the Ground State -/

/-- **Closed-form rational expression for `₂F₁(2, 2; 1; x)` on `(-1, 1)`.** For `|x| < 1`,
`ordinaryHypergeometric 2 2 1 x = (1 + x) / (1 - x) ^ 3`. -/
theorem ordinaryHypergeometric_two_two_one {x : ℝ} (hx : |x| < 1) :
    ordinaryHypergeometric (2 : ℝ) 2 1 x = (1 + x) / (1 - x) ^ 3 := by
  rw [Real.ordinaryHypergeometric_euler_transform 2 2 (fun n ↦ by positivity) hx]
  have h1x : 0 < 1 - x := by linarith [(abs_lt.mp hx).2]
  have hrpow : (1 - x) ^ ((1 : ℝ) - 2 - 2) = 1 / (1 - x) ^ 3 := by
    rw [show (1 : ℝ) - 2 - 2 = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1x.le,
      Real.rpow_natCast, one_div]
  have hpoly : ordinaryHypergeometric ((1 : ℝ) - 2) ((1 : ℝ) - 2) 1 x = 1 + x := by
    rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq, tsum_eq_sum (s := Finset.range 2)]
    · rw [Finset.sum_range_succ, Finset.sum_range_one]; simp; ring
    · intro n hn; rw [Finset.mem_range, not_lt] at hn
      have h0 : (ascPochhammer ℝ n).eval ((1 : ℝ) - 2) = 0 := by
        rw [show (1 : ℝ) - 2 = -((1 : ℕ) : ℝ) by norm_num]
        exact ascPochhammer_eval_neg_natCast_of_lt (by omega)
      simp [h0]
  rw [hrpow, hpoly]; ring

/-- For `‖a‖ < 1` and `s ∈ [0, 1]`, `₂F₁(2, 2; 1; ‖a‖ ^ 2 * s) = (1 + ‖a‖ ^ 2 * s) / (1 - ‖a‖ ^ 2 *
s) ^ 3`. -/
theorem ordinaryHypergeometric_two_two_one_mul_norm_sq {a : ℂ} (ha : ‖a‖ < 1) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : ordinaryHypergeometric (2 : ℝ) 2 1 (‖a‖ ^ 2 * s) =
      (1 + ‖a‖ ^ 2 * s) / (1 - ‖a‖ ^ 2 * s) ^ 3 := by
  refine ordinaryHypergeometric_two_two_one ?_; rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) hs0)]
  exact (mul_le_mul_of_nonneg_left hs1 (sq_nonneg _)).trans_lt (by nlinarith [norm_nonneg a])
private theorem hasDerivAt_div_one_sub_mul_sq (u s : ℝ) (h : 1 - u * s ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ t / (1 - u * t) ^ 2) ((1 + u * s) / (1 - u * s) ^ 3) s := by
  have hd_num : HasDerivAt (fun t : ℝ ↦ t) 1 s := hasDerivAt_id s
  have hd_inner : HasDerivAt (fun t : ℝ ↦ 1 - u * t) (-u) s := by
    simpa using ((hasDerivAt_id s).const_mul u).const_sub (1 : ℝ)
  have hd2 := (hd_num.div hd_inner h).div hd_inner h
  rw [← show (fun t : ℝ ↦ t / (1 - u * t) / (1 - u * t)) =
      fun t : ℝ ↦ t / (1 - u * t) ^ 2 by ext t; rw [div_div, sq]]
  refine hd2.congr_deriv ?_; dsimp only [Pi.div_apply]; field_simp [h]; ring

/-- **Definite integral evaluation for the `α = 2` rational hypergeometric integrand.** For `‖a‖ <
1` and `c ∈ [0, 1]`, `(1 - ‖a‖ ^ 2) ^ 2 * ∫ s in 0..c, (1 + ‖a‖ ^ 2 * s) / (1 - ‖a‖ ^ 2 * s) ^ 3` `=
(1 - ‖a‖ ^ 2) ^ 2 * c / (1 - ‖a‖ ^ 2 * c) ^ 2`. -/
theorem integral_two_two_one_rational {a : ℂ} (ha : ‖a‖ < 1) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (1 - ‖a‖ ^ 2) ^ 2 * (∫ s in (0 : ℝ)..c, (1 + ‖a‖ ^ 2 * s) / (1 - ‖a‖ ^ 2 * s) ^ 3) =
      (1 - ‖a‖ ^ 2) ^ 2 * c / (1 - ‖a‖ ^ 2 * c) ^ 2 := by
  have hden : ∀ s ∈ uIcc (0 : ℝ) c, 1 - ‖a‖ ^ 2 * s ≠ 0 := fun s hs ↦ by
    rw [uIcc_of_le hc0] at hs
    have hlt : ‖a‖ ^ 2 * s < 1 :=
      (mul_le_mul_of_nonneg_left (hs.2.trans hc1) (sq_nonneg _)).trans_lt
        (by nlinarith [norm_nonneg a])
    linarith
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ (1 + ‖a‖ ^ 2 * s) / (1 - ‖a‖ ^ 2 * s) ^ 3) volume 0 c :=
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs ↦
      pow_ne_zero 3 (hden s hs)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ ↦ s / (1 - ‖a‖ ^ 2 * s) ^ 2)
    (fun s hs ↦ hasDerivAt_div_one_sub_mul_sq (‖a‖ ^ 2) s (hden s hs)) hint
  rw [hftc, zero_div, sub_zero, mul_div_assoc]

/-- **Evaluation of `confNatHypergeomIntegral` at `α = 2`.** For `‖a‖ < 1` and `c ∈ [0, 1]`,
`confNatHypergeomIntegral 2 a c = (1 - ‖a‖ ^ 2) ^ 2 * c / (1 - ‖a‖ ^ 2 * c) ^ 2`. -/
theorem confNatHypergeomIntegral_two_eq {a : ℂ} (ha : ‖a‖ < 1) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    confNatHypergeomIntegral 2 a c = (1 - ‖a‖ ^ 2) ^ 2 * c / (1 - ‖a‖ ^ 2 * c) ^ 2 := by
  rw [confNatHypergeomIntegral_def,
    show ((2 : ℝ) - 1) * (1 - ‖a‖ ^ 2) ^ (2 : ℝ) = (1 - ‖a‖ ^ 2) ^ 2 by
      rw [show (2 : ℝ) - 1 = 1 by ring, one_mul, ← Real.rpow_natCast]; norm_num]
  have hcongr : (∫ s in (0 : ℝ)..c,
        (1 - s) ^ ((2 : ℝ) - 2) * ordinaryHypergeometric (2 : ℝ) 2 (1 : ℝ) (‖a‖ ^ 2 * s)) =
      ∫ s in (0 : ℝ)..c, (1 + ‖a‖ ^ 2 * s) / (1 - ‖a‖ ^ 2 * s) ^ 3 :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hc0] at hs
      rw [sub_self, Real.rpow_zero, one_mul,
        ordinaryHypergeometric_two_two_one_mul_norm_sq ha hs.1 (hs.2.trans hc1)]
  rw [hcongr, integral_two_two_one_rational ha hc0 hc1]

/-- **Closed-form evaluation of `paperProbSmallFormula` at `α = 2`.** For `‖a‖ < 1` and `b ≤ 1`,
`paperProbSmallFormula 2 a b = (1 - ‖a‖ ^ 2) ^ 2 * √b / (1 - ‖a‖ ^ 2 * √b) ^ 2`. -/
theorem paperProbSmallFormula_two_eq {a : ℂ} (ha : ‖a‖ < 1) {b : ℝ} (hb1 : b ≤ 1) :
    paperProbSmallFormula 2 a b =
      (1 - ‖a‖ ^ 2) ^ 2 * Real.sqrt b / (1 - ‖a‖ ^ 2 * Real.sqrt b) ^ 2 := by
  rw [paperProbSmallFormula_def]
  exact confNatHypergeomIntegral_two_eq ha (Real.sqrt_nonneg b) (Real.sqrt_le_one.mpr hb1)

/-- **Closed-form disc probability for `α = 2`.** For `‖a‖ < 1` and `0 ≤ b < 1`, `confNatDiscProb 2
a b = (1 - ‖a‖ ^ 2) ^ 2 * b ^ 2 / (1 - ‖a‖ ^ 2 * b ^ 2) ^ 2`. -/
theorem confNatDiscProb_two_eq {a : ℂ} (ha : ‖a‖ < 1) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    confNatDiscProb 2 a b = (1 - ‖a‖ ^ 2) ^ 2 * b ^ 2 / (1 - ‖a‖ ^ 2 * b ^ 2) ^ 2 := by
  rw [confNatDiscProb_eq_confNatHypergeomIntegral one_lt_two ha hb0 hb1]
  exact confNatHypergeomIntegral_two_eq ha (sq_nonneg b) (by nlinarith)

/-- **Ground-state density (`α = 2, a = 0`) with respect to hyperbolic area.** For all `z ∈ ℂ`,
`confNatDensity 2 0 z = (1 / π) * (1 - ‖z‖ ^ 2) ^ 2`. -/
theorem confNatDensity_two_zero (z : ℂ) :
    confNatDensity 2 0 z = (1 / Real.pi) * (1 - ‖z‖ ^ 2) ^ 2 := by
  rw [confNatDensity_zero_left, show (2 : ℝ) - 1 = 1 by ring,
    ← Real.rpow_natCast (1 - ‖z‖ ^ 2) 2]; norm_num

/-- **Euclidean uniformity of the ground-state density (`α = 2, a = 0`).** On `‖z‖ < 1`,
`confNatDensity 2 0 z * hyperbolicAreaDensity z = 1 / π`. -/
theorem confNatDensity_two_zero_mul_hyperbolicAreaDensity {z : ℂ} (hz : ‖z‖ < 1) :
    confNatDensity 2 0 z * hyperbolicAreaDensity z = 1 / Real.pi := by
  have hne : (1 - ‖z‖ ^ 2) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz).ne'
  rw [confNatDensity_two_zero, hyperbolicAreaDensity_def, mul_assoc, mul_one_div_cancel hne,
    mul_one]

/-- **The ground-state measure `confNatMeasure 2 0` is normalized Euclidean Lebesgue measure on the
unit disc `ball (0 : ℂ) 1`.** -/
theorem confNatMeasure_two_zero :
    confNatMeasure 2 0 = ENNReal.ofReal (1 / Real.pi) • volume.restrict (ball (0 : ℂ) 1) := by
  ext s hs
  rw [confNatMeasure_apply 2 0 hs, smul_apply, smul_eq_mul,
    ← lintegral_indicator_one hs, ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
  have hlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [mul_assoc, ← ENNReal.ofReal_mul (confNatDensity_pos one_lt_two (by simp) hlt).le,
    confNatDensity_two_zero_mul_hyperbolicAreaDensity hlt, mul_comm]; rfl

end Papers.arxiv_2407_16733

end
