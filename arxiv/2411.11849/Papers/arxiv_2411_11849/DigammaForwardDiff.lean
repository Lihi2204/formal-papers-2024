module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke and Robert Frontczak,
"New harmonic number series", arXiv:2411.11849 (v1), https://arxiv.org/abs/2411.11849.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.Polygamma

import Papers.arxiv_2411_11849.BinomialIdentities
import Papers.arxiv_2411_11849.ComplexHarmonic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Guillera–Sondow–Boyadzhiev Forward-Difference Series for Digamma and Trigamma

This module establishes the forward-difference logarithmic series representation of the complex
digamma function due to Guillera–Sondow and Boyadzhiev (`Eq. (2)` of
`arXiv:2411.11849v1`) on the open right half-plane `Re(z) > 0`, and differentiates it
term-by-term to obtain the trigamma forward-difference series (`line 177`).

## Main declarations

- `guilleraSondowTerm`, `guilleraSondowTerm_def`: the $n$-th forward-difference logarithmic term.
- `hasSum_digamma_forwardDiff`, `digamma_eq_tsum_forwardDiff`: Guillera–Sondow–Boyadzhiev
  series $\psi(z) = \sum_{n=0}^\infty \frac{1}{n+1} \sum_{k=0}^n \binom{n}{k} (-1)^k \ln(z + k)$
  for $\mathrm{Re}(z) > 0$.
- `hasSum_polygamma_one_forwardDiff`, `polygamma_one_eq_tsum_forwardDiff`: term-by-term trigamma
  derivative $\psi^{(1)}(z) = \sum_{n=0}^\infty \frac{1}{n+1} \sum_{k=0}^n \binom{n}{k}
  \frac{(-1)^k}{z + k}$ for $\mathrm{Re}(z) > 0$.

## Source correspondence

- `arXiv:2411.11849v1`:
  - Section 1 (`Eq. (2)`, line 120): `guilleraSondowTerm`,
    `hasSum_digamma_forwardDiff`, `digamma_eq_tsum_forwardDiff`.
  - Section 2 (`line 177`): `hasSum_polygamma_one_forwardDiff`,
    `polygamma_one_eq_tsum_forwardDiff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_11849

open Complex Filter MeasureTheory Set
open scoped Topology

/-- The $n$-th forward-difference logarithmic term in the Guillera–Sondow–Boyadzhiev series for
the digamma function:
`guilleraSondowTerm n z = (1 / (n + 1)) * ∑ k ∈ range (n + 1), choose n k * (-1)^k * log (z + k)`.
-/
noncomputable def guilleraSondowTerm (n : ℕ) (z : ℂ) : ℂ :=
  (1 / ((n : ℂ) + 1)) *
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (-1 : ℂ) ^ k * Complex.log (z + (k : ℂ))

/-- Definitional unfolding of `guilleraSondowTerm`. -/
theorem guilleraSondowTerm_def (n : ℕ) (z : ℂ) :
    guilleraSondowTerm n z =
      (1 / ((n : ℂ) + 1)) *
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℂ) * (-1 : ℂ) ^ k * Complex.log (z + (k : ℂ)) := by
  rw [guilleraSondowTerm]

private lemma re_add_natCast_pos {z : ℂ} (hz : 0 < z.re) (k : ℕ) : 0 < (z + (k : ℂ)).re := by
  simp only [add_re, natCast_re]
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma add_natCast_mem_slitPlane {z : ℂ} (hz : 0 < z.re) (k : ℕ) :
    z + (k : ℂ) ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (re_add_natCast_pos hz k))

private lemma hasDerivAt_guilleraSondowTerm (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (guilleraSondowTerm n)
      ((1 / ((n : ℂ) + 1)) *
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * ((-1 : ℂ) ^ k / (z + (k : ℂ)))) z := by
  have hsum :
      HasDerivAt
        (fun w : ℂ ↦
          ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (-1 : ℂ) ^ k * Complex.log (w + (k : ℂ)))
        (∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * ((-1 : ℂ) ^ k / (z + (k : ℂ)))) z := by
    have hterm (k : ℕ) :
        HasDerivAt
          (fun w : ℂ ↦ (n.choose k : ℂ) * (-1 : ℂ) ^ k * Complex.log (w + (k : ℂ)))
          ((n.choose k : ℂ) * ((-1 : ℂ) ^ k / (z + (k : ℂ)))) z := by
      have hid : HasDerivAt (fun w : ℂ ↦ w + (k : ℂ)) 1 z :=
        (hasDerivAt_id' z).add_const (k : ℂ)
      have hlog := (hid.clog (add_natCast_mem_slitPlane hz k)).const_mul
        ((n.choose k : ℂ) * (-1 : ℂ) ^ k)
      refine hlog.congr_deriv ?_
      ring
    exact (HasDerivAt.sum fun k _ ↦ hterm k).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by simp)
  exact hsum.const_mul (1 / ((n : ℂ) + 1))

private lemma deriv_guilleraSondowTerm_eq_inv_prod (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    (1 / ((n : ℂ) + 1)) *
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * ((-1 : ℂ) ^ k / (z + (k : ℂ))) =
      (n.factorial : ℂ) /
        (((n : ℂ) + 1) * (z * ∏ k ∈ Finset.Icc 1 n, (z + (k : ℂ)))) := by
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have hzk : ∀ k : ℕ, z + (k : ℂ) + 1 ≠ 0 := fun k ↦
    not_neg_natCast_of_neg_one_lt_re (by linarith) k
  have hinv : 1 / (z * gammaChoose ((n : ℂ) + z) (n : ℂ)) =
      (1 / z) * (1 / gammaChoose ((n : ℂ) + z) (n : ℂ)) := by ring
  rw [sum_range_choose_mul_neg_one_pow_div_add n hz0 hzk, hinv,
    inv_gammaChoose_natCast_add_eq_factorial_div_prod n hzk]
  have hprod : (∏ k ∈ Finset.Icc 1 n, (z + (k : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ h0 ↦ by
      have hre := congrArg Complex.re h0
      simp only [add_re, natCast_re, zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) k]
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp [hn1, hz0, hprod]

private lemma frullani_integral_of_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntegrableOn (fun t : ℝ ↦ (Real.exp (-a * t) - Real.exp (-b * t)) / t) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), (Real.exp (-a * t) - Real.exp (-b * t)) / t = Real.log (b / a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  let μ := volume.restrict (Ioi (0 : ℝ))
  let ν := volume.restrict (Ioc a b)
  have hinner_s (t : ℝ) (ht : 0 < t) :
      ∫ s in Ioc a b, Real.exp (-(s * t)) = (Real.exp (-a * t) - Real.exp (-b * t)) / t := by
    have hd : ∀ s ∈ uIcc a b,
        HasDerivAt (fun s : ℝ ↦ -Real.exp (-(s * t)) / t) (Real.exp (-(s * t))) s := fun s _ ↦
      ((((hasDerivAt_mul_const t (x := s)).neg.exp.neg).div_const t).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by dsimp; field_simp [ht.ne'])
    rw [← intervalIntegral.integral_of_le hlt.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-(s * t))).intervalIntegrable _ _)]
    simp only [neg_div, sub_neg_eq_add]; ring_nf
  have htonelli := lintegral_lintegral_swap (μ := μ) (ν := ν)
    (f := fun t s ↦ ENNReal.ofReal (Real.exp (-(s * t)))) (by fun_prop)
  have hlhs : ∫⁻ t, (∫⁻ s, ENNReal.ofReal (Real.exp (-(s * t))) ∂ν) ∂μ =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((Real.exp (-a * t) - Real.exp (-b * t)) / t) :=
    setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-(s * t))).integrableOn_Ioc)
        (ae_of_all _ fun _ ↦ Real.exp_nonneg _), hinner_s t ht]
  have hrhs : ∫⁻ s, (∫⁻ t, ENNReal.ofReal (Real.exp (-(s * t))) ∂μ) ∂ν =
      ENNReal.ofReal (Real.log (b / a)) := by
    have h1 : ∫⁻ s, (∫⁻ t, ENNReal.ofReal (Real.exp (-(s * t))) ∂μ) ∂ν =
        ∫⁻ s in Ioc a b, ENNReal.ofReal (s⁻¹) :=
      setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        have hs0 : 0 < s := ha.trans hs.1
        have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-(s * t))) (Ioi 0) :=
          (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi zero_lt_one hs0).congr_fun
            (fun _ _ ↦ by simp) measurableSet_Ioi
        have hval : ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) = s⁻¹ := by
          simpa [Real.Gamma_one] using Real.integral_rpow_mul_exp_neg_mul_Ioi zero_lt_one hs0
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun _ ↦ Real.exp_nonneg _), hval]
    have hint_inv : IntegrableOn (fun s : ℝ ↦ s⁻¹) (Ioc a b) :=
      (ContinuousOn.integrableOn_Icc fun s hs ↦
        (continuousAt_inv₀ (by linarith [hs.1])).continuousWithinAt).mono_set Ioc_subset_Icc_self
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint_inv
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ inv_nonneg.mpr (ha.trans hs.1).le),
      ← intervalIntegral.integral_of_le hlt.le, integral_inv_of_pos ha (ha.trans hlt)]
  have hnn : 0 ≤ᵐ[μ] fun t : ℝ ↦ (Real.exp (-a * t) - Real.exp (-b * t)) / t :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦
      div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))) ht.le
  have hlint : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((Real.exp (-a * t) - Real.exp (-b * t)) / t) =
      ENNReal.ofReal (Real.log (b / a)) := by
    rw [← hlhs, htonelli, hrhs]
  refine ⟨⟨Measurable.aestronglyMeasurable (by fun_prop), ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal hnn, hlint]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hnn (Measurable.aestronglyMeasurable (by fun_prop)),
      hlint, ENNReal.toReal_ofReal (Real.log_nonneg ((one_le_div ha).mpr hlt.le))]

private lemma frullani_pos_real {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ (Real.exp (-t) - Real.exp (-a * t)) / t) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), (Real.exp (-t) - Real.exp (-a * t)) / t = Real.log a := by
  rcases le_total 1 a with ha1 | ha1
  · obtain ⟨hint, hval⟩ := frullani_integral_of_le zero_lt_one ha1
    refine ⟨hint.congr_fun (fun _ _ ↦ by dsimp; ring_nf) measurableSet_Ioi, ?_⟩
    have hcongr : ∫ t in Ioi (0 : ℝ), (Real.exp (-t) - Real.exp (-a * t)) / t =
        ∫ t in Ioi (0 : ℝ), (Real.exp (-1 * t) - Real.exp (-a * t)) / t :=
      setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring_nf
    rw [hcongr, hval, div_one]
  · obtain ⟨hint, hval⟩ := frullani_integral_of_le ha ha1
    refine ⟨hint.neg.congr_fun (fun _ _ ↦ by dsimp; ring_nf) measurableSet_Ioi, ?_⟩
    have hcongr : ∫ t in Ioi (0 : ℝ), (Real.exp (-t) - Real.exp (-a * t)) / t =
        -∫ t in Ioi (0 : ℝ), (Real.exp (-a * t) - Real.exp (-1 * t)) / t := by
      rw [← integral_neg]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring_nf
    rw [hcongr, hval, one_div, Real.log_inv, neg_neg]

private lemma integrableOn_exp_neg_mul_pow_succ_div_t {x : ℝ} (hx : 0 < x) (m : ℕ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-x * t) * (1 - Real.exp (-t)) ^ (m + 1) / t) (Ioi 0) := by
  have hint_x : IntegrableOn (fun t : ℝ ↦ Real.exp (-x * t)) (Ioi 0) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi zero_lt_one hx).congr_fun
      (fun _ _ ↦ by simp) measurableSet_Ioi
  refine hint_x.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hu0 : 0 ≤ 1 - Real.exp (-t) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le))
  have hu1 : 1 - Real.exp (-t) ≤ 1 := by linarith [Real.exp_pos (-t)]
  have hut : 1 - Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hpow : (1 - Real.exp (-t)) ^ (m + 1) ≤ (1 - Real.exp (-t)) ^ 1 :=
    pow_le_pow_of_le_one hu0 hu1 (Nat.succ_pos m)
  rw [pow_one] at hpow
  calc
    Real.exp (-x * t) * (1 - Real.exp (-t)) ^ (m + 1) / t
      ≤ Real.exp (-x * t) * t / t := by
        gcongr
        exact hpow.trans hut
    _ = Real.exp (-x * t) := by field_simp [ht.ne']

private lemma forwardDiff_log_real_succ {x : ℝ} (hx : 0 < x) (m : ℕ) :
    (∑ k ∈ Finset.range (m + 2),
        ((m + 1).choose k : ℝ) * (-1 : ℝ) ^ k * Real.log (x + (k : ℝ))) =
      -∫ t in Ioi (0 : ℝ), Real.exp (-x * t) * (1 - Real.exp (-t)) ^ (m + 1) / t := by
  have h0 : ∑ k ∈ Finset.range (m + 2), ((m + 1).choose k : ℝ) * (-1 : ℝ) ^ k = 0 := by
    have h := (Commute.add_pow (Commute.one_right (-1 : ℝ)) (m + 1)).symm
    simp only [one_pow, mul_one, neg_add_cancel, zero_pow (Nat.succ_ne_zero m)] at h
    calc
      ∑ k ∈ Finset.range (m + 2), ((m + 1).choose k : ℝ) * (-1 : ℝ) ^ k
        = ∑ k ∈ Finset.range (m + 2), (-1 : ℝ) ^ k * ((m + 1).choose k : ℝ) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := h
  have hbin (t : ℝ) :
      (∑ k ∈ Finset.range (m + 2),
          ((m + 1).choose k : ℝ) * (-1 : ℝ) ^ k *
            ((Real.exp (-t) - Real.exp (-(x + (k : ℝ)) * t)) / t)) =
        -(Real.exp (-x * t) * (1 - Real.exp (-t)) ^ (m + 1) / t) := by
    have hexp_pow : (1 - Real.exp (-t)) ^ (m + 1) =
        ∑ k ∈ Finset.range (m + 2),
          ((m + 1).choose k : ℝ) * (-1 : ℝ) ^ k * Real.exp (-(k : ℝ) * t) := by
      have h := Commute.add_pow (Commute.one_right (-Real.exp (-t))) (m + 1)
      rw [sub_eq_add_neg, add_comm, h]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, ← Real.exp_nat_mul]
      ring_nf
    have hsplit :
        (∑ k ∈ Finset.range (m + 2),
            ((m + 1).choose k : ℝ) * (-1 : ℝ) ^ k *
              ((Real.exp (-t) - Real.exp (-(x + (k : ℝ)) * t)) / t)) =
          (Real.exp (-t) / t) *
              (∑ k ∈ Finset.range (m + 2), ((m + 1).choose k : ℝ) * (-1 : ℝ) ^ k) -
            (Real.exp (-x * t) / t) *
              (∑ k ∈ Finset.range (m + 2),
                ((m + 1).choose k : ℝ) * (-1 : ℝ) ^ k * Real.exp (-(k : ℝ) * t)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have he : Real.exp (-(x + (k : ℝ)) * t) = Real.exp (-x * t) * Real.exp (-(k : ℝ) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [he]; ring
    rw [hsplit, h0, mul_zero, zero_sub, ← hexp_pow]
    ring
  have hint (k : ℕ) :
      IntegrableOn
        (fun t : ℝ ↦ ((m + 1).choose k : ℝ) * (-1 : ℝ) ^ k *
          ((Real.exp (-t) - Real.exp (-(x + (k : ℝ)) * t)) / t)) (Ioi 0) :=
    (frullani_pos_real (by positivity : 0 < x + (k : ℝ))).1.const_mul _
  have hsum_int :
      (∑ k ∈ Finset.range (m + 2),
          ∫ t in Ioi (0 : ℝ), ((m + 1).choose k : ℝ) * (-1 : ℝ) ^ k *
            ((Real.exp (-t) - Real.exp (-(x + (k : ℝ)) * t)) / t)) =
        ∫ t in Ioi (0 : ℝ),
          ∑ k ∈ Finset.range (m + 2), ((m + 1).choose k : ℝ) * (-1 : ℝ) ^ k *
            ((Real.exp (-t) - Real.exp (-(x + (k : ℝ)) * t)) / t) := by
    induction Finset.range (m + 2) using Finset.induction with
    | empty => simp
    | @insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      rw [ih, ← integral_add (hint k)]
      clear hk ih
      induction s using Finset.induction with
      | empty => simp
      | @insert j s' hj ih' =>
        simp only [Finset.sum_insert hj]
        exact (hint j).add ih'
  calc
    (∑ k ∈ Finset.range (m + 2),
        ((m + 1).choose k : ℝ) * (-1 : ℝ) ^ k * Real.log (x + (k : ℝ)))
      = ∑ k ∈ Finset.range (m + 2),
          ∫ t in Ioi (0 : ℝ), ((m + 1).choose k : ℝ) * (-1 : ℝ) ^ k *
            ((Real.exp (-t) - Real.exp (-(x + (k : ℝ)) * t)) / t) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [integral_const_mul, (frullani_pos_real (by positivity : 0 < x + (k : ℝ))).2]
    _ = ∫ t in Ioi (0 : ℝ),
          ∑ k ∈ Finset.range (m + 2), ((m + 1).choose k : ℝ) * (-1 : ℝ) ^ k *
            ((Real.exp (-t) - Real.exp (-(x + (k : ℝ)) * t)) / t) := hsum_int
    _ = -∫ t in Ioi (0 : ℝ), Real.exp (-x * t) * (1 - Real.exp (-t)) ^ (m + 1) / t := by
        rw [← integral_neg]
        exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hbin t

private lemma sum_range_guilleraSondow_real {x : ℝ} (hx : 0 < x) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1),
        (1 / ((n : ℝ) + 1)) *
          ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (-1 : ℝ) ^ k * Real.log (x + (k : ℝ))) =
      ∫ t in Ioi (0 : ℝ),
        (Real.exp (-t) / t -
          Real.exp (-x * t) / t *
            ∑ n ∈ Finset.range (N + 1), (1 - Real.exp (-t)) ^ n / ((n : ℝ) + 1)) := by
  induction N with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, Nat.cast_one, zero_add,
      div_one, one_mul, mul_one, Nat.choose_zero_right, pow_zero, add_zero]
    simp_rw [← sub_div]
    exact (frullani_pos_real hx).2.symm
  | succ N ih =>
    have hint_prev :
        IntegrableOn
          (fun t : ℝ ↦ Real.exp (-t) / t -
            Real.exp (-x * t) / t *
              ∑ n ∈ Finset.range (N + 1), (1 - Real.exp (-t)) ^ n / ((n : ℝ) + 1)) (Ioi 0) := by
      have hrewrite :
          (fun t : ℝ ↦ Real.exp (-t) / t -
            Real.exp (-x * t) / t *
              ∑ n ∈ Finset.range (N + 1), (1 - Real.exp (-t)) ^ n / ((n : ℝ) + 1)) =
            fun t : ℝ ↦ (Real.exp (-t) - Real.exp (-x * t)) / t -
              ∑ n ∈ Finset.range N,
                (1 / (((n + 1 : ℕ) : ℝ) + 1)) *
                  (Real.exp (-x * t) * (1 - Real.exp (-t)) ^ (n + 1) / t) := by
        ext t
        rw [Finset.sum_range_succ', mul_add, Finset.mul_sum]
        simp only [Nat.cast_zero, zero_add, pow_zero, div_one]
        have hsum_eq :
            (∑ n ∈ Finset.range N,
              Real.exp (-x * t) / t *
                ((1 - Real.exp (-t)) ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + 1))) =
              ∑ n ∈ Finset.range N,
                (1 / (((n + 1 : ℕ) : ℝ) + 1)) *
                  (Real.exp (-x * t) * (1 - Real.exp (-t)) ^ (n + 1) / t) :=
          Finset.sum_congr rfl fun n _ ↦ by ring
        rw [hsum_eq]
        ring
      rw [hrewrite]
      refine (frullani_pos_real hx).1.sub ?_
      induction Finset.range N using Finset.induction with
      | empty => simp
      | @insert m s hm ih' =>
        simp only [Finset.sum_insert hm]
        exact ((integrableOn_exp_neg_mul_pow_succ_div_t hx m).const_mul _).add ih'
    have hint_step :
        IntegrableOn
          (fun t : ℝ ↦
            -((1 / (((N + 1 : ℕ) : ℝ) + 1)) *
              (Real.exp (-x * t) * (1 - Real.exp (-t)) ^ (N + 1) / t))) (Ioi 0) :=
      ((integrableOn_exp_neg_mul_pow_succ_div_t hx N).const_mul _).neg
    rw [Finset.sum_range_succ, ih, forwardDiff_log_real_succ hx N, mul_neg, ← integral_const_mul,
      ← integral_neg, ← integral_add hint_prev hint_step]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    conv_rhs => rw [Finset.sum_range_succ]
    ring

private lemma guilleraSondowTerm_ofReal_eq {x : ℝ} (hx : 0 < x) (n : ℕ) :
    guilleraSondowTerm n (x : ℂ) =
      (((1 / ((n : ℝ) + 1)) *
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (-1 : ℝ) ^ k * Real.log (x + (k : ℝ)) : ℝ) : ℂ) := by
  simp only [guilleraSondowTerm_def, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_sum, Complex.ofReal_pow,
    Complex.ofReal_neg]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hxk : (0 : ℝ) < x + (k : ℝ) := by positivity
  rw [Complex.ofReal_log hxk.le, Complex.ofReal_add, Complex.ofReal_natCast]

private lemma summable_norm_guilleraSondowTerm_ofReal {x : ℝ} (hx : 0 < x) :
    Summable (fun n : ℕ ↦ ‖guilleraSondowTerm n (x : ℂ)‖) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let F : ℕ → ℝ → ℝ := fun N t ↦
    Real.exp (-t) / t -
      Real.exp (-x * t) / t * ∑ n ∈ Finset.range (N + 1), (1 - Real.exp (-t)) ^ n / ((n : ℝ) + 1)
  let G : ℝ → ℝ := fun t ↦ Real.exp (-t) / t - Real.exp (-x * t) / (1 - Real.exp (-t))
  let B : ℝ → ℝ := fun t ↦ |G t| + |(Real.exp (-t) - Real.exp (-x * t)) / t|
  have hB_int : Integrable B μ :=
    (Real.integrableOn_gauss_digamma_Ioi hx).norm.add (frullani_pos_real hx).1.norm
  have hF_bound (N : ℕ) : ∀ᵐ t ∂μ, ‖F N t‖ ≤ B t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hu0 : 0 < 1 - Real.exp (-t) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
    have hu1 : 1 - Real.exp (-t) < 1 := by linarith [Real.exp_pos (-t)]
    have hlog_sum : HasSum (fun n : ℕ ↦ (1 - Real.exp (-t)) ^ (n + 1) / ((n : ℝ) + 1)) t := by
      have h := Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_pos hu0]; exact hu1)
      have hlog : -Real.log (1 - (1 - Real.exp (-t))) = t := by
        rw [sub_sub_cancel, Real.log_exp]; ring
      rwa [hlog] at h
    have hsum_le :
        (∑ n ∈ Finset.range (N + 1), (1 - Real.exp (-t)) ^ n / ((n : ℝ) + 1)) ≤
          t / (1 - Real.exp (-t)) := by
      have hmul :
          (1 - Real.exp (-t)) *
              (∑ n ∈ Finset.range (N + 1), (1 - Real.exp (-t)) ^ n / ((n : ℝ) + 1)) =
            ∑ n ∈ Finset.range (N + 1), (1 - Real.exp (-t)) ^ (n + 1) / ((n : ℝ) + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [pow_succ']; ring
      rw [le_div_iff₀' hu0, hmul]
      exact (hlog_sum.summable.sum_le_tsum (Finset.range (N + 1))
        (fun _ _ ↦ by positivity)).trans_eq hlog_sum.tsum_eq
    have hsum_ge :
        1 ≤ ∑ n ∈ Finset.range (N + 1), (1 - Real.exp (-t)) ^ n / ((n : ℝ) + 1) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_add, pow_zero, div_one]
      linarith [Finset.sum_nonneg (s := Finset.range N)
        (f := fun n : ℕ ↦ (1 - Real.exp (-t)) ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + 1))
        fun _ _ ↦ by positivity]
    have hlow : G t ≤ F N t := by
      dsimp only [G, F]
      have h1 : Real.exp (-x * t) / t *
          (∑ n ∈ Finset.range (N + 1), (1 - Real.exp (-t)) ^ n / ((n : ℝ) + 1)) ≤
          Real.exp (-x * t) / (1 - Real.exp (-t)) := by
        calc
          Real.exp (-x * t) / t *
              (∑ n ∈ Finset.range (N + 1), (1 - Real.exp (-t)) ^ n / ((n : ℝ) + 1))
            ≤ Real.exp (-x * t) / t * (t / (1 - Real.exp (-t))) := by gcongr
          _ = Real.exp (-x * t) / (1 - Real.exp (-t)) := by field_simp [ht.ne', hu0.ne']
      linarith
    have hhigh : F N t ≤ (Real.exp (-t) - Real.exp (-x * t)) / t := by
      dsimp only [F]
      have h2 : Real.exp (-x * t) / t * 1 ≤
          Real.exp (-x * t) / t *
            (∑ n ∈ Finset.range (N + 1), (1 - Real.exp (-t)) ^ n / ((n : ℝ) + 1)) := by gcongr
      rw [sub_div]
      linarith
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩
    · have h1 : -B t ≤ -|G t| := by
        dsimp [B]; linarith [abs_nonneg ((Real.exp (-t) - Real.exp (-x * t)) / t)]
      linarith [neg_abs_le (G t)]
    · have h2 : |(Real.exp (-t) - Real.exp (-x * t)) / t| ≤ B t := by
        dsimp [B]; linarith [abs_nonneg (G t)]
      linarith [le_abs_self ((Real.exp (-t) - Real.exp (-x * t)) / t)]
  have hF_lim : ∀ᵐ t ∂μ, Tendsto (fun N : ℕ ↦ F N t) atTop (𝓝 (G t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hu0 : 0 < 1 - Real.exp (-t) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
    have hu1 : 1 - Real.exp (-t) < 1 := by linarith [Real.exp_pos (-t)]
    have hlog_sum : HasSum (fun n : ℕ ↦ (1 - Real.exp (-t)) ^ (n + 1) / ((n : ℝ) + 1)) t := by
      have h := Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_pos hu0]; exact hu1)
      have hlog : -Real.log (1 - (1 - Real.exp (-t))) = t := by
        rw [sub_sub_cancel, Real.log_exp]; ring
      rwa [hlog] at h
    have hquot :
        Tendsto
          (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), (1 - Real.exp (-t)) ^ n / ((n : ℝ) + 1))
          atTop (𝓝 (t / (1 - Real.exp (-t)))) := by
      have ht_sum := (hlog_sum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).div_const
        (1 - Real.exp (-t))
      refine ht_sum.congr fun N ↦ ?_
      simp only [Function.comp_apply, Finset.sum_div]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [pow_succ']; field_simp [hu0.ne']
    have hlim : Tendsto (fun N : ℕ ↦ F N t) atTop
        (𝓝 (Real.exp (-t) / t - Real.exp (-x * t) / t * (t / (1 - Real.exp (-t))))) :=
      tendsto_const_nhds.sub (hquot.const_mul _)
    have hge : Real.exp (-t) / t - Real.exp (-x * t) / t * (t / (1 - Real.exp (-t))) = G t := by
      dsimp [G]; field_simp [ht.ne', hu0.ne']
    rwa [hge] at hlim
  have hdct := tendsto_integral_of_dominated_convergence (μ := μ) (bound := B)
    (fun N ↦ Measurable.aestronglyMeasurable (by fun_prop)) hB_int hF_bound hF_lim
  have hreal_lim :
      Tendsto
        (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1),
          (1 / ((n : ℝ) + 1)) *
            ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (-1 : ℝ) ^ k * Real.log (x + (k : ℝ)))
        atTop (𝓝 (Real.digamma x)) := by
    simp_rw [sum_range_guilleraSondow_real hx]
    rwa [Real.digamma_eq_integral_Ioi hx]
  have htail_nonneg (m : ℕ) :
      0 ≤ -(1 / (((m + 1 : ℕ) : ℝ) + 1)) *
        ∑ k ∈ Finset.range (m + 2),
          ((m + 1).choose k : ℝ) * (-1 : ℝ) ^ k * Real.log (x + (k : ℝ)) := by
    rw [forwardDiff_log_real_succ hx m, neg_mul, mul_neg, neg_neg]
    refine mul_nonneg (by positivity) ?_
    exact setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) ↦ by
      have hu0 : 0 ≤ 1 - Real.exp (-t) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le))
      positivity
  have htail_tendsto :
      Tendsto
        (fun N : ℕ ↦ ∑ m ∈ Finset.range N,
          -(1 / (((m + 1 : ℕ) : ℝ) + 1)) *
            ∑ k ∈ Finset.range (m + 2),
              ((m + 1).choose k : ℝ) * (-1 : ℝ) ^ k * Real.log (x + (k : ℝ)))
        atTop (𝓝 (Real.log x - Real.digamma x)) := by
    have hsplit :
        (fun N : ℕ ↦ ∑ m ∈ Finset.range N,
          -(1 / (((m + 1 : ℕ) : ℝ) + 1)) *
            ∑ k ∈ Finset.range (m + 2),
              ((m + 1).choose k : ℝ) * (-1 : ℝ) ^ k * Real.log (x + (k : ℝ))) =
          fun N : ℕ ↦ Real.log x -
            ∑ n ∈ Finset.range (N + 1),
              (1 / ((n : ℝ) + 1)) *
                ∑ k ∈ Finset.range (n + 1),
                  (n.choose k : ℝ) * (-1 : ℝ) ^ k * Real.log (x + (k : ℝ)) := by
      ext N
      rw [Finset.sum_range_succ']
      simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add, div_one, one_mul,
        Nat.choose_zero_right, pow_zero, add_zero, Finset.sum_neg_distrib, neg_mul]
      push_cast
      ring
    rw [hsplit]
    exact tendsto_const_nhds.sub hreal_lim
  have htail_summ :=
    ((hasSum_iff_tendsto_nat_of_nonneg htail_nonneg (Real.log x - Real.digamma x)).mpr
      htail_tendsto).summable
  rw [← summable_nat_add_iff 1]
  refine htail_summ.congr fun m ↦ ?_
  rw [guilleraSondowTerm_ofReal_eq hx (m + 1), Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (by linarith [htail_nonneg m])]
  ring

private lemma hasSum_guilleraSondowTerm_ofReal {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ guilleraSondowTerm n (x : ℂ)) (Complex.digamma (x : ℂ)) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let F : ℕ → ℝ → ℝ := fun N t ↦
    Real.exp (-t) / t -
      Real.exp (-x * t) / t * ∑ n ∈ Finset.range (N + 1), (1 - Real.exp (-t)) ^ n / ((n : ℝ) + 1)
  let G : ℝ → ℝ := fun t ↦ Real.exp (-t) / t - Real.exp (-x * t) / (1 - Real.exp (-t))
  let B : ℝ → ℝ := fun t ↦ |G t| + |(Real.exp (-t) - Real.exp (-x * t)) / t|
  have hB_int : Integrable B μ :=
    (Real.integrableOn_gauss_digamma_Ioi hx).norm.add (frullani_pos_real hx).1.norm
  have hF_bound (N : ℕ) : ∀ᵐ t ∂μ, ‖F N t‖ ≤ B t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hu0 : 0 < 1 - Real.exp (-t) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
    have hu1 : 1 - Real.exp (-t) < 1 := by linarith [Real.exp_pos (-t)]
    have hlog_sum : HasSum (fun n : ℕ ↦ (1 - Real.exp (-t)) ^ (n + 1) / ((n : ℝ) + 1)) t := by
      have h := Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_pos hu0]; exact hu1)
      have hlog : -Real.log (1 - (1 - Real.exp (-t))) = t := by
        rw [sub_sub_cancel, Real.log_exp]; ring
      rwa [hlog] at h
    have hsum_le :
        (∑ n ∈ Finset.range (N + 1), (1 - Real.exp (-t)) ^ n / ((n : ℝ) + 1)) ≤
          t / (1 - Real.exp (-t)) := by
      have hmul :
          (1 - Real.exp (-t)) *
              (∑ n ∈ Finset.range (N + 1), (1 - Real.exp (-t)) ^ n / ((n : ℝ) + 1)) =
            ∑ n ∈ Finset.range (N + 1), (1 - Real.exp (-t)) ^ (n + 1) / ((n : ℝ) + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [pow_succ']; ring
      rw [le_div_iff₀' hu0, hmul]
      exact (hlog_sum.summable.sum_le_tsum (Finset.range (N + 1))
        (fun _ _ ↦ by positivity)).trans_eq hlog_sum.tsum_eq
    have hsum_ge :
        1 ≤ ∑ n ∈ Finset.range (N + 1), (1 - Real.exp (-t)) ^ n / ((n : ℝ) + 1) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_add, pow_zero, div_one]
      linarith [Finset.sum_nonneg (s := Finset.range N)
        (f := fun n : ℕ ↦ (1 - Real.exp (-t)) ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + 1))
        fun _ _ ↦ by positivity]
    have hlow : G t ≤ F N t := by
      dsimp only [G, F]
      have h1 : Real.exp (-x * t) / t *
          (∑ n ∈ Finset.range (N + 1), (1 - Real.exp (-t)) ^ n / ((n : ℝ) + 1)) ≤
          Real.exp (-x * t) / (1 - Real.exp (-t)) := by
        calc
          Real.exp (-x * t) / t *
              (∑ n ∈ Finset.range (N + 1), (1 - Real.exp (-t)) ^ n / ((n : ℝ) + 1))
            ≤ Real.exp (-x * t) / t * (t / (1 - Real.exp (-t))) := by gcongr
          _ = Real.exp (-x * t) / (1 - Real.exp (-t)) := by field_simp [ht.ne', hu0.ne']
      linarith
    have hhigh : F N t ≤ (Real.exp (-t) - Real.exp (-x * t)) / t := by
      dsimp only [F]
      have h2 : Real.exp (-x * t) / t * 1 ≤
          Real.exp (-x * t) / t *
            (∑ n ∈ Finset.range (N + 1), (1 - Real.exp (-t)) ^ n / ((n : ℝ) + 1)) := by gcongr
      rw [sub_div]
      linarith
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩
    · have h1 : -B t ≤ -|G t| := by
        dsimp [B]; linarith [abs_nonneg ((Real.exp (-t) - Real.exp (-x * t)) / t)]
      linarith [neg_abs_le (G t)]
    · have h2 : |(Real.exp (-t) - Real.exp (-x * t)) / t| ≤ B t := by
        dsimp [B]; linarith [abs_nonneg (G t)]
      linarith [le_abs_self ((Real.exp (-t) - Real.exp (-x * t)) / t)]
  have hF_lim : ∀ᵐ t ∂μ, Tendsto (fun N : ℕ ↦ F N t) atTop (𝓝 (G t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hu0 : 0 < 1 - Real.exp (-t) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
    have hu1 : 1 - Real.exp (-t) < 1 := by linarith [Real.exp_pos (-t)]
    have hlog_sum : HasSum (fun n : ℕ ↦ (1 - Real.exp (-t)) ^ (n + 1) / ((n : ℝ) + 1)) t := by
      have h := Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_pos hu0]; exact hu1)
      have hlog : -Real.log (1 - (1 - Real.exp (-t))) = t := by
        rw [sub_sub_cancel, Real.log_exp]; ring
      rwa [hlog] at h
    have hquot :
        Tendsto
          (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), (1 - Real.exp (-t)) ^ n / ((n : ℝ) + 1))
          atTop (𝓝 (t / (1 - Real.exp (-t)))) := by
      have ht_sum := (hlog_sum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).div_const
        (1 - Real.exp (-t))
      refine ht_sum.congr fun N ↦ ?_
      simp only [Function.comp_apply, Finset.sum_div]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [pow_succ']; field_simp [hu0.ne']
    have hlim : Tendsto (fun N : ℕ ↦ F N t) atTop
        (𝓝 (Real.exp (-t) / t - Real.exp (-x * t) / t * (t / (1 - Real.exp (-t))))) :=
      tendsto_const_nhds.sub (hquot.const_mul _)
    have hge : Real.exp (-t) / t - Real.exp (-x * t) / t * (t / (1 - Real.exp (-t))) = G t := by
      dsimp [G]; field_simp [ht.ne', hu0.ne']
    rwa [hge] at hlim
  have hdct := tendsto_integral_of_dominated_convergence (μ := μ) (bound := B)
    (fun N ↦ Measurable.aestronglyMeasurable (by fun_prop)) hB_int hF_bound hF_lim
  have hreal_lim :
      Tendsto
        (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
          (1 / ((n : ℝ) + 1)) *
            ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (-1 : ℝ) ^ k * Real.log (x + (k : ℝ)))
        atTop (𝓝 (Real.digamma x)) := by
    have hshift :
        Tendsto
          (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1),
            (1 / ((n : ℝ) + 1)) *
              ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (-1 : ℝ) ^ k * Real.log (x + (k : ℝ)))
          atTop (𝓝 (Real.digamma x)) := by
      simp_rw [sum_range_guilleraSondow_real hx]
      rwa [Real.digamma_eq_integral_Ioi hx]
    exact (tendsto_add_atTop_iff_nat 1).mp hshift
  have hcomplex_lim :
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, guilleraSondowTerm n (x : ℂ))
        atTop (𝓝 (Complex.digamma (x : ℂ))) := by
    have hc := (Complex.continuous_ofReal.tendsto (Real.digamma x)).comp hreal_lim
    rw [← Complex.digamma_ofReal] at hc
    refine hc.congr fun N ↦ ?_
    simp only [Function.comp_apply, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun n _ ↦ (guilleraSondowTerm_ofReal_eq hx n).symm
  exact (hasSum_iff_tendsto_nat_of_summable_norm (summable_norm_guilleraSondowTerm_ofReal hx)).mpr
    hcomplex_lim

private lemma summable_factorial_div_add_one_mul_prod {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    Summable (fun n : ℕ ↦
      (n.factorial : ℝ) / (((n : ℝ) + 1) * ∏ k ∈ Finset.range (n + 1), (σ + (k : ℝ)))) := by
  let c : ℕ → ℝ := fun n ↦ (n.factorial : ℝ) / ∏ k ∈ Finset.range (n + 1), (σ + (k : ℝ))
  have hc_nonneg (n : ℕ) : 0 ≤ c n := by
    dsimp [c]
    have hprod : 0 < ∏ k ∈ Finset.range (n + 1), (σ + (k : ℝ)) :=
      Finset.prod_pos fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
    positivity
  have hc_step (n : ℕ) :
      c n - c (n + 1) =
        σ * ((n.factorial : ℝ) / ∏ k ∈ Finset.range (n + 2), (σ + (k : ℝ))) := by
    dsimp [c]
    have hprod : 0 < ∏ k ∈ Finset.range (n + 1), (σ + (k : ℝ)) :=
      Finset.prod_pos fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hsn : 0 < σ + ((n + 1 : ℕ) : ℝ) := by positivity
    rw [Finset.prod_range_succ _ (n + 1), Nat.factorial_succ]
    push_cast
    field_simp [hprod.ne', hsn.ne']
    ring
  have hsum_le (N : ℕ) :
      (∑ n ∈ Finset.range N,
        (n.factorial : ℝ) / (((n : ℝ) + 1) * ∏ k ∈ Finset.range (n + 1), (σ + (k : ℝ)))) ≤
        2 / σ ^ 2 := by
    have hterm_le (n : ℕ) :
        (n.factorial : ℝ) / (((n : ℝ) + 1) * ∏ k ∈ Finset.range (n + 1), (σ + (k : ℝ))) ≤
          (2 / σ) * (c n - c (n + 1)) := by
      rw [hc_step n]
      have hprod : 0 < ∏ k ∈ Finset.range (n + 1), (σ + (k : ℝ)) :=
        Finset.prod_pos fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hsn : 0 < σ + ((n + 1 : ℕ) : ℝ) := by positivity
      rw [Finset.prod_range_succ _ (n + 1)]
      have h2 : σ + ((n + 1 : ℕ) : ℝ) ≤ 2 * ((n : ℝ) + 1) := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
      calc
        (n.factorial : ℝ) / (((n : ℝ) + 1) * ∏ k ∈ Finset.range (n + 1), (σ + (k : ℝ)))
          = (2 * (n.factorial : ℝ)) /
              ((2 * ((n : ℝ) + 1)) * ∏ k ∈ Finset.range (n + 1), (σ + (k : ℝ))) := by
            field_simp [hprod.ne']
        _ ≤ (2 * (n.factorial : ℝ)) /
              ((∏ k ∈ Finset.range (n + 1), (σ + (k : ℝ))) * (σ + ((n + 1 : ℕ) : ℝ))) := by
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
            rw [mul_comm (∏ k ∈ Finset.range (n + 1), (σ + (k : ℝ)))]
            exact mul_le_mul_of_nonneg_right h2 hprod.le
        _ = (2 / σ) * (σ * ((n.factorial : ℝ) /
              ((∏ k ∈ Finset.range (n + 1), (σ + (k : ℝ))) * (σ + ((n + 1 : ℕ) : ℝ))))) := by
            field_simp [hσ0.ne', hprod.ne', hsn.ne']
    calc
      (∑ n ∈ Finset.range N,
          (n.factorial : ℝ) / (((n : ℝ) + 1) * ∏ k ∈ Finset.range (n + 1), (σ + (k : ℝ))))
        ≤ ∑ n ∈ Finset.range N, (2 / σ) * (c n - c (n + 1)) :=
          Finset.sum_le_sum fun n _ ↦ hterm_le n
      _ = (2 / σ) * ∑ n ∈ Finset.range N, (c n - c (n + 1)) := (Finset.mul_sum _ _ _).symm
      _ = (2 / σ) * (c 0 - c N) := by rw [Finset.sum_range_sub']
      _ ≤ (2 / σ) * (1 / σ) := by
          have hc0 : c 0 = 1 / σ := by simp [c]
          gcongr
          linarith [hc_nonneg N]
      _ = 2 / σ ^ 2 := by ring
  exact summable_of_sum_range_le (fun n ↦ by
    have hprod : 0 < ∏ k ∈ Finset.range (n + 1), (σ + (k : ℝ)) :=
      Finset.prod_pos fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
    positivity) hsum_le

private lemma norm_deriv_guilleraSondowTerm_le (n : ℕ) {σ : ℝ} (hσ0 : 0 < σ) {w : ℂ}
    (hw : σ ≤ w.re) :
    ‖(1 / ((n : ℂ) + 1)) *
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * ((-1 : ℂ) ^ k / (w + (k : ℂ)))‖ ≤
      (n.factorial : ℝ) / (((n : ℝ) + 1) * ∏ k ∈ Finset.range (n + 1), (σ + (k : ℝ))) := by
  have hw0 : 0 < w.re := hσ0.trans_le hw
  rw [deriv_guilleraSondowTerm_eq_inv_prod n hw0, norm_div, Complex.norm_natCast, norm_mul,
    norm_mul]
  have hn1 : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
    simpa [Nat.cast_add, Nat.cast_one] using Complex.norm_natCast (n + 1)
  have hprod_eq : ‖w‖ * ‖∏ k ∈ Finset.Icc 1 n, (w + (k : ℂ))‖ =
      ∏ k ∈ Finset.range (n + 1), ‖w + (k : ℂ)‖ := by
    rw [Finset.prod_range_succ', Nat.cast_zero, add_zero, mul_comm _ ‖w‖, Complex.norm_prod]
    congr 1
    refine Finset.prod_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by omega))
      (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun j hj ↦ by
        rw [Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        simp)
  rw [hn1, hprod_eq]
  have hprod_pos : 0 < ∏ k ∈ Finset.range (n + 1), (σ + (k : ℝ)) :=
    Finset.prod_pos fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  gcongr with k _
  calc
    σ + (k : ℝ) ≤ (w + (k : ℂ)).re := by simp only [add_re, natCast_re]; linarith
    _ ≤ ‖w + (k : ℂ)‖ := Complex.re_le_norm _

private lemma norm_guilleraSondowTerm_sub_ofReal_le (n : ℕ) {σ : ℝ} (hσ0 : 0 < σ) {z : ℂ}
    (hz : σ ≤ z.re) :
    ‖guilleraSondowTerm n z - guilleraSondowTerm n (z.re : ℂ)‖ ≤
      |z.im| *
        ((n.factorial : ℝ) / (((n : ℝ) + 1) * ∏ k ∈ Finset.range (n + 1), (σ + (k : ℝ)))) := by
  have hz_pos : 0 < z.re := hσ0.trans_le hz
  let γ : ℝ → ℂ := fun t ↦ (z.re : ℂ) + (t : ℂ) * Complex.I
  let g : ℝ → ℂ := fun t ↦
    Complex.I * ((1 / ((n : ℂ) + 1)) *
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * ((-1 : ℂ) ^ k / (γ t + (k : ℂ))))
  have hγ_re (t : ℝ) : (γ t).re = z.re := by simp [γ]
  have hγ_deriv (t : ℝ) : HasDerivAt γ Complex.I t := by
    simpa [γ] using ((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I).const_add (z.re : ℂ)
  have hcomp (t : ℝ) : HasDerivAt (fun s : ℝ ↦ guilleraSondowTerm n (γ s)) (g t) t := by
    have hd := (hasDerivAt_guilleraSondowTerm n (by rw [hγ_re t]; exact hz_pos)).comp t (hγ_deriv t)
    refine hd.congr_deriv ?_
    dsimp [g]; ring
  have hg_cont : Continuous g := by
    dsimp [g]
    refine continuous_const.mul (continuous_const.mul ?_)
    induction Finset.range (n + 1) using Finset.induction with
    | empty => simpa using continuous_const
    | @insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      refine Continuous.add ?_ ih
      refine continuous_const.mul (continuous_const.div (by fun_prop) fun t h0 ↦ ?_)
      have hre := congrArg Complex.re h0
      simp only [γ, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, natCast_re, zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) k]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := z.im)
    (fun t _ ↦ hcomp t) (hg_cont.intervalIntegrable _ _)
  have hγ0 : γ 0 = (z.re : ℂ) := by simp [γ]
  have hγy : γ z.im = z := by
    apply Complex.ext <;> simp [γ]
  rw [hγ0, hγy] at hftc
  rw [← hftc]
  have hnorm_g (t : ℝ) :
      ‖g t‖ ≤
        (n.factorial : ℝ) / (((n : ℝ) + 1) * ∏ k ∈ Finset.range (n + 1), (σ + (k : ℝ))) := by
    dsimp [g]
    rw [norm_mul, Complex.norm_I, one_mul]
    exact norm_deriv_guilleraSondowTerm_le n hσ0 (by rw [hγ_re t]; exact hz)
  calc
    ‖∫ t in (0 : ℝ)..z.im, g t‖
      ≤ ((n.factorial : ℝ) /
            (((n : ℝ) + 1) * ∏ k ∈ Finset.range (n + 1), (σ + (k : ℝ)))) * |z.im - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ hnorm_g t
    _ = |z.im| * ((n.factorial : ℝ) /
          (((n : ℝ) + 1) * ∏ k ∈ Finset.range (n + 1), (σ + (k : ℝ)))) := by rw [sub_zero]; ring

private lemma norm_guilleraSondowTerm_ofReal_le (n : ℕ) {σ x : ℝ} (hσ0 : 0 < σ) (hx : σ ≤ x) :
    ‖guilleraSondowTerm n (x : ℂ)‖ ≤
      ‖guilleraSondowTerm n (σ : ℂ)‖ + |Real.log x| := by
  have hx0 : 0 < x := hσ0.trans_le hx
  cases n with
  | zero =>
    rw [guilleraSondowTerm_ofReal_eq hx0 0]
    simp only [Nat.cast_zero, Nat.cast_one, zero_add, div_one, Finset.range_one,
      Finset.sum_singleton, Nat.choose_zero_right, pow_zero, one_mul, mul_one, add_zero,
      Complex.norm_real, Real.norm_eq_abs]
    linarith [norm_nonneg (guilleraSondowTerm 0 (σ : ℂ))]
  | succ m =>
    have hval (y : ℝ) (hy : 0 < y) :
        ‖guilleraSondowTerm (m + 1) (y : ℂ)‖ =
          (1 / (((m + 1 : ℕ) : ℝ) + 1)) *
            ∫ t in Ioi (0 : ℝ), Real.exp (-y * t) * (1 - Real.exp (-t)) ^ (m + 1) / t := by
      rw [guilleraSondowTerm_ofReal_eq hy (m + 1), forwardDiff_log_real_succ hy m, mul_neg,
        Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg]
      refine mul_nonneg (by positivity) ?_
      exact setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) ↦ by
        have hu0 : 0 ≤ 1 - Real.exp (-t) :=
          sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le))
        positivity
    rw [hval x hx0, hval σ hσ0]
    have hle_int :
        (1 / (((m + 1 : ℕ) : ℝ) + 1)) *
            ∫ t in Ioi (0 : ℝ), Real.exp (-x * t) * (1 - Real.exp (-t)) ^ (m + 1) / t ≤
          (1 / (((m + 1 : ℕ) : ℝ) + 1)) *
            ∫ t in Ioi (0 : ℝ), Real.exp (-σ * t) * (1 - Real.exp (-t)) ^ (m + 1) / t := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine setIntegral_mono_on (integrableOn_exp_neg_mul_pow_succ_div_t hx0 m)
        (integrableOn_exp_neg_mul_pow_succ_div_t hσ0 m) measurableSet_Ioi
        fun t (ht : 0 < t) ↦ ?_
      have hu0 : 0 ≤ 1 - Real.exp (-t) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le))
      gcongr
    linarith [abs_nonneg (Real.log x)]

private lemma summable_guilleraSondowTerm {z : ℂ} (hz : 0 < z.re) :
    Summable (fun n : ℕ ↦ guilleraSondowTerm n z) := by
  let σ : ℝ := min (z.re) (1 / 2)
  have hσ0 : 0 < σ := lt_min hz (by norm_num)
  have hσ1 : σ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hσz : σ ≤ z.re := min_le_left _ _
  have hM_sum : Summable (fun n : ℕ ↦ |z.im| *
      ((n.factorial : ℝ) / (((n : ℝ) + 1) * ∏ k ∈ Finset.range (n + 1), (σ + (k : ℝ))))) :=
    (summable_factorial_div_add_one_mul_prod hσ0 hσ1).mul_left |z.im|
  have hdiff_sum :
      Summable (fun n : ℕ ↦ guilleraSondowTerm n z - guilleraSondowTerm n (z.re : ℂ)) :=
    hM_sum.of_norm_bounded fun n ↦ norm_guilleraSondowTerm_sub_ofReal_le n hσ0 hσz
  have hre_sum : Summable (fun n : ℕ ↦ guilleraSondowTerm n (z.re : ℂ)) :=
    (hasSum_guilleraSondowTerm_ofReal hz).summable
  simpa using hdiff_sum.add hre_sum

private lemma exists_ball_guilleraSondow_bound {w : ℂ} (hw : 0 < w.re) :
    ∃ δ > 0, ∃ u : ℕ → ℝ, Summable u ∧
      Metric.ball w δ ⊆ {z : ℂ | 0 < z.re} ∧
      ∀ n : ℕ, ∀ z ∈ Metric.ball w δ, ‖guilleraSondowTerm n z‖ ≤ u n := by
  let σ : ℝ := min (w.re / 2) (1 / 2)
  have hσ0 : 0 < σ := lt_min (half_pos hw) (by norm_num)
  have hσ1 : σ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let δ : ℝ := w.re / 2
  have hδ : 0 < δ := half_pos hw
  have hball_sub : Metric.ball w δ ⊆ {z : ℂ | 0 < z.re} := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hre : |z.re - w.re| ≤ ‖z - w‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - w)
    have hlow : w.re - δ < z.re := by linarith [(abs_lt.mp (hre.trans_lt hz)).1]
    change 0 < z.re
    dsimp [δ] at hlow
    linarith
  let Clog : ℝ := max |Real.log σ| |Real.log (w.re + δ)|
  let u : ℕ → ℝ := fun n ↦
    ‖guilleraSondowTerm n (σ : ℂ)‖ + (if n = 0 then Clog else 0) +
      (|w.im| + δ) *
        ((n.factorial : ℝ) / (((n : ℝ) + 1) * ∏ k ∈ Finset.range (n + 1), (σ + (k : ℝ))))
  have hsingle : Summable (fun n : ℕ ↦ if n = 0 then Clog else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp at hn; simp [hn]
  have hu_sum : Summable u :=
    ((summable_norm_guilleraSondowTerm_ofReal hσ0).add hsingle).add
      ((summable_factorial_div_add_one_mul_prod hσ0 hσ1).mul_left (|w.im| + δ))
  refine ⟨δ, hδ, u, hu_sum, hball_sub, fun n z hz ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hre : |z.re - w.re| ≤ ‖z - w‖ := by
    simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - w)
  have him : |z.im - w.im| ≤ ‖z - w‖ := by
    simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - w)
  have hlow : w.re / 2 ≤ z.re := by
    have := (abs_lt.mp (hre.trans_lt hz)).1
    dsimp [δ] at this
    linarith
  have hhigh : z.re ≤ w.re + δ := by
    have := (abs_lt.mp (hre.trans_lt hz)).2
    linarith
  have him_le : |z.im| ≤ |w.im| + δ := by
    have h1 := (abs_lt.mp (him.trans_lt hz)).1
    have h2 := (abs_lt.mp (him.trans_lt hz)).2
    rw [abs_le]
    constructor <;> linarith [neg_abs_le w.im, le_abs_self w.im]
  have hσz : σ ≤ z.re := (min_le_left _ _).trans hlow
  have hsub := norm_guilleraSondowTerm_sub_ofReal_le n hσ0 hσz
  have htri : ‖guilleraSondowTerm n z‖ ≤
      ‖guilleraSondowTerm n z - guilleraSondowTerm n (z.re : ℂ)‖ +
        ‖guilleraSondowTerm n (z.re : ℂ)‖ := by
    simpa using norm_add_le (guilleraSondowTerm n z - guilleraSondowTerm n (z.re : ℂ))
      (guilleraSondowTerm n (z.re : ℂ))
  have hterm_nonneg : 0 ≤ (n.factorial : ℝ) /
      (((n : ℝ) + 1) * ∏ k ∈ Finset.range (n + 1), (σ + (k : ℝ))) := by
    have hprod : 0 < ∏ k ∈ Finset.range (n + 1), (σ + (k : ℝ)) :=
      Finset.prod_pos fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
    positivity
  have h1 : |z.im| * ((n.factorial : ℝ) /
      (((n : ℝ) + 1) * ∏ k ∈ Finset.range (n + 1), (σ + (k : ℝ)))) ≤
      (|w.im| + δ) * ((n.factorial : ℝ) /
        (((n : ℝ) + 1) * ∏ k ∈ Finset.range (n + 1), (σ + (k : ℝ)))) :=
    mul_le_mul_of_nonneg_right him_le hterm_nonneg
  cases n with
  | zero =>
    have hlog_le : |Real.log z.re| ≤ Clog := by
      have hz0 : 0 < z.re := hσ0.trans_le hσz
      rcases le_total 1 z.re with hz1 | hz1
      · rw [abs_of_nonneg (Real.log_nonneg hz1)]
        have h1 : Real.log z.re ≤ Real.log (w.re + δ) := Real.log_le_log hz0 hhigh
        exact h1.trans ((le_abs_self _).trans (le_max_right _ _))
      · rw [abs_of_nonpos (Real.log_nonpos hz0.le hz1)]
        have h1 : -Real.log z.re ≤ -Real.log σ :=
          neg_le_neg (Real.log_le_log hσ0 hσz)
        have h2 : -Real.log σ ≤ |Real.log σ| := neg_le_abs _
        exact (h1.trans h2).trans (le_max_left _ _)
    have hre0 := norm_guilleraSondowTerm_ofReal_le 0 hσ0 hσz
    dsimp [u] at *
    linarith
  | succ m =>
    have hrem := norm_guilleraSondowTerm_ofReal_le (m + 1) hσ0 hσz
    have hval_eq : ‖guilleraSondowTerm (m + 1) (z.re : ℂ)‖ ≤
        ‖guilleraSondowTerm (m + 1) (σ : ℂ)‖ := by
      have hre0 : 0 < z.re := hσ0.trans_le hσz
      have hval (y : ℝ) (hy : 0 < y) :
          ‖guilleraSondowTerm (m + 1) (y : ℂ)‖ =
            (1 / (((m + 1 : ℕ) : ℝ) + 1)) *
              ∫ t in Ioi (0 : ℝ), Real.exp (-y * t) * (1 - Real.exp (-t)) ^ (m + 1) / t := by
        rw [guilleraSondowTerm_ofReal_eq hy (m + 1), forwardDiff_log_real_succ hy m, mul_neg,
          Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg]
        refine mul_nonneg (by positivity) ?_
        exact setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) ↦ by
          have hu0 : 0 ≤ 1 - Real.exp (-t) :=
            sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le))
          positivity
      rw [hval z.re hre0, hval σ hσ0]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine setIntegral_mono_on (integrableOn_exp_neg_mul_pow_succ_div_t hre0 m)
        (integrableOn_exp_neg_mul_pow_succ_div_t hσ0 m) measurableSet_Ioi
        fun t (ht : 0 < t) ↦ ?_
      have hu0 : 0 ≤ 1 - Real.exp (-t) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le))
      gcongr
    dsimp [u]
    linarith

/-- **Guillera–Sondow–Boyadzhiev representation of the digamma function** (`Eq. (2)` of
`arXiv:2411.11849v1`): for all $z \in \mathbb{C}$ with
$\mathrm{Re}(z) > 0$,
$\psi(z) = \sum_{n=0}^\infty \frac{1}{n + 1} \sum_{k=0}^n \binom{n}{k} (-1)^k \ln(z + k)$. -/
theorem hasSum_digamma_forwardDiff {z : ℂ} (hz : 0 < z.re) :
    HasSum (fun n : ℕ ↦ guilleraSondowTerm n z) (Complex.digamma z) := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := convex_halfSpace_re_gt 0
  let F : ℂ → ℂ := fun w ↦ ∑' n : ℕ, guilleraSondowTerm n w
  have hF_diff : DifferentiableOn ℂ F U := by
    intro w (hw : 0 < w.re)
    obtain ⟨δ, hδ, u, hu_sum, hball_sub, hbound⟩ := exists_ball_guilleraSondow_bound hw
    have hd := differentiableOn_tsum_of_summable_norm hu_sum
      (fun n z' hz' ↦
        (hasDerivAt_guilleraSondowTerm n (hball_sub hz')).differentiableAt.differentiableWithinAt)
      Metric.isOpen_ball hbound
    exact ((hd w (Metric.mem_ball_self hδ)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))).differentiableWithinAt
  have hF_ana : AnalyticOnNhd ℂ F U := hF_diff.analyticOnNhd hU_open
  have hdig_ana : AnalyticOnNhd ℂ Complex.digamma U := by
    have h0 := Complex.analyticOnNhd_polygamma 0
    have hsub : U ⊆ {w : ℂ | ∀ k : ℕ, w + k ≠ 0} := fun w (hw : 0 < w.re) k hwk ↦ by
      have hre := congrArg Complex.re hwk
      simp only [add_re, natCast_re, zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) k]
    refine (h0.mono hsub).congr hU_open fun w _ ↦ ?_
    rw [Complex.polygamma_zero]
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), F w = Complex.digamma w := by
    rw [Filter.Frequently, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    rintro ⟨ε, hε, hball⟩
    let x : ℝ := 1 + min (ε / 2) (1 / 2)
    have hx_pos : 0 < x := by
      have : 0 < min (ε / 2) (1 / 2) := lt_min (half_pos hε) (by norm_num)
      linarith
    have hx_dist : dist (x : ℂ) 1 < ε := by
      rw [Complex.dist_eq, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      have h1 : 0 < min (ε / 2) (1 / 2) := lt_min (half_pos hε) (by norm_num)
      have h2 : min (ε / 2) (1 / 2) ≤ ε / 2 := min_le_left _ _
      rw [abs_of_pos (by dsimp [x]; linarith)]
      dsimp [x]; linarith
    have hx_ne : (x : ℂ) ≠ 1 := by
      intro h1
      have hre := congrArg Complex.re h1
      simp only [ofReal_re, one_re, x] at hre
      have : 0 < min (ε / 2) (1 / 2) := lt_min (half_pos hε) (by norm_num)
      linarith
    exact hball hx_dist hx_ne (hasSum_guilleraSondowTerm_ofReal hx_pos).tsum_eq
  have heq_on : EqOn F Complex.digamma U :=
    hF_ana.eqOn_of_preconnected_of_frequently_eq hdig_ana hU_conv.isPreconnected
      (show (1 : ℂ) ∈ U by simp [U]) hfreq
  have hval : F z = Complex.digamma z := heq_on hz
  rw [← hval]
  exact (summable_guilleraSondowTerm hz).hasSum

/-- `tsum` form of the Guillera–Sondow–Boyadzhiev digamma representation for
$\mathrm{Re}(z) > 0$. -/
theorem digamma_eq_tsum_forwardDiff {z : ℂ} (hz : 0 < z.re) :
    Complex.digamma z = ∑' n : ℕ, guilleraSondowTerm n z :=
  (hasSum_digamma_forwardDiff hz).tsum_eq.symm

/-- **Trigamma forward-difference series** (`line 177` of `arXiv:2411.11849v1`): for all
$z \in \mathbb{C}$ with $\mathrm{Re}(z) > 0$,
$\psi^{(1)}(z) = \sum_{n=0}^\infty \frac{1}{n + 1} \sum_{k=0}^n \binom{n}{k}
\frac{(-1)^k}{z + k}$. -/
theorem hasSum_polygamma_one_forwardDiff {z : ℂ} (hz : 0 < z.re) :
    HasSum
      (fun n : ℕ ↦ (1 / ((n : ℂ) + 1)) *
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * ((-1 : ℂ) ^ k / (z + (k : ℂ))))
      (Complex.polygamma 1 z) := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  obtain ⟨δ, hδ, u, hu_sum, hball_sub, hbound⟩ := exists_ball_guilleraSondow_bound hz
  have hd := hasSum_deriv_of_summable_norm hu_sum
    (fun n w hw ↦
      (hasDerivAt_guilleraSondowTerm n (hball_sub hw)).differentiableAt.differentiableWithinAt)
    Metric.isOpen_ball hbound (Metric.mem_ball_self hδ)
  have hev : (fun w : ℂ ↦ ∑' n : ℕ, guilleraSondowTerm n w) =ᶠ[𝓝 z] Complex.digamma := by
    filter_upwards [hU_open.mem_nhds hz] with w hw
    exact (hasSum_digamma_forwardDiff hw).tsum_eq
  have hderiv_eq :
      deriv (fun w : ℂ ↦ ∑' n : ℕ, guilleraSondowTerm n w) z = Complex.polygamma 1 z := by
    rw [hev.deriv_eq, ← Complex.polygamma_one]
  rw [hderiv_eq] at hd
  refine hd.congr_fun fun n ↦ ?_
  exact (hasDerivAt_guilleraSondowTerm n hz).deriv.symm

/-- `tsum` form of the trigamma forward-difference series for $\mathrm{Re}(z) > 0$. -/
theorem polygamma_one_eq_tsum_forwardDiff {z : ℂ} (hz : 0 < z.re) :
    Complex.polygamma 1 z =
      ∑' n : ℕ, (1 / ((n : ℂ) + 1)) *
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * ((-1 : ℂ) ^ k / (z + (k : ℂ))) :=
  (hasSum_polygamma_one_forwardDiff hz).tsum_eq.symm

end Papers.arxiv_2411_11849
