module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Battey, Nancy Reid, "On the role of
   parametrization in models with a misspecified nuisance component", arXiv:2402.05708,
   https://arxiv.org/abs/2402.05708. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2402_05708.Defs
public import Papers.arxiv_2402_05708.TwoGroupPoisson
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.Poisson.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Concrete Stratified Two-Group Poisson Witness (`arXiv:2402.05708`)

This module constructs a concrete, non-degenerate, standard-Lean-axiom joint non-vacuity witness
for the stratified two-group Poisson consistency theorem `propCWPoisson`.

## Main declarations

- `propCWPoisson_witness`: `Fin 2` stratified two-group Poisson witness with non-gamma two-point
  random-effects distribution `(1 / 2) δ_{1/2} + (1 / 2) δ_{3/2}` instantiating `propCWPoisson`.
-/

namespace Papers.arxiv_2402_05708

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal RealInnerProductSpace InnerProductSpace Matrix

public section

section PropCWPoissonWitness

private lemma cwWitness_gamma_ratio_log (s : ℕ) {ω : ℝ} (hω : 0 < ω) :
    Real.log (Real.Gamma ((s : ℝ) + ω) / Real.Gamma ω) =
      ∑ k ∈ Finset.range s, Real.log (ω + (k : ℝ)) := by
  have hprod : Real.Gamma ((s : ℝ) + ω) / Real.Gamma ω =
      ∏ k ∈ Finset.range s, (ω + (k : ℝ)) := by
    induction s with
    | zero => simp [(Real.Gamma_pos_of_pos hω).ne']
    | succ k ih =>
      have hk : (k : ℝ) + ω ≠ 0 := by positivity
      rw [Nat.cast_add, Nat.cast_one, add_right_comm, Real.Gamma_add_one hk,
        mul_div_assoc, ih, Finset.prod_range_succ, mul_comm ((k : ℝ) + ω), add_comm (k : ℝ) ω]
  rw [hprod, Real.log_prod]
  intro k _
  positivity

private lemma cwWitness_stratum_hasDerivAt_omega {r₀ r₁ : Fin 2 → ℝ}
    (hrsum : ∀ j : Fin 2, r₀ j + r₁ j = 3) (j : Fin 2) {ω : ℝ} (hω : 0 < ω) (y : ℕ × ℕ) :
    HasDerivAt (fun ω' ↦ cwStratumLogLik r₀ r₁ j 0 1 ω' y)
      ((∑ k ∈ Finset.range (y.2 + y.1), (ω + (k : ℝ))⁻¹) - Real.log ((3 + ω) / ω) +
        (3 - ((y.2 + y.1 : ℕ) : ℝ)) / (3 + ω)) ω := by
  set s : ℕ := y.2 + y.1
  have hev : (fun ω' ↦ cwStratumLogLik r₀ r₁ j 0 1 ω' y) =ᶠ[𝓝 ω]
      fun ω' ↦ (∑ k ∈ Finset.range s, Real.log (ω' + (k : ℝ))) +
        ω' * Real.log ω' - ((s : ℝ) + ω') * Real.log (3 + ω') := by
    filter_upwards [eventually_gt_nhds hω] with ω' (hω' : 0 < ω')
    have hden : cwRiskDenom r₀ r₁ j 0 1 ω' = 3 + ω' := by
      simp only [cwRiskDenom_apply, cwRiskSum_apply, neg_zero, Real.exp_zero, mul_one, one_mul]
      exact congrArg (· + ω') (hrsum j)
    rw [cwStratumLogLik_apply, cwWitness_gamma_ratio_log s hω', hden]
    simp [s]
  have h1 : HasDerivAt (fun ω' ↦ ∑ k ∈ Finset.range s, Real.log (ω' + (k : ℝ)))
      (∑ k ∈ Finset.range s, (ω + (k : ℝ))⁻¹) ω :=
    HasDerivAt.fun_sum fun k _ ↦ by
      have hpos : ω + (k : ℝ) ≠ 0 := by positivity
      exact (((hasDerivAt_id' ω).add_const (k : ℝ)).log hpos).congr_deriv (one_div _)
  have h2 : HasDerivAt (fun ω' ↦ ω' * Real.log ω') (Real.log ω + 1) ω := by
    have := (hasDerivAt_id' ω).mul (Real.hasDerivAt_log hω.ne')
    refine this.congr_deriv ?_
    rw [one_mul, mul_inv_cancel₀ hω.ne', add_comm]
  have h3 : HasDerivAt (fun ω' ↦ ((s : ℝ) + ω') * Real.log (3 + ω'))
      (Real.log (3 + ω) + ((s : ℝ) + ω) / (3 + ω)) ω := by
    have hpos3 : 3 + ω ≠ 0 := by positivity
    have hlog3 : HasDerivAt (fun ω' ↦ Real.log (3 + ω')) (3 + ω)⁻¹ ω :=
      (((hasDerivAt_id' ω).const_add 3).log hpos3).congr_deriv (by ring)
    have hlin : HasDerivAt (fun ω' ↦ (s : ℝ) + ω') 1 ω := (hasDerivAt_id' ω).const_add (s : ℝ)
    exact (hlin.mul hlog3).congr_deriv (by ring)
  have hlog_div : Real.log ((3 + ω) / ω) = Real.log (3 + ω) - Real.log ω :=
    Real.log_div (by positivity) hω.ne'
  refine ((h1.add h2).sub h3).congr_of_eventuallyEq hev |>.congr_deriv ?_
  rw [hlog_div]; field_simp [(by positivity : 3 + ω ≠ 0)]; ring

private lemma cwWitness_harmonic_upper (s : ℕ) {ω : ℝ} (hω : 0 < ω) :
    ∑ k ∈ Finset.range s, (ω + (k : ℝ))⁻¹ ≤
      (s : ℝ) / ω - (s : ℝ) * ((s : ℝ) - 1) / (2 * ω ^ 2) + (s : ℝ) ^ 3 / ω ^ 3 := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hstep : (ω + (s : ℝ))⁻¹ ≤ 1 / ω - (s : ℝ) / ω ^ 2 + (s : ℝ) ^ 2 / ω ^ 3 := by
      have hsub : 1 / ω - (s : ℝ) / ω ^ 2 + (s : ℝ) ^ 2 / ω ^ 3 - (ω + (s : ℝ))⁻¹ =
          (s : ℝ) ^ 3 / (ω ^ 3 * (ω + (s : ℝ))) := by
        field_simp [hω.ne', (by positivity : ω + (s : ℝ) ≠ 0)]; ring
      have hnn : 0 ≤ (s : ℝ) ^ 3 / (ω ^ 3 * (ω + (s : ℝ))) := by positivity
      linarith
    have hdiff : ((s + 1 : ℕ) : ℝ) / ω -
          ((s + 1 : ℕ) : ℝ) * (((s + 1 : ℕ) : ℝ) - 1) / (2 * ω ^ 2) +
          ((s + 1 : ℕ) : ℝ) ^ 3 / ω ^ 3 -
        ((s : ℝ) / ω - (s : ℝ) * ((s : ℝ) - 1) / (2 * ω ^ 2) + (s : ℝ) ^ 3 / ω ^ 3) =
        1 / ω - (s : ℝ) / ω ^ 2 + (3 * (s : ℝ) ^ 2 + 3 * (s : ℝ) + 1) / ω ^ 3 := by
      push_cast; ring
    have hge : (s : ℝ) ^ 2 / ω ^ 3 ≤ (3 * (s : ℝ) ^ 2 + 3 * (s : ℝ) + 1) / ω ^ 3 := by
      have : (s : ℝ) ^ 2 ≤ 3 * (s : ℝ) ^ 2 + 3 * (s : ℝ) + 1 := by nlinarith
      exact div_le_div_of_nonneg_right this (by positivity)
    rw [Finset.sum_range_succ]
    linarith

private lemma cwWitness_poisson_desc_integral (r : ℝ≥0) (n : ℕ) :
    ∫ k : ℕ, (k.descFactorial n : ℝ) ∂poissonMeasure r = (r : ℝ) ^ n := by
  have hlin := TauCeti.Probability.lintegral_ofReal_poissonMeasure
    (fun k ↦ Nat.cast_nonneg (k.descFactorial n)) r
    (TauCeti.Probability.hasSum_descFactorial_poissonMeasure r n)
  have hint : Integrable (fun k : ℕ ↦ (k.descFactorial n : ℝ)) (poissonMeasure r) := by
    refine (TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r
      (p := (n : ℝ)) (Nat.cast_nonneg n)).mono'
      (StronglyMeasurable.aestronglyMeasurable .of_discrete)
      (Filter.Eventually.of_forall fun k ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.rpow_natCast]
    exact_mod_cast Nat.descFactorial_le_pow k n
  have hnn : (0 : ℕ → ℝ) ≤ᵐ[poissonMeasure r] fun k ↦ (k.descFactorial n : ℝ) :=
    Filter.Eventually.of_forall fun k ↦ Nat.cast_nonneg _
  rw [integral_eq_lintegral_of_nonneg_ae hnn hint.aestronglyMeasurable, hlin,
    ENNReal.toReal_ofReal (by positivity)]

private lemma cwWitness_poisson_sum_moments (a b : ℝ≥0) :
    let P := (poissonMeasure a).prod (poissonMeasure b)
    Integrable (fun y : ℕ × ℕ ↦ ((y.2 + y.1 : ℕ) : ℝ) ^ 3) P ∧
      ∫ y : ℕ × ℕ, ((y.2 + y.1 : ℕ) : ℝ) ∂P = (a : ℝ) + b ∧
      ∫ y : ℕ × ℕ, ((y.2 + y.1 : ℕ) : ℝ) ^ 2 ∂P = ((a : ℝ) + b) ^ 2 + ((a : ℝ) + b) ∧
      ∫ y : ℕ × ℕ, ((y.2 + y.1 : ℕ) : ℝ) ^ 3 ∂P =
        ((a : ℝ) + b) ^ 3 + 3 * ((a : ℝ) + b) ^ 2 + ((a : ℝ) + b) := by
  intro P
  have hi : ∀ (r : ℝ≥0) (m : ℕ), Integrable (fun k : ℕ ↦ (k : ℝ) ^ m) (poissonMeasure r) :=
    fun r m ↦ (TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r
      (Nat.cast_nonneg m)).congr (Filter.Eventually.of_forall fun k ↦ by simp [Real.rpow_natCast])
  have hi1 : ∀ r : ℝ≥0, Integrable (fun k : ℕ ↦ (k : ℝ)) (poissonMeasure r) :=
    fun r ↦ (hi r 1).congr (Filter.Eventually.of_forall fun k ↦ by simp)
  have hm1 : ∀ r : ℝ≥0, ∫ k : ℕ, (k : ℝ) ∂poissonMeasure r = r := fun r ↦ by
    have h := cwWitness_poisson_desc_integral r 1
    simp only [Nat.descFactorial_one, pow_one] at h
    exact h
  have heq2 : (fun k : ℕ ↦ (k : ℝ) ^ 2) = fun k : ℕ ↦ (k.descFactorial 2 : ℝ) + k := by
    ext k
    have h : k ^ 2 = k.descFactorial 2 + k := by
      rcases k with _ | _ | k
      · simp
      · simp
      · simp only [Nat.succ_descFactorial_succ, Nat.descFactorial_zero, mul_one]; ring
    exact_mod_cast h
  have hd2 : ∀ r : ℝ≥0, Integrable (fun k : ℕ ↦ (k.descFactorial 2 : ℝ)) (poissonMeasure r) :=
    fun r ↦ by
      have : (fun k : ℕ ↦ (k.descFactorial 2 : ℝ)) = fun k : ℕ ↦ (k : ℝ) ^ 2 - k :=
        funext fun k ↦ by rw [congrFun heq2 k]; ring
      rw [this]; exact (hi r 2).sub (hi1 r)
  have hm2 : ∀ r : ℝ≥0, ∫ k : ℕ, (k : ℝ) ^ 2 ∂poissonMeasure r = (r : ℝ) ^ 2 + r := fun r ↦ by
    rw [heq2]
    erw [integral_add (hd2 r) (hi1 r), cwWitness_poisson_desc_integral r 2, hm1 r]
  have hm3 : ∀ r : ℝ≥0,
      ∫ k : ℕ, (k : ℝ) ^ 3 ∂poissonMeasure r = (r : ℝ) ^ 3 + 3 * (r : ℝ) ^ 2 + r := fun r ↦ by
    have heq : (fun k : ℕ ↦ (k : ℝ) ^ 3) =
        fun k : ℕ ↦ (k.descFactorial 3 : ℝ) + 3 * (k.descFactorial 2 : ℝ) + k := by
      ext k
      have h : k ^ 3 = k.descFactorial 3 + 3 * k.descFactorial 2 + k := by
        rcases k with _ | _ | _ | k
        · simp
        · simp
        · simp
        · simp only [Nat.succ_descFactorial_succ, Nat.descFactorial_zero, mul_one]; ring
      exact_mod_cast h
    have hd3 : Integrable (fun k : ℕ ↦ (k.descFactorial 3 : ℝ)) (poissonMeasure r) := by
      have : (fun k : ℕ ↦ (k.descFactorial 3 : ℝ)) =
          fun k : ℕ ↦ (k : ℝ) ^ 3 - 3 * (k.descFactorial 2 : ℝ) - k :=
        funext fun k ↦ by rw [congrFun heq k]; ring
      rw [this]; exact ((hi r 3).sub ((hd2 r).const_mul 3)).sub (hi1 r)
    rw [heq]
    erw [integral_add (hd3.add ((hd2 r).const_mul 3)) (hi1 r),
      integral_add hd3 ((hd2 r).const_mul 3), integral_const_mul,
      cwWitness_poisson_desc_integral r 3, cwWitness_poisson_desc_integral r 2, hm1 r]
  have h1a : Integrable (fun y : ℕ × ℕ ↦ (y.1 : ℝ)) P :=
    ((hi a 1).comp_fst (poissonMeasure b)).congr (Filter.Eventually.of_forall fun y ↦ by simp)
  have h1b : Integrable (fun y : ℕ × ℕ ↦ (y.2 : ℝ)) P :=
    ((hi b 1).comp_snd (poissonMeasure a)).congr (Filter.Eventually.of_forall fun y ↦ by simp)
  have h2a : Integrable (fun y : ℕ × ℕ ↦ (y.1 : ℝ) ^ 2) P := (hi a 2).comp_fst (poissonMeasure b)
  have h2b : Integrable (fun y : ℕ × ℕ ↦ (y.2 : ℝ) ^ 2) P := (hi b 2).comp_snd (poissonMeasure a)
  have h3a : Integrable (fun y : ℕ × ℕ ↦ (y.1 : ℝ) ^ 3) P := (hi a 3).comp_fst (poissonMeasure b)
  have h3b : Integrable (fun y : ℕ × ℕ ↦ (y.2 : ℝ) ^ 3) P := (hi b 3).comp_snd (poissonMeasure a)
  have h1ab : Integrable (fun y : ℕ × ℕ ↦ (y.2 : ℝ) * y.1) P :=
    (hi a 1).mul_prod (hi b 1) |>.congr (Filter.Eventually.of_forall fun y ↦ by dsimp; ring)
  have h21a : Integrable (fun y : ℕ × ℕ ↦ (y.2 : ℝ) ^ 2 * y.1) P :=
    (hi a 1).mul_prod (hi b 2) |>.congr (Filter.Eventually.of_forall fun y ↦ by dsimp; ring)
  have h21b : Integrable (fun y : ℕ × ℕ ↦ (y.2 : ℝ) * (y.1 : ℝ) ^ 2) P :=
    (hi a 2).mul_prod (hi b 1) |>.congr (Filter.Eventually.of_forall fun y ↦ by dsimp; ring)
  have hcast1 : (fun y : ℕ × ℕ ↦ ((y.2 + y.1 : ℕ) : ℝ)) = fun y ↦ (y.2 : ℝ) + y.1 :=
    funext fun y ↦ by push_cast; rfl
  have hcast2 : (fun y : ℕ × ℕ ↦ ((y.2 + y.1 : ℕ) : ℝ) ^ 2) =
      fun y ↦ (y.2 : ℝ) ^ 2 + 2 * ((y.2 : ℝ) * y.1) + (y.1 : ℝ) ^ 2 :=
    funext fun y ↦ by push_cast; ring
  have hcast3 : (fun y : ℕ × ℕ ↦ ((y.2 + y.1 : ℕ) : ℝ) ^ 3) =
      fun y ↦ (y.2 : ℝ) ^ 3 + 3 * ((y.2 : ℝ) ^ 2 * y.1) + 3 * ((y.2 : ℝ) * (y.1 : ℝ) ^ 2) +
        (y.1 : ℝ) ^ 3 :=
    funext fun y ↦ by push_cast; ring
  have i1a : ∫ y : ℕ × ℕ, (y.1 : ℝ) ∂P = a := by
    rw [integral_fun_fst (fun k : ℕ ↦ (k : ℝ)), hm1 a]; simp
  have i1b : ∫ y : ℕ × ℕ, (y.2 : ℝ) ∂P = b := by
    rw [integral_fun_snd (fun k : ℕ ↦ (k : ℝ)), hm1 b]; simp
  have i2a : ∫ y : ℕ × ℕ, (y.1 : ℝ) ^ 2 ∂P = (a : ℝ) ^ 2 + a := by
    rw [integral_fun_fst (fun k : ℕ ↦ (k : ℝ) ^ 2), hm2 a]; simp
  have i2b : ∫ y : ℕ × ℕ, (y.2 : ℝ) ^ 2 ∂P = (b : ℝ) ^ 2 + b := by
    rw [integral_fun_snd (fun k : ℕ ↦ (k : ℝ) ^ 2), hm2 b]; simp
  have i3a : ∫ y : ℕ × ℕ, (y.1 : ℝ) ^ 3 ∂P = (a : ℝ) ^ 3 + 3 * (a : ℝ) ^ 2 + a := by
    rw [integral_fun_fst (fun k : ℕ ↦ (k : ℝ) ^ 3), hm3 a]; simp
  have i3b : ∫ y : ℕ × ℕ, (y.2 : ℝ) ^ 3 ∂P = (b : ℝ) ^ 3 + 3 * (b : ℝ) ^ 2 + b := by
    rw [integral_fun_snd (fun k : ℕ ↦ (k : ℝ) ^ 3), hm3 b]; simp
  have i1ab : ∫ y : ℕ × ℕ, (y.2 : ℝ) * y.1 ∂P = (b : ℝ) * a := by
    rw [show (fun y : ℕ × ℕ ↦ (y.2 : ℝ) * y.1) =
      fun y ↦ (y.1 : ℝ) * y.2 from funext fun y ↦ by ring,
      integral_prod_mul (fun k : ℕ ↦ (k : ℝ)) (fun k : ℕ ↦ (k : ℝ)), hm1 a, hm1 b]; ring
  have i21a : ∫ y : ℕ × ℕ, (y.2 : ℝ) ^ 2 * y.1 ∂P = ((b : ℝ) ^ 2 + b) * a := by
    rw [show (fun y : ℕ × ℕ ↦ (y.2 : ℝ) ^ 2 * y.1) = fun y ↦ (y.1 : ℝ) * (y.2 : ℝ) ^ 2 from
        funext fun y ↦ by ring,
      integral_prod_mul (fun k : ℕ ↦ (k : ℝ)) (fun k : ℕ ↦ (k : ℝ) ^ 2), hm1 a, hm2 b]; ring
  have i21b : ∫ y : ℕ × ℕ, (y.2 : ℝ) * (y.1 : ℝ) ^ 2 ∂P = (b : ℝ) * ((a : ℝ) ^ 2 + a) := by
    rw [show (fun y : ℕ × ℕ ↦ (y.2 : ℝ) * (y.1 : ℝ) ^ 2) = fun y ↦ (y.1 : ℝ) ^ 2 * (y.2 : ℝ) from
        funext fun y ↦ by ring,
      integral_prod_mul (fun k : ℕ ↦ (k : ℝ) ^ 2) (fun k : ℕ ↦ (k : ℝ)), hm2 a, hm1 b]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hcast3]
    exact ((h3b.add (h21a.const_mul 3)).add (h21b.const_mul 3)).add h3a
  · rw [hcast1, integral_add h1b h1a, i1b, i1a]; ring
  · rw [hcast2]
    erw [integral_add (h2b.add (h1ab.const_mul 2)) h2a, integral_add h2b (h1ab.const_mul 2),
      integral_const_mul, i2b, i1ab, i2a]; ring
  · rw [hcast3]
    erw [integral_add ((h3b.add (h21a.const_mul 3)).add (h21b.const_mul 3)) h3a,
      integral_add (h3b.add (h21a.const_mul 3)) (h21b.const_mul 3),
      integral_add h3b (h21a.const_mul 3), integral_const_mul, integral_const_mul,
      i3b, i21a, i21b, i3a]; ring

private noncomputable def cwWitnessD (ω : ℝ) (s : ℕ) : ℝ :=
  (∑ k ∈ Finset.range s, (ω + (k : ℝ))⁻¹) - Real.log ((3 + ω) / ω) + (3 - (s : ℝ)) / (3 + ω)

private theorem cwWitnessD_apply (ω : ℝ) (s : ℕ) :
    cwWitnessD ω s =
      (∑ k ∈ Finset.range s, (ω + (k : ℝ))⁻¹) - Real.log ((3 + ω) / ω) +
        (3 - (s : ℝ)) / (3 + ω) := rfl

private lemma cwWitness_stratum_moments {μ_γ : Measure ℝ}
    (hμ_γ : μ_γ =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (1 / 2 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (3 / 2 : ℝ))
    {r₀ r₁ : Fin 2 → ℝ} (hr₀ : ∀ j, 0 < r₀ j) (hr₁ : ∀ j, 0 < r₁ j)
    (hrsum : ∀ j, r₀ j + r₁ j = 3) :
    (∀ j : Fin 2, Measurable (cwCondPairMeasure r₀ r₁ j 0)) ∧
      (∀ j : Fin 2,
        Integrable (fun z : ℕ × ℕ ↦ ((z.2 + z.1 : ℕ) : ℝ)) (cwStratumMeasure μ_γ r₀ r₁ j 0) ∧
        Integrable (fun z : ℕ × ℕ ↦ ((z.2 + z.1 : ℕ) : ℝ) ^ 2) (cwStratumMeasure μ_γ r₀ r₁ j 0) ∧
        Integrable (fun z : ℕ × ℕ ↦ ((z.2 + z.1 : ℕ) : ℝ) ^ 3) (cwStratumMeasure μ_γ r₀ r₁ j 0) ∧
        ∫ z : ℕ × ℕ, ((z.2 + z.1 : ℕ) : ℝ) ∂(cwStratumMeasure μ_γ r₀ r₁ j 0) = 3 ∧
        ∫ z : ℕ × ℕ, ((z.2 + z.1 : ℕ) : ℝ) ^ 2 ∂(cwStratumMeasure μ_γ r₀ r₁ j 0) = 57 / 4 ∧
        ∫ z : ℕ × ℕ, ((z.2 + z.1 : ℕ) : ℝ) ^ 3 ∂(cwStratumMeasure μ_γ r₀ r₁ j 0) = 84) := by
  have hhalf : (1 / 2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hK_meas : ∀ j : Fin 2, Measurable (cwCondPairMeasure r₀ r₁ j 0) := fun j ↦ by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp_rw [show ∀ γ : ℝ, cwCondPairMeasure r₀ r₁ j 0 γ s =
        ∑' y : ℕ × ℕ, s.indicator 1 y * cwCondPairMeasure r₀ r₁ j 0 γ {y} from fun γ ↦ by
      rw [← lintegral_indicator_one hs, lintegral_countable']]
    refine Measurable.tsum fun y ↦ Measurable.const_mul ?_ _
    have hsing : ({y} : Set (ℕ × ℕ)) = {y.1} ×ˢ {y.2} := by ext p; simp [Prod.ext_iff]
    simp_rw [cwCondPairMeasure_def, hsing, Measure.prod_prod, poissonMeasure_singleton]; fun_prop
  refine ⟨hK_meas, fun j ↦ ?_⟩
  have ha_sum : ∀ γ : ℝ, 0 < γ →
      ((r₁ j * γ * Real.exp 0).toNNReal : ℝ) + ((r₀ j * γ * Real.exp (-0)).toNNReal : ℝ) =
        3 * γ := fun γ hγ ↦ by
    simp only [neg_zero, Real.exp_zero, mul_one]
    rw [Real.coe_toNNReal _ (mul_nonneg (hr₁ j).le hγ.le),
      Real.coe_toNNReal _ (mul_nonneg (hr₀ j).le hγ.le), ← add_mul, add_comm (r₁ j), hrsum j]
  have hbind_int : Integrable (fun z : ℕ × ℕ ↦ ((z.2 + z.1 : ℕ) : ℝ) ^ 3)
      (cwStratumMeasure μ_γ r₀ r₁ j 0) := by
    rw [cwStratumMeasure_def, Measure.integrable_bind_iff (hK_meas j)
      (StronglyMeasurable.aestronglyMeasurable .of_discrete)]
    refine ⟨Filter.Eventually.of_forall fun γ ↦ ?_, ?_⟩
    · rw [cwCondPairMeasure_def]; exact (cwWitness_poisson_sum_moments _ _).1
    · rw [hμ_γ]
      exact ((integrable_dirac (by simp)).smul_measure hhalf).add_measure
        ((integrable_dirac (by simp)).smul_measure hhalf)
  have hbind_eval : ∀ (f : ℕ × ℕ → ℝ), Integrable f (cwStratumMeasure μ_γ r₀ r₁ j 0) →
      ∫ z : ℕ × ℕ, f z ∂(cwStratumMeasure μ_γ r₀ r₁ j 0) =
        (1 / 2 : ℝ) * (∫ z, f z ∂cwCondPairMeasure r₀ r₁ j 0 (1 / 2)) +
        (1 / 2 : ℝ) * (∫ z, f z ∂cwCondPairMeasure r₀ r₁ j 0 (3 / 2)) := by
    intro f hf
    rw [cwStratumMeasure_def] at hf ⊢
    rw [Measure.integral_bind (hK_meas j).aemeasurable hf, hμ_γ]
    have hfd1 := (integrable_dirac (a := (1 / 2 : ℝ))
      (f := fun γ ↦ ∫ z, f z ∂cwCondPairMeasure r₀ r₁ j 0 γ) (by simp)).smul_measure hhalf
    have hfd2 := (integrable_dirac (a := (3 / 2 : ℝ))
      (f := fun γ ↦ ∫ z, f z ∂cwCondPairMeasure r₀ r₁ j 0 γ) (by simp)).smul_measure hhalf
    rw [integral_add_measure hfd1 hfd2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp
  have hint1 : Integrable (fun z : ℕ × ℕ ↦ ((z.2 + z.1 : ℕ) : ℝ))
      (cwStratumMeasure μ_γ r₀ r₁ j 0) := by
    refine hbind_int.mono' (StronglyMeasurable.aestronglyMeasurable .of_discrete)
      (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    rcases eq_or_ne (z.2 + z.1) 0 with h0 | hne
    · simp [h0]
    · have hge : (1 : ℝ) ≤ ((z.2 + z.1 : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
      nlinarith [sq_nonneg ((z.2 + z.1 : ℕ) : ℝ)]
  have hint2 : Integrable (fun z : ℕ × ℕ ↦ ((z.2 + z.1 : ℕ) : ℝ) ^ 2)
      (cwStratumMeasure μ_γ r₀ r₁ j 0) := by
    refine hbind_int.mono' (StronglyMeasurable.aestronglyMeasurable .of_discrete)
      (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    rcases eq_or_ne (z.2 + z.1) 0 with h0 | hne
    · simp [h0]
    · have hge : (1 : ℝ) ≤ ((z.2 + z.1 : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
      nlinarith [sq_nonneg ((z.2 + z.1 : ℕ) : ℝ)]
  refine ⟨hint1, hint2, hbind_int, ?_, ?_, ?_⟩
  · rw [hbind_eval _ hint1]; simp only [cwCondPairMeasure_def]
    rw [(cwWitness_poisson_sum_moments _ _).2.1, (cwWitness_poisson_sum_moments _ _).2.1,
      ha_sum _ (by norm_num), ha_sum _ (by norm_num)]; norm_num
  · rw [hbind_eval _ hint2]; simp only [cwCondPairMeasure_def]
    rw [(cwWitness_poisson_sum_moments _ _).2.2.1, (cwWitness_poisson_sum_moments _ _).2.2.1,
      ha_sum _ (by norm_num), ha_sum _ (by norm_num)]; norm_num
  · rw [hbind_eval _ hbind_int]; simp only [cwCondPairMeasure_def]
    rw [(cwWitness_poisson_sum_moments _ _).2.2.2, (cwWitness_poisson_sum_moments _ _).2.2.2,
      ha_sum _ (by norm_num), ha_sum _ (by norm_num)]; norm_num

private lemma cwWitness_scoreLambda_props {r₀ r₁ : Fin 2 → ℝ} (hrsum : ∀ j, r₀ j + r₁ j = 3)
    (μ : Measure (Fin 2 → ℕ × ℕ)) [IsFiniteMeasure μ]
    (hS_int1 : ∀ j : Fin 2,
      Integrable (fun y : Fin 2 → ℕ × ℕ ↦ (((y j).2 + (y j).1 : ℕ) : ℝ)) μ) :
    let g : ℝ → ℝ := fun ω ↦ ∑ j : Fin 2, ∫ y : Fin 2 → ℕ × ℕ, cwWitnessD ω ((y j).2 + (y j).1) ∂μ
    ContinuousOn g (Set.Icc (1 / 10 : ℝ) 100) ∧
      (∀ ω ∈ Set.Ioi (0 : ℝ),
        expectedScoreLambda μ (cwPairParamLogLik r₀ r₁) (0, 1) ω = g ω • (1 : ℝ →L[ℝ] ℝ)) := by
  intro g
  have hmeas_S : ∀ j : Fin 2, Measurable (fun y : Fin 2 → ℕ × ℕ ↦ (y j).2 + (y j).1) :=
    fun j ↦ (measurable_snd.add measurable_fst).comp (measurable_pi_apply j)
  have hd_bnd : ∀ ω ∈ Set.Icc (1 / 10 : ℝ) 100, ∀ s : ℕ,
      |cwWitnessD ω s| ≤ 11 * (s : ℝ) + Real.log 31 + 1 := by
    intro ω ⟨hlo, hhi⟩ s
    have hω_pos : 0 < ω := by linarith
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range s, (ω + (k : ℝ))⁻¹ :=
      Finset.sum_nonneg fun k _ ↦ inv_nonneg.mpr (by positivity)
    have hsum_le : ∑ k ∈ Finset.range s, (ω + (k : ℝ))⁻¹ ≤ 10 * (s : ℝ) := by
      calc ∑ k ∈ Finset.range s, (ω + (k : ℝ))⁻¹
          ≤ ∑ _ ∈ Finset.range s, (10 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
            rw [inv_le_comm₀ (by positivity) (by norm_num)]
            linarith [Nat.cast_nonneg (α := ℝ) k]
        _ = 10 * (s : ℝ) := by simp; ring
    have hlog_bnd : |Real.log ((3 + ω) / ω)| ≤ Real.log 31 := by
      have h1 : 1 ≤ (3 + ω) / ω := (one_le_div hω_pos).mpr (by linarith)
      have h31 : (3 + ω) / ω ≤ 31 := (div_le_iff₀ hω_pos).mpr (by linarith)
      rw [abs_of_nonneg (Real.log_nonneg h1)]
      exact Real.log_le_log (by linarith) h31
    have hrem_bnd : |(3 - (s : ℝ)) / (3 + ω)| ≤ (s : ℝ) + 1 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 3 + ω)]
      calc |3 - (s : ℝ)| / (3 + ω) ≤ (3 + (s : ℝ)) / 3 := by
            gcongr
            · exact (abs_sub 3 (s : ℝ)).trans_eq (by
                rw [abs_of_nonneg (by norm_num), abs_of_nonneg (Nat.cast_nonneg _)])
            · linarith
        _ = (s : ℝ) / 3 + 1 := by ring
        _ ≤ (s : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) s]
    rw [cwWitnessD_apply]
    calc |∑ k ∈ Finset.range s, (ω + (k : ℝ))⁻¹ - Real.log ((3 + ω) / ω) +
            (3 - (s : ℝ)) / (3 + ω)|
        ≤ |∑ k ∈ Finset.range s, (ω + (k : ℝ))⁻¹ - Real.log ((3 + ω) / ω)| +
            |(3 - (s : ℝ)) / (3 + ω)| := abs_add_le _ _
      _ ≤ (|∑ k ∈ Finset.range s, (ω + (k : ℝ))⁻¹| + |Real.log ((3 + ω) / ω)|) +
            ((s : ℝ) + 1) := by gcongr; exact abs_sub _ _
      _ ≤ (10 * (s : ℝ) + Real.log 31) + ((s : ℝ) + 1) := by
            rw [abs_of_nonneg hsum_nn]; gcongr
      _ = 11 * (s : ℝ) + Real.log 31 + 1 := by ring
  refine ⟨?_, ?_⟩
  · intro ω₀ hω₀
    have hj : ∀ j : Fin 2, ContinuousWithinAt
        (fun ω ↦ ∫ y : Fin 2 → ℕ × ℕ, cwWitnessD ω ((y j).2 + (y j).1) ∂μ)
        (Set.Icc (1 / 10 : ℝ) 100) ω₀ := by
      intro j
      have hbound_int : Integrable
          (fun y : Fin 2 → ℕ × ℕ ↦ 11 * (((y j).2 + (y j).1 : ℕ) : ℝ) + Real.log 31 + 1) μ :=
        (((hS_int1 j).const_mul 11).add (integrable_const (Real.log 31))).add (integrable_const 1)
      have hF_meas : ∀ ω : ℝ,
          AEStronglyMeasurable (fun y : Fin 2 → ℕ × ℕ ↦ cwWitnessD ω ((y j).2 + (y j).1)) μ :=
        fun ω ↦ ((Measurable.of_discrete (f := cwWitnessD ω)).comp (hmeas_S j)).aestronglyMeasurable
      refine continuousWithinAt_of_dominated ?_ ?_ hbound_int ?_
      · exact Filter.Eventually.of_forall hF_meas
      · filter_upwards [self_mem_nhdsWithin] with ω hω
        exact Filter.Eventually.of_forall fun y ↦ by
          simpa [Real.norm_eq_abs] using hd_bnd ω hω ((y j).2 + (y j).1)
      · refine Filter.Eventually.of_forall fun y ↦ ?_
        have hω₀_pos : 0 < ω₀ := by linarith [hω₀.1]
        have hc1 : ContinuousWithinAt
            (fun ω ↦ ∑ k ∈ Finset.range ((y j).2 + (y j).1), (ω + (k : ℝ))⁻¹)
            (Set.Icc (1 / 10 : ℝ) 100) ω₀ := by
          induction ((y j).2 + (y j).1) with
          | zero => simp [continuousWithinAt_const]
          | succ n ih =>
            simpa only [Finset.sum_range_succ, Pi.add_def, Pi.inv_def, id_eq] using
              ih.add ((continuousWithinAt_id.add continuousWithinAt_const).inv₀
                (by dsimp; positivity))
        have hc2 : ContinuousWithinAt (fun ω ↦ Real.log ((3 + ω) / ω))
            (Set.Icc (1 / 10 : ℝ) 100) ω₀ := by
          simpa only [Pi.div_def, id_eq] using
            (((continuousWithinAt_id.const_add 3).div continuousWithinAt_id hω₀_pos.ne').log
              (by dsimp; positivity))
        have hc3 : ContinuousWithinAt (fun ω ↦ (3 - (((y j).2 + (y j).1 : ℕ) : ℝ)) / (3 + ω))
            (Set.Icc (1 / 10 : ℝ) 100) ω₀ := by
          simpa only [Pi.div_def, id_eq] using
            continuousWithinAt_const.div (continuousWithinAt_id.const_add 3) (by dsimp; positivity)
        simpa only [cwWitnessD_apply, Pi.add_def, Pi.sub_def] using (hc1.sub hc2).add hc3
    simpa only [g, Fin.sum_univ_two, Pi.add_def] using (hj 0).add (hj 1)
  · intro ω hω
    have hω_pos : 0 < ω := hω
    have hpt : ∀ y : Fin 2 → ℕ × ℕ,
        fderiv ℝ (fun ω' ↦ cwPairParamLogLik r₀ r₁ (0, 1) ω' y) ω =
          (∑ j : Fin 2, cwWitnessD ω ((y j).2 + (y j).1)) • (1 : ℝ →L[ℝ] ℝ) := fun y ↦ by
      have hd : HasDerivAt (fun ω' ↦ cwPairParamLogLik r₀ r₁ (0, 1) ω' y)
          (∑ j : Fin 2, cwWitnessD ω ((y j).2 + (y j).1)) ω := by
        simp_rw [cwPairParamLogLik_apply, cwPoissonLogLik_apply, cwWitnessD_apply]
        exact HasDerivAt.fun_sum fun j _ ↦ cwWitness_stratum_hasDerivAt_omega hrsum j hω_pos (y j)
      rw [hd.hasFDerivAt.fderiv]
      ext; simp [smul_eq_mul, mul_comm]
    have hd_int : ∀ j : Fin 2,
        Integrable (fun y : Fin 2 → ℕ × ℕ ↦ cwWitnessD ω ((y j).2 + (y j).1)) μ := fun j ↦ by
      refine (((hS_int1 j).const_mul (ω⁻¹ + 1 / (3 + ω))).add
        (integrable_const (|Real.log ((3 + ω) / ω)| + 3 / (3 + ω)))).mono'
        ((Measurable.of_discrete (α := ℕ) (f := cwWitnessD ω)).comp
          (hmeas_S j)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y ↦ ?_)
      set s : ℕ := (y j).2 + (y j).1
      have h1 : ‖∑ k ∈ Finset.range s, (ω + (k : ℝ))⁻¹‖ ≤ (s : ℝ) * ω⁻¹ := by
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ inv_nonneg.mpr (by positivity))]
        calc ∑ k ∈ Finset.range s, (ω + (k : ℝ))⁻¹
            ≤ ∑ _ ∈ Finset.range s, ω⁻¹ := Finset.sum_le_sum fun k _ ↦
              inv_anti₀ hω_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
          _ = (s : ℝ) * ω⁻¹ := by simp
      have h2 : |(3 - (s : ℝ)) / (3 + ω)| ≤ (s : ℝ) / (3 + ω) + 3 / (3 + ω) := by
        rw [abs_div, abs_of_pos (by positivity : 0 < 3 + ω)]
        have : |3 - (s : ℝ)| ≤ (s : ℝ) + 3 :=
          (abs_sub 3 (s : ℝ)).trans (by rw [abs_of_nonneg (by norm_num),
            abs_of_nonneg (Nat.cast_nonneg _)]; linarith)
        calc |3 - (s : ℝ)| / (3 + ω) ≤ ((s : ℝ) + 3) / (3 + ω) :=
              div_le_div_of_nonneg_right this (by positivity)
          _ = (s : ℝ) / (3 + ω) + 3 / (3 + ω) := by ring
      rw [Real.norm_eq_abs, cwWitnessD_apply]
      calc |∑ k ∈ Finset.range s, (ω + (k : ℝ))⁻¹ - Real.log ((3 + ω) / ω) +
              (3 - (s : ℝ)) / (3 + ω)|
          ≤ |∑ k ∈ Finset.range s, (ω + (k : ℝ))⁻¹ - Real.log ((3 + ω) / ω)| +
              |(3 - (s : ℝ)) / (3 + ω)| := abs_add_le _ _
        _ ≤ (|∑ k ∈ Finset.range s, (ω + (k : ℝ))⁻¹| + |Real.log ((3 + ω) / ω)|) +
              ((s : ℝ) / (3 + ω) + 3 / (3 + ω)) := by gcongr; exact abs_sub _ _
        _ ≤ ((s : ℝ) * ω⁻¹ + |Real.log ((3 + ω) / ω)|) + ((s : ℝ) / (3 + ω) + 3 / (3 + ω)) := by
              gcongr; simpa [Real.norm_eq_abs] using h1
        _ = (ω⁻¹ + 1 / (3 + ω)) * (s : ℝ) + (|Real.log ((3 + ω) / ω)| + 3 / (3 + ω)) := by ring
    rw [expectedScoreLambda_def]
    simp_rw [hpt]
    rw [integral_smul_const]
    erw [integral_finsetSum Finset.univ fun j _ ↦ hd_int j]

private lemma cwWitness_omega0_exists {μ_γ : Measure ℝ} [IsProbabilityMeasure μ_γ]
    (hμ_γ : μ_γ =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (1 / 2 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (3 / 2 : ℝ))
    {r₀ r₁ : Fin 2 → ℝ} (hr₀ : ∀ j, 0 < r₀ j) (hr₁ : ∀ j, 0 < r₁ j)
    (hrsum : ∀ j, r₀ j + r₁ j = 3) :
    ∃ ω₀ ∈ Set.Ioi (0 : ℝ),
      expectedScoreLambda (cwSampleMeasure μ_γ r₀ r₁ 0) (cwPairParamLogLik r₀ r₁) (0, 1) ω₀ =
        0 := by
  have hhalf : (1 / 2 : ℝ≥0∞) ≠ ∞ := by norm_num
  obtain ⟨hK_meas, hstr_mom⟩ := cwWitness_stratum_moments hμ_γ hr₀ hr₁ hrsum
  let μ := cwSampleMeasure μ_γ r₀ r₁ 0
  have hS_int1 : ∀ j : Fin 2,
      Integrable (fun y : Fin 2 → ℕ × ℕ ↦ (((y j).2 + (y j).1 : ℕ) : ℝ)) μ := fun j ↦ by
    have hmp := measurePreserving_eval (fun i : Fin 2 ↦ cwStratumMeasure μ_γ r₀ r₁ i 0) j
    dsimp only [μ]; rw [cwSampleMeasure_def]
    exact (hmp.integrable_comp (StronglyMeasurable.aestronglyMeasurable .of_discrete)).mpr
      (hstr_mom j).1
  obtain ⟨hg_cont, hg_score⟩ := cwWitness_scoreLambda_props hrsum μ hS_int1
  let g : ℝ → ℝ := fun ω ↦ ∑ j : Fin 2, ∫ y : Fin 2 → ℕ × ℕ, cwWitnessD ω ((y j).2 + (y j).1) ∂μ
  have hstr_eq : ∀ ω : ℝ, ∀ j : Fin 2,
      ∫ y : Fin 2 → ℕ × ℕ, cwWitnessD ω ((y j).2 + (y j).1) ∂μ =
        ∫ z : ℕ × ℕ, cwWitnessD ω (z.2 + z.1) ∂(cwStratumMeasure μ_γ r₀ r₁ j 0) :=
    fun ω j ↦ by
      have hmp := measurePreserving_eval (fun i : Fin 2 ↦ cwStratumMeasure μ_γ r₀ r₁ i 0) j
      dsimp only [μ]; rw [cwSampleMeasure_def, ← hmp.map_eq,
        integral_map (measurable_pi_apply j).aemeasurable
          (StronglyMeasurable.aestronglyMeasurable .of_discrete)]
  have hstr_mean : ∀ ω : ℝ, ω ≠ -3 → ∀ j : Fin 2,
      ∫ z : ℕ × ℕ, (3 - ((z.2 + z.1 : ℕ) : ℝ)) / (3 + ω)
        ∂(cwStratumMeasure μ_γ r₀ r₁ j 0) = 0 := fun ω _ j ↦ by
    rw [integral_div, integral_sub (integrable_const 3) (hstr_mom j).1, integral_const,
      (hstr_mom j).2.2.2.1]; simp
  have hg_lo : 0 < g (1 / 10) := by
    have hlog31 : Real.log ((3 + 1 / 10 : ℝ) / (1 / 10)) < 3.5 := by
      rw [show (3 + 1 / 10 : ℝ) / (1 / 10) = 31 by norm_num]
      have := Real.log_lt_log (by norm_num) (by norm_num : (31 : ℝ) < 2 ^ 5)
      rw [Real.log_pow] at this; norm_num at this; linarith [Real.log_two_lt_d9]
    have hterm : ∀ j : Fin 2,
        0 < ∫ y : Fin 2 → ℕ × ℕ, cwWitnessD (1 / 10) ((y j).2 + (y j).1) ∂μ := by
      intro j
      let p1 : ℕ × ℕ → ℝ := fun z ↦ if z = (0, 0) then 0 else 10
      have hp1_le : ∀ z : ℕ × ℕ, p1 z ≤ ∑ k ∈ Finset.range (z.2 + z.1), (1 / 10 + (k : ℝ))⁻¹ := by
        intro z; by_cases hz : z = (0, 0)
        · simp [p1, hz]
        · have hpos : 0 < z.2 + z.1 := by rcases z with ⟨a, b⟩; simp at hz; omega
          have h0 := Finset.single_le_sum (f := fun k : ℕ ↦ (1 / 10 + (k : ℝ))⁻¹)
            (fun k _ ↦ inv_nonneg.mpr (by positivity)) (Finset.mem_range.mpr hpos)
          simp only [p1, hz, ↓reduceIte]; norm_num at h0 ⊢; exact h0
      have hsum_int : Integrable (fun z : ℕ × ℕ ↦
          ∑ k ∈ Finset.range (z.2 + z.1), (1 / 10 + (k : ℝ))⁻¹)
          (cwStratumMeasure μ_γ r₀ r₁ j 0) := by
        refine ((hstr_mom j).1.const_mul 10).mono'
          (StronglyMeasurable.aestronglyMeasurable .of_discrete)
          (Filter.Eventually.of_forall fun z ↦ ?_)
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ inv_nonneg.mpr (by positivity))]
        calc ∑ k ∈ Finset.range (z.2 + z.1), (1 / 10 + (k : ℝ))⁻¹
            ≤ ∑ _ ∈ Finset.range (z.2 + z.1), (10 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
              rw [inv_le_comm₀ (by positivity) (by norm_num)]
              linarith [Nat.cast_nonneg (α := ℝ) k]
          _ = 10 * ((z.2 + z.1 : ℕ) : ℝ) := by simp; ring
      have hp1_int : Integrable p1 (cwStratumMeasure μ_γ r₀ r₁ j 0) :=
        Integrable.of_bound (StronglyMeasurable.aestronglyMeasurable .of_discrete) 10
          (Filter.Eventually.of_forall fun z ↦ by dsimp [p1]; split_ifs <;> norm_num)
      let ind : ℕ × ℕ → ℝ := ({(0, 0)} : Set (ℕ × ℕ)).indicator 1
      have hind_int : Integrable ind (cwStratumMeasure μ_γ r₀ r₁ j 0) :=
        Integrable.of_bound (StronglyMeasurable.aestronglyMeasurable .of_discrete) 1
          (Filter.Eventually.of_forall fun z ↦ by
            simp only [ind, Set.indicator_apply, Pi.one_apply]; split_ifs <;> norm_num)
      have h00 : (cwStratumMeasure μ_γ r₀ r₁ j 0).real {(0, 0)} < 1 / 4 := by
        have hsing : ({(0, 0)} : Set (ℕ × ℕ)) = {0} ×ˢ {0} := by ext p; simp [Prod.ext_iff]
        have hcond00 : ∀ γ : ℝ, 0 < γ →
            (cwCondPairMeasure r₀ r₁ j 0 γ).real {(0, 0)} = Real.exp (-(3 * γ)) := fun γ hγ ↦ by
          rw [cwCondPairMeasure_def, hsing, Measure.real_def, Measure.prod_prod,
            ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def,
            TauCeti.Probability.poissonMeasure_real_singleton_zero,
            TauCeti.Probability.poissonMeasure_real_singleton_zero,
            neg_zero, Real.exp_zero, mul_one, mul_one,
            Real.coe_toNNReal _ (mul_nonneg (hr₁ j).le hγ.le),
            Real.coe_toNNReal _ (mul_nonneg (hr₀ j).le hγ.le), ← Real.exp_add]
          congr 1; linear_combination -γ * hrsum j
        have hbind00 : (cwStratumMeasure μ_γ r₀ r₁ j 0).real {(0, 0)} =
            (1 / 2 : ℝ) * Real.exp (-(3 / 2 : ℝ)) + (1 / 2 : ℝ) * Real.exp (-(9 / 2 : ℝ)) := by
          rw [← integral_indicator_one (μ := cwStratumMeasure μ_γ r₀ r₁ j 0)
            (measurableSet_singleton _), cwStratumMeasure_def,
            Measure.integral_bind (hK_meas j).aemeasurable
              (cwStratumMeasure_def μ_γ r₀ r₁ j 0 ▸ hind_int), hμ_γ]
          have hfd1 := (integrable_dirac (a := (1 / 2 : ℝ))
            (f := fun γ ↦ ∫ z, ind z ∂cwCondPairMeasure r₀ r₁ j 0 γ) (by simp)).smul_measure hhalf
          have hfd2 := (integrable_dirac (a := (3 / 2 : ℝ))
            (f := fun γ ↦ ∫ z, ind z ∂cwCondPairMeasure r₀ r₁ j 0 γ) (by simp)).smul_measure hhalf
          rw [integral_add_measure hfd1 hfd2, integral_smul_measure, integral_smul_measure,
            integral_dirac, integral_dirac]
          simp only [ind, integral_indicator_one (measurableSet_singleton _)]
          rw [hcond00 (1 / 2) (by norm_num), hcond00 (3 / 2) (by norm_num)]
          simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
          ring_nf
        have he32 : Real.exp (-(3 / 2 : ℝ)) < 1 / 4 := by
          have h4 : (4 : ℝ) < Real.exp (3 / 2) := by
            have := Real.sum_le_exp_of_nonneg (x := (3 / 2 : ℝ)) (by norm_num) 4
            simp [Finset.sum_range_succ, Nat.factorial] at this
            linarith
          rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
        have he92 : Real.exp (-(9 / 2 : ℝ)) < 1 / 4 := by
          have := Real.exp_lt_exp.mpr (by norm_num : -(9 / 2 : ℝ) < -(3 / 2))
          linarith
        rw [hbind00]; linarith
      have hp1_val : 15 / 2 < ∫ z : ℕ × ℕ, p1 z ∂(cwStratumMeasure μ_γ r₀ r₁ j 0) := by
        have heq_p1 : p1 = fun z : ℕ × ℕ ↦ 10 * (1 - ind z) :=
          funext fun z ↦ by by_cases hz : z = (0, 0) <;> simp [p1, ind, hz]
        rw [heq_p1, integral_const_mul, integral_sub (integrable_const 1) hind_int,
          integral_const, integral_indicator_one (measurableSet_singleton _)]
        rw [measureReal_def] at h00
        simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one]
        linarith
      have hsplit : (fun z : ℕ × ℕ ↦ cwWitnessD (1 / 10) (z.2 + z.1)) =
          (fun z ↦ (∑ k ∈ Finset.range (z.2 + z.1), (1 / 10 + (k : ℝ))⁻¹) -
            Real.log ((3 + 1 / 10) / (1 / 10))) +
          fun z ↦ (3 - ((z.2 + z.1 : ℕ) : ℝ)) / (3 + 1 / 10) :=
        funext fun z ↦ cwWitnessD_apply (1 / 10) (z.2 + z.1)
      rw [hstr_eq (1 / 10) j, hsplit]
      erw [integral_add (hsum_int.sub (integrable_const _))
        (((integrable_const 3).sub (hstr_mom j).1).div_const _),
        hstr_mean (1 / 10) (by norm_num) j, add_zero,
        integral_sub hsum_int (integrable_const _), integral_const]
      simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
      have hmono := integral_mono hp1_int hsum_int hp1_le
      linarith
    exact Finset.sum_pos (fun j _ ↦ hterm j) Finset.univ_nonempty
  have hg_hi : g 100 < 0 := by
    have hlog103 : 2955 / 100000 < Real.log ((3 + 100 : ℝ) / 100) := by
      have h3100 : ((3 + 100 : ℝ) / 100) = 1 + (3 / 100 : ℝ) := by norm_num
      rw [h3100]
      have h2 := Real.lt_log_one_add_of_pos (by norm_num : (0 : ℝ) < 3 / 100)
      linarith
    have hterm : ∀ j : Fin 2,
        ∫ y : Fin 2 → ℕ × ℕ, cwWitnessD 100 ((y j).2 + (y j).1) ∂μ < 0 := by
      intro j
      have hm : (fun z : ℕ × ℕ ↦
          ((z.2 + z.1 : ℕ) : ℝ) * (((z.2 + z.1 : ℕ) : ℝ) - 1)) =
          fun z ↦ ((z.2 + z.1 : ℕ) : ℝ) ^ 2 - ((z.2 + z.1 : ℕ) : ℝ) :=
        funext fun z ↦ by ring
      have hmid : Integrable
          (fun z : ℕ × ℕ ↦ ((z.2 + z.1 : ℕ) : ℝ) * (((z.2 + z.1 : ℕ) : ℝ) - 1))
          (cwStratumMeasure μ_γ r₀ r₁ j 0) := by
        rw [hm]; exact (hstr_mom j).2.1.sub (hstr_mom j).1
      let U : ℕ × ℕ → ℝ := fun z ↦
        ((z.2 + z.1 : ℕ) : ℝ) / 100 -
          ((z.2 + z.1 : ℕ) : ℝ) * (((z.2 + z.1 : ℕ) : ℝ) - 1) / (2 * (100 : ℝ) ^ 2) +
          ((z.2 + z.1 : ℕ) : ℝ) ^ 3 / (100 : ℝ) ^ 3
      have hU_int : Integrable U (cwStratumMeasure μ_γ r₀ r₁ j 0) :=
        (((hstr_mom j).1.div_const 100).sub (hmid.div_const (2 * (100 : ℝ) ^ 2))).add
          ((hstr_mom j).2.2.1.div_const ((100 : ℝ) ^ 3))
      have hsum_int : Integrable (fun z : ℕ × ℕ ↦
          ∑ k ∈ Finset.range (z.2 + z.1), (100 + (k : ℝ))⁻¹)
          (cwStratumMeasure μ_γ r₀ r₁ j 0) := by
        refine (hstr_mom j).1.mono' (StronglyMeasurable.aestronglyMeasurable .of_discrete)
          (Filter.Eventually.of_forall fun z ↦ ?_)
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ inv_nonneg.mpr (by positivity))]
        calc ∑ k ∈ Finset.range (z.2 + z.1), (100 + (k : ℝ))⁻¹
            ≤ ∑ _ ∈ Finset.range (z.2 + z.1), (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
              rw [inv_le_one₀ (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
          _ = ((z.2 + z.1 : ℕ) : ℝ) := by simp
      have hmono := integral_mono hsum_int hU_int fun z ↦
        cwWitness_harmonic_upper (z.2 + z.1) (by norm_num : (0 : ℝ) < 100)
      have hU_val : ∫ z : ℕ × ℕ, U z ∂(cwStratumMeasure μ_γ r₀ r₁ j 0) =
          3 / 100 - (57 / 4 - 3) / (2 * (100 : ℝ) ^ 2) + 84 / (100 : ℝ) ^ 3 := by
        have hmid_val : ∫ z : ℕ × ℕ,
            ((z.2 + z.1 : ℕ) : ℝ) * (((z.2 + z.1 : ℕ) : ℝ) - 1)
              ∂(cwStratumMeasure μ_γ r₀ r₁ j 0) = 57 / 4 - 3 := by
          rw [hm, integral_sub (hstr_mom j).2.1 (hstr_mom j).1, (hstr_mom j).2.2.2.2.1,
            (hstr_mom j).2.2.2.1]
        have hU_eq : U = (fun z ↦ ((z.2 + z.1 : ℕ) : ℝ) / 100 -
            ((z.2 + z.1 : ℕ) : ℝ) * (((z.2 + z.1 : ℕ) : ℝ) - 1) / (2 * (100 : ℝ) ^ 2)) +
            fun z ↦ ((z.2 + z.1 : ℕ) : ℝ) ^ 3 / (100 : ℝ) ^ 3 := rfl
        rw [hU_eq]
        erw [integral_add (((hstr_mom j).1.div_const 100).sub (hmid.div_const _))
          ((hstr_mom j).2.2.1.div_const _),
          integral_sub ((hstr_mom j).1.div_const 100) (hmid.div_const _),
          integral_div, (hstr_mom j).2.2.2.1, integral_div, hmid_val,
          integral_div, (hstr_mom j).2.2.2.2.2]
      have hsplit : (fun z : ℕ × ℕ ↦ cwWitnessD 100 (z.2 + z.1)) =
          (fun z ↦ (∑ k ∈ Finset.range (z.2 + z.1), (100 + (k : ℝ))⁻¹) -
            Real.log ((3 + 100) / 100)) +
          fun z ↦ (3 - ((z.2 + z.1 : ℕ) : ℝ)) / (3 + 100) :=
        funext fun z ↦ cwWitnessD_apply 100 (z.2 + z.1)
      rw [hstr_eq 100 j, hsplit]
      erw [integral_add (hsum_int.sub (integrable_const _))
        (((integrable_const 3).sub (hstr_mom j).1).div_const _),
        hstr_mean 100 (by norm_num) j, add_zero,
        integral_sub hsum_int (integrable_const _), integral_const]
      simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
      linarith
    exact Finset.sum_neg (fun j _ ↦ hterm j) Finset.univ_nonempty
  obtain ⟨ω₀, hω₀_mem, hω₀_eq⟩ := intermediate_value_Icc' (by norm_num : (1 / 10 : ℝ) ≤ 100)
    hg_cont ⟨hg_hi.le, hg_lo.le⟩
  refine ⟨ω₀, lt_of_lt_of_le (by norm_num) hω₀_mem.1, ?_⟩
  rw [hg_score ω₀ (lt_of_lt_of_le (by norm_num) hω₀_mem.1), hω₀_eq, zero_smul]

private lemma cwWitness_scorePsi_zero {μ_γ : Measure ℝ} [IsProbabilityMeasure μ_γ]
    {r₀ r₁ : Fin 2 → ℝ} (hr₀ : ∀ j, 0 < r₀ j) (hr₁ : ∀ j, 0 < r₁ j) (hrsum : ∀ j, r₀ j + r₁ j = 3)
    (hnonneg : 0 ≤ᵐ[μ_γ] (id : ℝ → ℝ)) (hint_γ : Integrable id μ_γ)
    (hmean : ∫ γ, γ ∂μ_γ = 1 / 1) {ω₀ : ℝ} (hω₀_pos : 0 < ω₀) :
    expectedScorePsi (cwSampleMeasure μ_γ r₀ r₁ 0) (cwPairParamLogLik r₀ r₁) (0, 1) ω₀ = 0 := by
  let μ := cwSampleMeasure μ_γ r₀ r₁ 0
  have hstr_fd : ∀ j : Fin 2, ∀ z : ℕ × ℕ,
      HasFDerivAt (fun p : ℝ × ℝ ↦ cwStratumLogLik r₀ r₁ j p.1 p.2 ω₀ z)
        ((((z.1 : ℝ) - (z.2 : ℝ)) -
            (((z.2 + z.1 : ℕ) : ℝ) + ω₀) * cwRiskDeriv r₀ r₁ j 0 / (3 + ω₀)) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
          (ω₀ - (((z.2 + z.1 : ℕ) : ℝ) + ω₀) * ω₀ / (3 + ω₀)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 1) := by
    intro j z
    set s : ℝ := ((z.2 + z.1 : ℕ) : ℝ)
    set d : ℝ := (z.1 : ℝ) - (z.2 : ℝ)
    have hfst := ContinuousLinearMap.hasFDerivAt (ContinuousLinearMap.fst ℝ ℝ ℝ) (x := (0, 1))
    have hsnd := ContinuousLinearMap.hasFDerivAt (ContinuousLinearMap.snd ℝ ℝ ℝ) (x := (0, 1))
    have hR : cwRiskDenom r₀ r₁ j 0 1 ω₀ = 3 + ω₀ := by
      simp only [cwRiskDenom_apply, cwRiskSum_apply, neg_zero, Real.exp_zero, mul_one, one_mul]
      exact congrArg (· + ω₀) (hrsum j)
    have hR_ne : cwRiskDenom r₀ r₁ j 0 1 ω₀ ≠ 0 := by rw [hR]; positivity
    have hdr : HasDerivAt (cwRiskSum r₀ r₁ j) (cwRiskDeriv r₀ r₁ j 0) 0 := by
      rw [cwRiskSum_def, cwRiskDeriv_apply]
      exact (((hasDerivAt_neg (0 : ℝ)).exp.const_mul (r₀ j)).congr_deriv (by ring)).add
        ((Real.hasDerivAt_exp (0 : ℝ)).const_mul (r₁ j))
    have hnu_om : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 * ω₀)
        (ω₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 1) := by
      simpa [mul_comm] using hsnd.mul_const ω₀
    have hdenom : HasFDerivAt (fun p : ℝ × ℝ ↦ cwRiskDenom r₀ r₁ j p.1 p.2 ω₀)
        (cwRiskDeriv r₀ r₁ j 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          ω₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 1) := by
      simp_rw [cwRiskDenom_apply]
      exact (hdr.comp_hasFDerivAt (f := Prod.fst) (0, 1) hfst).add hnu_om
    have hlogR : HasFDerivAt
        (fun p : ℝ × ℝ ↦ (s + ω₀) * Real.log (cwRiskDenom r₀ r₁ j p.1 p.2 ω₀))
        (((s + ω₀) * (3 + ω₀)⁻¹) • (cwRiskDeriv r₀ r₁ j 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          ω₀ • ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 1) := by
      have h1 := ((Real.hasDerivAt_log hR_ne).comp_hasFDerivAt (0, 1) hdenom).const_mul (s + ω₀)
      rwa [Function.comp_def, smul_smul, hR] at h1
    have htheta_d : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 * d)
        (d • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 1) := by
      simpa [mul_comm] using hfst.mul_const d
    have hlog_nu : HasFDerivAt (fun p : ℝ × ℝ ↦ ω₀ * Real.log p.2)
        (ω₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 1) := by
      simpa [Function.comp_def] using
        ((Real.hasDerivAt_log one_ne_zero).comp_hasFDerivAt (0, 1) hsnd).const_mul ω₀
    refine (((((htheta_d.const_add (Real.log (Real.Gamma (s + ω₀) / Real.Gamma ω₀))).add_const
      (ω₀ * Real.log ω₀)).add hlog_nu).sub hlogR).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p ↦
        cwStratumLogLik_apply r₀ r₁ j p.1 p.2 ω₀ z)).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring
  have hfderiv_eq : ∀ y : Fin 2 → ℕ × ℕ,
      fderiv ℝ (fun p : ℝ × ℝ ↦ cwPairParamLogLik r₀ r₁ p ω₀ y) (0, 1) =
        ∑ j : Fin 2,
          ((((y j).1 : ℝ) - ((y j).2 : ℝ) -
              (((y j).2 + (y j).1 : ℕ) + ω₀) * cwRiskDeriv r₀ r₁ j 0 / (3 + ω₀)) •
            ContinuousLinearMap.fst ℝ ℝ ℝ +
            (ω₀ - (((y j).2 + (y j).1 : ℕ) + ω₀) * ω₀ / (3 + ω₀)) •
            ContinuousLinearMap.snd ℝ ℝ ℝ) := fun y ↦ by
    simp_rw [cwPairParamLogLik_apply, cwPoissonLogLik_apply]
    exact (HasFDerivAt.fun_sum fun j _ ↦ hstr_fd j (y j)).fderiv
  have hterm_int : ∀ j : Fin 2, Integrable (fun y : Fin 2 → ℕ × ℕ ↦
      ((((y j).1 : ℝ) - ((y j).2 : ℝ) -
          (((y j).2 + (y j).1 : ℕ) + ω₀) * cwRiskDeriv r₀ r₁ j 0 / (3 + ω₀)) •
        ContinuousLinearMap.fst ℝ ℝ ℝ +
        (ω₀ - (((y j).2 + (y j).1 : ℕ) + ω₀) * ω₀ / (3 + ω₀)) •
        ContinuousLinearMap.snd ℝ ℝ ℝ)) μ := fun j ↦ by
    have hm := cwTrue_moments hr₀ hr₁ 0 hnonneg hint_γ hmean j
    have hSω := hm.1.add (integrable_const ω₀)
    exact ((hm.2.1.sub ((hSω.mul_const _).div_const _)).smul_const _).add
      (((integrable_const ω₀).sub ((hSω.mul_const _).div_const _)).smul_const _)
  rw [expectedScorePsi_def]
  simp_rw [hfderiv_eq]
  erw [integral_finsetSum Finset.univ fun j _ ↦ hterm_int j]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hm := cwTrue_moments hr₀ hr₁ 0 hnonneg hint_γ hmean j
  have hSω := hm.1.add (integrable_const ω₀)
  have hsum3 : cwRiskSum r₀ r₁ j 0 = 3 := by
    simp only [cwRiskSum_apply, neg_zero, Real.exp_zero, mul_one]; exact hrsum j
  have hvalSω : ∫ y : Fin 2 → ℕ × ℕ, ((((y j).2 + (y j).1 : ℕ) : ℝ) + ω₀) ∂μ = 3 + ω₀ := by
    erw [integral_add hm.1 (integrable_const ω₀), hm.2.2.1, hsum3, integral_const]; simp
  have hpos3 : (3 + ω₀) ≠ 0 := by positivity
  erw [integral_add ((hm.2.1.sub ((hSω.mul_const _).div_const _)).smul_const _)
    (((integrable_const ω₀).sub ((hSω.mul_const _).div_const _)).smul_const _),
    integral_smul_const, integral_smul_const,
    integral_sub hm.2.1 ((hSω.mul_const _).div_const _), hm.2.2.2,
    integral_div, integral_mul_const, hvalSω,
    integral_sub (integrable_const ω₀) ((hSω.mul_const _).div_const _), integral_const,
    integral_div, integral_mul_const, hvalSω]
  simp only [div_one, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  rw [show cwRiskDeriv r₀ r₁ j 0 - (3 + ω₀) * cwRiskDeriv r₀ r₁ j 0 / (3 + ω₀) = 0 by
        field_simp [hpos3]; ring,
      show ω₀ - (3 + ω₀) * ω₀ / (3 + ω₀) = 0 by field_simp [hpos3]; ring,
      zero_smul, zero_smul, add_zero]

/-- Concrete `Fin 2` Cox–Wong stratified two-group Poisson witness with non-gamma two-point
random-effects distribution `μ_γ = (1 / 2) δ_{1/2} + (1 / 2) δ_{3/2}` (`1 / ν₀ = 1`, `θStar = 0`)
instantiating `propCWPoisson`. -/
theorem propCWPoisson_witness :
    let μ_γ : Measure ℝ :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac (1 / 2 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (3 / 2 : ℝ)
    let r₀ : Fin 2 → ℝ := ![1, 2]
    let r₁ : Fin 2 → ℝ := ![2, 1]
    IsProbabilityMeasure μ_γ ∧
      (∀ ν > 0, ∀ ω > 0, μ_γ ≠ gammaMeasure ω (ν * ω)) ∧
      (∫ γ, γ ∂μ_γ = 1 / (1 : ℝ)) ∧
      (∃ ω₀ ∈ Set.Ioi (0 : ℝ),
        IsScoreLimit (cwSampleMeasure μ_γ r₀ r₁ 0) (cwPairParamLogLik r₀ r₁)
          (Set.univ ×ˢ Set.Ioi 0) (Set.Ioi 0) (0, 1) ω₀) ∧
      IsLocalMOrthogonalPsi (cwSampleMeasure μ_γ r₀ r₁ 0) (cwPairParamLogLik r₀ r₁)
        (0, 1) (Set.Ioi 0) ∧
      (∀ θ₀ ν_lim ω₀ : ℝ,
        IsScoreLimit (cwSampleMeasure μ_γ r₀ r₁ 0) (cwPairParamLogLik r₀ r₁)
          (Set.univ ×ˢ Set.Ioi 0) (Set.Ioi 0) (θ₀, ν_lim) ω₀ →
          θ₀ = 0 ∧ ν_lim = 1) := by
  intro μ_γ r₀ r₁
  have hhalf : (1 / 2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hprob : IsProbabilityMeasure μ_γ := ⟨by
    simp only [μ_γ, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two⟩
  have hne_gamma : ∀ ν > 0, ∀ ω > 0, μ_γ ≠ gammaMeasure ω (ν * ω) := fun ν _ ω _ heq ↦ by
    have hmeas : MeasurableSet ({(1 / 2 : ℝ)} : Set ℝ) := measurableSet_singleton _
    have hhalf_pos : (0 : ℝ≥0∞) < 1 / 2 := ENNReal.div_pos one_ne_zero ENNReal.ofNat_ne_top
    have h0 : gammaMeasure ω (ν * ω) {1 / 2} = 0 := measure_singleton (1 / 2)
    have h1 : μ_γ {(1 / 2 : ℝ)} ≠ 0 := by
      simp only [μ_γ, add_apply, smul_apply, Measure.dirac_apply' _ hmeas,
        Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, smul_eq_mul, mul_one]
      exact ne_of_gt (lt_of_lt_of_le hhalf_pos le_self_add)
    rw [heq, h0] at h1
    exact h1 rfl
  have hnonneg : 0 ≤ᵐ[μ_γ] (id : ℝ → ℝ) := by
    rw [Filter.EventuallyLE, ae_iff]
    change μ_γ {x : ℝ | ¬ (0 : ℝ) ≤ x} = 0
    simp [μ_γ]; norm_num
  have hd1 := (integrable_dirac (a := (1 / 2 : ℝ)) (f := id) (by simp)).smul_measure hhalf
  have hd2 := (integrable_dirac (a := (3 / 2 : ℝ)) (f := id) (by simp)).smul_measure hhalf
  have hint_γ : Integrable id μ_γ := hd1.add_measure hd2
  have hmean : ∫ γ, γ ∂μ_γ = 1 / (1 : ℝ) := by
    change ∫ γ, id γ ∂μ_γ = 1 / 1
    rw [integral_add_measure hd1 hd2, integral_smul_measure, integral_smul_measure, integral_dirac,
      integral_dirac]; simp; norm_num
  have hr₀ : ∀ j : Fin 2, 0 < r₀ j := fun j ↦ by fin_cases j <;> norm_num [r₀]
  have hr₁ : ∀ j : Fin 2, 0 < r₁ j := fun j ↦ by fin_cases j <;> norm_num [r₁]
  have hrsum : ∀ j : Fin 2, r₀ j + r₁ j = 3 := fun j ↦ by fin_cases j <;> norm_num [r₀, r₁]
  obtain ⟨ω₀, hω₀_pos, hlam0⟩ := cwWitness_omega0_exists rfl hr₀ hr₁ hrsum
  have hlim_star : IsScoreLimit (cwSampleMeasure μ_γ r₀ r₁ 0) (cwPairParamLogLik r₀ r₁)
      (Set.univ ×ˢ Set.Ioi 0) (Set.Ioi 0) (0, 1) ω₀ := by
    rw [isScoreLimit_iff]
    exact ⟨⟨Set.mem_univ _, one_pos⟩, hω₀_pos,
      cwWitness_scorePsi_zero hr₀ hr₁ hrsum hnonneg hint_γ hmean hω₀_pos, hlam0⟩
  have horth := cw_isLocalMOrthogonalPsi_at_true hr₀ hr₁ 0 one_pos hnonneg hint_γ hmean
  refine ⟨hprob, hne_gamma, hmean, ⟨ω₀, hω₀_pos, hlim_star⟩, horth, fun θ₀ ν_lim ω_lim hlim ↦ ?_⟩
  exact (propCWPoisson hr₀ hr₁ Subset.rfl Subset.rfl one_pos hnonneg hint_γ hmean hlim).2

end PropCWPoissonWitness

end

end Papers.arxiv_2402_05708
