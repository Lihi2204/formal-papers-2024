module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Pittel, "On Constrained Matchings,
   Stable Under Random Preferences", arXiv:2406.10319, https://arxiv.org/abs/2406.10319, DOI:
   https://doi.org/10.1002/rsa.70036. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2406_10319.UniformSpacings

import PaperLib.Probability.Concentration.ExponentialMoment
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2406_10319.AsymptoticHelpers

/-!
# Second Moment Concentration and Large Deviations for Uniform Spacings

Exponential-square MGF bounds on unit exponential variables, truncated Chernoff bounds for
sums of squares of i.i.d. `Exp(1)` variables, the repaired Lemma 2 large-deviation estimate for
`U_ℓ = ∑_{j=1}^ℓ L_j^2` across `-1/3 ≤ δ < 1/3`, convergence in probability `ℓ U_ℓ →_p 2` and
`P(U_ℓ ≤ 3 / ℓ) → 1`, and the Erratum 1 counterexample disproving the `δ < -1/3` claim at
`δ = -1/2`. All declarations are verified under standard Lean axioms.

## Main declarations

- `exp_sq_tail_ineq`, `integrable_exp_mul_sq_trunc_expMeasure`,
  `integral_exp_mul_sq_trunc_expMeasure_le`, `integral_exp_mul_sq_Ioc_expMeasure_le`,
  `integrable_exp_neg_mul_sq_expMeasure`, `integral_exp_neg_mul_sq_expMeasure_le`.
- `sum_sq_exp_ge_prob_le_of_mul_le`, `sum_sq_exp_ge_prob_le`, `sum_sq_exp_le_prob_le`.
- `sumSqSpacing_largeDeviation`, `tendstoInProb_mul_sumSqSpacing`,
  `prob_sumSqSpacing_le_three_div_tendsto_one`.
- `sumSqSpacing_largeDeviation_false_neg_half`.

## Source correspondence

Formalizes the `U_ℓ` second-moment assertions of Lemma `\label{lem2}` and the Note
(`main.tex`, lines 330–345, `arXiv:2406.10319`).

## Formalization notes

Lemma 1.2 states the large-deviation bound
`P(|ℓ U_ℓ / 2 - 1| ≥ ℓ^{-δ}) = O(exp(-Θ(ℓ^{1/3 - δ})))` for all `δ < 1/3`. For `δ < -1/3`,
this claim fails because a single spacing `L_1 ≥ √(2(1 + ℓ^{-δ})/ℓ)` forces
`ℓ U_ℓ / 2 - 1 ≥ ℓ^{-δ}` with probability `(1 - √(2(1 + ℓ^{-δ})/ℓ))^{ℓ - 1}`; at `δ = -1/2`
this gives a lower bound `exp(-4 ℓ^{3/4}) ≫ exp(-c ℓ^{5/6})`, proved in
`sumSqSpacing_largeDeviation_false_neg_half`. Restricting to `-1/3 ≤ δ < 1/3` yields
`sumSqSpacing_largeDeviation`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Nat

namespace Papers.arxiv_2406_10319

/-! ### Exponential-square moment bounds on unit exponential variables -/

/-- Quadratic-exponential upper bounds: for `u ≥ 0`,
`exp u ≤ 1 + u + (u^2 / 2) * exp u` and `exp (-u) ≤ 1 - u + u^2 / 2`. -/
theorem exp_sq_tail_ineq {u : ℝ} (hu : 0 ≤ u) :
    Real.exp u ≤ 1 + u + (u ^ 2 / 2) * Real.exp u ∧ Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t ↦ 1 + t + (t ^ 2 / 2) * Real.exp t - Real.exp t
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (1 - (1 - t - t ^ 2 / 2) * Real.exp t) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1
      ring
    have h2 : HasDerivAt (fun x : ℝ ↦ (x ^ 2 / 2) * Real.exp x)
        (t * Real.exp t + (t ^ 2 / 2) * Real.exp t) t :=
      hsq.fun_mul (Real.hasDerivAt_exp t)
    convert (h1.fun_add h2).fun_sub (Real.hasDerivAt_exp t) using 1
    ring
  have hf_nonneg : ∀ t : ℝ, 0 ≤ 1 - (1 - t - t ^ 2 / 2) * Real.exp t := by
    intro t
    have hle : 1 - t - t ^ 2 / 2 ≤ Real.exp (-t) := by
      linarith [Real.one_sub_le_exp_neg t, sq_nonneg t]
    have hmul : (1 - t - t ^ 2 / 2) * Real.exp t ≤ 1 := by
      calc (1 - t - t ^ 2 / 2) * Real.exp t
          ≤ Real.exp (-t) * Real.exp t :=
            mul_le_mul_of_nonneg_right hle (Real.exp_pos t).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linarith
  have hf0 : f 0 ≤ f u := monotone_of_hasDerivAt_nonneg hf_deriv hf_nonneg hu
  have hf_zero : f 0 = 0 := by simp [f]
  rw [hf_zero] at hf0
  dsimp only [f] at hf0
  let g : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (Real.exp (-t) - (1 - t)) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1
      ring
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id' t).fun_neg.exp
    convert (h1.fun_add hsq).fun_sub hexp using 1
    ring
  have hg_nonneg : ∀ t : ℝ, 0 ≤ Real.exp (-t) - (1 - t) := fun t ↦
    sub_nonneg.mpr (Real.one_sub_le_exp_neg t)
  have hg0 : g 0 ≤ g u := monotone_of_hasDerivAt_nonneg hg_deriv hg_nonneg hu
  have hg_zero : g 0 = 0 := by simp [g]
  rw [hg_zero] at hg0
  dsimp only [g] at hg0
  exact ⟨by linarith, by linarith⟩

private lemma integrableOn_exp_sq_dom (lam : ℝ) :
    IntegrableOn
      (fun x : ℝ ↦ (1 * Real.exp (-(1 * x))) *
        (1 + lam * x ^ 2 + (lam ^ 2 / 2) * (x ^ 4 * Real.exp (x / 2))))
      (Set.Ioi 0) := by
  have h0 : IntegrableOn (fun x : ℝ ↦ x ^ 0 * Real.exp (-(1 * x))) (Set.Ioi 0) :=
    integrableOn_pow_mul_exp_neg_Ioi 0 zero_lt_one
  have h2 : IntegrableOn (fun x : ℝ ↦ lam * (x ^ 2 * Real.exp (-(1 * x)))) (Set.Ioi 0) :=
    (integrableOn_pow_mul_exp_neg_Ioi 2 zero_lt_one).const_mul lam
  have h4 : IntegrableOn
      (fun x : ℝ ↦ (lam ^ 2 / 2) * (x ^ 4 * Real.exp (-((1 / 2 : ℝ) * x)))) (Set.Ioi 0) :=
    (integrableOn_pow_mul_exp_neg_Ioi 4 (by norm_num)).const_mul (lam ^ 2 / 2)
  refine ((h0.add h2).add h4).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  have hexp_eq : Real.exp (-(1 * x)) * Real.exp (x / 2) = Real.exp (-((1 / 2 : ℝ) * x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc x ^ 0 * Real.exp (-(1 * x)) + lam * (x ^ 2 * Real.exp (-(1 * x))) +
        (lam ^ 2 / 2) * (x ^ 4 * Real.exp (-((1 / 2 : ℝ) * x)))
      = Real.exp (-(1 * x)) + lam * (x ^ 2 * Real.exp (-(1 * x))) +
          (lam ^ 2 / 2) * (x ^ 4 * (Real.exp (-(1 * x)) * Real.exp (x / 2))) := by
        rw [pow_zero, one_mul, hexp_eq]
    _ = (1 * Real.exp (-(1 * x))) *
          (1 + lam * x ^ 2 + (lam ^ 2 / 2) * (x ^ 4 * Real.exp (x / 2))) := by ring

private lemma integral_exp_sq_dom (lam : ℝ) :
    ∫ x in Set.Ioi (0 : ℝ), (1 * Real.exp (-(1 * x))) *
        (1 + lam * x ^ 2 + (lam ^ 2 / 2) * (x ^ 4 * Real.exp (x / 2))) =
      1 + 2 * lam + 384 * lam ^ 2 := by
  let f0 : ℝ → ℝ := fun x ↦ x ^ 0 * Real.exp (-(1 * x))
  let f2 : ℝ → ℝ := fun x ↦ lam * (x ^ 2 * Real.exp (-(1 * x)))
  let f4 : ℝ → ℝ := fun x ↦ (lam ^ 2 / 2) * (x ^ 4 * Real.exp (-((1 / 2 : ℝ) * x)))
  have h0 : IntegrableOn f0 (Set.Ioi 0) := integrableOn_pow_mul_exp_neg_Ioi 0 zero_lt_one
  have h2 : IntegrableOn f2 (Set.Ioi 0) :=
    (integrableOn_pow_mul_exp_neg_Ioi 2 zero_lt_one).const_mul lam
  have h4 : IntegrableOn f4 (Set.Ioi 0) :=
    (integrableOn_pow_mul_exp_neg_Ioi 4 (by norm_num)).const_mul (lam ^ 2 / 2)
  have hcongr : ∫ x in Set.Ioi (0 : ℝ), (1 * Real.exp (-(1 * x))) *
        (1 + lam * x ^ 2 + (lam ^ 2 / 2) * (x ^ 4 * Real.exp (x / 2))) =
      ∫ x in Set.Ioi (0 : ℝ), (f0 x + f2 x) + f4 x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    dsimp only [f0, f2, f4]
    have hexp_eq : Real.exp (-(1 * x)) * Real.exp (x / 2) = Real.exp (-((1 / 2 : ℝ) * x)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← hexp_eq]
    simp only [pow_zero, one_mul]
    ring
  have hi0 : ∫ u in Set.Ioi (0 : ℝ), f0 u = 1 := by
    have h := integral_pow_mul_exp_neg_Ioi (k := 1) (by omega) zero_lt_one
    simpa only [f0, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_pow, div_one] using h
  have hi2 : ∫ u in Set.Ioi (0 : ℝ), f2 u = 2 * lam := by
    have h := integral_pow_mul_exp_neg_Ioi (k := 3) (by omega) zero_lt_one
    rw [show (3 - 1 : ℕ) = 2 by rfl] at h
    dsimp only [f2]
    rw [integral_const_mul, h]
    norm_num [Nat.factorial]
    ring
  have hi4 : ∫ u in Set.Ioi (0 : ℝ), f4 u = 384 * lam ^ 2 := by
    have h := integral_pow_mul_exp_neg_Ioi (k := 5) (by omega) (by norm_num : (0 : ℝ) < 1 / 2)
    rw [show (5 - 1 : ℕ) = 4 by rfl] at h
    dsimp only [f4]
    rw [integral_const_mul, h]
    norm_num [Nat.factorial]
    ring
  have h02 : IntegrableOn (fun x ↦ f0 x + f2 x) (Set.Ioi 0) := h0.add h2
  rw [hcongr, integral_add h02 h4, integral_add h0 h2, hi0, hi2, hi4]

/-- Integrability of the truncated exponential-square function under `expMeasure 1` when
`lam * M ≤ 1 / 2`. -/
theorem integrable_exp_mul_sq_trunc_expMeasure {lam M : ℝ} (hlam : 0 < lam) (_hM : 0 < M)
    (hlamM : lam * M ≤ 1 / 2) :
    Integrable (fun x : ℝ ↦ Real.exp (lam * (if x ≤ M then x else 0) ^ 2)) (expMeasure 1) := by
  rw [TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi one_pos]
  have hm_ite : Measurable (fun x : ℝ ↦ if x ≤ M then x else 0) :=
    Measurable.ite measurableSet_Iic measurable_id measurable_const
  have hm : Measurable fun x : ℝ ↦
      (1 * Real.exp (-(1 * x))) • Real.exp (lam * (if x ≤ M then x else 0) ^ 2) := by
    simp only [smul_eq_mul]
    exact (measurable_const.mul ((measurable_const.mul measurable_id).neg.exp)).mul
      ((measurable_const.mul (hm_ite.pow_const 2)).exp)
  refine (integrableOn_exp_sq_dom lam).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  have hnn : 0 ≤ (1 * Real.exp (-(1 * x))) * Real.exp (lam * (if x ≤ M then x else 0) ^ 2) :=
    by positivity
  rw [smul_eq_mul, Real.norm_of_nonneg hnn]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases hxM : x ≤ M
  · simp only [hxM, ↓reduceIte]
    have hu : 0 ≤ lam * x ^ 2 := by positivity
    have htail := (exp_sq_tail_ineq hu).1
    have hmul_le : lam * x ^ 2 ≤ x / 2 := by
      calc lam * x ^ 2 = (lam * x) * x := by ring
        _ ≤ (lam * M) * x := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hxM hlam.le) hx.le
        _ ≤ (1 / 2 : ℝ) * x := mul_le_mul_of_nonneg_right hlamM hx.le
        _ = x / 2 := by ring
    have hexp_le : Real.exp (lam * x ^ 2) ≤ Real.exp (x / 2) := Real.exp_le_exp.mpr hmul_le
    calc Real.exp (lam * x ^ 2)
        ≤ 1 + lam * x ^ 2 + ((lam * x ^ 2) ^ 2 / 2) * Real.exp (lam * x ^ 2) := htail
      _ ≤ 1 + lam * x ^ 2 + ((lam * x ^ 2) ^ 2 / 2) * Real.exp (x / 2) := by
          gcongr
      _ = 1 + lam * x ^ 2 + (lam ^ 2 / 2) * (x ^ 4 * Real.exp (x / 2)) := by ring
  · simp only [hxM, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, Real.exp_zero]
    linarith [show 0 ≤ lam * x ^ 2 by positivity,
      show 0 ≤ (lam ^ 2 / 2) * (x ^ 4 * Real.exp (x / 2)) by positivity]

/-- Truncated exponential-square MGF bound under `expMeasure 1`: for `lam > 0`, `M > 0`,
`lam * M ≤ 1 / 2`, `E[exp (lam * (X 1_{X ≤ M})^2)] ≤ 1 + 2 * lam + 384 * lam^2`. -/
theorem integral_exp_mul_sq_trunc_expMeasure_le {lam M : ℝ} (hlam : 0 < lam) (hM : 0 < M)
    (hlamM : lam * M ≤ 1 / 2) :
    ∫ x : ℝ, Real.exp (lam * (if x ≤ M then x else 0) ^ 2) ∂(expMeasure 1) ≤
      1 + 2 * lam + 384 * lam ^ 2 := by
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi one_pos]
  have hint_lhs : IntegrableOn (fun x : ℝ ↦
      (1 * Real.exp (-(1 * x))) • Real.exp (lam * (if x ≤ M then x else 0) ^ 2))
      (Set.Ioi 0) :=
    (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi one_pos _).mp
      (integrable_exp_mul_sq_trunc_expMeasure hlam hM hlamM)
  have hle : ∫ x in Set.Ioi (0 : ℝ),
        (1 * Real.exp (-(1 * x))) • Real.exp (lam * (if x ≤ M then x else 0) ^ 2) ≤
      ∫ x in Set.Ioi (0 : ℝ), (1 * Real.exp (-(1 * x))) *
        (1 + lam * x ^ 2 + (lam ^ 2 / 2) * (x ^ 4 * Real.exp (x / 2))) := by
    refine setIntegral_mono_on hint_lhs (integrableOn_exp_sq_dom lam) measurableSet_Ioi
      fun x hx ↦ ?_
    simp only [smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    by_cases hxM : x ≤ M
    · simp only [hxM, ↓reduceIte]
      have hmul_le : lam * x ^ 2 ≤ x / 2 := by
        calc lam * x ^ 2 = (lam * x) * x := by ring
          _ ≤ (lam * M) * x := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hxM hlam.le) (Set.mem_Ioi.mp hx).le
          _ ≤ (1 / 2 : ℝ) * x := mul_le_mul_of_nonneg_right hlamM (Set.mem_Ioi.mp hx).le
          _ = x / 2 := by ring
      calc Real.exp (lam * x ^ 2)
          ≤ 1 + lam * x ^ 2 + ((lam * x ^ 2) ^ 2 / 2) * Real.exp (lam * x ^ 2) :=
            (exp_sq_tail_ineq (by positivity)).1
        _ ≤ 1 + lam * x ^ 2 + ((lam * x ^ 2) ^ 2 / 2) * Real.exp (x / 2) := by
            gcongr
        _ = 1 + lam * x ^ 2 + (lam ^ 2 / 2) * (x ^ 4 * Real.exp (x / 2)) := by ring
    · simp only [hxM, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, Real.exp_zero]
      linarith [show 0 ≤ lam * x ^ 2 by positivity,
        show 0 ≤ (lam ^ 2 / 2) * (x ^ 4 * Real.exp (x / 2)) by positivity]
  exact hle.trans_eq (integral_exp_sq_dom lam)

/-- Truncated exponential-square integral on `(0, M]`: for `lam > 0`, `M > 0`, `lam * M ≤ 1 / 2`,
`∫ x in Ioc 0 M, exp (lam * x^2 - x) ≤ 1 + 2 * lam + 384 * lam^2`. -/
theorem integral_exp_mul_sq_Ioc_expMeasure_le {lam M : ℝ} (hlam : 0 < lam) (hM : 0 < M)
    (hlamM : lam * M ≤ 1 / 2) :
    ∫ x in Set.Ioc (0 : ℝ) M, Real.exp (lam * x ^ 2 - x) ≤ 1 + 2 * lam + 384 * lam ^ 2 := by
  have hint_trunc : IntegrableOn (fun x : ℝ ↦
      (1 * Real.exp (-(1 * x))) * Real.exp (lam * (if x ≤ M then x else 0) ^ 2))
      (Set.Ioi 0) := by
    simpa only [smul_eq_mul] using
      (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi one_pos _).mp
        (integrable_exp_mul_sq_trunc_expMeasure hlam hM hlamM)
  have hsub : ∫ x in Set.Ioc (0 : ℝ) M, Real.exp (lam * x ^ 2 - x) ≤
      ∫ x in Set.Ioi (0 : ℝ),
        (1 * Real.exp (-(1 * x))) * Real.exp (lam * (if x ≤ M then x else 0) ^ 2) := by
    have hcongr : ∫ x in Set.Ioc (0 : ℝ) M, Real.exp (lam * x ^ 2 - x) =
        ∫ x in Set.Ioc (0 : ℝ) M,
          (1 * Real.exp (-(1 * x))) * Real.exp (lam * (if x ≤ M then x else 0) ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      simp only [hx.2, ↓reduceIte, one_mul, ← Real.exp_add]
      congr 1; ring
    rw [hcongr]
    exact setIntegral_mono_set hint_trunc (.of_forall fun _ ↦ by positivity)
      (Eventually.of_forall fun _ h ↦ h.1)
  have htrunc := integral_exp_mul_sq_trunc_expMeasure_le hlam hM hlamM
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi one_pos] at htrunc
  simpa only [smul_eq_mul] using hsub.trans htrunc

/-- Integrability of `exp (-lam * x^2)` under `expMeasure 1` for `lam ≥ 0`. -/
theorem integrable_exp_neg_mul_sq_expMeasure {lam : ℝ} (hlam : 0 ≤ lam) :
    Integrable (fun x : ℝ ↦ Real.exp (-lam * x ^ 2)) (expMeasure 1) := by
  have _ := isProbabilityMeasure_expMeasure one_pos
  refine (integrable_const (1 : ℝ)).mono'
    (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-lam * x ^ 2)).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) (sq_nonneg x))

/-- Lower-tail exponential-square MGF bound under `expMeasure 1`: for `lam > 0`,
`∫ x, exp (-lam * x^2) ∂(expMeasure 1) ≤ 1 - 2 * lam + 12 * lam^2`. -/
theorem integral_exp_neg_mul_sq_expMeasure_le {lam : ℝ} (hlam : 0 < lam) :
    ∫ x : ℝ, Real.exp (-lam * x ^ 2) ∂(expMeasure 1) ≤ 1 - 2 * lam + 12 * lam ^ 2 := by
  have _ := isProbabilityMeasure_expMeasure one_pos
  have h0 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (expMeasure 1) := integrable_const 1
  have h2 : Integrable (fun x : ℝ ↦ lam * x ^ 2) (expMeasure 1) :=
    (TauCeti.Probability.integrable_pow_expMeasure one_pos 2).const_mul lam
  have h4 : Integrable (fun x : ℝ ↦ (lam ^ 2 / 2) * x ^ 4) (expMeasure 1) :=
    (TauCeti.Probability.integrable_pow_expMeasure one_pos 4).const_mul (lam ^ 2 / 2)
  have h02 : Integrable (fun x : ℝ ↦ 1 - lam * x ^ 2) (expMeasure 1) := h0.sub h2
  have hint_dom : Integrable (fun x : ℝ ↦ (1 - lam * x ^ 2) + (lam ^ 2 / 2) * x ^ 4)
      (expMeasure 1) := h02.add h4
  have hle : ∫ x : ℝ, Real.exp (-lam * x ^ 2) ∂(expMeasure 1) ≤
      ∫ x : ℝ, ((1 - lam * x ^ 2) + (lam ^ 2 / 2) * x ^ 4) ∂(expMeasure 1) := by
    refine integral_mono (integrable_exp_neg_mul_sq_expMeasure hlam.le) hint_dom fun x ↦ ?_
    have htail := (exp_sq_tail_ineq (by positivity : 0 ≤ lam * x ^ 2)).2
    calc Real.exp (-lam * x ^ 2) = Real.exp (-(lam * x ^ 2)) := by ring_nf
      _ ≤ 1 - lam * x ^ 2 + (lam * x ^ 2) ^ 2 / 2 := htail
      _ = (1 - lam * x ^ 2) + (lam ^ 2 / 2) * x ^ 4 := by ring
  have hi2 : ∫ x : ℝ, x ^ 2 ∂(expMeasure 1) = 2 := by
    rw [TauCeti.Probability.integral_pow_expMeasure one_pos 2]
    norm_num [Nat.factorial]
  have hi4 : ∫ x : ℝ, x ^ 4 ∂(expMeasure 1) = 24 := by
    rw [TauCeti.Probability.integral_pow_expMeasure one_pos 4]
    norm_num [Nat.factorial]
  have heval : ∫ x : ℝ, ((1 - lam * x ^ 2) + (lam ^ 2 / 2) * x ^ 4) ∂(expMeasure 1) =
      1 - 2 * lam + 12 * lam ^ 2 := by
    rw [integral_add h02 h4, integral_sub h0 h2, integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_const_mul, hi2, hi4]
    ring
  exact hle.trans_eq heval

private lemma hasLaw_identDistrib_id' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {X : Ω → ℝ} (hX : HasLaw X μ P) : IdentDistrib X id P μ :=
  ⟨hX.aemeasurable, measurable_id.aemeasurable, by rw [hX.map_eq, Measure.map_id]⟩

/-- General truncated-Chernoff upper-tail bound for sums of squares of i.i.d. unit exponentials,
valid for any truncation level `M > 0` and tilt `lam > 0` with `lam * M ≤ 1 / 2`. -/
theorem sum_sq_exp_ge_prob_le_of_mul_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℕ → Ω → ℝ} (hindep : iIndepFun W P) (hlaw : ∀ k, HasLaw (W k) (expMeasure 1) P)
    (ℓ : ℕ) {ε M lam : ℝ} (_hε : 0 < ε) (hM : 0 < M) (hlam : 0 < lam)
    (hlamM : lam * M ≤ 1 / 2) :
    P.real {ω | (2 + ε) * (ℓ : ℝ) ≤ ∑ j ∈ Finset.range ℓ, (W j ω) ^ 2} ≤
      (ℓ : ℝ) * Real.exp (-M) + Real.exp (-lam * ε * (ℓ : ℝ) + 384 * lam ^ 2 * (ℓ : ℝ)) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have _ : IsProbabilityMeasure P := (hlaw 0).isProbabilityMeasure
  let truncSq : ℝ → ℝ := fun x ↦ (if x ≤ M then x else 0) ^ 2
  have hm_trunc : Measurable truncSq :=
    (Measurable.ite measurableSet_Iic measurable_id measurable_const).pow_const 2
  let U : ℕ → Ω → ℝ := fun j ω ↦ truncSq (W j ω)
  have hU_indep : iIndepFun U P := hindep.comp (fun _ ↦ truncSq) (fun _ ↦ hm_trunc)
  have hU_meas : ∀ j, AEMeasurable (U j) P :=
    fun j ↦ hm_trunc.comp_aemeasurable (hlaw j).aemeasurable
  have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (lam * truncSq x)) (expMeasure 1) :=
    integrable_exp_mul_sq_trunc_expMeasure hlam hM hlamM
  have hint_U : ∀ j, Integrable (fun ω ↦ Real.exp (lam * U j ω)) P := fun j ↦
    ((hasLaw_identDistrib_id' (hlaw j)).comp
      (measurable_const_mul lam |>.comp hm_trunc).exp).integrable_iff.mpr hint_exp
  have hsum_int : Integrable (fun ω ↦ Real.exp (lam * (∑ j ∈ Finset.range ℓ, U j) ω)) P := by
    rw [← mgf_pos_iff, hU_indep.mgf_sum₀ hU_meas]
    exact Finset.prod_pos fun j _ ↦ mgf_pos (hint_U j)
  have hmgf_U (j : ℕ) : mgf (U j) P lam ≤ Real.exp (2 * lam + 384 * lam ^ 2) := by
    have hid := (hasLaw_identDistrib_id' (hlaw j)).comp
      ((measurable_const_mul lam).comp hm_trunc).exp
    have heq : mgf (U j) P lam = ∫ x : ℝ, Real.exp (lam * truncSq x) ∂(expMeasure 1) := by
      simpa only [mgf, Function.comp_def, id_eq] using hid.integral_eq
    rw [heq]
    calc ∫ x : ℝ, Real.exp (lam * truncSq x) ∂(expMeasure 1)
        ≤ 1 + 2 * lam + 384 * lam ^ 2 := integral_exp_mul_sq_trunc_expMeasure_le hlam hM hlamM
      _ ≤ Real.exp (2 * lam + 384 * lam ^ 2) := by
          linarith [Real.add_one_le_exp (2 * lam + 384 * lam ^ 2)]
  have hmarkov : P.real {ω | (2 + ε) * (ℓ : ℝ) ≤ ∑ j ∈ Finset.range ℓ, U j ω} ≤
      Real.exp (-lam * ((2 + ε) * (ℓ : ℝ))) * mgf (∑ j ∈ Finset.range ℓ, U j) P lam := by
    simpa only [Finset.sum_apply] using
      measure_ge_le_exp_mul_mgf ((2 + ε) * (ℓ : ℝ)) hlam.le hsum_int
  have hprob_U : P.real {ω | (2 + ε) * (ℓ : ℝ) ≤ ∑ j ∈ Finset.range ℓ, U j ω} ≤
      Real.exp (-lam * ε * (ℓ : ℝ) + 384 * lam ^ 2 * (ℓ : ℝ)) := by
    refine hmarkov.trans ?_
    rw [hU_indep.mgf_sum₀ hU_meas]
    have hprod : ∏ j ∈ Finset.range ℓ, mgf (U j) P lam ≤
        Real.exp ((2 * lam + 384 * lam ^ 2) * (ℓ : ℝ)) := by
      calc ∏ j ∈ Finset.range ℓ, mgf (U j) P lam
          ≤ ∏ _j ∈ Finset.range ℓ, Real.exp (2 * lam + 384 * lam ^ 2) :=
            Finset.prod_le_prod₀ (fun j _ ↦ (mgf_pos (hint_U j)).le) fun j _ ↦ hmgf_U j
        _ = (Real.exp (2 * lam + 384 * lam ^ 2)) ^ ℓ := by
            rw [Finset.prod_const, Finset.card_range]
        _ = Real.exp ((2 * lam + 384 * lam ^ 2) * (ℓ : ℝ)) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
    calc Real.exp (-lam * ((2 + ε) * (ℓ : ℝ))) * ∏ j ∈ Finset.range ℓ, mgf (U j) P lam
        ≤ Real.exp (-lam * ((2 + ε) * (ℓ : ℝ))) *
            Real.exp ((2 * lam + 384 * lam ^ 2) * (ℓ : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
      _ = Real.exp (-lam * ε * (ℓ : ℝ) + 384 * lam ^ 2 * (ℓ : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
  have hsub : {ω | (2 + ε) * (ℓ : ℝ) ≤ ∑ j ∈ Finset.range ℓ, (W j ω) ^ 2} ⊆
      {ω | ∃ j ∈ Finset.range ℓ, M < W j ω} ∪
        {ω | (2 + ε) * (ℓ : ℝ) ≤ ∑ j ∈ Finset.range ℓ, U j ω} := by
    intro ω hω
    by_cases hmax : ∃ j ∈ Finset.range ℓ, M < W j ω
    · exact Or.inl hmax
    · right
      have hle_M : ∀ j ∈ Finset.range ℓ, W j ω ≤ M := fun j hj ↦
        not_lt.mp fun hgt ↦ hmax ⟨j, hj, hgt⟩
      have hsum_eq : ∑ j ∈ Finset.range ℓ, U j ω = ∑ j ∈ Finset.range ℓ, (W j ω) ^ 2 :=
        Finset.sum_congr rfl fun j hj ↦ by simp [U, truncSq, hle_M j hj]
      simpa only [Set.mem_ofPred_eq, hsum_eq] using hω
  have hmax_le := measureReal_exists_expMeasure_gt_le (fun j _ ↦ hlaw j) hM.le (n := ℓ)
  exact (measureReal_mono hsub).trans
    ((measureReal_union_le _ _).trans (add_le_add hmax_le hprob_U))

/-- Truncated-Chernoff upper-tail bound for sums of squares of `ℓ ≥ 1` i.i.d. unit exponentials,
specialized to `M = √(ε * ℓ)` and `lam = (2 * M)⁻¹`. -/
theorem sum_sq_exp_ge_prob_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℕ → Ω → ℝ} (hindep : iIndepFun W P) (hlaw : ∀ k, HasLaw (W k) (expMeasure 1) P)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | (2 + ε) * (ℓ : ℝ) ≤ ∑ j ∈ Finset.range ℓ, (W j ω) ^ 2} ≤
      (ℓ : ℝ) * Real.exp (-Real.sqrt (ε * (ℓ : ℝ))) +
        Real.exp (-Real.sqrt (ε * (ℓ : ℝ)) / 2 + 96 / ε) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  let M : ℝ := Real.sqrt (ε * (ℓ : ℝ))
  let lam : ℝ := (2 * M)⁻¹
  have hM_pos : 0 < M := Real.sqrt_pos.mpr (mul_pos hε hℓ_pos)
  have hlam_pos : 0 < lam := inv_pos.mpr (by positivity)
  have hlamM : lam * M ≤ 1 / 2 := by
    dsimp only [lam]
    rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith
  have hbd := sum_sq_exp_ge_prob_le_of_mul_le hindep hlaw ℓ hε hM_pos hlam_pos hlamM
  have hM_sq : M ^ 2 = ε * (ℓ : ℝ) := Real.sq_sqrt (mul_pos hε hℓ_pos).le
  have hexp_eq : -lam * ε * (ℓ : ℝ) + 384 * lam ^ 2 * (ℓ : ℝ) = -M / 2 + 96 / ε := by
    dsimp only [lam]
    have heq1 : (2 * M)⁻¹ * ε * (ℓ : ℝ) = M / 2 := by
      have : ε * (ℓ : ℝ) = M ^ 2 := hM_sq.symm
      rw [mul_assoc, this]
      field_simp [hM_pos.ne']
    have heq2 : 384 * ((2 * M)⁻¹) ^ 2 * (ℓ : ℝ) = 96 / ε := by
      calc 384 * ((2 * M)⁻¹) ^ 2 * (ℓ : ℝ)
          = 96 * (ℓ : ℝ) / M ^ 2 := by ring
        _ = 96 * (ℓ : ℝ) / (ε * (ℓ : ℝ)) := by rw [hM_sq]
        _ = 96 / ε := by field_simp [hℓ_pos.ne', hε.ne']
    rw [neg_mul, neg_mul, heq1, heq2]
    ring
  simpa only [hexp_eq] using hbd

/-- Lower-tail bound for sums of squares of i.i.d. unit exponentials: for `ℓ ≥ 1` and `ε > 0`,
`P(∑_{j < ℓ} W_j^2 ≤ (2 - ε / 2) * ℓ) ≤ exp (-ε^2 * ℓ / 192)`. -/
theorem sum_sq_exp_le_prob_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℕ → Ω → ℝ} (hindep : iIndepFun W P) (hlaw : ∀ k, HasLaw (W k) (expMeasure 1) P)
    {ℓ : ℕ} (_hℓ : 1 ≤ ℓ) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ∑ j ∈ Finset.range ℓ, (W j ω) ^ 2 ≤ (2 - ε / 2) * (ℓ : ℝ)} ≤
      Real.exp (-ε ^ 2 * (ℓ : ℝ) / 192) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have _ : IsProbabilityMeasure P := (hlaw 0).isProbabilityMeasure
  let lam : ℝ := ε / 48
  have hlam_pos : 0 < lam := div_pos hε (by norm_num)
  let negSq : ℝ → ℝ := fun x ↦ -(x ^ 2)
  have hm_negSq : Measurable negSq := (measurable_id.pow_const 2).neg
  let U : ℕ → Ω → ℝ := fun j ω ↦ negSq (W j ω)
  have hU_indep : iIndepFun U P := hindep.comp (fun _ ↦ negSq) (fun _ ↦ hm_negSq)
  have hU_meas : ∀ j, AEMeasurable (U j) P :=
    fun j ↦ hm_negSq.comp_aemeasurable (hlaw j).aemeasurable
  have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (lam * negSq x)) (expMeasure 1) := by
    simpa only [negSq, mul_neg, ← neg_mul] using integrable_exp_neg_mul_sq_expMeasure hlam_pos.le
  have hint_U : ∀ j, Integrable (fun ω ↦ Real.exp (lam * U j ω)) P := fun j ↦
    ((hasLaw_identDistrib_id' (hlaw j)).comp
      (measurable_const_mul lam |>.comp hm_negSq).exp).integrable_iff.mpr hint_exp
  have hsum_int : Integrable (fun ω ↦ Real.exp (lam * (∑ j ∈ Finset.range ℓ, U j) ω)) P := by
    rw [← mgf_pos_iff, hU_indep.mgf_sum₀ hU_meas]
    exact Finset.prod_pos fun j _ ↦ mgf_pos (hint_U j)
  have hmgf_U (j : ℕ) : mgf (U j) P lam ≤ Real.exp (-2 * lam + 12 * lam ^ 2) := by
    have hid := (hasLaw_identDistrib_id' (hlaw j)).comp
      ((measurable_const_mul lam).comp hm_negSq).exp
    have heq : mgf (U j) P lam = ∫ x : ℝ, Real.exp (-lam * x ^ 2) ∂(expMeasure 1) := by
      have h1 : mgf (U j) P lam = ∫ x : ℝ, Real.exp (lam * negSq x) ∂(expMeasure 1) := by
        simpa only [mgf, Function.comp_def, id_eq] using hid.integral_eq
      rw [h1]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp [negSq]
    rw [heq]
    calc ∫ x : ℝ, Real.exp (-lam * x ^ 2) ∂(expMeasure 1)
        ≤ 1 - 2 * lam + 12 * lam ^ 2 := integral_exp_neg_mul_sq_expMeasure_le hlam_pos
      _ ≤ Real.exp (-2 * lam + 12 * lam ^ 2) := by
          linarith [Real.add_one_le_exp (-2 * lam + 12 * lam ^ 2)]
  have hset_eq : {ω | ∑ j ∈ Finset.range ℓ, (W j ω) ^ 2 ≤ (2 - ε / 2) * (ℓ : ℝ)} =
      {ω | -((2 - ε / 2) * (ℓ : ℝ)) ≤ (∑ j ∈ Finset.range ℓ, U j) ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.sum_apply, U, negSq, Finset.sum_neg_distrib,
      neg_le_neg_iff]
  rw [hset_eq]
  refine (measure_ge_le_exp_mul_mgf (-((2 - ε / 2) * (ℓ : ℝ))) hlam_pos.le hsum_int).trans ?_
  rw [hU_indep.mgf_sum₀ hU_meas]
  have hprod : ∏ j ∈ Finset.range ℓ, mgf (U j) P lam ≤
      Real.exp ((-2 * lam + 12 * lam ^ 2) * (ℓ : ℝ)) := by
    calc ∏ j ∈ Finset.range ℓ, mgf (U j) P lam
        ≤ ∏ _j ∈ Finset.range ℓ, Real.exp (-2 * lam + 12 * lam ^ 2) :=
          Finset.prod_le_prod₀ (fun j _ ↦ (mgf_pos (hint_U j)).le) fun j _ ↦ hmgf_U j
      _ = (Real.exp (-2 * lam + 12 * lam ^ 2)) ^ ℓ := by
          rw [Finset.prod_const, Finset.card_range]
      _ = Real.exp ((-2 * lam + 12 * lam ^ 2) * (ℓ : ℝ)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  calc Real.exp (-lam * -((2 - ε / 2) * (ℓ : ℝ))) * ∏ j ∈ Finset.range ℓ, mgf (U j) P lam
      ≤ Real.exp (-lam * -((2 - ε / 2) * (ℓ : ℝ))) *
          Real.exp ((-2 * lam + 12 * lam ^ 2) * (ℓ : ℝ)) :=
        mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
    _ = Real.exp (-ε ^ 2 * (ℓ : ℝ) / 192) := by
        rw [← Real.exp_add]
        congr 1
        dsimp only [lam]
        ring

/-! ### Repaired Lemma 2 large deviation estimate (`-1/3 ≤ δ < 1/3`) -/

private lemma expSumLowerRate_ge_sq_div_two {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    ε ^ 2 / 2 ≤ ProbabilityTheory.expSumLowerRate ε := by
  have h1 := one_sub_le_exp_sub_sq_half ⟨hε0, hε1.le⟩
  have hlog := Real.log_le_log (by linarith : 0 < 1 - ε) h1
  rw [Real.log_exp] at hlog
  rw [ProbabilityTheory.expSumLowerRate_def]
  linarith

private lemma expSumRate_ge_sq_div_four' {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ε ^ 2 / 4 ≤ ProbabilityTheory.expSumRate ε := by
  let g : ℝ → ℝ := fun t ↦ t - Real.log (1 + t) - t ^ 2 / 4
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    refine ContinuousOn.sub (continuousOn_id.sub (ContinuousOn.log (by fun_prop) fun t ht ↦ ?_))
      (by fun_prop)
    linarith [ht.1]
  have hderiv : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1),
      HasDerivAt g (1 - (1 + t)⁻¹ * 1 - 2 * t / 4) t := fun t ht ↦ by
    rw [interior_Icc] at ht
    have h1t : 0 < 1 + t := by linarith [ht.1]
    have hd : HasDerivAt (fun x : ℝ ↦ x - Real.log (1 + x) - x ^ 2 / 4)
        (1 - 1 / (1 + t) - (2 : ℕ) * t ^ (2 - 1) / 4) t :=
      ((hasDerivAt_id t).sub (((hasDerivAt_id t).const_add 1).log h1t.ne')).sub
        ((hasDerivAt_pow 2 t).div_const 4)
    convert hd using 1
    simp [one_div]
  have hmono : MonotoneOn g (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hg_cont
      (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hderiv t ht).deriv]
        rw [interior_Icc] at ht
        have h1t : 0 < 1 + t := by linarith [ht.1]
        have heq : 1 - (1 + t)⁻¹ * 1 - 2 * t / 4 = t * (1 - t) / (2 * (1 + t)) := by
          field_simp [h1t.ne']; ring
        rw [heq]
        exact div_nonneg (mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le)) (by positivity))
  have hg0 : g 0 = 0 := by simp [g]
  have hle := hmono ⟨le_rfl, zero_le_one⟩ ⟨hε0, hε1⟩ hε0
  rw [hg0] at hle
  dsimp only [g] at hle
  rw [ProbabilityTheory.expSumRate_def]
  linarith

private lemma eventually_mul_exp_neg_rpow_le_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ ℓ : ℕ in atTop, (ℓ : ℝ) * Real.exp (-a * (ℓ : ℝ) ^ b) ≤ 1 := by
  have htend : Tendsto (fun ℓ : ℕ ↦ (ℓ : ℝ) * Real.exp (-a * (ℓ : ℝ) ^ b)) atTop (𝓝 0) := by
    let k : ℕ := ⌈2 / b⌉₊ + 1
    have hk_mul : (2 : ℝ) ≤ (k : ℝ) * b :=
      (div_le_iff₀ hb).mp ((Nat.le_ceil (2 / b)).trans (by exact_mod_cast Nat.le_succ _))
    have hbound : ∀ᶠ ℓ : ℕ in atTop,
        0 ≤ (ℓ : ℝ) * Real.exp (-a * (ℓ : ℝ) ^ b) ∧
          (ℓ : ℝ) * Real.exp (-a * (ℓ : ℝ) ^ b) ≤ ((k ! : ℝ) / a ^ k) * (ℓ : ℝ)⁻¹ := by
      filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
      have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      have hℓ0 : (0 : ℝ) < (ℓ : ℝ) := by positivity
      refine ⟨by positivity, ?_⟩
      have hrpow : (ℓ : ℝ) ^ 2 ≤ ((ℓ : ℝ) ^ b) ^ k := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast ((ℓ : ℝ) ^ b), ← Real.rpow_mul hℓ0.le,
          mul_comm]
        exact Real.rpow_le_rpow_of_exponent_le hℓ1 hk_mul
      have hpow : a ^ k * (ℓ : ℝ) ^ 2 ≤ (a * (ℓ : ℝ) ^ b) ^ k :=
        (mul_le_mul_of_nonneg_left hrpow (by positivity)).trans_eq (mul_pow _ _ _).symm
      have hkf : (0 : ℝ) < (k ! : ℝ) := by positivity
      have hexp := (div_le_div_of_nonneg_right hpow hkf.le).trans
        (Real.pow_div_factorial_le_exp (a * (ℓ : ℝ) ^ b) (by positivity) k)
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      have heq : (ℓ : ℝ) =
          ((k ! : ℝ) / a ^ k) * (ℓ : ℝ)⁻¹ * (a ^ k * (ℓ : ℝ) ^ 2 / (k ! : ℝ)) := by
        field_simp [ha.ne', hℓ0.ne', hkf.ne']
      calc (ℓ : ℝ)
          = ((k ! : ℝ) / a ^ k) * (ℓ : ℝ)⁻¹ * (a ^ k * (ℓ : ℝ) ^ 2 / (k ! : ℝ)) := heq
        _ ≤ ((k ! : ℝ) / a ^ k) * (ℓ : ℝ)⁻¹ * Real.exp (a * (ℓ : ℝ) ^ b) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
    have hrhs : Tendsto (fun ℓ : ℕ ↦ ((k ! : ℝ) / a ^ k) * (ℓ : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul ((k ! : ℝ) / a ^ k)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
      (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)
  exact htend.eventually (Iic_mem_nhds one_pos)

private def unitExpPi2 : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ expMeasure 1

private lemma isProbabilityMeasure_unitExpPi2 : IsProbabilityMeasure unitExpPi2 := by
  have _ := isProbabilityMeasure_expMeasure one_pos
  unfold unitExpPi2
  infer_instance

private lemma iIndepFun_unitExpPi2 : iIndepFun (fun k (ω : ℕ → ℝ) ↦ ω k) unitExpPi2 := by
  have _ := isProbabilityMeasure_expMeasure one_pos
  exact iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id

private lemma hasLaw_unitExpPi2 (k : ℕ) :
    HasLaw (fun ω : ℕ → ℝ ↦ ω k) (expMeasure 1) unitExpPi2 := by
  have _ := isProbabilityMeasure_expMeasure one_pos
  exact ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ k⟩

private lemma prob_sumSqSpacing_ge_eq_unitExpPi2 {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (t : ℝ) :
    (uniformSpacingsLaw ℓ).real {v | t ≤ (ℓ : ℝ) * sumSqSpacing v} =
      unitExpPi2.real {ω |
        t * (∑ i ∈ Finset.range ℓ, ω i) ^ 2 ≤
          (ℓ : ℝ) * ∑ j ∈ Finset.range ℓ, (ω j) ^ 2} := by
  have _ := isProbabilityMeasure_unitExpPi2
  have hfin_law : HasLaw (fun (ω : ℕ → ℝ) (j : Fin ℓ) ↦ ω j.val / ∑ i : Fin ℓ, ω i.val)
      (uniformSpacingsLaw ℓ) unitExpPi2 :=
    hasLaw_normalized_exp_eq_uniformSpacingsLaw hℓ
      (iIndepFun_unitExpPi2.precomp Fin.val_injective) fun j ↦ hasLaw_unitExpPi2 j.val
  have hmeas_set : MeasurableSet {v : Fin ℓ → ℝ | t ≤ (ℓ : ℝ) * sumSqSpacing v} :=
    measurableSet_le measurable_const (measurable_const.mul measurable_sumSqSpacing)
  rw [← hfin_law.measureReal_eq hmeas_set]
  have hae_pos : ∀ᵐ ω ∂unitExpPi2, 0 < ∑ i ∈ Finset.range ℓ, ω i := by
    have hae_all : ∀ᵐ ω ∂unitExpPi2, ∀ k ∈ Finset.range ℓ, 0 < ω k :=
      (ae_ball_iff (Finset.range ℓ).countable_toSet).mpr fun k _ ↦
        TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hasLaw_unitExpPi2 k)
    exact hae_all.mono fun ω hω ↦ Finset.sum_pos hω ⟨0, Finset.mem_range.mpr hℓ⟩
  refine measureReal_congr ?_
  filter_upwards [hae_pos] with ω hsum_pos
  have hsum_eq : ∑ i : Fin ℓ, ω i.val = ∑ i ∈ Finset.range ℓ, ω i := Fin.sum_univ_eq_sum_range ω ℓ
  have hsq_eq : ∑ j : Fin ℓ, (ω j.val) ^ 2 = ∑ j ∈ Finset.range ℓ, (ω j) ^ 2 :=
    Fin.sum_univ_eq_sum_range (fun j ↦ (ω j) ^ 2) ℓ
  have hU_eq : sumSqSpacing (fun j : Fin ℓ ↦ ω j.val / ∑ i : Fin ℓ, ω i.val) =
      (∑ j ∈ Finset.range ℓ, (ω j) ^ 2) / (∑ i ∈ Finset.range ℓ, ω i) ^ 2 := by
    rw [sumSqSpacing_def]
    simp_rw [div_pow, hsum_eq, ← Finset.sum_div, hsq_eq]
  change (t ≤ (ℓ : ℝ) * sumSqSpacing (fun j : Fin ℓ ↦ ω j.val / ∑ i : Fin ℓ, ω i.val)) ↔
    (t * (∑ i ∈ Finset.range ℓ, ω i) ^ 2 ≤ (ℓ : ℝ) * ∑ j ∈ Finset.range ℓ, (ω j) ^ 2)
  rw [hU_eq, mul_div_assoc', le_div_iff₀ (sq_pos_of_pos hsum_pos)]

private lemma prob_sumSqSpacing_le_eq_unitExpPi2 {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (t : ℝ) :
    (uniformSpacingsLaw ℓ).real {v | (ℓ : ℝ) * sumSqSpacing v ≤ t} =
      unitExpPi2.real {ω |
        (ℓ : ℝ) * ∑ j ∈ Finset.range ℓ, (ω j) ^ 2 ≤
          t * (∑ i ∈ Finset.range ℓ, ω i) ^ 2} := by
  have _ := isProbabilityMeasure_unitExpPi2
  have hfin_law : HasLaw (fun (ω : ℕ → ℝ) (j : Fin ℓ) ↦ ω j.val / ∑ i : Fin ℓ, ω i.val)
      (uniformSpacingsLaw ℓ) unitExpPi2 :=
    hasLaw_normalized_exp_eq_uniformSpacingsLaw hℓ
      (iIndepFun_unitExpPi2.precomp Fin.val_injective) fun j ↦ hasLaw_unitExpPi2 j.val
  have hmeas_set : MeasurableSet {v : Fin ℓ → ℝ | (ℓ : ℝ) * sumSqSpacing v ≤ t} :=
    measurableSet_le (measurable_const.mul measurable_sumSqSpacing) measurable_const
  rw [← hfin_law.measureReal_eq hmeas_set]
  have hae_pos : ∀ᵐ ω ∂unitExpPi2, 0 < ∑ i ∈ Finset.range ℓ, ω i := by
    have hae_all : ∀ᵐ ω ∂unitExpPi2, ∀ k ∈ Finset.range ℓ, 0 < ω k :=
      (ae_ball_iff (Finset.range ℓ).countable_toSet).mpr fun k _ ↦
        TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hasLaw_unitExpPi2 k)
    exact hae_all.mono fun ω hω ↦ Finset.sum_pos hω ⟨0, Finset.mem_range.mpr hℓ⟩
  refine measureReal_congr ?_
  filter_upwards [hae_pos] with ω hsum_pos
  have hsum_eq : ∑ i : Fin ℓ, ω i.val = ∑ i ∈ Finset.range ℓ, ω i := Fin.sum_univ_eq_sum_range ω ℓ
  have hsq_eq : ∑ j : Fin ℓ, (ω j.val) ^ 2 = ∑ j ∈ Finset.range ℓ, (ω j) ^ 2 :=
    Fin.sum_univ_eq_sum_range (fun j ↦ (ω j) ^ 2) ℓ
  have hU_eq : sumSqSpacing (fun j : Fin ℓ ↦ ω j.val / ∑ i : Fin ℓ, ω i.val) =
      (∑ j ∈ Finset.range ℓ, (ω j) ^ 2) / (∑ i ∈ Finset.range ℓ, ω i) ^ 2 := by
    rw [sumSqSpacing_def]
    simp_rw [div_pow, hsum_eq, ← Finset.sum_div, hsq_eq]
  change ((ℓ : ℝ) * sumSqSpacing (fun j : Fin ℓ ↦ ω j.val / ∑ i : Fin ℓ, ω i.val) ≤ t) ↔
    ((ℓ : ℝ) * ∑ j ∈ Finset.range ℓ, (ω j) ^ 2 ≤ t * (∑ i ∈ Finset.range ℓ, ω i) ^ 2)
  rw [hU_eq, mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hsum_pos)]

private lemma sumSqSpacing_largeDeviation_nonpos {δ : ℝ} (hδ1 : -1 / 3 ≤ δ) (hδ0 : δ ≤ 0) :
    ∃ c > 0, ∃ C > 0, ∀ᶠ ℓ : ℕ in atTop,
      (uniformSpacingsLaw ℓ).real
          {v | (ℓ : ℝ) ^ (-δ) ≤ |(ℓ : ℝ) * sumSqSpacing v / 2 - 1|} ≤
        C * Real.exp (-c * (ℓ : ℝ) ^ (1 / 3 - δ)) := by
  let c₀ : ℝ := ProbabilityTheory.expSumLowerRate (1 / 10)
  have hc₀_pos : 0 < c₀ := ProbabilityTheory.expSumLowerRate_pos (by norm_num) (by norm_num)
  let c₁ : ℝ := Real.sqrt (1 / 2) / 2
  have hc₁_pos : 0 < c₁ := half_pos (Real.sqrt_pos.mpr (by norm_num))
  let c : ℝ := min c₀ c₁
  have hc_pos : 0 < c := lt_min hc₀_pos hc₁_pos
  let C : ℝ := 2 + Real.exp 192
  have hC_pos : 0 < C := by positivity
  refine ⟨c, hc_pos, C, hC_pos, ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    eventually_mul_exp_neg_rpow_le_one hc₁_pos (by norm_num : (0 : ℝ) < 1 / 2)] with ℓ hℓ htail
  have _ := isProbabilityMeasure_uniformSpacingsLaw hℓ
  have _ := isProbabilityMeasure_unitExpPi2
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  let ε : ℝ := (ℓ : ℝ) ^ (-δ)
  have hε_ge1 : 1 ≤ ε := Real.one_le_rpow hℓ1 (neg_nonneg.mpr hδ0)
  have hε_pos : 0 < ε := by linarith
  have hsplit_ev : {v : Fin ℓ → ℝ | ε ≤ |(ℓ : ℝ) * sumSqSpacing v / 2 - 1|} ⊆
      {v | 2 * (1 + ε) ≤ (ℓ : ℝ) * sumSqSpacing v} ∪
        {v | (ℓ : ℝ) * sumSqSpacing v ≤ 2 * (1 - ε)} := by
    intro v (hv : ε ≤ |(ℓ : ℝ) * sumSqSpacing v / 2 - 1|)
    rcases le_abs.mp hv with h1 | h2
    · exact Or.inl (by change 2 * (1 + ε) ≤ (ℓ : ℝ) * sumSqSpacing v; linarith)
    · exact Or.inr (by change (ℓ : ℝ) * sumSqSpacing v ≤ 2 * (1 - ε); linarith)
  have hlo_zero :
      (uniformSpacingsLaw ℓ).real {v | (ℓ : ℝ) * sumSqSpacing v ≤ 2 * (1 - ε)} = 0 := by
    have hnull : uniformSpacingsLaw ℓ {v | (ℓ : ℝ) * sumSqSpacing v ≤ 2 * (1 - ε)} = 0 := by
      refine measure_mono_null (fun v (hv : (ℓ : ℝ) * sumSqSpacing v ≤ 2 * (1 - ε)) ↦ ?_)
        (ae_iff.mp (ae_one_le_mul_sumSqSpacing_uniformSpacingsLaw (ℓ := ℓ)))
      change ¬ 1 ≤ (ℓ : ℝ) * sumSqSpacing v
      linarith
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
  have hhi_le : (uniformSpacingsLaw ℓ).real {v | 2 * (1 + ε) ≤ (ℓ : ℝ) * sumSqSpacing v} ≤
      Real.exp (-c₀ * (ℓ : ℝ)) +
        ((ℓ : ℝ) * Real.exp (-Real.sqrt (ε / 2 * (ℓ : ℝ))) +
          Real.exp (-Real.sqrt (ε / 2 * (ℓ : ℝ)) / 2 + 96 / (ε / 2))) := by
    rw [prob_sumSqSpacing_ge_eq_unitExpPi2 hℓ (2 * (1 + ε))]
    let A₁ : Set (ℕ → ℝ) := {ω | ∑ i ∈ Finset.range ℓ, ω i ≤ (1 - 1 / 10 : ℝ) * (ℓ : ℝ)}
    let A₂ : Set (ℕ → ℝ) := {ω | (2 + ε / 2) * (ℓ : ℝ) ≤ ∑ j ∈ Finset.range ℓ, (ω j) ^ 2}
    have hsub : {ω : ℕ → ℝ | 2 * (1 + ε) * (∑ i ∈ Finset.range ℓ, ω i) ^ 2 ≤
        (ℓ : ℝ) * ∑ j ∈ Finset.range ℓ, (ω j) ^ 2} ⊆ A₁ ∪ A₂ := by
      intro ω (hω : 2 * (1 + ε) * (∑ i ∈ Finset.range ℓ, ω i) ^ 2 ≤
        (ℓ : ℝ) * ∑ j ∈ Finset.range ℓ, (ω j) ^ 2)
      by_cases hsum : ∑ i ∈ Finset.range ℓ, ω i ≤ (1 - 1 / 10 : ℝ) * (ℓ : ℝ)
      · exact Or.inl hsum
      · right
        have hsum_gt : (9 / 10 : ℝ) * (ℓ : ℝ) < ∑ i ∈ Finset.range ℓ, ω i := by
          linarith [not_le.mp hsum]
        have hsq : ((9 / 10 : ℝ) * (ℓ : ℝ)) ^ 2 ≤ (∑ i ∈ Finset.range ℓ, ω i) ^ 2 :=
          sq_le_sq' (by linarith) hsum_gt.le
        have h1 : 2 * (1 + ε) * ((9 / 10 : ℝ) * (ℓ : ℝ)) ^ 2 ≤
            (ℓ : ℝ) * ∑ j ∈ Finset.range ℓ, (ω j) ^ 2 :=
          (mul_le_mul_of_nonneg_left hsq (by positivity)).trans hω
        have h2 : (2 + ε / 2) * (ℓ : ℝ) ^ 2 ≤ 2 * (1 + ε) * ((9 / 10 : ℝ) * (ℓ : ℝ)) ^ 2 := by
          have hcoef : 2 + ε / 2 ≤ 2 * (1 + ε) * (9 / 10 : ℝ) ^ 2 := by linarith
          calc (2 + ε / 2) * (ℓ : ℝ) ^ 2
              ≤ (2 * (1 + ε) * (9 / 10 : ℝ) ^ 2) * (ℓ : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
            _ = 2 * (1 + ε) * ((9 / 10 : ℝ) * (ℓ : ℝ)) ^ 2 := by ring
        have h3 : (2 + ε / 2) * (ℓ : ℝ) * (ℓ : ℝ) ≤
            (∑ j ∈ Finset.range ℓ, (ω j) ^ 2) * (ℓ : ℝ) := by
          linarith [h2.trans h1]
        exact le_of_mul_le_mul_right h3 hℓ_pos
    have hA₁ := iIndepFun_unitExpPi2.measureReal_sum_expMeasure_le_le hasLaw_unitExpPi2
      (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (1 / 10 : ℝ) < 1) ℓ
    have hA₂ := sum_sq_exp_ge_prob_le iIndepFun_unitExpPi2 hasLaw_unitExpPi2 hℓ (half_pos hε_pos)
    exact (measureReal_mono hsub).trans ((measureReal_union_le A₁ A₂).trans (add_le_add hA₁ hA₂))
  have hexp_le1 : (ℓ : ℝ) ^ (1 / 3 - δ) ≤ (ℓ : ℝ) := by
    calc (ℓ : ℝ) ^ (1 / 3 - δ) ≤ (ℓ : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hℓ1 (by linarith)
      _ = (ℓ : ℝ) := Real.rpow_one _
  have hterm1 : Real.exp (-c₀ * (ℓ : ℝ)) ≤ Real.exp (-c * (ℓ : ℝ) ^ (1 / 3 - δ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hc_le : c ≤ c₀ := min_le_left _ _
    nlinarith [Real.rpow_nonneg hℓ_pos.le (1 / 3 - δ)]
  have hsqrt_ge : Real.sqrt (1 / 2) * (ℓ : ℝ) ^ ((1 - δ) / 2) =
      Real.sqrt (ε / 2 * (ℓ : ℝ)) := by
    have hrw : ε / 2 * (ℓ : ℝ) = (1 / 2) * (ℓ : ℝ) ^ (1 - δ) := by
      dsimp only [ε]
      rw [mul_comm (ε / 2), ← mul_div_assoc, ← Real.rpow_one_add' hℓ_pos.le (by linarith)]
      ring_nf
    rw [hrw, Real.sqrt_mul (by norm_num)]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hℓ_pos.le]
    congr 1; ring
  have hexp_half : (1 / 2 : ℝ) ≤ (1 - δ) / 2 := by linarith
  have hexp_third : 1 / 3 - δ ≤ (1 - δ) / 2 := by linarith
  have hpow_third : (ℓ : ℝ) ^ (1 / 3 - δ) ≤ (ℓ : ℝ) ^ ((1 - δ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hℓ1 hexp_third
  have hpow_half : (ℓ : ℝ) ^ (1 / 2 : ℝ) ≤ (ℓ : ℝ) ^ ((1 - δ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hℓ1 hexp_half
  have hterm2 : (ℓ : ℝ) * Real.exp (-Real.sqrt (ε / 2 * (ℓ : ℝ))) ≤
      Real.exp (-c * (ℓ : ℝ) ^ (1 / 3 - δ)) := by
    rw [← hsqrt_ge]
    have hsplit_exp : -(Real.sqrt (1 / 2) * (ℓ : ℝ) ^ ((1 - δ) / 2)) ≤
        -c₁ * (ℓ : ℝ) ^ (1 / 2 : ℝ) + -c₁ * (ℓ : ℝ) ^ (1 / 3 - δ) := by
      dsimp only [c₁]
      nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2)]
    calc (ℓ : ℝ) * Real.exp (-(Real.sqrt (1 / 2) * (ℓ : ℝ) ^ ((1 - δ) / 2)))
        ≤ (ℓ : ℝ) * (Real.exp (-c₁ * (ℓ : ℝ) ^ (1 / 2 : ℝ)) *
            Real.exp (-c₁ * (ℓ : ℝ) ^ (1 / 3 - δ))) := by
          rw [← Real.exp_add]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsplit_exp) hℓ_pos.le
      _ = ((ℓ : ℝ) * Real.exp (-c₁ * (ℓ : ℝ) ^ (1 / 2 : ℝ))) *
            Real.exp (-c₁ * (ℓ : ℝ) ^ (1 / 3 - δ)) := by ring
      _ ≤ 1 * Real.exp (-c₁ * (ℓ : ℝ) ^ (1 / 3 - δ)) :=
          mul_le_mul_of_nonneg_right htail (Real.exp_pos _).le
      _ ≤ Real.exp (-c * (ℓ : ℝ) ^ (1 / 3 - δ)) := by
          rw [one_mul]
          refine Real.exp_le_exp.mpr ?_
          exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _))
            (Real.rpow_nonneg hℓ_pos.le _)
  have hterm3 : Real.exp (-Real.sqrt (ε / 2 * (ℓ : ℝ)) / 2 + 96 / (ε / 2)) ≤
      Real.exp 192 * Real.exp (-c * (ℓ : ℝ) ^ (1 / 3 - δ)) := by
    rw [← Real.exp_add, ← hsqrt_ge]
    refine Real.exp_le_exp.mpr ?_
    have hdiv_le : 96 / (ε / 2) ≤ 192 := by
      rw [div_eq_mul_inv, inv_div, show 96 * (2 / ε) = 192 / ε by ring, div_le_iff₀ hε_pos]
      linarith
    have hc_mul : c * (ℓ : ℝ) ^ (1 / 3 - δ) ≤ c₁ * (ℓ : ℝ) ^ ((1 - δ) / 2) :=
      mul_le_mul (min_le_right _ _) hpow_third (Real.rpow_nonneg hℓ_pos.le _) hc₁_pos.le
    dsimp only [c₁] at hc_mul
    linarith
  have hmeas_sum : (uniformSpacingsLaw ℓ).real {v | ε ≤ |(ℓ : ℝ) * sumSqSpacing v / 2 - 1|} ≤
      (uniformSpacingsLaw ℓ).real {v | 2 * (1 + ε) ≤ (ℓ : ℝ) * sumSqSpacing v} := by
    have h1 := measureReal_mono (μ := uniformSpacingsLaw ℓ) hsplit_ev
    have h2 := measureReal_union_le (μ := uniformSpacingsLaw ℓ)
      {v | 2 * (1 + ε) ≤ (ℓ : ℝ) * sumSqSpacing v}
      {v | (ℓ : ℝ) * sumSqSpacing v ≤ 2 * (1 - ε)}
    rw [hlo_zero, add_zero] at h2
    exact h1.trans h2
  calc (uniformSpacingsLaw ℓ).real {v | ε ≤ |(ℓ : ℝ) * sumSqSpacing v / 2 - 1|}
      ≤ (uniformSpacingsLaw ℓ).real {v | 2 * (1 + ε) ≤ (ℓ : ℝ) * sumSqSpacing v} := hmeas_sum
    _ ≤ Real.exp (-c₀ * (ℓ : ℝ)) +
          ((ℓ : ℝ) * Real.exp (-Real.sqrt (ε / 2 * (ℓ : ℝ))) +
            Real.exp (-Real.sqrt (ε / 2 * (ℓ : ℝ)) / 2 + 96 / (ε / 2))) := hhi_le
    _ ≤ Real.exp (-c * (ℓ : ℝ) ^ (1 / 3 - δ)) +
          (Real.exp (-c * (ℓ : ℝ) ^ (1 / 3 - δ)) +
            Real.exp 192 * Real.exp (-c * (ℓ : ℝ) ^ (1 / 3 - δ))) :=
        add_le_add hterm1 (add_le_add hterm2 hterm3)
    _ = C * Real.exp (-c * (ℓ : ℝ) ^ (1 / 3 - δ)) := by dsimp only [C]; ring

private lemma sumSqSpacing_largeDeviation_pos_upper {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 1 / 3)
    {c₁ c : ℝ} (hc₁ : c₁ = Real.sqrt (1 / 8) / 4) (hc : c = min (1 / 64 : ℝ) c₁)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hε_half : (ℓ : ℝ) ^ (-δ) ≤ 1 / 2)
    (hgap : (ℓ : ℝ) ^ (-((1 - 3 * δ) / 2)) ≤ c₁ / 768)
    (htail : (ℓ : ℝ) * Real.exp (-(Real.sqrt (1 / 8) / 2) * (ℓ : ℝ) ^ (1 / 3 : ℝ)) ≤ 1) :
    (uniformSpacingsLaw ℓ).real
        {v | 2 * (1 + (ℓ : ℝ) ^ (-δ)) ≤ (ℓ : ℝ) * sumSqSpacing v} ≤
      3 * Real.exp (-c * (ℓ : ℝ) ^ (1 / 3 - δ)) := by
  have _ := isProbabilityMeasure_unitExpPi2
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  let ε : ℝ := (ℓ : ℝ) ^ (-δ)
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hℓ_pos (-δ)
  have hc₁_pos : 0 < c₁ := by rw [hc₁]; positivity
  have hpow_12d : (ℓ : ℝ) ^ (1 / 3 - δ) ≤ (ℓ : ℝ) ^ (1 - 2 * δ) :=
    Real.rpow_le_rpow_of_exponent_le hℓ1 (by linarith)
  have hpow_half : (ℓ : ℝ) ^ (1 / 3 - δ) ≤ (ℓ : ℝ) ^ ((1 - δ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hℓ1 (by linarith)
  have hpow_third : (ℓ : ℝ) ^ (1 / 3 : ℝ) ≤ (ℓ : ℝ) ^ ((1 - δ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hℓ1 (by linarith)
  have hrpow_sq_mul : ε ^ 2 * (ℓ : ℝ) = (ℓ : ℝ) ^ (1 - 2 * δ) := by
    dsimp only [ε]
    rw [← Real.rpow_natCast ((ℓ : ℝ) ^ (-δ)) 2, ← Real.rpow_mul hℓ_pos.le,
      ← Real.rpow_add_one hℓ_pos.ne']
    congr 1; ring
  rw [prob_sumSqSpacing_ge_eq_unitExpPi2 hℓ (2 * (1 + ε))]
  let B₁ : Set (ℕ → ℝ) := {ω | ∑ i ∈ Finset.range ℓ, ω i ≤ (1 - ε / 4) * (ℓ : ℝ)}
  let B₂ : Set (ℕ → ℝ) := {ω | (2 + ε / 8) * (ℓ : ℝ) ≤ ∑ j ∈ Finset.range ℓ, (ω j) ^ 2}
  have hsub : {ω : ℕ → ℝ | 2 * (1 + ε) * (∑ i ∈ Finset.range ℓ, ω i) ^ 2 ≤
      (ℓ : ℝ) * ∑ j ∈ Finset.range ℓ, (ω j) ^ 2} ⊆ B₁ ∪ B₂ := by
    intro ω (hω : 2 * (1 + ε) * (∑ i ∈ Finset.range ℓ, ω i) ^ 2 ≤
      (ℓ : ℝ) * ∑ j ∈ Finset.range ℓ, (ω j) ^ 2)
    by_cases hsum : ∑ i ∈ Finset.range ℓ, ω i ≤ (1 - ε / 4) * (ℓ : ℝ)
    · exact Or.inl hsum
    · right
      have hsum_gt : (1 - ε / 4) * (ℓ : ℝ) < ∑ i ∈ Finset.range ℓ, ω i := not_le.mp hsum
      have hnn_1e : 0 ≤ (1 - ε / 4) * (ℓ : ℝ) := mul_nonneg (by linarith) hℓ_pos.le
      have hsq : ((1 - ε / 4) * (ℓ : ℝ)) ^ 2 ≤ (∑ i ∈ Finset.range ℓ, ω i) ^ 2 :=
        sq_le_sq' (by linarith) hsum_gt.le
      have h1 : 2 * (1 + ε) * ((1 - ε / 4) * (ℓ : ℝ)) ^ 2 ≤
          (ℓ : ℝ) * ∑ j ∈ Finset.range ℓ, (ω j) ^ 2 :=
        (mul_le_mul_of_nonneg_left hsq (by positivity)).trans hω
      have hcoef : 2 + ε / 8 ≤ 2 * (1 + ε) * (1 - ε / 4) ^ 2 := by
        have hpoly : 2 * (1 + ε) * (1 - ε / 4) ^ 2 - (2 + ε / 8) =
            ε * (7 * (1 - ε) + ε ^ 2) / 8 := by ring
        have hnn : 0 ≤ ε * (7 * (1 - ε) + ε ^ 2) / 8 :=
          div_nonneg (mul_nonneg hε_pos.le (add_nonneg (by linarith) (sq_nonneg ε))) (by norm_num)
        linarith
      have h2 : (2 + ε / 8) * (ℓ : ℝ) ^ 2 ≤ 2 * (1 + ε) * ((1 - ε / 4) * (ℓ : ℝ)) ^ 2 := by
        calc (2 + ε / 8) * (ℓ : ℝ) ^ 2
            ≤ (2 * (1 + ε) * (1 - ε / 4) ^ 2) * (ℓ : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
          _ = 2 * (1 + ε) * ((1 - ε / 4) * (ℓ : ℝ)) ^ 2 := by ring
      have h3 : (2 + ε / 8) * (ℓ : ℝ) * (ℓ : ℝ) ≤
          (∑ j ∈ Finset.range ℓ, (ω j) ^ 2) * (ℓ : ℝ) := by linarith [h2.trans h1]
      exact le_of_mul_le_mul_right h3 hℓ_pos
  have hB₁_bd := iIndepFun_unitExpPi2.measureReal_sum_expMeasure_le_le hasLaw_unitExpPi2
    (by positivity : 0 < ε / 4) (by linarith) ℓ
  have hB₁_le : Real.exp (-ProbabilityTheory.expSumLowerRate (ε / 4) * (ℓ : ℝ)) ≤
      Real.exp (-c * (ℓ : ℝ) ^ (1 / 3 - δ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hr := expSumLowerRate_ge_sq_div_two (by positivity : 0 ≤ ε / 4) (by linarith)
    have hc_le : c ≤ 1 / 64 := hc ▸ min_le_left _ _
    have harg : (1 / 32 : ℝ) * (ℓ : ℝ) ^ (1 - 2 * δ) ≤
        ProbabilityTheory.expSumLowerRate (ε / 4) * (ℓ : ℝ) := by
      calc (1 / 32 : ℝ) * (ℓ : ℝ) ^ (1 - 2 * δ)
          = ((ε / 4) ^ 2 / 2) * (ℓ : ℝ) := by rw [← hrpow_sq_mul]; ring
        _ ≤ ProbabilityTheory.expSumLowerRate (ε / 4) * (ℓ : ℝ) :=
            mul_le_mul_of_nonneg_right hr hℓ_pos.le
    have hc_mul : c * (ℓ : ℝ) ^ (1 / 3 - δ) ≤ (1 / 32 : ℝ) * (ℓ : ℝ) ^ (1 - 2 * δ) :=
      (mul_le_mul hc_le hpow_12d (Real.rpow_nonneg hℓ_pos.le _) (by norm_num)).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hℓ_pos.le _))
    linarith
  have hB₂_bd := sum_sq_exp_ge_prob_le iIndepFun_unitExpPi2 hasLaw_unitExpPi2 hℓ
    (by positivity : 0 < ε / 8)
  have hsqrt_eq : Real.sqrt (ε / 8 * (ℓ : ℝ)) = Real.sqrt (1 / 8) * (ℓ : ℝ) ^ ((1 - δ) / 2) := by
    have hrw : ε / 8 * (ℓ : ℝ) = (1 / 8) * (ℓ : ℝ) ^ (1 - δ) := by
      dsimp only [ε]
      rw [mul_comm (ε / 8), ← mul_div_assoc, ← Real.rpow_one_add' hℓ_pos.le (by linarith)]
      ring_nf
    rw [hrw, Real.sqrt_mul (by norm_num)]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hℓ_pos.le]
    congr 1; ring
  have hB₂_t1 : (ℓ : ℝ) * Real.exp (-Real.sqrt (ε / 8 * (ℓ : ℝ))) ≤
      Real.exp (-c * (ℓ : ℝ) ^ (1 / 3 - δ)) := by
    rw [hsqrt_eq]
    have hsplit_exp : -(Real.sqrt (1 / 8) * (ℓ : ℝ) ^ ((1 - δ) / 2)) ≤
        -(Real.sqrt (1 / 8) / 2) * (ℓ : ℝ) ^ (1 / 3 : ℝ) + -c₁ * (ℓ : ℝ) ^ (1 / 3 - δ) := by
      have h1 : (Real.sqrt (1 / 8) / 2) * (ℓ : ℝ) ^ (1 / 3 : ℝ) ≤
          (Real.sqrt (1 / 8) / 2) * (ℓ : ℝ) ^ ((1 - δ) / 2) :=
        mul_le_mul_of_nonneg_left hpow_third (by positivity)
      have h2 : c₁ * (ℓ : ℝ) ^ (1 / 3 - δ) ≤
          (Real.sqrt (1 / 8) / 4) * (ℓ : ℝ) ^ ((1 - δ) / 2) := by
        rw [hc₁]; exact mul_le_mul_of_nonneg_left hpow_half (by positivity)
      have hnn : 0 ≤ Real.sqrt (1 / 8) * (ℓ : ℝ) ^ ((1 - δ) / 2) := by positivity
      linarith
    calc (ℓ : ℝ) * Real.exp (-(Real.sqrt (1 / 8) * (ℓ : ℝ) ^ ((1 - δ) / 2)))
        ≤ (ℓ : ℝ) * (Real.exp (-(Real.sqrt (1 / 8) / 2) * (ℓ : ℝ) ^ (1 / 3 : ℝ)) *
            Real.exp (-c₁ * (ℓ : ℝ) ^ (1 / 3 - δ))) := by
          rw [← Real.exp_add]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsplit_exp) hℓ_pos.le
      _ = ((ℓ : ℝ) * Real.exp (-(Real.sqrt (1 / 8) / 2) * (ℓ : ℝ) ^ (1 / 3 : ℝ))) *
            Real.exp (-c₁ * (ℓ : ℝ) ^ (1 / 3 - δ)) := by ring
      _ ≤ 1 * Real.exp (-c₁ * (ℓ : ℝ) ^ (1 / 3 - δ)) :=
          mul_le_mul_of_nonneg_right htail (Real.exp_pos _).le
      _ ≤ Real.exp (-c * (ℓ : ℝ) ^ (1 / 3 - δ)) := by
          rw [one_mul]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
            (neg_le_neg (hc ▸ min_le_right _ _)) (Real.rpow_nonneg hℓ_pos.le _))
  have hB₂_t2 : Real.exp (-Real.sqrt (ε / 8 * (ℓ : ℝ)) / 2 + 96 / (ε / 8)) ≤
      Real.exp (-c * (ℓ : ℝ) ^ (1 / 3 - δ)) := by
    rw [hsqrt_eq]
    refine Real.exp_le_exp.mpr ?_
    have hdiv_eq : 96 / (ε / 8) = 768 * (ℓ : ℝ) ^ δ := by
      dsimp only [ε]
      rw [Real.rpow_neg hℓ_pos.le]
      field_simp [(Real.rpow_pos_of_pos hℓ_pos δ).ne']
      ring
    have h96_le : 96 / (ε / 8) ≤ c₁ * (ℓ : ℝ) ^ ((1 - δ) / 2) := by
      rw [hdiv_eq]
      have hmul : (ℓ : ℝ) ^ δ =
          (ℓ : ℝ) ^ (-((1 - 3 * δ) / 2)) * (ℓ : ℝ) ^ ((1 - δ) / 2) := by
        rw [← Real.rpow_add hℓ_pos]
        congr 1; ring
      rw [hmul]
      calc 768 * ((ℓ : ℝ) ^ (-((1 - 3 * δ) / 2)) * (ℓ : ℝ) ^ ((1 - δ) / 2))
          = (768 * (ℓ : ℝ) ^ (-((1 - 3 * δ) / 2))) * (ℓ : ℝ) ^ ((1 - δ) / 2) := by ring
        _ ≤ c₁ * (ℓ : ℝ) ^ ((1 - δ) / 2) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hℓ_pos.le _)
    have hc_le : c * (ℓ : ℝ) ^ (1 / 3 - δ) ≤ c₁ * (ℓ : ℝ) ^ ((1 - δ) / 2) :=
      mul_le_mul (hc ▸ min_le_right _ _) hpow_half (Real.rpow_nonneg hℓ_pos.le _) hc₁_pos.le
    rw [hc₁] at h96_le hc_le
    linarith
  calc unitExpPi2.real {ω | 2 * (1 + ε) * (∑ i ∈ Finset.range ℓ, ω i) ^ 2 ≤
        (ℓ : ℝ) * ∑ j ∈ Finset.range ℓ, (ω j) ^ 2}
      ≤ unitExpPi2.real B₁ + unitExpPi2.real B₂ :=
        (measureReal_mono hsub).trans (measureReal_union_le B₁ B₂)
    _ ≤ Real.exp (-c * (ℓ : ℝ) ^ (1 / 3 - δ)) +
          (Real.exp (-c * (ℓ : ℝ) ^ (1 / 3 - δ)) + Real.exp (-c * (ℓ : ℝ) ^ (1 / 3 - δ))) :=
        add_le_add (hB₁_bd.trans hB₁_le) (hB₂_bd.trans (add_le_add hB₂_t1 hB₂_t2))
    _ = 3 * Real.exp (-c * (ℓ : ℝ) ^ (1 / 3 - δ)) := by ring

private lemma sumSqSpacing_largeDeviation_pos_lower {δ : ℝ} (_hδ0 : 0 < δ) (hδ2 : δ < 1 / 3)
    {c : ℝ} (hc_le : c ≤ 1 / 64) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hε_half : (ℓ : ℝ) ^ (-δ) ≤ 1 / 2) :
    (uniformSpacingsLaw ℓ).real
        {v | (ℓ : ℝ) * sumSqSpacing v ≤ 2 * (1 - (ℓ : ℝ) ^ (-δ))} ≤
      2 * Real.exp (-c * (ℓ : ℝ) ^ (1 / 3 - δ)) := by
  have _ := isProbabilityMeasure_unitExpPi2
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  let ε : ℝ := (ℓ : ℝ) ^ (-δ)
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hℓ_pos (-δ)
  have hpow_12d : (ℓ : ℝ) ^ (1 / 3 - δ) ≤ (ℓ : ℝ) ^ (1 - 2 * δ) :=
    Real.rpow_le_rpow_of_exponent_le hℓ1 (by linarith)
  have hrpow_sq_mul : ε ^ 2 * (ℓ : ℝ) = (ℓ : ℝ) ^ (1 - 2 * δ) := by
    dsimp only [ε]
    rw [← Real.rpow_natCast ((ℓ : ℝ) ^ (-δ)) 2, ← Real.rpow_mul hℓ_pos.le,
      ← Real.rpow_add_one hℓ_pos.ne']
    congr 1; ring
  rw [prob_sumSqSpacing_le_eq_unitExpPi2 hℓ (2 * (1 - ε))]
  let C₁ : Set (ℕ → ℝ) := {ω | (1 + ε / 4) * (ℓ : ℝ) ≤ ∑ i ∈ Finset.range ℓ, ω i}
  let C₂ : Set (ℕ → ℝ) := {ω | ∑ j ∈ Finset.range ℓ, (ω j) ^ 2 ≤ (2 - (2 * ε) / 2) * (ℓ : ℝ)}
  have hae_nn : ∀ᵐ ω ∂unitExpPi2, 0 ≤ ∑ i ∈ Finset.range ℓ, ω i := by
    have hae_all : ∀ᵐ ω ∂unitExpPi2, ∀ k ∈ Finset.range ℓ, 0 < ω k :=
      (ae_ball_iff (Finset.range ℓ).countable_toSet).mpr fun k _ ↦
        TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hasLaw_unitExpPi2 k)
    exact hae_all.mono fun ω hω ↦ Finset.sum_nonneg fun k hk ↦ (hω k hk).le
  let E : Set (ℕ → ℝ) := {ω | (ℓ : ℝ) * ∑ j ∈ Finset.range ℓ, (ω j) ^ 2 ≤
      2 * (1 - ε) * (∑ i ∈ Finset.range ℓ, ω i) ^ 2}
  have hcongr_E : unitExpPi2.real E =
      unitExpPi2.real (E ∩ {ω | 0 ≤ ∑ i ∈ Finset.range ℓ, ω i}) := by
    refine measureReal_congr ?_
    filter_upwards [hae_nn] with ω hω
    exact ⟨fun h ↦ ⟨h, hω⟩, fun h ↦ h.1⟩
  have hsub : E ∩ {ω | 0 ≤ ∑ i ∈ Finset.range ℓ, ω i} ⊆ C₁ ∪ C₂ := by
    rintro ω ⟨hω : (ℓ : ℝ) * ∑ j ∈ Finset.range ℓ, (ω j) ^ 2 ≤
      2 * (1 - ε) * (∑ i ∈ Finset.range ℓ, ω i) ^ 2, hsum_nn : 0 ≤ ∑ i ∈ Finset.range ℓ, ω i⟩
    by_cases hsum : (1 + ε / 4) * (ℓ : ℝ) ≤ ∑ i ∈ Finset.range ℓ, ω i
    · exact Or.inl hsum
    · right
      have hsum_lt : ∑ i ∈ Finset.range ℓ, ω i < (1 + ε / 4) * (ℓ : ℝ) := not_le.mp hsum
      have hsq : (∑ i ∈ Finset.range ℓ, ω i) ^ 2 ≤ ((1 + ε / 4) * (ℓ : ℝ)) ^ 2 :=
        sq_le_sq' (by linarith [show 0 ≤ (1 + ε / 4) * (ℓ : ℝ) by positivity]) hsum_lt.le
      have h1 : (ℓ : ℝ) * ∑ j ∈ Finset.range ℓ, (ω j) ^ 2 ≤
          2 * (1 - ε) * ((1 + ε / 4) * (ℓ : ℝ)) ^ 2 :=
        hω.trans (mul_le_mul_of_nonneg_left hsq (by linarith))
      have hcoef : 2 * (1 - ε) * (1 + ε / 4) ^ 2 ≤ 2 - (2 * ε) / 2 := by
        have hpoly : (2 - (2 * ε) / 2) - 2 * (1 - ε) * (1 + ε / 4) ^ 2 =
            ε ^ 2 * (7 + ε) / 8 := by ring
        have hnn : 0 ≤ ε ^ 2 * (7 + ε) / 8 := by positivity
        linarith
      have h2 : 2 * (1 - ε) * ((1 + ε / 4) * (ℓ : ℝ)) ^ 2 ≤
          (2 - (2 * ε) / 2) * (ℓ : ℝ) ^ 2 := by
        calc 2 * (1 - ε) * ((1 + ε / 4) * (ℓ : ℝ)) ^ 2
            = (2 * (1 - ε) * (1 + ε / 4) ^ 2) * (ℓ : ℝ) ^ 2 := by ring
          _ ≤ (2 - (2 * ε) / 2) * (ℓ : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
      have h3 : (∑ j ∈ Finset.range ℓ, (ω j) ^ 2) * (ℓ : ℝ) ≤
          (2 - (2 * ε) / 2) * (ℓ : ℝ) * (ℓ : ℝ) := by linarith [h1.trans h2]
      exact le_of_mul_le_mul_right h3 hℓ_pos
  have hC₁_bd := iIndepFun_unitExpPi2.measureReal_sum_expMeasure_ge_le hasLaw_unitExpPi2
    (by positivity : 0 < ε / 4) ℓ
  have hC₁_le : Real.exp (-ProbabilityTheory.expSumRate (ε / 4) * (ℓ : ℝ)) ≤
      Real.exp (-c * (ℓ : ℝ) ^ (1 / 3 - δ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hr := expSumRate_ge_sq_div_four' (by positivity : 0 ≤ ε / 4) (by linarith)
    have harg : (1 / 64 : ℝ) * (ℓ : ℝ) ^ (1 - 2 * δ) ≤
        ProbabilityTheory.expSumRate (ε / 4) * (ℓ : ℝ) := by
      calc (1 / 64 : ℝ) * (ℓ : ℝ) ^ (1 - 2 * δ)
          = ((ε / 4) ^ 2 / 4) * (ℓ : ℝ) := by rw [← hrpow_sq_mul]; ring
        _ ≤ ProbabilityTheory.expSumRate (ε / 4) * (ℓ : ℝ) :=
            mul_le_mul_of_nonneg_right hr hℓ_pos.le
    have hc_mul : c * (ℓ : ℝ) ^ (1 / 3 - δ) ≤ (1 / 64 : ℝ) * (ℓ : ℝ) ^ (1 - 2 * δ) :=
      mul_le_mul hc_le hpow_12d (Real.rpow_nonneg hℓ_pos.le _) (by norm_num)
    linarith
  have hC₂_bd := sum_sq_exp_le_prob_le iIndepFun_unitExpPi2 hasLaw_unitExpPi2 hℓ
    (by positivity : 0 < 2 * ε)
  have hC₂_le : Real.exp (-(2 * ε) ^ 2 * (ℓ : ℝ) / 192) ≤
      Real.exp (-c * (ℓ : ℝ) ^ (1 / 3 - δ)) := by
    refine Real.exp_le_exp.mpr ?_
    have heq : -(2 * ε) ^ 2 * (ℓ : ℝ) / 192 = -(1 / 48 : ℝ) * (ℓ : ℝ) ^ (1 - 2 * δ) := by
      rw [← hrpow_sq_mul]; ring
    rw [heq]
    have hc_mul : c * (ℓ : ℝ) ^ (1 / 3 - δ) ≤ (1 / 48 : ℝ) * (ℓ : ℝ) ^ (1 - 2 * δ) :=
      (mul_le_mul hc_le hpow_12d (Real.rpow_nonneg hℓ_pos.le _) (by norm_num)).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hℓ_pos.le _))
    linarith
  rw [hcongr_E]
  calc unitExpPi2.real (E ∩ {ω | 0 ≤ ∑ i ∈ Finset.range ℓ, ω i})
      ≤ unitExpPi2.real C₁ + unitExpPi2.real C₂ :=
        (measureReal_mono hsub).trans (measureReal_union_le C₁ C₂)
    _ ≤ Real.exp (-c * (ℓ : ℝ) ^ (1 / 3 - δ)) + Real.exp (-c * (ℓ : ℝ) ^ (1 / 3 - δ)) :=
        add_le_add (hC₁_bd.trans hC₁_le) (hC₂_bd.trans hC₂_le)
    _ = 2 * Real.exp (-c * (ℓ : ℝ) ^ (1 / 3 - δ)) := by ring

private lemma sumSqSpacing_largeDeviation_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 1 / 3) :
    ∃ c > 0, ∃ C > 0, ∀ᶠ ℓ : ℕ in atTop,
      (uniformSpacingsLaw ℓ).real
          {v | (ℓ : ℝ) ^ (-δ) ≤ |(ℓ : ℝ) * sumSqSpacing v / 2 - 1|} ≤
        C * Real.exp (-c * (ℓ : ℝ) ^ (1 / 3 - δ)) := by
  let c₁ : ℝ := Real.sqrt (1 / 8) / 4
  have hc₁_pos : 0 < c₁ := by positivity
  let c : ℝ := min (1 / 64 : ℝ) c₁
  have hc_pos : 0 < c := lt_min (by norm_num) hc₁_pos
  refine ⟨c, hc_pos, 5, by norm_num, ?_⟩
  have hrpow_neg_tend : Tendsto (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ (-δ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hδ0).comp tendsto_natCast_atTop_atTop
  have hgap_pos : 0 < (1 - 3 * δ) / 2 := by linarith
  have hrpow_gap_tend : Tendsto (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ (-((1 - 3 * δ) / 2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hgap_pos).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,
    hrpow_neg_tend.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hrpow_gap_tend.eventually (Iic_mem_nhds (by positivity : 0 < c₁ / 768)),
    eventually_mul_exp_neg_rpow_le_one (by positivity : 0 < Real.sqrt (1 / 8) / 2)
      (by norm_num : (0 : ℝ) < 1 / 3)] with ℓ hℓ hε_half hgap htail
  have _ := isProbabilityMeasure_uniformSpacingsLaw hℓ
  let ε : ℝ := (ℓ : ℝ) ^ (-δ)
  have hsplit_ev : {v : Fin ℓ → ℝ | ε ≤ |(ℓ : ℝ) * sumSqSpacing v / 2 - 1|} ⊆
      {v | 2 * (1 + ε) ≤ (ℓ : ℝ) * sumSqSpacing v} ∪
        {v | (ℓ : ℝ) * sumSqSpacing v ≤ 2 * (1 - ε)} := by
    intro v (hv : ε ≤ |(ℓ : ℝ) * sumSqSpacing v / 2 - 1|)
    rcases le_abs.mp hv with h1 | h2
    · exact Or.inl (by change 2 * (1 + ε) ≤ (ℓ : ℝ) * sumSqSpacing v; linarith)
    · exact Or.inr (by change (ℓ : ℝ) * sumSqSpacing v ≤ 2 * (1 - ε); linarith)
  have hhi := sumSqSpacing_largeDeviation_pos_upper hδ0 hδ2 (c₁ := c₁) (c := c) rfl rfl hℓ
    hε_half hgap htail
  have hlo := sumSqSpacing_largeDeviation_pos_lower hδ0 hδ2 (c := c) (min_le_left _ _) hℓ hε_half
  calc (uniformSpacingsLaw ℓ).real {v | ε ≤ |(ℓ : ℝ) * sumSqSpacing v / 2 - 1|}
      ≤ (uniformSpacingsLaw ℓ).real {v | 2 * (1 + ε) ≤ (ℓ : ℝ) * sumSqSpacing v} +
          (uniformSpacingsLaw ℓ).real {v | (ℓ : ℝ) * sumSqSpacing v ≤ 2 * (1 - ε)} :=
        (measureReal_mono (μ := uniformSpacingsLaw ℓ) hsplit_ev).trans
          (measureReal_union_le (μ := uniformSpacingsLaw ℓ) _ _)
    _ ≤ 3 * Real.exp (-c * (ℓ : ℝ) ^ (1 / 3 - δ)) +
          2 * Real.exp (-c * (ℓ : ℝ) ^ (1 / 3 - δ)) := add_le_add hhi hlo
    _ = 5 * Real.exp (-c * (ℓ : ℝ) ^ (1 / 3 - δ)) := by ring

/-- **Repaired Lemma 2 large-deviation bound**: for `-1/3 ≤ δ < 1/3`, there exist `c > 0` and
`C > 0` such that eventually `P(|ℓ U_ℓ / 2 - 1| ≥ ℓ^{-δ}) ≤ C * exp (-c * ℓ^{1/3 - δ})`. -/
theorem sumSqSpacing_largeDeviation {δ : ℝ} (hδ1 : -1 / 3 ≤ δ) (hδ2 : δ < 1 / 3) :
    ∃ c > 0, ∃ C > 0, ∀ᶠ ℓ : ℕ in atTop,
      (uniformSpacingsLaw ℓ).real
          {v | (ℓ : ℝ) ^ (-δ) ≤ |(ℓ : ℝ) * sumSqSpacing v / 2 - 1|} ≤
        C * Real.exp (-c * (ℓ : ℝ) ^ (1 / 3 - δ)) := by
  rcases le_or_gt δ 0 with hδ0 | hδ0
  · exact sumSqSpacing_largeDeviation_nonpos hδ1 hδ0
  · exact sumSqSpacing_largeDeviation_pos hδ0 hδ2

/-! ### Convergence in probability for `ℓ * sumSqSpacing` -/

/-- **Convergence in probability `ℓ U_ℓ →_p 2`** (Lemma `\label{lem2}`, second limit). -/
theorem tendstoInProb_mul_sumSqSpacing {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun ℓ ↦ (uniformSpacingsLaw ℓ).real
        {v | ε ≤ |(ℓ : ℝ) * sumSqSpacing v - 2|}) atTop (𝓝 0) := by
  obtain ⟨c, hc_pos, C, _hC_pos, hld⟩ :=
    sumSqSpacing_largeDeviation (δ := 1 / 6) (by norm_num) (by norm_num)
  have hrpow_tend : Tendsto (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ (-(1 / 6 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp tendsto_natCast_atTop_atTop
  have hle_ev : ∀ᶠ ℓ : ℕ in atTop,
      0 ≤ (uniformSpacingsLaw ℓ).real {v | ε ≤ |(ℓ : ℝ) * sumSqSpacing v - 2|} ∧
        (uniformSpacingsLaw ℓ).real {v | ε ≤ |(ℓ : ℝ) * sumSqSpacing v - 2|} ≤
          C * Real.exp (-c * (ℓ : ℝ) ^ (1 / 6 : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1,
      hrpow_tend.eventually (Iic_mem_nhds (half_pos hε)), hld] with ℓ hℓ hδ hbound
    have _ := isProbabilityMeasure_uniformSpacingsLaw hℓ
    refine ⟨measureReal_nonneg, ?_⟩
    have hsub : {v : Fin ℓ → ℝ | ε ≤ |(ℓ : ℝ) * sumSqSpacing v - 2|} ⊆
        {v | (ℓ : ℝ) ^ (-(1 / 6 : ℝ)) ≤ |(ℓ : ℝ) * sumSqSpacing v / 2 - 1|} := by
      intro v (hv : ε ≤ |(ℓ : ℝ) * sumSqSpacing v - 2|)
      change (ℓ : ℝ) ^ (-(1 / 6 : ℝ)) ≤ |(ℓ : ℝ) * sumSqSpacing v / 2 - 1|
      have heq : |(ℓ : ℝ) * sumSqSpacing v - 2| = 2 * |(ℓ : ℝ) * sumSqSpacing v / 2 - 1| := by
        rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul]
        congr 1; ring
      rw [heq] at hv
      linarith
    have hrpow_eq : (1 / 3 : ℝ) - (1 / 6 : ℝ) = 1 / 6 := by norm_num
    rw [hrpow_eq] at hbound
    exact (measureReal_mono (μ := uniformSpacingsLaw ℓ) hsub).trans hbound
  have hexp_tend : Tendsto (fun ℓ : ℕ ↦ C * Real.exp (-c * (ℓ : ℝ) ^ (1 / 6 : ℝ)))
      atTop (𝓝 0) := by
    have htop : Tendsto (fun ℓ : ℕ ↦ c * (ℓ : ℝ) ^ (1 / 6 : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hc_pos
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp tendsto_natCast_atTop_atTop)
    have hbot : Tendsto (fun ℓ : ℕ ↦ -c * (ℓ : ℝ) ^ (1 / 6 : ℝ)) atTop atBot := by
      refine (tendsto_neg_atTop_atBot.comp htop).congr fun ℓ ↦ ?_
      dsimp only [Function.comp_def]
      ring
    simpa using (Real.tendsto_exp_atBot.comp hbot).const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_tend
    (hle_ev.mono fun _ h ↦ h.1) (hle_ev.mono fun _ h ↦ h.2)

/-- High-probability bound `P(U_ℓ ≤ 3 / ℓ) → 1`. -/
theorem prob_sumSqSpacing_le_three_div_tendsto_one :
    Tendsto (fun ℓ ↦ (uniformSpacingsLaw ℓ).real
        {v | sumSqSpacing v ≤ 3 / (ℓ : ℝ)}) atTop (𝓝 1) := by
  have h1_sub : ∀ᶠ ℓ : ℕ in atTop,
      0 ≤ 1 - (uniformSpacingsLaw ℓ).real {v | sumSqSpacing v ≤ 3 / (ℓ : ℝ)} ∧
        1 - (uniformSpacingsLaw ℓ).real {v | sumSqSpacing v ≤ 3 / (ℓ : ℝ)} ≤
          (uniformSpacingsLaw ℓ).real {v | 1 ≤ |(ℓ : ℝ) * sumSqSpacing v - 2|} := by
    filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
    have _ := isProbabilityMeasure_uniformSpacingsLaw hℓ
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
    refine ⟨sub_nonneg.mpr measureReal_le_one, ?_⟩
    have hmeas : MeasurableSet {v : Fin ℓ → ℝ | sumSqSpacing v ≤ 3 / (ℓ : ℝ)} :=
      measurableSet_le measurable_sumSqSpacing measurable_const
    rw [show 1 - (uniformSpacingsLaw ℓ).real {v | sumSqSpacing v ≤ 3 / (ℓ : ℝ)} =
        (uniformSpacingsLaw ℓ).real {v | sumSqSpacing v ≤ 3 / (ℓ : ℝ)}ᶜ by
      rw [measureReal_compl hmeas, probReal_univ]]
    refine measureReal_mono (μ := uniformSpacingsLaw ℓ)
      fun v (hv : ¬ sumSqSpacing v ≤ 3 / (ℓ : ℝ)) ↦ ?_
    change 1 ≤ |(ℓ : ℝ) * sumSqSpacing v - 2|
    have hgt : 3 / (ℓ : ℝ) < sumSqSpacing v := not_le.mp hv
    have hmul : 3 < (ℓ : ℝ) * sumSqSpacing v := by
      rwa [div_lt_iff₀ hℓ_pos, mul_comm] at hgt
    exact le_trans (by linarith) (le_abs_self _)
  have hsub_tend : Tendsto (fun ℓ ↦
      1 - (uniformSpacingsLaw ℓ).real {v | sumSqSpacing v ≤ 3 / (ℓ : ℝ)}) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendstoInProb_mul_sumSqSpacing one_pos)
      (h1_sub.mono fun _ h ↦ h.1) (h1_sub.mono fun _ h ↦ h.2)
  simpa only [sub_sub_cancel, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hsub_tend

/-! ### Erratum 1 counterexample (`δ = -1/2`) -/

/-- **Erratum 1 counterexample (`δ = -1/2`)**: the large-deviation bound
`P(|ℓ U_ℓ / 2 - 1| ≥ ℓ^{-δ}) ≤ C * exp (-c * ℓ^{1/3 - δ})` fails at `δ = -1/2`. -/
theorem sumSqSpacing_largeDeviation_false_neg_half :
    ∀ c > 0, ∀ C > 0,
      ¬ ∀ᶠ ℓ : ℕ in atTop,
        (uniformSpacingsLaw ℓ).real
            {v | (ℓ : ℝ) ^ (-(-1 / 2 : ℝ)) ≤ |(ℓ : ℝ) * sumSqSpacing v / 2 - 1|} ≤
          C * Real.exp (-c * (ℓ : ℝ) ^ (1 / 3 - (-1 / 2 : ℝ))) := by
  intro c hc C hC hbound
  have hratio_top : Tendsto (fun ℓ : ℕ ↦
      c * (ℓ : ℝ) ^ (5 / 6 : ℝ) - 4 * (ℓ : ℝ) ^ (3 / 4 : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ (3 / 4 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun ℓ : ℕ ↦ c * (ℓ : ℝ) ^ (1 / 12 : ℝ) - 4) atTop atTop := by
      have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).comp
        tendsto_natCast_atTop_atTop
      exact Tendsto.atTop_add (Tendsto.const_mul_atTop hc ht) tendsto_const_nhds
    have hprod := h1.atTop_mul_atTop₀ h2
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
    calc (ℓ : ℝ) ^ (3 / 4 : ℝ) * (c * (ℓ : ℝ) ^ (1 / 12 : ℝ) - 4)
        = c * ((ℓ : ℝ) ^ (3 / 4 : ℝ) * (ℓ : ℝ) ^ (1 / 12 : ℝ)) - 4 * (ℓ : ℝ) ^ (3 / 4 : ℝ) := by
          ring
      _ = c * (ℓ : ℝ) ^ (5 / 6 : ℝ) - 4 * (ℓ : ℝ) ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_add hℓ_pos]; norm_num
  have hcmp_ev : ∀ᶠ ℓ : ℕ in atTop,
      C * Real.exp (-c * (ℓ : ℝ) ^ (1 / 3 - (-1 / 2 : ℝ))) <
        Real.exp (-4 * (ℓ : ℝ) ^ (3 / 4 : ℝ)) := by
    filter_upwards [hratio_top.eventually_gt_atTop (Real.log C)] with ℓ hlog
    have harg : Real.log C - c * (ℓ : ℝ) ^ (1 / 3 - (-1 / 2 : ℝ)) <
        -4 * (ℓ : ℝ) ^ (3 / 4 : ℝ) := by
      rw [show (1 / 3 - (-1 / 2 : ℝ)) = 5 / 6 by norm_num]
      linarith
    calc C * Real.exp (-c * (ℓ : ℝ) ^ (1 / 3 - (-1 / 2 : ℝ)))
        = Real.exp (Real.log C) * Real.exp (-c * (ℓ : ℝ) ^ (1 / 3 - (-1 / 2 : ℝ))) := by
          rw [Real.exp_log hC]
      _ = Real.exp (Real.log C - c * (ℓ : ℝ) ^ (1 / 3 - (-1 / 2 : ℝ))) := by
          rw [← Real.exp_add]; congr 1; ring
      _ < Real.exp (-4 * (ℓ : ℝ) ^ (3 / 4 : ℝ)) := Real.exp_lt_exp.mpr harg
  have hlower_ev : ∀ᶠ ℓ : ℕ in atTop,
      Real.exp (-4 * (ℓ : ℝ) ^ (3 / 4 : ℝ)) ≤
        (uniformSpacingsLaw ℓ).real
          {v | (ℓ : ℝ) ^ (-(-1 / 2 : ℝ)) ≤ |(ℓ : ℝ) * sumSqSpacing v / 2 - 1|} := by
    filter_upwards [eventually_ge_atTop 100] with ℓ hℓ
    have hℓ1 : 1 ≤ ℓ := by omega
    have _ := isProbabilityMeasure_uniformSpacingsLaw hℓ1
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
    have hℓ_100 : (100 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    let t : ℝ := Real.sqrt (2 * (1 + (ℓ : ℝ) ^ (1 / 2 : ℝ)) / (ℓ : ℝ))
    have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
    have hsqrt_ge10 : (10 : ℝ) ≤ (ℓ : ℝ) ^ (1 / 2 : ℝ) := by
      have h100 : (10 : ℝ) ^ (2 : ℝ) ≤ (ℓ : ℝ) := by norm_num; linarith
      calc (10 : ℝ) = ((10 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (ℓ : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) h100 (by norm_num)
    have h1_le_sqrt : (1 : ℝ) ≤ (ℓ : ℝ) ^ (1 / 2 : ℝ) := by linarith
    have ht_le_quarter : 2 * (1 + (ℓ : ℝ) ^ (1 / 2 : ℝ)) / (ℓ : ℝ) ≤ 1 / 4 := by
      have hsq_ell : (ℓ : ℝ) ^ (1 / 2 : ℝ) * (ℓ : ℝ) ^ (1 / 2 : ℝ) = (ℓ : ℝ) := by
        rw [← Real.rpow_add hℓ_pos]; norm_num
      have hprod : 10 * (ℓ : ℝ) ^ (1 / 2 : ℝ) ≤ (ℓ : ℝ) := by
        calc 10 * (ℓ : ℝ) ^ (1 / 2 : ℝ)
            ≤ (ℓ : ℝ) ^ (1 / 2 : ℝ) * (ℓ : ℝ) ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right hsqrt_ge10 (Real.rpow_nonneg hℓ_pos.le _)
          _ = (ℓ : ℝ) := hsq_ell
      rw [div_le_iff₀ hℓ_pos]
      linarith
    have hsqrt_quarter : Real.sqrt (1 / 4) = 1 / 2 := by
      refine (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr ?_
      norm_num
    have ht_le_half : t ≤ 1 / 2 := (Real.sqrt_le_sqrt ht_le_quarter).trans_eq hsqrt_quarter
    let j₀ : Fin ℓ := ⟨0, hℓ1⟩
    have hsub : {v : Fin ℓ → ℝ | t ≤ v j₀} ⊆
        {v | (ℓ : ℝ) ^ (-(-1 / 2 : ℝ)) ≤ |(ℓ : ℝ) * sumSqSpacing v / 2 - 1|} := by
      intro v (hv : t ≤ v j₀)
      change (ℓ : ℝ) ^ (-(-1 / 2 : ℝ)) ≤ |(ℓ : ℝ) * sumSqSpacing v / 2 - 1|
      have hv_sq : t ^ 2 ≤ sumSqSpacing v := by
        calc t ^ 2 ≤ (v j₀) ^ 2 := by gcongr
          _ ≤ ∑ j : Fin ℓ, (v j) ^ 2 :=
              Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ j₀)
          _ = sumSqSpacing v := (sumSqSpacing_def v).symm
      have ht_sq : t ^ 2 = 2 * (1 + (ℓ : ℝ) ^ (1 / 2 : ℝ)) / (ℓ : ℝ) :=
        Real.sq_sqrt (by positivity)
      have hmul : 1 + (ℓ : ℝ) ^ (1 / 2 : ℝ) ≤ (ℓ : ℝ) * sumSqSpacing v / 2 := by
        have hm := mul_le_mul_of_nonneg_left hv_sq hℓ_pos.le
        rw [ht_sq, mul_div_cancel₀ _ hℓ_pos.ne'] at hm
        linarith
      have hrpow_eq : (ℓ : ℝ) ^ (-(-1 / 2 : ℝ)) = (ℓ : ℝ) ^ (1 / 2 : ℝ) := by norm_num
      rw [hrpow_eq]
      exact le_trans (by linarith) (le_abs_self _)
    have hcoord := prob_coord_ge_uniformSpacingsLaw hℓ1 j₀ ⟨ht_nn, by linarith⟩
    have hexp_1t : Real.exp (-2 * t) ≤ 1 - t := by
      have hcub := exp_sub_sq_sub_cube_le_one_sub ⟨ht_nn, ht_le_half⟩
      refine le_trans (Real.exp_le_exp.mpr ?_) hcub
      nlinarith [sq_nonneg t]
    have ht_rpow_ub : t ≤ 2 * (ℓ : ℝ) ^ (-(1 / 4 : ℝ)) := by
      have harg_le :
          2 * (1 + (ℓ : ℝ) ^ (1 / 2 : ℝ)) / (ℓ : ℝ) ≤ 4 * (ℓ : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have heq : 4 * (ℓ : ℝ) ^ (-(1 / 2 : ℝ)) = (4 * (ℓ : ℝ) ^ (1 / 2 : ℝ)) / (ℓ : ℝ) := by
          have hrp : (ℓ : ℝ) ^ (-(1 / 2 : ℝ)) = (ℓ : ℝ) ^ (1 / 2 : ℝ) * (ℓ : ℝ)⁻¹ := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add hℓ_pos]
            norm_num
          rw [hrp]
          ring
        rw [heq]
        exact div_le_div_of_nonneg_right (by linarith) hℓ_pos.le
      have hsqrt_ub :
          Real.sqrt (4 * (ℓ : ℝ) ^ (-(1 / 2 : ℝ))) = 2 * (ℓ : ℝ) ^ (-(1 / 4 : ℝ)) := by
        refine (Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).mpr ?_
        rw [mul_mul_mul_comm, ← Real.rpow_add hℓ_pos]
        norm_num
      exact (Real.sqrt_le_sqrt harg_le).trans_eq hsqrt_ub
    have h2lt : 2 * ((ℓ - 1 : ℕ) : ℝ) * t ≤ 4 * (ℓ : ℝ) ^ (3 / 4 : ℝ) := by
      have hsub_le : ((ℓ - 1 : ℕ) : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast Nat.sub_le ℓ 1
      have hmul_rpow : (ℓ : ℝ) * (ℓ : ℝ) ^ (-(1 / 4 : ℝ)) = (ℓ : ℝ) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_one_add' hℓ_pos.le (by norm_num : (1 : ℝ) + -(1 / 4 : ℝ) ≠ 0)]
        norm_num
      calc 2 * ((ℓ - 1 : ℕ) : ℝ) * t
          ≤ 2 * (ℓ : ℝ) * (2 * (ℓ : ℝ) ^ (-(1 / 4 : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsub_le (by norm_num)) ht_rpow_ub ht_nn
              (by positivity)
        _ = 4 * ((ℓ : ℝ) * (ℓ : ℝ) ^ (-(1 / 4 : ℝ))) := by ring
        _ = 4 * (ℓ : ℝ) ^ (3 / 4 : ℝ) := by rw [hmul_rpow]
    calc Real.exp (-4 * (ℓ : ℝ) ^ (3 / 4 : ℝ))
        ≤ Real.exp (-2 * ((ℓ - 1 : ℕ) : ℝ) * t) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (-2 * t)) ^ (ℓ - 1) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (1 - t) ^ (ℓ - 1) := pow_le_pow_left₀ (Real.exp_pos _).le hexp_1t _
      _ = (uniformSpacingsLaw ℓ).real {v | t ≤ v j₀} := hcoord.symm
      _ ≤ (uniformSpacingsLaw ℓ).real
            {v | (ℓ : ℝ) ^ (-(-1 / 2 : ℝ)) ≤ |(ℓ : ℝ) * sumSqSpacing v / 2 - 1|} :=
          measureReal_mono (μ := uniformSpacingsLaw ℓ) hsub
  obtain ⟨ℓ, h1, h2, h3⟩ := (hbound.and (hcmp_ev.and hlower_ev)).exists
  linarith

end Papers.arxiv_2406_10319

end
