module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Taekyun Kim and Dae San Kim, "Generalization of Spivey's
recurrence relation", arXiv:2404.02413v1 (2024-04-02),
https://arxiv.org/abs/2404.02413v1. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2404.02413/README.md. -/

public import PaperLib.Combinatorics.Enumerative.RBell
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2404_02413.ProbabilisticRBell

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Canonical Bernoulli Product Witnesses and Subscript Discrepancy Analysis

This module constructs an explicit canonical countable product probability space
$(\mathbb{N} \to \mathrm{Bool}, \mu_{\mathrm{prod}})$ carrying a sequence of mutually independent,
identically distributed $\{0, 2\}$-valued random variables with unit mean, unit variance, and
everywhere-convergent moment-generating function $\frac{1 + e^{2 t}}{2}$. On this explicit space we
verify all standing probabilistic hypotheses, compute concrete benchmark evaluations of
`probStirlingSecond`, `probRStirlingSecond`, `probBellPoly`, `probRBellPoly`, and `probRBell`
(separating the non-constant probabilistic invariants from their classical constant-$1$
counterparts), and establish concrete standing-assumption-compliant counterexamples to the literal
printed left-hand subscript $\phi_{l+y}^{Y}(y)$ in Theorem 2.6 of `arXiv:2404.02413v1`.

## Main declarations

- **Canonical fair-coin and countable product Bernoulli measures**:
  `Papers.arxiv_2404_02413.bernoulliCoinMeasure`,
  `Papers.arxiv_2404_02413.bernoulliCoinMeasure_def`,
  `Papers.arxiv_2404_02413.bernoulliCoinMeasure_singleton`,
  `Papers.arxiv_2404_02413.instIsProbabilityMeasureBernoulliCoinMeasure`,
  `Papers.arxiv_2404_02413.integral_bernoulliCoinMeasure`,
  `Papers.arxiv_2404_02413.bernoulliProdMeasure`,
  `Papers.arxiv_2404_02413.bernoulliProdMeasure_def`,
  `Papers.arxiv_2404_02413.instIsProbabilityMeasureBernoulliProdMeasure`,
  `Papers.arxiv_2404_02413.bernoulliProdMeasure_map_eval`.
- **Non-constant $\{0, 2\}$-valued i.i.d. sequence and moment-generating properties**:
  `Papers.arxiv_2404_02413.twoBernoulliSeq`, `Papers.arxiv_2404_02413.twoBernoulliRV`,
  `Papers.arxiv_2404_02413.twoBernoulliSeq_def`, `Papers.arxiv_2404_02413.twoBernoulliRV_def`,
  `Papers.arxiv_2404_02413.twoBernoulliSeq_zero`,
  `Papers.arxiv_2404_02413.twoBernoulliSeq_const_true`,
  `Papers.arxiv_2404_02413.twoBernoulliSeq_const_false`,
  `Papers.arxiv_2404_02413.twoBernoulliRV_const_true`,
  `Papers.arxiv_2404_02413.twoBernoulliRV_const_false`,
  `Papers.arxiv_2404_02413.twoBernoulliSeq_eq_two_of_eq_true`,
  `Papers.arxiv_2404_02413.twoBernoulliSeq_eq_zero_of_eq_false`,
  `Papers.arxiv_2404_02413.measurable_twoBernoulliSeq`,
  `Papers.arxiv_2404_02413.measurable_twoBernoulliRV`,
  `Papers.arxiv_2404_02413.iIndepFun_twoBernoulliSeq`,
  `Papers.arxiv_2404_02413.identDistrib_twoBernoulliSeq`,
  `Papers.arxiv_2404_02413.integrableExpSet_twoBernoulliRV`,
  `Papers.arxiv_2404_02413.mem_interior_integrableExpSet_twoBernoulliRV`,
  `Papers.arxiv_2404_02413.mgf_twoBernoulliRV`,
  `Papers.arxiv_2404_02413.integral_twoBernoulliRV`,
  `Papers.arxiv_2404_02413.integral_twoBernoulliRV_pow`,
  `Papers.arxiv_2404_02413.variance_twoBernoulliRV`,
  `Papers.arxiv_2404_02413.variance_twoBernoulliRV_pos`.
- **Benchmark evaluations of probabilistic Stirling numbers and Bell polynomials**:
  `Papers.arxiv_2404_02413.probStirlingSecond_twoBernoulliRV_one_one`,
  `Papers.arxiv_2404_02413.probStirlingSecond_twoBernoulliRV_two_one`,
  `Papers.arxiv_2404_02413.probStirlingSecond_twoBernoulliRV_two_two`,
  `Papers.arxiv_2404_02413.probRStirlingSecond_one_twoBernoulliRV_two_one`,
  `Papers.arxiv_2404_02413.probRStirlingSecond_one_twoBernoulliRV_two_two`,
  `Papers.arxiv_2404_02413.probBellPoly_twoBernoulliRV_zero`,
  `Papers.arxiv_2404_02413.probBellPoly_twoBernoulliRV_one`,
  `Papers.arxiv_2404_02413.probBellPoly_twoBernoulliRV_two`,
  `Papers.arxiv_2404_02413.probRBellPoly_one_twoBernoulliRV_two`,
  `Papers.arxiv_2404_02413.probRBell_one_twoBernoulliRV_two`,
  `Papers.arxiv_2404_02413.probRBell_one_twoBernoulliRV_two_ne_rBell`.
- **Subscript counterexamples for Theorem 2.6**:
  `Papers.arxiv_2404_02413.spivey_rhs_twoBernoulliRV_zero_two_one`,
  `Papers.arxiv_2404_02413.probBellPoly_printed_sub_ne_rhs_twoBernoulli`,
  `Papers.arxiv_2404_02413.spivey_rhs_const_one_zero_two_one`,
  `Papers.arxiv_2404_02413.probBellPoly_printed_sub_ne_rhs_const_one`,
  `Papers.arxiv_2404_02413.exists_theorem_2_6_subscript_counterexample`.

## Source correspondence

In `main.tex` (`arXiv:2404.02413v1`):
- Section 1 (lines 66, 151–167) and Section 2 (lines 171–238): explicit product-measure model and
  non-constant $\{0, 2\}$-valued i.i.d. witness verifying the standing moment-generating function
  and independence assumptions alongside concrete evaluations of `${n \brace k}_Y`,
  `${n+r \brace k+r}_{r,Y}`, $\phi_n^Y(y)$, and $\phi_{n,r}^Y(y)$.
- Section 2, Theorem 2.6 (lines 314–320, compared with `\eqref{34}` on line 311 and `\eqref{34-1}`
  on line 323): `probBellPoly_printed_sub_ne_rhs_twoBernoulli`,
  `probBellPoly_printed_sub_ne_rhs_const_one`, and
  `exists_theorem_2_6_subscript_counterexample`.
-/

@[expose] public section

open MeasureTheory Filter Finset ProbabilityTheory
open scoped ProbabilityTheory Topology ENNReal

namespace Papers.arxiv_2404_02413

/-! ### 1. Canonical fair-coin and countable product Bernoulli measures -/

/-- Fair-coin probability measure $\frac{1}{2}\delta_{\mathrm{false}} +
\frac{1}{2}\delta_{\mathrm{true}}$ on `Bool`. -/
noncomputable def bernoulliCoinMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac false + (2 : ℝ≥0∞)⁻¹ • Measure.dirac true

/-- Definitional unfolding of `Papers.arxiv_2404_02413.bernoulliCoinMeasure`. -/
theorem bernoulliCoinMeasure_def :
    bernoulliCoinMeasure =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac false + (2 : ℝ≥0∞)⁻¹ • Measure.dirac true :=
  rfl

@[simp, grind =]
theorem bernoulliCoinMeasure_singleton (b : Bool) :
    bernoulliCoinMeasure {b} = (2 : ℝ≥0∞)⁻¹ := by
  rw [bernoulliCoinMeasure_def]
  cases b <;> simp

/-- `bernoulliCoinMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureBernoulliCoinMeasure :
    IsProbabilityMeasure bernoulliCoinMeasure where
  measure_univ := by
    simp [bernoulliCoinMeasure_def, ENNReal.inv_two_add_inv_two]

/-- Bochner integral of any real-valued function on `Bool` with respect to
`bernoulliCoinMeasure`. -/
@[simp, grind =]
theorem integral_bernoulliCoinMeasure (g : Bool → ℝ) :
    ∫ b, g b ∂bernoulliCoinMeasure = (g false + g true) / 2 := by
  have hdf : Integrable g (Measure.dirac false) := integrable_dirac (by simp)
  have hdt : Integrable g (Measure.dirac true) := integrable_dirac (by simp)
  rw [bernoulliCoinMeasure_def,
    integral_add_measure (hdf.smul_measure (by norm_num)) (hdt.smul_measure (by norm_num)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num
  ring

/-- Countable infinite product measure $\bigotimes_{i \in \mathbb{N}} \mu_{\mathrm{coin}}$ on
`ℕ → Bool`. -/
noncomputable def bernoulliProdMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ bernoulliCoinMeasure)

/-- Definitional unfolding of `Papers.arxiv_2404_02413.bernoulliProdMeasure`. -/
theorem bernoulliProdMeasure_def :
    bernoulliProdMeasure = Measure.infinitePi (fun _ : ℕ ↦ bernoulliCoinMeasure) :=
  rfl

/-- `bernoulliProdMeasure` is a probability measure on `ℕ → Bool`. -/
instance instIsProbabilityMeasureBernoulliProdMeasure :
    IsProbabilityMeasure bernoulliProdMeasure := by
  rw [bernoulliProdMeasure_def]
  infer_instance

/-- Every coordinate projection `ω ↦ ω i` pushes `bernoulliProdMeasure` forward to
`bernoulliCoinMeasure`. -/
@[simp]
theorem bernoulliProdMeasure_map_eval (i : ℕ) :
    bernoulliProdMeasure.map (fun ω ↦ ω i) = bernoulliCoinMeasure := by
  rw [bernoulliProdMeasure_def]
  exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ bernoulliCoinMeasure) i

private lemma integral_comp_eval_bernoulliProdMeasure (i : ℕ) (g : Bool → ℝ) :
    ∫ ω, g (ω i) ∂bernoulliProdMeasure = (g false + g true) / 2 := by
  have hg : AEStronglyMeasurable g (bernoulliProdMeasure.map (fun ω ↦ ω i)) :=
    (measurable_of_countable g).aestronglyMeasurable
  rw [← integral_map (measurable_pi_apply i).aemeasurable hg, bernoulliProdMeasure_map_eval,
    integral_bernoulliCoinMeasure]

/-! ### 2. Non-constant `{0, 2}`-valued i.i.d. sequence and moment-generating properties -/

/-- Coordinate sequence of `{0, 2}`-valued random variables on `ℕ → Bool`, taking value `2` when
`ω i = true` and `0` when `ω i = false`. -/
def twoBernoulliSeq (i : ℕ) (ω : ℕ → Bool) : ℝ :=
  if ω i then 2 else 0

/-- Canonical `{0, 2}`-valued random variable on `ℕ → Bool`, defined as coordinate `0` of
`twoBernoulliSeq`. -/
def twoBernoulliRV (ω : ℕ → Bool) : ℝ :=
  twoBernoulliSeq 0 ω

/-- Definitional unfolding of `Papers.arxiv_2404_02413.twoBernoulliSeq`. -/
theorem twoBernoulliSeq_def (i : ℕ) (ω : ℕ → Bool) :
    twoBernoulliSeq i ω = if ω i then 2 else 0 :=
  rfl

/-- Definitional unfolding of `Papers.arxiv_2404_02413.twoBernoulliRV`. -/
theorem twoBernoulliRV_def (ω : ℕ → Bool) :
    twoBernoulliRV ω = twoBernoulliSeq 0 ω :=
  rfl

@[simp, grind =]
theorem twoBernoulliSeq_zero : twoBernoulliSeq 0 = twoBernoulliRV :=
  rfl

@[simp, grind =]
theorem twoBernoulliSeq_const_true (i : ℕ) : twoBernoulliSeq i (fun _ ↦ true) = 2 :=
  rfl

@[simp, grind =]
theorem twoBernoulliSeq_const_false (i : ℕ) : twoBernoulliSeq i (fun _ ↦ false) = 0 :=
  rfl

@[simp, grind =]
theorem twoBernoulliRV_const_true : twoBernoulliRV (fun _ ↦ true) = 2 :=
  rfl

@[simp, grind =]
theorem twoBernoulliRV_const_false : twoBernoulliRV (fun _ ↦ false) = 0 :=
  rfl

/-- Pointwise evaluation of `twoBernoulliSeq i ω` when `ω i = true`. -/
theorem twoBernoulliSeq_eq_two_of_eq_true {i : ℕ} {ω : ℕ → Bool} (h : ω i = true) :
    twoBernoulliSeq i ω = 2 := by
  simp [twoBernoulliSeq_def, h]

/-- Pointwise evaluation of `twoBernoulliSeq i ω` when `ω i = false`. -/
theorem twoBernoulliSeq_eq_zero_of_eq_false {i : ℕ} {ω : ℕ → Bool} (h : ω i = false) :
    twoBernoulliSeq i ω = 0 := by
  simp [twoBernoulliSeq_def, h]

/-- Measurability of each coordinate random variable `twoBernoulliSeq i`. -/
@[fun_prop]
theorem measurable_twoBernoulliSeq (i : ℕ) : Measurable (twoBernoulliSeq i) :=
  (measurable_of_countable (fun b : Bool ↦ if b then (2 : ℝ) else 0)).comp (measurable_pi_apply i)

/-- Measurability of `twoBernoulliRV`. -/
@[fun_prop]
theorem measurable_twoBernoulliRV : Measurable twoBernoulliRV :=
  measurable_twoBernoulliSeq 0

/-- Mutual independence of the coordinate sequence `twoBernoulliSeq` under
`bernoulliProdMeasure`. -/
theorem iIndepFun_twoBernoulliSeq : iIndepFun twoBernoulliSeq bernoulliProdMeasure := by
  rw [bernoulliProdMeasure_def]
  exact iIndepFun_infinitePi (X := fun _ : ℕ ↦ fun b : Bool ↦ if b then (2 : ℝ) else 0)
    (fun _ ↦ measurable_of_countable _)

/-- Every coordinate `twoBernoulliSeq i` has the same distribution as `twoBernoulliRV` under
`bernoulliProdMeasure`. -/
theorem identDistrib_twoBernoulliSeq (i : ℕ) :
    IdentDistrib (twoBernoulliSeq i) twoBernoulliRV bernoulliProdMeasure bernoulliProdMeasure := by
  let g : Bool → ℝ := fun b ↦ if b then 2 else 0
  have hmap : ∀ j : ℕ, bernoulliProdMeasure.map (twoBernoulliSeq j) = bernoulliCoinMeasure.map g :=
    fun j ↦ by
      have hcomp : twoBernoulliSeq j = g ∘ fun ω : ℕ → Bool ↦ ω j := rfl
      rw [hcomp, ← Measure.map_map (measurable_of_countable g) (measurable_pi_apply j),
        bernoulliProdMeasure_map_eval]
  refine ⟨(measurable_twoBernoulliSeq i).aemeasurable, measurable_twoBernoulliRV.aemeasurable, ?_⟩
  change bernoulliProdMeasure.map (twoBernoulliSeq i) = bernoulliProdMeasure.map (twoBernoulliSeq 0)
  rw [hmap i, hmap 0]

/-- The exponential integrability domain of `twoBernoulliRV` under `bernoulliProdMeasure` is the
entire real line. -/
@[simp]
theorem integrableExpSet_twoBernoulliRV :
    integrableExpSet twoBernoulliRV bernoulliProdMeasure = Set.univ := by
  ext t
  simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  have h_Icc : ∀ᵐ ω ∂bernoulliProdMeasure, twoBernoulliRV ω ∈ Set.Icc (0 : ℝ) 2 := by
    refine ae_of_all _ fun ω ↦ ?_
    rw [twoBernoulliRV_def, twoBernoulliSeq_def]
    cases ω 0 <;> simp
  exact integrable_exp_mul_of_mem_Icc measurable_twoBernoulliRV.aemeasurable h_Icc

/-- The origin belongs to the interior of `integrableExpSet twoBernoulliRV bernoulliProdMeasure`. -/
theorem mem_interior_integrableExpSet_twoBernoulliRV :
    0 ∈ interior (integrableExpSet twoBernoulliRV bernoulliProdMeasure) := by
  rw [integrableExpSet_twoBernoulliRV, interior_univ]
  trivial

/-- Moment-generating function of `twoBernoulliRV`:
$\mathrm{mgf}_Y(t) = \frac{1 + e^{2 t}}{2}$ for all $t \in \mathbb{R}$. -/
@[simp]
theorem mgf_twoBernoulliRV (t : ℝ) :
    mgf twoBernoulliRV bernoulliProdMeasure t = (1 + Real.exp (2 * t)) / 2 := by
  change (∫ ω, Real.exp (t * twoBernoulliRV ω) ∂bernoulliProdMeasure) = _
  have h := integral_comp_eval_bernoulliProdMeasure 0
    (fun b : Bool ↦ Real.exp (t * if b then 2 else 0))
  simpa [twoBernoulliRV_def, twoBernoulliSeq_def, mul_comm t 2] using h

/-- First moment of `twoBernoulliRV` under `bernoulliProdMeasure`: $\mathbb{E}[Y] = 1$. -/
@[simp]
theorem integral_twoBernoulliRV : bernoulliProdMeasure[twoBernoulliRV] = 1 := by
  have h := integral_comp_eval_bernoulliProdMeasure 0 (fun b : Bool ↦ if b then (2 : ℝ) else 0)
  norm_num at h
  exact h

/-- Positive integer moments of `twoBernoulliRV` under `bernoulliProdMeasure`:
$\mathbb{E}[Y^m] = 2^{m - 1}$ for all $m \ge 1$. -/
theorem integral_twoBernoulliRV_pow {m : ℕ} (hm : 1 ≤ m) :
    bernoulliProdMeasure[twoBernoulliRV ^ m] = (2 : ℝ) ^ (m - 1) := by
  change (∫ ω, twoBernoulliRV ω ^ m ∂bernoulliProdMeasure) = (2 : ℝ) ^ (m - 1)
  have h := integral_comp_eval_bernoulliProdMeasure 0
    (fun b : Bool ↦ (if b then (2 : ℝ) else 0) ^ m)
  have hm0 : m ≠ 0 := by omega
  have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 1) * 2 := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
  simp only [Bool.false_eq_true, ↓reduceIte, zero_pow hm0, zero_add, hpow,
    mul_div_cancel_right₀ _ (two_ne_zero' ℝ)] at h
  exact h

/-- Variance of `twoBernoulliRV` under `bernoulliProdMeasure`: $\mathrm{Var}[Y] = 1$. -/
@[simp]
theorem variance_twoBernoulliRV : variance twoBernoulliRV bernoulliProdMeasure = 1 := by
  rw [variance_eq_integral measurable_twoBernoulliRV.aemeasurable, integral_twoBernoulliRV]
  have h := integral_comp_eval_bernoulliProdMeasure 0
    (fun b : Bool ↦ ((if b then (2 : ℝ) else 0) - 1) ^ 2)
  norm_num at h
  exact h

/-- Strict positivity of the variance of `twoBernoulliRV`, confirming that `twoBernoulliRV` is
non-constant. -/
theorem variance_twoBernoulliRV_pos : 0 < variance twoBernoulliRV bernoulliProdMeasure := by
  rw [variance_twoBernoulliRV]
  norm_num

/-! ### 3. Benchmark evaluations of probabilistic Stirling numbers and Bell polynomials -/

/-- Evaluation $\genfrac{\{}{\}}{0pt}{}{1}{1}_Y = 1$ for `twoBernoulliRV`. -/
theorem probStirlingSecond_twoBernoulliRV_one_one :
    probStirlingSecond twoBernoulliRV bernoulliProdMeasure 1 1 = 1 := by
  rw [probStirlingSecond_eq_incompleteBellPoly mem_interior_integrableExpSet_twoBernoulliRV 1 1,
    Combinatorics.incompleteBellPoly_self, pow_one, pow_one, integral_twoBernoulliRV]

/-- Evaluation $\genfrac{\{}{\}}{0pt}{}{2}{1}_Y = 2$ for `twoBernoulliRV` (separating from the
classical Stirling number $\genfrac{\{}{\}}{0pt}{}{2}{1} = 1$). -/
theorem probStirlingSecond_twoBernoulliRV_two_one :
    probStirlingSecond twoBernoulliRV bernoulliProdMeasure 2 1 = 2 := by
  rw [probStirlingSecond_eq_incompleteBellPoly mem_interior_integrableExpSet_twoBernoulliRV 2 1,
    Combinatorics.incompleteBellPoly_two_one, integral_twoBernoulliRV_pow (by decide)]
  norm_num

/-- Evaluation $\genfrac{\{}{\}}{0pt}{}{2}{2}_Y = 1$ for `twoBernoulliRV`. -/
theorem probStirlingSecond_twoBernoulliRV_two_two :
    probStirlingSecond twoBernoulliRV bernoulliProdMeasure 2 2 = 1 := by
  rw [probStirlingSecond_eq_incompleteBellPoly mem_interior_integrableExpSet_twoBernoulliRV 2 2,
    Combinatorics.incompleteBellPoly_two_two, pow_one, integral_twoBernoulliRV]
  norm_num

/-- Evaluation $\genfrac{\{}{\}}{0pt}{}{2+1}{1+1}_{1,Y} = 4$ for `twoBernoulliRV` (separating from
the classical $1$-Stirling number $\genfrac{\{}{\}}{0pt}{}{3}{2}_1 = 3$). -/
theorem probRStirlingSecond_one_twoBernoulliRV_two_one :
    probRStirlingSecond 1 twoBernoulliRV bernoulliProdMeasure 2 1 = 4 := by
  rw [probRStirlingSecond_eq_sum_incompleteBellPoly
    mem_interior_integrableExpSet_twoBernoulliRV 1 2 1]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Combinatorics.incompleteBellPoly_zero_succ, Combinatorics.incompleteBellPoly_self,
    Combinatorics.incompleteBellPoly_two_one, pow_one, integral_twoBernoulliRV,
    integral_twoBernoulliRV_pow (by decide : 1 ≤ 2)]
  norm_num

/-- Evaluation $\genfrac{\{}{\}}{0pt}{}{2+1}{2+1}_{1,Y} = 1$ for `twoBernoulliRV`. -/
theorem probRStirlingSecond_one_twoBernoulliRV_two_two :
    probRStirlingSecond 1 twoBernoulliRV bernoulliProdMeasure 2 2 = 1 := by
  rw [probRStirlingSecond_eq_sum_incompleteBellPoly
    mem_interior_integrableExpSet_twoBernoulliRV 1 2 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Combinatorics.incompleteBellPoly_zero_succ,
    Combinatorics.incompleteBellPoly_eq_zero_of_lt (by decide : 1 < 2),
    Combinatorics.incompleteBellPoly_two_two, pow_one, integral_twoBernoulliRV]
  norm_num

/-- Degree-$0$ probabilistic Bell polynomial of `twoBernoulliRV`: $\phi_0^Y(y) = 1$. -/
theorem probBellPoly_twoBernoulliRV_zero (y : ℝ) :
    probBellPoly twoBernoulliRV bernoulliProdMeasure 0 y = 1 :=
  probBellPoly_zero twoBernoulliRV bernoulliProdMeasure y

/-- Degree-$1$ probabilistic Bell polynomial of `twoBernoulliRV`: $\phi_1^Y(y) = y$. -/
theorem probBellPoly_twoBernoulliRV_one (y : ℝ) :
    probBellPoly twoBernoulliRV bernoulliProdMeasure 1 y = y := by
  rw [probBellPoly_eq_completeBellPoly mem_interior_integrableExpSet_twoBernoulliRV 1 y,
    Combinatorics.completeBellPoly_one, pow_one, integral_twoBernoulliRV, mul_one]

/-- Degree-$2$ probabilistic Bell polynomial of `twoBernoulliRV`:
$\phi_2^Y(y) = 2 y + y^2$. -/
theorem probBellPoly_twoBernoulliRV_two (y : ℝ) :
    probBellPoly twoBernoulliRV bernoulliProdMeasure 2 y = 2 * y + y ^ 2 := by
  rw [probBellPoly_eq_completeBellPoly mem_interior_integrableExpSet_twoBernoulliRV 2 y,
    Combinatorics.completeBellPoly_two, pow_one, integral_twoBernoulliRV,
    integral_twoBernoulliRV_pow (by decide : 1 ≤ 2)]
  ring

/-- Degree-$2$ probabilistic $1$-Bell polynomial of `twoBernoulliRV`:
$\phi_{2,1}^Y(y) = 1 + 4 y + y^2$. -/
theorem probRBellPoly_one_twoBernoulliRV_two (y : ℝ) :
    probRBellPoly 1 twoBernoulliRV bernoulliProdMeasure 2 y = 1 + 4 * y + y ^ 2 := by
  rw [probRBellPoly_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    probRStirlingSecond_zero_right, probRStirlingSecond_one_twoBernoulliRV_two_one,
    probRStirlingSecond_one_twoBernoulliRV_two_two]
  ring

/-- Degree-$2$ probabilistic $1$-Bell number of `twoBernoulliRV`: $\phi_{2,1}^Y = 6$. -/
theorem probRBell_one_twoBernoulliRV_two :
    probRBell 1 twoBernoulliRV bernoulliProdMeasure 2 = 6 := by
  rw [probRBell_def, probRBellPoly_one_twoBernoulliRV_two]
  norm_num

/-- Separation of the probabilistic $1$-Bell number $\phi_{2,1}^Y = 6$ for `twoBernoulliRV` from
the classical $1$-Bell number $B_{1,2} = 5$. -/
theorem probRBell_one_twoBernoulliRV_two_ne_rBell :
    probRBell 1 twoBernoulliRV bernoulliProdMeasure 2 ≠ (Nat.rBell 1 2 : ℝ) := by
  have hr : Nat.rBell 1 2 = 5 := by
    rw [Nat.rBell_one_left, Nat.bell_eq_sum_stirlingSecond]
    decide
  rw [probRBell_one_twoBernoulliRV_two, hr]
  norm_num

/-! ### 4. Subscript discrepancy witnesses at `(l, n, y) = (0, 2, 1)` -/

private lemma filter_finAntidiagonal_zero_two :
    (Finset.finAntidiagonal 0 2).filter (fun c : Fin 0 → ℕ ↦ ∀ i, 0 < c i) = ∅ := by
  ext c
  simp

private lemma filter_finAntidiagonal_one_two :
    (Finset.finAntidiagonal 1 2).filter (fun c : Fin 1 → ℕ ↦ ∀ i, 0 < c i) =
      {fun _ : Fin 1 ↦ 2} := by
  ext c
  simp only [Finset.mem_filter, Finset.mem_finAntidiagonal, Fin.sum_univ_one,
    Finset.mem_singleton, Fin.forall_fin_one]
  constructor
  · intro ⟨hc, _⟩
    ext i
    rw [Fin.eq_zero i]
    exact hc
  · rintro rfl
    simp

private lemma filter_finAntidiagonal_two_two :
    (Finset.finAntidiagonal 2 2).filter (fun c : Fin 2 → ℕ ↦ ∀ i, 0 < c i) =
      {fun _ : Fin 2 ↦ 1} := by
  ext c
  simp only [Finset.mem_filter, Finset.mem_finAntidiagonal, Fin.sum_univ_two,
    Finset.mem_singleton, Fin.forall_fin_two]
  constructor
  · intro ⟨hsum, h0, h1⟩
    ext i
    fin_cases i <;>
    · dsimp
      omega
  · rintro rfl
    simp

private lemma spivey_rhs_zero_two_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Ω → ℝ) (Y_seq : ℕ → Ω → ℝ) (y : ℝ) :
    (∑ k ∈ Finset.range (2 + 1), ∑ m ∈ Finset.range (0 + 1),
      (Nat.choose 0 m : ℝ) * (y ^ k / (k.factorial : ℝ)) *
        (∑ c ∈ (Finset.finAntidiagonal k 2).filter (fun c ↦ ∀ i, 0 < c i),
          (Nat.multinomial Finset.univ c : ℝ) *
            P[fun ω ↦ partialSum Y_seq k ω ^ (0 - m) * ∏ i : Fin k, Y_seq i ω ^ c i]) *
        probBellPoly Y P m y) =
      y * P[fun ω ↦ Y_seq 0 ω ^ 2] + y ^ 2 * P[fun ω ↦ Y_seq 0 ω * Y_seq 1 ω] := by
  have hm1 : Nat.multinomial (Finset.univ : Finset (Fin 1)) (fun _ ↦ 2) = 1 := by decide
  have hm2 : Nat.multinomial (Finset.univ : Finset (Fin 2)) (fun _ ↦ 1) = 2 := by decide
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_self, Nat.cast_one,
    one_mul, Nat.sub_self, pow_zero, probBellPoly_zero, mul_one,
    filter_finAntidiagonal_zero_two, Finset.sum_empty, mul_zero,
    filter_finAntidiagonal_one_two, filter_finAntidiagonal_two_two, Finset.sum_singleton,
    hm1, hm2, Fin.prod_univ_one, Fin.isValue, Fin.prod_univ_two, pow_one]
  norm_num [Nat.factorial]
  ring

/-- At `l = 0, n = 2, y = 1`, the probabilistic Spivey sum for `twoBernoulliSeq` evaluates to `3`
(matching `probBellPoly twoBernoulliRV bernoulliProdMeasure (0 + 2) 1 = 3`). -/
theorem spivey_rhs_twoBernoulliRV_zero_two_one :
    (∑ k ∈ Finset.range (2 + 1), ∑ m ∈ Finset.range (0 + 1),
      (Nat.choose 0 m : ℝ) * ((1 : ℝ) ^ k / (k.factorial : ℝ)) *
        (∑ c ∈ (Finset.finAntidiagonal k 2).filter (fun c ↦ ∀ i, 0 < c i),
          (Nat.multinomial Finset.univ c : ℝ) *
            bernoulliProdMeasure[fun ω ↦
              partialSum twoBernoulliSeq k ω ^ (0 - m) *
                ∏ i : Fin k, twoBernoulliSeq i ω ^ c i]) *
        probBellPoly twoBernoulliRV bernoulliProdMeasure m (1 : ℝ)) = 3 := by
  rw [spivey_rhs_zero_two_eq]
  have h_sq : bernoulliProdMeasure[fun ω ↦ twoBernoulliSeq 0 ω ^ 2] = 2 := by
    simpa [twoBernoulliSeq_zero] using integral_twoBernoulliRV_pow (by decide : 1 ≤ 2)
  have hind01 : IndepFun (twoBernoulliSeq 0) (twoBernoulliSeq 1) bernoulliProdMeasure :=
    iIndepFun_twoBernoulliSeq.indepFun (by decide : (0 : ℕ) ≠ 1)
  have h_prod :
      bernoulliProdMeasure[fun ω ↦ twoBernoulliSeq 0 ω * twoBernoulliSeq 1 ω] = 1 := by
    rw [hind01.integral_fun_mul_eq_mul_integral
      (measurable_twoBernoulliSeq 0).aestronglyMeasurable
      (measurable_twoBernoulliSeq 1).aestronglyMeasurable,
      twoBernoulliSeq_zero, (identDistrib_twoBernoulliSeq 1).integral_eq,
      integral_twoBernoulliRV, mul_one]
  rw [h_sq, h_prod]
  norm_num

/-- Non-constant Bernoulli counterexample at `l = 0, n = 2, y_nat = 1`: on
`(ℕ → Bool, bernoulliProdMeasure, twoBernoulliRV, twoBernoulliSeq)`, the degree-`l + y_nat`
evaluation `probBellPoly twoBernoulliRV bernoulliProdMeasure (0 + 1) 1 = 1` does not equal the
degree-`l + n` probabilistic Spivey right-hand side (`= 3`). -/
theorem probBellPoly_printed_sub_ne_rhs_twoBernoulli :
    probBellPoly twoBernoulliRV bernoulliProdMeasure (0 + 1) (1 : ℝ) ≠
      ∑ k ∈ Finset.range (2 + 1), ∑ m ∈ Finset.range (0 + 1),
        (Nat.choose 0 m : ℝ) * ((1 : ℝ) ^ k / (k.factorial : ℝ)) *
          (∑ c ∈ (Finset.finAntidiagonal k 2).filter (fun c ↦ ∀ i, 0 < c i),
            (Nat.multinomial Finset.univ c : ℝ) *
              bernoulliProdMeasure[fun ω ↦
                partialSum twoBernoulliSeq k ω ^ (0 - m) *
                  ∏ i : Fin k, twoBernoulliSeq i ω ^ c i]) *
          probBellPoly twoBernoulliRV bernoulliProdMeasure m (1 : ℝ) := by
  rw [zero_add, probBellPoly_twoBernoulliRV_one, spivey_rhs_twoBernoulliRV_zero_two_one]
  norm_num

/-- At `l = 0, n = 2, y = 1`, the probabilistic Spivey sum for the constant-$1$ sequence evaluates
to `2` (matching `probBellPoly (fun _ ↦ 1) bernoulliProdMeasure (0 + 2) 1 = 2`). -/
theorem spivey_rhs_const_one_zero_two_one :
    (∑ k ∈ Finset.range (2 + 1), ∑ m ∈ Finset.range (0 + 1),
      (Nat.choose 0 m : ℝ) * ((1 : ℝ) ^ k / (k.factorial : ℝ)) *
        (∑ c ∈ (Finset.finAntidiagonal k 2).filter (fun c ↦ ∀ i, 0 < c i),
          (Nat.multinomial Finset.univ c : ℝ) *
            bernoulliProdMeasure[fun ω ↦
              partialSum (fun _ _ ↦ (1 : ℝ)) k ω ^ (0 - m) *
                ∏ i : Fin k, (fun _ _ ↦ (1 : ℝ)) i ω ^ c i]) *
        probBellPoly (fun _ : ℕ → Bool ↦ (1 : ℝ)) bernoulliProdMeasure m (1 : ℝ)) = 2 := by
  rw [spivey_rhs_zero_two_eq]
  simp only [one_pow, mul_one, integral_const, probReal_univ, smul_eq_mul]
  norm_num

/-- Constant-$1$ counterexample at `l = 0, n = 2, y_nat = 1`: for `Y = fun _ : ℕ → Bool ↦ 1` and
`Y_seq = fun _ _ ↦ 1` on `bernoulliProdMeasure`, the degree-`l + y_nat` evaluation
`probBellPoly Y bernoulliProdMeasure (0 + 1) 1 = 1` does not equal the degree-`l + n` right-hand
side (`= 2`). -/
theorem probBellPoly_printed_sub_ne_rhs_const_one :
    probBellPoly (fun _ : ℕ → Bool ↦ (1 : ℝ)) bernoulliProdMeasure (0 + 1) (1 : ℝ) ≠
      ∑ k ∈ Finset.range (2 + 1), ∑ m ∈ Finset.range (0 + 1),
        (Nat.choose 0 m : ℝ) * ((1 : ℝ) ^ k / (k.factorial : ℝ)) *
          (∑ c ∈ (Finset.finAntidiagonal k 2).filter (fun c ↦ ∀ i, 0 < c i),
            (Nat.multinomial Finset.univ c : ℝ) *
              bernoulliProdMeasure[fun ω ↦
                partialSum (fun _ _ ↦ (1 : ℝ)) k ω ^ (0 - m) *
                  ∏ i : Fin k, (fun _ _ ↦ (1 : ℝ)) i ω ^ c i]) *
          probBellPoly (fun _ : ℕ → Bool ↦ (1 : ℝ)) bernoulliProdMeasure m (1 : ℝ) := by
  have hlhs :
      probBellPoly (fun _ : ℕ → Bool ↦ (1 : ℝ)) bernoulliProdMeasure (0 + 1) (1 : ℝ) = 1 := by
    rw [zero_add, probBellPoly_const_one, Combinatorics.touchardBellPoly_one]
    have hb1 : Nat.bell 1 = 1 := by
      rw [Nat.bell_eq_sum_stirlingSecond]
      decide
    rw [hb1, Nat.cast_one]
  rw [hlhs, spivey_rhs_const_one_zero_two_one]
  norm_num

/-- Summary witness packaging a probability space `(Ω, P)` with `IsProbabilityMeasure P`, a
non-constant random variable `Y` with positive variance `0 < variance Y P` and
`0 ∈ interior (integrableExpSet Y P)`, an i.i.d. sequence `Y_seq` of copies of `Y`, and natural
numbers `(l, n, y_nat)` for which the printed degree-`l + y_nat` left-hand side
`probBellPoly Y P (l + y_nat) (y_nat : ℝ)` differs from the probabilistic Spivey right-hand side
(whereas the degree-`l + n` polynomial `probBellPoly Y P (l + n) (y_nat : ℝ)` matches it). -/
theorem exists_theorem_2_6_subscript_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y : Ω → ℝ) (Y_seq : ℕ → Ω → ℝ) (l n y_nat : ℕ),
      0 ∈ interior (integrableExpSet Y P) ∧
      iIndepFun Y_seq P ∧
      (∀ i, IdentDistrib (Y_seq i) Y P P) ∧
      0 < variance Y P ∧
      probBellPoly Y P (l + y_nat) (y_nat : ℝ) ≠
        ∑ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (l + 1),
          (l.choose m : ℝ) * ((y_nat : ℝ) ^ k / (k.factorial : ℝ)) *
            (∑ c ∈ (Finset.finAntidiagonal k n).filter (fun c ↦ ∀ i, 0 < c i),
              (Nat.multinomial Finset.univ c : ℝ) *
                P[fun ω ↦
                  partialSum Y_seq k ω ^ (l - m) *
                    ∏ i : Fin k, Y_seq i ω ^ c i]) *
            probBellPoly Y P m (y_nat : ℝ) ∧
      probBellPoly Y P (l + n) (y_nat : ℝ) =
        ∑ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (l + 1),
          (l.choose m : ℝ) * ((y_nat : ℝ) ^ k / (k.factorial : ℝ)) *
            (∑ c ∈ (Finset.finAntidiagonal k n).filter (fun c ↦ ∀ i, 0 < c i),
              (Nat.multinomial Finset.univ c : ℝ) *
                P[fun ω ↦
                  partialSum Y_seq k ω ^ (l - m) *
                    ∏ i : Fin k, Y_seq i ω ^ c i]) *
            probBellPoly Y P m (y_nat : ℝ) := by
  refine ⟨ℕ → Bool, inferInstance, bernoulliProdMeasure, inferInstance,
    twoBernoulliRV, twoBernoulliSeq, 0, 2, 1,
    mem_interior_integrableExpSet_twoBernoulliRV,
    iIndepFun_twoBernoulliSeq,
    identDistrib_twoBernoulliSeq,
    variance_twoBernoulliRV_pos, ?_, ?_⟩
  · simpa using probBellPoly_printed_sub_ne_rhs_twoBernoulli
  · simp only [zero_add, Nat.cast_one]
    rw [probBellPoly_twoBernoulliRV_two, spivey_rhs_twoBernoulliRV_zero_two_one]
    norm_num

end Papers.arxiv_2404_02413
