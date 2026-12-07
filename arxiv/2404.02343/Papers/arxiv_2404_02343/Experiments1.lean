module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evangelia Dragazi, Shuaiqiang Liu, Antonis
   Papapantoleon, "Improved model-free bounds for multi-asset options using option-implied
   information and deep learning", arXiv:2404.02343 (v1), https://arxiv.org/abs/2404.02343.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2404_02343.Duality

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Tactic.FinCases

/-!
# Multi-Asset Option Payoffs, Black–Scholes Benchmark, and Experiment 1

This module formalizes multi-asset option payoffs, bounded continuous variants and cap-removal
convergence, nested option-implied information monotonicity, integrable consistent measures,
unbounded model-free bounds and weak duality, the Black–Scholes log-normal benchmark model,
Experiment 1 capped and uncapped hierarchies, concrete superhedging witnesses, and counterexamples
to additivity of the superhedging strategy set and price functional under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_02343.callOnMaxPayoff`, `callOnMinPayoff`, `putOnMinPayoff`,
  `basketCallPayoff`, `cappedCallOnMax`, `cappedCallOnMin`, `cappedPutOnMin`, `cappedBasketCall`,
  `tendsto_integral_cappedCallOnMax`, `tendsto_integral_cappedCallOnMin`,
  `tendsto_integral_cappedPutOnMin`, and `tendsto_integral_cappedBasketCall`.
* `Papers.arxiv_2404_02343.integrableConsistentMeasures`, `unboundedModelFreeBound`,
  `integrableSuperhedgingStrategies`, `integrableSuperhedgingPrice`,
  `unboundedModelFreeBound_le_integrableSuperhedgingPrice`,
  `bddAbove_unboundedModelFreeBound_of_bound`, and `unboundedModelFreeBound_anti_of_subset`.
* `Papers.arxiv_2404_02343.blackScholesLogReturnMeasure`, `blackScholesBenchmarkMeasure`,
  `ae_pos_blackScholesBenchmarkMeasure`, `integrable_eval_blackScholesBenchmarkMeasure`,
  `integral_eval_blackScholesBenchmarkMeasure`, `exp1GaussianMeasure`, `exp1CaseBound_chain_one`,
  `exp1CaseBound_chain_two`, `exp1CaseBound_supersedes`, `exp1UnboundedCaseBound_chain_one`,
  `exp1UnboundedCaseBound_chain_two`, and `exp1UnboundedCaseBound_supersedes`.
* `Papers.arxiv_2404_02343.threeAssetCallOnMaxWitness`, `twoAssetCallOnMaxWitness`,
  `superhedgingPrice_not_additive_witness`, and `superhedgingStrategies_not_additive_witness`.

## Source correspondence

Formalizes the Black–Scholes benchmark setup (`main.tex:884`), Subsection 5.1 (`main.tex:890–985`,
cases `E1.0`–`E1.8` at `main.tex:920–930, 973–978`), and counterexamples to the additivity remarks
in Steps I and II of Proposition 2.4 (`arXiv:2404.02343v1`).

## Formalization Notes

Steps I and II of Proposition 2.4 write `Θ(f + g) = Θ(f) + Θ(g)` and `Φ(f + g) = Φ(f) + Φ(g)`
rather than inclusion and subadditivity; see `superhedgingStrategies_not_additive_witness` and
`superhedgingPrice_not_additive_witness`.
-/

public section

open Filter MeasureTheory
open scoped BoundedContinuousFunction ENNReal Matrix NNReal Pointwise ProbabilityTheory Topology

noncomputable section

namespace Papers.arxiv_2404_02343

/-! ### Multi-Asset Payoffs and Bounded Variants -/

/-- Payoff of a call-on-max option `(max_{j ∈ S} x_j - K)^+` on a nonempty asset subset `S`. -/
def callOnMaxPayoff {d : ℕ} (S : Finset (Fin d)) (hS : S.Nonempty) (K : ℝ) (x : Fin d → ℝ) : ℝ :=
  max (S.sup' hS x - K) 0
@[simp, grind =] theorem callOnMaxPayoff_apply {d : ℕ} (S : Finset (Fin d)) (hS : S.Nonempty)
    (K : ℝ) (x : Fin d → ℝ) : callOnMaxPayoff S hS K x = max (S.sup' hS x - K) 0 := by rfl
/-- Payoff of a call-on-min option `(min_{j ∈ S} x_j - K)^+` on a nonempty asset subset `S`. -/
def callOnMinPayoff {d : ℕ} (S : Finset (Fin d)) (hS : S.Nonempty) (K : ℝ) (x : Fin d → ℝ) : ℝ :=
  max (S.inf' hS x - K) 0
@[simp, grind =] theorem callOnMinPayoff_apply {d : ℕ} (S : Finset (Fin d)) (hS : S.Nonempty)
    (K : ℝ) (x : Fin d → ℝ) : callOnMinPayoff S hS K x = max (S.inf' hS x - K) 0 := by rfl
/-- Payoff of a put-on-min option `(K - min_{j ∈ S} x_j)^+` on a nonempty asset subset `S`. -/
def putOnMinPayoff {d : ℕ} (S : Finset (Fin d)) (hS : S.Nonempty) (K : ℝ) (x : Fin d → ℝ) : ℝ :=
  max (K - S.inf' hS x) 0
@[simp, grind =] theorem putOnMinPayoff_apply {d : ℕ} (S : Finset (Fin d)) (hS : S.Nonempty)
    (K : ℝ) (x : Fin d → ℝ) : putOnMinPayoff S hS K x = max (K - S.inf' hS x) 0 := by rfl
/-- Payoff of an equally weighted basket call option `((1 / |S|) ∑_{j ∈ S} x_j - K)^+`. -/
def basketCallPayoff {d : ℕ} (S : Finset (Fin d)) (K : ℝ) (x : Fin d → ℝ) : ℝ :=
  max ((∑ j ∈ S, x j) / (S.card : ℝ) - K) 0
@[simp, grind =] theorem basketCallPayoff_apply {d : ℕ} (S : Finset (Fin d)) (K : ℝ)
    (x : Fin d → ℝ) : basketCallPayoff S K x = max ((∑ j ∈ S, x j) / (S.card : ℝ) - K) 0 := by rfl

private lemma continuous_finset_sup' {d : ℕ} (S : Finset (Fin d)) (hS : S.Nonempty) :
    Continuous (fun x : Fin d → ℝ ↦ S.sup' hS x) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => simpa using continuous_apply a
  | cons a s has hs ih =>
    exact (funext fun x ↦ Finset.sup'_cons hs x :
      (fun x : Fin d → ℝ ↦ (Finset.cons a s has).sup' (Finset.cons_nonempty has) x) = _) ▸
      (continuous_apply a).max ih
private lemma continuous_finset_inf' {d : ℕ} (S : Finset (Fin d)) (hS : S.Nonempty) :
    Continuous (fun x : Fin d → ℝ ↦ S.inf' hS x) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => simpa using continuous_apply a
  | cons a s has hs ih =>
    exact (funext fun x ↦ Finset.inf'_cons hs x :
      (fun x : Fin d → ℝ ↦ (Finset.cons a s has).inf' (Finset.cons_nonempty has) x) = _) ▸
      (continuous_apply a).min ih
/-- Pointwise ordering between call-on-min and equally weighted basket call payoffs. -/
theorem callOnMinPayoff_le_basketCallPayoff {d : ℕ} (S : Finset (Fin d)) (hS : S.Nonempty)
    (K : ℝ) (x : Fin d → ℝ) : callOnMinPayoff S hS K x ≤ basketCallPayoff S K x := by
  have hsum : (S.card : ℝ) * S.inf' hS x ≤ ∑ j ∈ S, x j := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum fun j hj ↦ Finset.inf'_le x hj : ∑ _j ∈ S, S.inf' hS x ≤ ∑ j ∈ S, x j)
  exact max_le_max_right 0 (sub_le_sub_right ((le_div_iff₀' (Nat.cast_pos.mpr hS.card_pos)).mpr
    hsum) K)
/-- Pointwise ordering between equally weighted basket call and call-on-max payoffs. -/
theorem basketCallPayoff_le_callOnMaxPayoff {d : ℕ} (S : Finset (Fin d)) (hS : S.Nonempty)
    (K : ℝ) (x : Fin d → ℝ) : basketCallPayoff S K x ≤ callOnMaxPayoff S hS K x := by
  have hsum : ∑ j ∈ S, x j ≤ S.sup' hS x * (S.card : ℝ) := by
    simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using
      (Finset.sum_le_sum fun j hj ↦ Finset.le_sup' x hj : ∑ j ∈ S, x j ≤ ∑ _j ∈ S, S.sup' hS x)
  exact max_le_max_right 0 (sub_le_sub_right ((div_le_iff₀ (Nat.cast_pos.mpr hS.card_pos)).mpr
    hsum) K)
/-- Packages a nonnegative continuous payoff on `Fin d → ℝ` capped at `M ≥ 0` into BCF. -/
def cappedNonnegBCF {d : ℕ} (g : (Fin d → ℝ) → ℝ) (hg_cont : Continuous g)
    (hg_nonneg : ∀ x, 0 ≤ g x) (M : ℝ) (hM : 0 ≤ M) : (Fin d → ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x ↦ min M (g x), continuous_const.min hg_cont⟩ M
    fun x y ↦ by
      rw [Real.dist_eq]; change |min M (g x) - min M (g y)| ≤ M
      have := le_min hM (hg_nonneg x); have := min_le_left M (g x)
      have := le_min hM (hg_nonneg y); have := min_le_left M (g y)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
@[simp, grind =] theorem cappedNonnegBCF_apply {d : ℕ} (g : (Fin d → ℝ) → ℝ)
    (hg_cont : Continuous g) (hg_nonneg : ∀ x, 0 ≤ g x) (M : ℝ) (hM : 0 ≤ M) (x : Fin d → ℝ) :
    cappedNonnegBCF g hg_cont hg_nonneg M hM x = min M (g x) := by rfl
/-- Bounded capped call-on-max payoff in `(Fin d → ℝ) →ᵇ ℝ`. -/
def cappedCallOnMax {d : ℕ} (S : Finset (Fin d)) (hS : S.Nonempty) (K M : ℝ) (hM : 0 ≤ M) :
    (Fin d → ℝ) →ᵇ ℝ :=
  cappedNonnegBCF (callOnMaxPayoff S hS K)
    (((continuous_finset_sup' S hS).sub continuous_const).max continuous_const)
    (fun _ ↦ le_max_right _ 0) M hM
@[simp, grind =] theorem cappedCallOnMax_apply {d : ℕ} (S : Finset (Fin d)) (hS : S.Nonempty)
    (K M : ℝ) (hM : 0 ≤ M) (x : Fin d → ℝ) :
    cappedCallOnMax S hS K M hM x = min M (callOnMaxPayoff S hS K x) := by rfl
/-- Bounded capped call-on-min payoff in `(Fin d → ℝ) →ᵇ ℝ`. -/
def cappedCallOnMin {d : ℕ} (S : Finset (Fin d)) (hS : S.Nonempty) (K M : ℝ) (hM : 0 ≤ M) :
    (Fin d → ℝ) →ᵇ ℝ :=
  cappedNonnegBCF (callOnMinPayoff S hS K)
    (((continuous_finset_inf' S hS).sub continuous_const).max continuous_const)
    (fun _ ↦ le_max_right _ 0) M hM
@[simp, grind =] theorem cappedCallOnMin_apply {d : ℕ} (S : Finset (Fin d)) (hS : S.Nonempty)
    (K M : ℝ) (hM : 0 ≤ M) (x : Fin d → ℝ) :
    cappedCallOnMin S hS K M hM x = min M (callOnMinPayoff S hS K x) := by rfl
/-- Bounded capped put-on-min payoff in `(Fin d → ℝ) →ᵇ ℝ`. -/
def cappedPutOnMin {d : ℕ} (S : Finset (Fin d)) (hS : S.Nonempty) (K M : ℝ) (hM : 0 ≤ M) :
    (Fin d → ℝ) →ᵇ ℝ :=
  cappedNonnegBCF (putOnMinPayoff S hS K)
    ((continuous_const.sub (continuous_finset_inf' S hS)).max continuous_const)
    (fun _ ↦ le_max_right _ 0) M hM
@[simp, grind =] theorem cappedPutOnMin_apply {d : ℕ} (S : Finset (Fin d)) (hS : S.Nonempty)
    (K M : ℝ) (hM : 0 ≤ M) (x : Fin d → ℝ) :
    cappedPutOnMin S hS K M hM x = min M (putOnMinPayoff S hS K x) := by rfl
/-- Bounded capped basket call payoff in `(Fin d → ℝ) →ᵇ ℝ`. -/
def cappedBasketCall {d : ℕ} (S : Finset (Fin d)) (K M : ℝ) (hM : 0 ≤ M) : (Fin d → ℝ) →ᵇ ℝ :=
  cappedNonnegBCF (basketCallPayoff S K) (by unfold basketCallPayoff; fun_prop)
    (fun _ ↦ le_max_right _ 0) M hM
@[simp, grind =] theorem cappedBasketCall_apply {d : ℕ} (S : Finset (Fin d)) (K M : ℝ)
    (hM : 0 ≤ M) (x : Fin d → ℝ) :
    cappedBasketCall S K M hM x = min M (basketCallPayoff S K x) := by rfl
/-- Pointwise ordering between capped call-on-min and capped basket call payoffs. -/
theorem cappedCallOnMin_le_cappedBasketCall {d : ℕ} (S : Finset (Fin d)) (hS : S.Nonempty)
    (K M : ℝ) (hM : 0 ≤ M) : cappedCallOnMin S hS K M hM ≤ cappedBasketCall S K M hM :=
  fun x ↦ min_le_min_left M (callOnMinPayoff_le_basketCallPayoff S hS K x)
/-- Pointwise ordering between capped basket call and capped call-on-max payoffs. -/
theorem cappedBasketCall_le_cappedCallOnMax {d : ℕ} (S : Finset (Fin d)) (hS : S.Nonempty)
    (K M : ℝ) (hM : 0 ≤ M) : cappedBasketCall S K M hM ≤ cappedCallOnMax S hS K M hM :=
  fun x ↦ min_le_min_left M (basketCallPayoff_le_callOnMaxPayoff S hS K x)
/-- Linear coordinate bound `|callOnMaxPayoff S hS K x| ≤ |K| + ∑ j, |x j|`. -/
theorem abs_callOnMaxPayoff_le {d : ℕ} (S : Finset (Fin d)) (hS : S.Nonempty)
    (K : ℝ) (x : Fin d → ℝ) : |callOnMaxPayoff S hS K x| ≤ |K| + ∑ j : Fin d, |x j| := by
  rw [callOnMaxPayoff_apply, abs_of_nonneg (le_max_right _ 0)]
  obtain ⟨j₀, _, hmax⟩ := Finset.exists_mem_eq_sup' hS x
  have hsup : S.sup' hS x ≤ ∑ j : Fin d, |x j| := hmax ▸ (le_abs_self (x j₀)).trans
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ j₀))
  exact max_le (by linarith [neg_le_abs K]) (add_nonneg (abs_nonneg K)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
/-- Linear coordinate bound `|callOnMinPayoff S hS K x| ≤ |K| + ∑ j, |x j|`. -/
theorem abs_callOnMinPayoff_le {d : ℕ} (S : Finset (Fin d)) (hS : S.Nonempty)
    (K : ℝ) (x : Fin d → ℝ) : |callOnMinPayoff S hS K x| ≤ |K| + ∑ j : Fin d, |x j| := by
  have hmax := abs_callOnMaxPayoff_le S hS K x
  rw [callOnMaxPayoff_apply, abs_of_nonneg (le_max_right _ 0)] at hmax
  rw [callOnMinPayoff_apply, abs_of_nonneg (le_max_right _ 0)]
  exact (callOnMinPayoff_le_basketCallPayoff S hS K x).trans
    ((basketCallPayoff_le_callOnMaxPayoff S hS K x).trans hmax)
/-- Linear coordinate bound `|putOnMinPayoff S hS K x| ≤ |K| + ∑ j, |x j|`. -/
theorem abs_putOnMinPayoff_le {d : ℕ} (S : Finset (Fin d)) (hS : S.Nonempty)
    (K : ℝ) (x : Fin d → ℝ) : |putOnMinPayoff S hS K x| ≤ |K| + ∑ j : Fin d, |x j| := by
  rw [putOnMinPayoff_apply, abs_of_nonneg (le_max_right _ 0)]
  obtain ⟨j₀, _, hmin⟩ := Finset.exists_mem_eq_inf' hS x
  have hinf : -S.inf' hS x ≤ ∑ j : Fin d, |x j| := hmin ▸ (neg_le_abs (x j₀)).trans
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ j₀))
  exact max_le (by linarith [le_abs_self K]) (add_nonneg (abs_nonneg K)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
/-- Linear coordinate bound `|basketCallPayoff S K x| ≤ |K| + ∑ j, |x j|`. -/
theorem abs_basketCallPayoff_le {d : ℕ} (S : Finset (Fin d)) (K : ℝ) (x : Fin d → ℝ) :
    |basketCallPayoff S K x| ≤ |K| + ∑ j : Fin d, |x j| := by
  by_cases hS : S.Nonempty
  · have hmax := abs_callOnMaxPayoff_le S hS K x
    rw [callOnMaxPayoff_apply, abs_of_nonneg (le_max_right _ 0)] at hmax
    rw [basketCallPayoff_apply, abs_of_nonneg (le_max_right _ 0)]
    exact (basketCallPayoff_le_callOnMaxPayoff S hS K x).trans hmax
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, basketCallPayoff_apply, Finset.sum_empty,
      zero_div, zero_sub, abs_of_nonneg (le_max_right _ 0)]
    exact max_le (by linarith [neg_le_abs K,
      Finset.sum_nonneg (fun j (_ : j ∈ (Finset.univ : Finset (Fin d))) ↦ abs_nonneg (x j))])
      (add_nonneg (abs_nonneg K) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
private lemma integrable_of_abs_le_sum_eval {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ]
    (h_eval : ∀ j, Integrable (fun x ↦ x j) μ) {g : (Fin d → ℝ) → ℝ} (K : ℝ)
    (hg_cont : Continuous g) (hbound : ∀ x, |g x| ≤ |K| + ∑ j : Fin d, |x j|) :
    Integrable g μ :=
  ((integrable_const |K|).add (integrable_finsetSum Finset.univ fun j _ ↦
    (h_eval j).abs)).mono' hg_cont.aestronglyMeasurable
    (ae_of_all μ fun x ↦ by simpa only [Real.norm_eq_abs, Pi.add_apply] using hbound x)
/-- Integrability of `callOnMaxPayoff` under any finite measure with finite first moments. -/
theorem integrable_callOnMaxPayoff_of_integrable_eval {d : ℕ} (μ : Measure (Fin d → ℝ))
    [IsFiniteMeasure μ] (h_eval : ∀ j, Integrable (fun x ↦ x j) μ)
    (S : Finset (Fin d)) (hS : S.Nonempty) (K : ℝ) : Integrable (callOnMaxPayoff S hS K) μ :=
  integrable_of_abs_le_sum_eval μ h_eval K
    (((continuous_finset_sup' S hS).sub continuous_const).max continuous_const)
    (abs_callOnMaxPayoff_le S hS K)
/-- Integrability of `callOnMinPayoff` under any finite measure with finite first moments. -/
theorem integrable_callOnMinPayoff_of_integrable_eval {d : ℕ} (μ : Measure (Fin d → ℝ))
    [IsFiniteMeasure μ] (h_eval : ∀ j, Integrable (fun x ↦ x j) μ)
    (S : Finset (Fin d)) (hS : S.Nonempty) (K : ℝ) : Integrable (callOnMinPayoff S hS K) μ :=
  integrable_of_abs_le_sum_eval μ h_eval K
    (((continuous_finset_inf' S hS).sub continuous_const).max continuous_const)
    (abs_callOnMinPayoff_le S hS K)
/-- Integrability of `putOnMinPayoff` under any finite measure with finite first moments. -/
theorem integrable_putOnMinPayoff_of_integrable_eval {d : ℕ} (μ : Measure (Fin d → ℝ))
    [IsFiniteMeasure μ] (h_eval : ∀ j, Integrable (fun x ↦ x j) μ)
    (S : Finset (Fin d)) (hS : S.Nonempty) (K : ℝ) : Integrable (putOnMinPayoff S hS K) μ :=
  integrable_of_abs_le_sum_eval μ h_eval K
    ((continuous_const.sub (continuous_finset_inf' S hS)).max continuous_const)
    (abs_putOnMinPayoff_le S hS K)
/-- Integrability of `basketCallPayoff` under any finite measure with finite first moments. -/
theorem integrable_basketCallPayoff_of_integrable_eval {d : ℕ} (μ : Measure (Fin d → ℝ))
    [IsFiniteMeasure μ] (h_eval : ∀ j, Integrable (fun x ↦ x j) μ)
    (S : Finset (Fin d)) (K : ℝ) : Integrable (basketCallPayoff S K) μ :=
  integrable_of_abs_le_sum_eval μ h_eval K (by unfold basketCallPayoff; fun_prop)
    (abs_basketCallPayoff_le S K)
/-- Cap-removal convergence for any nonnegative continuous `μ`-integrable payoff. -/
theorem tendsto_integral_cappedNonnegBCF {d : ℕ} (μ : Measure (Fin d → ℝ))
    (g : (Fin d → ℝ) → ℝ) (hg_cont : Continuous g) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_int : Integrable g μ) :
    Tendsto (fun M : ℕ ↦
      ∫ x, cappedNonnegBCF g hg_cont hg_nonneg (M : ℝ) (Nat.cast_nonneg M) x ∂μ)
      atTop (𝓝 (∫ x, g x ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence g
    (fun M ↦ (cappedNonnegBCF g hg_cont hg_nonneg (M : ℝ)
      (Nat.cast_nonneg M)).continuous.aestronglyMeasurable)
    hg_int (fun M ↦ ae_of_all μ fun x ↦ ?_) (ae_of_all μ fun x ↦ ?_)
  · rw [cappedNonnegBCF_apply, Real.norm_of_nonneg (le_min (Nat.cast_nonneg M) (hg_nonneg x))]
    exact min_le_right _ _
  · obtain ⟨N, hN⟩ := exists_nat_ge (g x)
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun M hM ↦ ?_⟩)
    dsimp only; rw [cappedNonnegBCF_apply, min_eq_right (hN.trans (Nat.cast_le.mpr hM))]
/-- Cap-removal convergence for `cappedCallOnMax` under finite coordinate first moments. -/
theorem tendsto_integral_cappedCallOnMax {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ]
    (h_eval : ∀ j, Integrable (fun x ↦ x j) μ) (S : Finset (Fin d)) (hS : S.Nonempty) (K : ℝ) :
    Tendsto (fun M : ℕ ↦ ∫ x, cappedCallOnMax S hS K (M : ℝ) (Nat.cast_nonneg M) x ∂μ)
      atTop (𝓝 (∫ x, callOnMaxPayoff S hS K x ∂μ)) :=
  tendsto_integral_cappedNonnegBCF μ (callOnMaxPayoff S hS K)
    (((continuous_finset_sup' S hS).sub continuous_const).max continuous_const)
    (fun _ ↦ le_max_right _ 0) (integrable_callOnMaxPayoff_of_integrable_eval μ h_eval S hS K)
/-- Cap-removal convergence for `cappedCallOnMin` under finite coordinate first moments. -/
theorem tendsto_integral_cappedCallOnMin {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ]
    (h_eval : ∀ j, Integrable (fun x ↦ x j) μ) (S : Finset (Fin d)) (hS : S.Nonempty) (K : ℝ) :
    Tendsto (fun M : ℕ ↦ ∫ x, cappedCallOnMin S hS K (M : ℝ) (Nat.cast_nonneg M) x ∂μ)
      atTop (𝓝 (∫ x, callOnMinPayoff S hS K x ∂μ)) :=
  tendsto_integral_cappedNonnegBCF μ (callOnMinPayoff S hS K)
    (((continuous_finset_inf' S hS).sub continuous_const).max continuous_const)
    (fun _ ↦ le_max_right _ 0) (integrable_callOnMinPayoff_of_integrable_eval μ h_eval S hS K)
/-- Cap-removal convergence for `cappedPutOnMin` under finite coordinate first moments. -/
theorem tendsto_integral_cappedPutOnMin {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ]
    (h_eval : ∀ j, Integrable (fun x ↦ x j) μ) (S : Finset (Fin d)) (hS : S.Nonempty) (K : ℝ) :
    Tendsto (fun M : ℕ ↦ ∫ x, cappedPutOnMin S hS K (M : ℝ) (Nat.cast_nonneg M) x ∂μ)
      atTop (𝓝 (∫ x, putOnMinPayoff S hS K x ∂μ)) :=
  tendsto_integral_cappedNonnegBCF μ (putOnMinPayoff S hS K)
    ((continuous_const.sub (continuous_finset_inf' S hS)).max continuous_const)
    (fun _ ↦ le_max_right _ 0) (integrable_putOnMinPayoff_of_integrable_eval μ h_eval S hS K)
/-- Cap-removal convergence for `cappedBasketCall` under finite coordinate first moments. -/
theorem tendsto_integral_cappedBasketCall {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ]
    (h_eval : ∀ j, Integrable (fun x ↦ x j) μ) (S : Finset (Fin d)) (K : ℝ) :
    Tendsto (fun M : ℕ ↦ ∫ x, cappedBasketCall S K (M : ℝ) (Nat.cast_nonneg M) x ∂μ)
      atTop (𝓝 (∫ x, basketCallPayoff S K x ∂μ)) :=
  tendsto_integral_cappedNonnegBCF μ (basketCallPayoff S K) (by unfold basketCallPayoff; fun_prop)
    (fun _ ↦ le_max_right _ 0) (integrable_basketCallPayoff_of_integrable_eval μ h_eval S K)

/-! ### Nested Information Monotonicity and Reference-Model Lower Bound -/

/-- Adding traded multi-asset options shrinks `consistentMeasures` along `e : ι₁ ↪ ι₂`. -/
theorem consistentMeasures_anti_of_embed {d : ℕ} {ι₁ ι₂ : Type*} (e : ι₁ ↪ ι₂)
    (ν : Fin d → Measure ℝ) (φ : ι₂ → (Fin d → ℝ) →ᵇ ℝ) (p : ι₂ → ℝ) :
    consistentMeasures ν φ p ⊆ consistentMeasures ν (φ ∘ e) (p ∘ e) :=
  fun _ ⟨hprob, hmarg, hint⟩ ↦ ⟨hprob, hmarg, fun i ↦ hint (e i)⟩
/-- Any consistent reference measure `μ_ref` lower-bounds `superhedgingPrice ν φ p f`. -/
theorem reference_le_superhedgingPrice {d : ℕ} {ι : Type*} [Fintype ι] (hd : 0 < d)
    (ν : Fin d → Measure ℝ) (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (p : ι → ℝ)
    (f : (Fin d → ℝ) →ᵇ ℝ) (μ_ref : Measure (Fin d → ℝ)) (hμ : μ_ref ∈ consistentMeasures ν φ p) :
    ∫ x, f x ∂μ_ref ≤ superhedgingPrice ν φ p f := by
  rw [superhedgingPrice_def]
  exact le_csInf ((superhedgingStrategies_nonempty hd φ f).image _) fun _ ⟨⟨_, _⟩, hsb, h⟩ ↦
    h ▸ integral_le_strategyCost_of_mem_consistentMeasures hμ hsb
/-- Adding traded multi-asset options lowers `superhedgingPrice` along `e : ι₁ ↪ ι₂`. -/
theorem superhedgingPrice_anti_of_embed {d : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (hd : 0 < d) (e : ι₁ ↪ ι₂) (ν : Fin d → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (φ : ι₂ → (Fin d → ℝ) →ᵇ ℝ) (p : ι₂ → ℝ)
    (hNA : ¬ ExistsUniformStrongArbitrage ν φ p) (f : (Fin d → ℝ) →ᵇ ℝ) :
    superhedgingPrice ν φ p f ≤ superhedgingPrice ν (φ ∘ e) (p ∘ e) f := by
  obtain ⟨μ, hμ, _, heq⟩ := exists_mem_consistentMeasures_integral_eq_superhedgingPrice hd hNA f
  exact heq.trans_le (reference_le_superhedgingPrice hd ν (φ ∘ e) (p ∘ e) f μ
    (consistentMeasures_anti_of_embed e ν φ p hμ))
/-- Subset monotonicity of `superhedgingPrice` over finite option sets `I₁ ⊆ I₂`. -/
theorem superhedgingPrice_anti_of_subset {d : ℕ} {α : Type*} (hd : 0 < d) {I₁ I₂ : Finset α}
    (hsub : I₁ ⊆ I₂) (ν : Fin d → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (φ : α → (Fin d → ℝ) →ᵇ ℝ) (p : α → ℝ)
    (hNA : ¬ ExistsUniformStrongArbitrage ν (fun i : ↥I₂ ↦ φ i.1) (fun i : ↥I₂ ↦ p i.1))
    (f : (Fin d → ℝ) →ᵇ ℝ) :
    superhedgingPrice ν (fun i : ↥I₂ ↦ φ i.1) (fun i : ↥I₂ ↦ p i.1) f ≤
      superhedgingPrice ν (fun i : ↥I₁ ↦ φ i.1) (fun i : ↥I₁ ↦ p i.1) f :=
  superhedgingPrice_anti_of_embed hd ⟨fun x ↦ ⟨x.1, hsub x.2⟩, fun _ _ h ↦ Subtype.ext
    (Subtype.mk.inj h)⟩ ν (fun i : ↥I₂ ↦ φ i.1) (fun i : ↥I₂ ↦ p i.1) hNA f
/-- For `∅ : Finset α`, `superhedgingPrice` equals the `Empty`-indexed base bound. -/
theorem superhedgingPrice_empty_finset_eq {d : ℕ} {α : Type*} (ν : Fin d → Measure ℝ)
    (φ : α → (Fin d → ℝ) →ᵇ ℝ) (p : α → ℝ) (f : (Fin d → ℝ) →ᵇ ℝ) :
    superhedgingPrice ν (fun i : ↥(∅ : Finset α) ↦ φ i.1) (fun i : ↥(∅ : Finset α) ↦ p i.1) f =
      superhedgingPrice ν (Empty.elim : Empty → (Fin d → ℝ) →ᵇ ℝ) Empty.elim f := by
  rw [superhedgingPrice_def, superhedgingPrice_def]; congr 1; ext c
  simp only [Set.mem_image, Prod.exists, mem_superhedgingStrategies_iff, strategyPayoff_apply,
    strategyCost_def, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  exact ⟨fun ⟨ψ, _, h, hc⟩ ↦ ⟨ψ, Empty.elim, h, hc⟩,
    fun ⟨ψ, _, h, hc⟩ ↦ ⟨ψ, fun i ↦ (Finset.notMem_empty i.1 i.2).elim, h, hc⟩⟩
/-- Existence of a consistent pricing measure rules out uniform strong arbitrage. -/
theorem noArbitrage_of_mem_consistentMeasures {d : ℕ} {ι : Type*} [Fintype ι]
    {ν : Fin d → Measure ℝ} {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ} {μ : Measure (Fin d → ℝ)}
    (hμ : μ ∈ consistentMeasures ν φ p) : ¬ ExistsUniformStrongArbitrage ν φ p := by
  rintro ⟨ψ, b, ε, hε, hsuper, hcost⟩; have _ : IsProbabilityMeasure μ := hμ.1
  have hle := integral_le_strategyCost_of_mem_consistentMeasures hμ hsuper
  have hint : ∫ x, BoundedContinuousFunction.const (Fin d → ℝ) ε x ∂μ = ε := by simp
  linarith
/-- One-dimensional marginal family induced by a reference measure `μ_ref` on `Fin d → ℝ`. -/
def benchmarkMarginals {d : ℕ} (μ_ref : Measure (Fin d → ℝ)) : Fin d → Measure ℝ :=
  fun j ↦ μ_ref.map (Function.eval j)
@[simp] theorem benchmarkMarginals_apply {d : ℕ} (μ_ref : Measure (Fin d → ℝ)) (j : Fin d) :
    benchmarkMarginals μ_ref j = μ_ref.map (Function.eval j) := by rfl
/-- Each marginal induced by a probability measure `μ_ref` is a probability measure. -/
instance instIsProbabilityMeasureBenchmarkMarginals {d : ℕ} (μ_ref : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ_ref] (j : Fin d) : IsProbabilityMeasure (benchmarkMarginals μ_ref j) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply j).aemeasurable).mpr inferInstance
/-- Any probability measure `μ_ref` belongs to the consistent set of its generated market. -/
theorem mem_consistentMeasures_benchmarkMarginals {d : ℕ} {ι : Type*}
    (μ_ref : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ_ref] (φ : ι → (Fin d → ℝ) →ᵇ ℝ) :
    μ_ref ∈ consistentMeasures (benchmarkMarginals μ_ref) φ (fun i ↦ ∫ x, φ i x ∂μ_ref) :=
  ⟨inferInstance, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-! ### Unbounded Model-Free Bounds and Integrable Semi-Static Superhedging -/

/-- Consistent pricing measures for general integrable payoffs `φ : ι → (Fin d → ℝ) → ℝ` with
prescribed marginals `ν` and prices `p`. -/
@[expose]
def integrableConsistentMeasures {d : ℕ} {ι : Type*} (ν : Fin d → Measure ℝ)
    (φ : ι → (Fin d → ℝ) → ℝ) (p : ι → ℝ) : Set (Measure (Fin d → ℝ)) :=
  {μ | IsProbabilityMeasure μ ∧ (∀ j, μ.map (Function.eval j) = ν j) ∧
    (∀ i, Integrable (φ i) μ) ∧ ∀ i, ∫ x, φ i x ∂μ = p i}
/-- Membership characterization for `integrableConsistentMeasures`. -/
@[simp, grind =]
theorem mem_integrableConsistentMeasures_iff {d : ℕ} {ι : Type*} (ν : Fin d → Measure ℝ)
    (φ : ι → (Fin d → ℝ) → ℝ) (p : ι → ℝ) (μ : Measure (Fin d → ℝ)) :
    μ ∈ integrableConsistentMeasures ν φ p ↔
      IsProbabilityMeasure μ ∧ (∀ j, μ.map (Function.eval j) = ν j) ∧
        (∀ i, Integrable (φ i) μ) ∧ ∀ i, ∫ x, φ i x ∂μ = p i := by rfl
/-- Adding traded integrable options shrinks `integrableConsistentMeasures` along `e : ι₁ ↪ ι₂`. -/
theorem integrableConsistentMeasures_anti_of_embed {d : ℕ} {ι₁ ι₂ : Type*} (e : ι₁ ↪ ι₂)
    (ν : Fin d → Measure ℝ) (φ : ι₂ → (Fin d → ℝ) → ℝ) (p : ι₂ → ℝ) :
    integrableConsistentMeasures ν φ p ⊆ integrableConsistentMeasures ν (φ ∘ e) (p ∘ e) :=
  fun _ ⟨hprob, hmarg, hint, hprice⟩ ↦ ⟨hprob, hmarg, fun i ↦ hint (e i), fun i ↦ hprice (e i)⟩
/-- Any probability measure `μ_ref` belongs to `integrableConsistentMeasures` of its generated
market for `μ_ref`-integrable payoffs `φ`. -/
theorem mem_integrableConsistentMeasures_benchmarkMarginals {d : ℕ} {ι : Type*}
    (μ_ref : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ_ref] (φ : ι → (Fin d → ℝ) → ℝ)
    (hφ : ∀ i, Integrable (φ i) μ_ref) :
    μ_ref ∈ integrableConsistentMeasures (benchmarkMarginals μ_ref) φ
      (fun i ↦ ∫ x, φ i x ∂μ_ref) :=
  ⟨inferInstance, fun _ ↦ rfl, hφ, fun _ ↦ rfl⟩
/-- Model-free upper bound `sup_{μ ∈ Q_int, f ∈ L¹(μ)} ∫ f dμ` for an unbounded payoff `f`. -/
def unboundedModelFreeBound {d : ℕ} {ι : Type*} (ν : Fin d → Measure ℝ)
    (φ : ι → (Fin d → ℝ) → ℝ) (p : ι → ℝ) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  sSup ((fun μ ↦ ∫ x, f x ∂μ) '' {μ ∈ integrableConsistentMeasures ν φ p | Integrable f μ})
/-- Pointwise payoff of an unbounded semi-static strategy `(ψ, b)`. -/
def unboundedStrategyPayoff {d : ℕ} {ι : Type*} [Fintype ι]
    (φ : ι → (Fin d → ℝ) → ℝ) (ψ : Fin d → ℝ → ℝ) (b : ι → ℝ) (x : Fin d → ℝ) : ℝ :=
  (∑ j : Fin d, ψ j (x j)) + ∑ i : ι, b i * φ i x
/-- Pointwise evaluation of `unboundedStrategyPayoff`. -/
@[simp, grind =]
theorem unboundedStrategyPayoff_apply {d : ℕ} {ι : Type*} [Fintype ι]
    (φ : ι → (Fin d → ℝ) → ℝ) (ψ : Fin d → ℝ → ℝ) (b : ι → ℝ) (x : Fin d → ℝ) :
    unboundedStrategyPayoff φ ψ b x = (∑ j : Fin d, ψ j (x j)) + ∑ i : ι, b i * φ i x := by rfl
/-- Initial cost of an unbounded semi-static strategy `(ψ, b)` under `ν` and `p`. -/
def unboundedStrategyCost {d : ℕ} {ι : Type*} [Fintype ι]
    (ν : Fin d → Measure ℝ) (p : ι → ℝ) (ψ : Fin d → ℝ → ℝ) (b : ι → ℝ) : ℝ :=
  (∑ j : Fin d, ∫ y, ψ j y ∂(ν j)) + ∑ i : ι, b i * p i
/-- Semi-static superhedging strategies `(ψ, b)` with continuous `L¹(ν)` single-asset legs. -/
@[expose]
def integrableSuperhedgingStrategies {d : ℕ} {ι : Type*} [Fintype ι]
    (ν : Fin d → Measure ℝ) (φ : ι → (Fin d → ℝ) → ℝ) (f : (Fin d → ℝ) → ℝ) :
    Set ((Fin d → ℝ → ℝ) × (ι → ℝ)) :=
  {sb | (∀ j, Continuous (sb.1 j)) ∧ (∀ j, Integrable (sb.1 j) (ν j)) ∧
    ∀ x, f x ≤ unboundedStrategyPayoff φ sb.1 sb.2 x}
/-- Membership characterization for `integrableSuperhedgingStrategies`. -/
@[simp, grind =]
theorem mem_integrableSuperhedgingStrategies_iff {d : ℕ} {ι : Type*} [Fintype ι]
    (ν : Fin d → Measure ℝ) (φ : ι → (Fin d → ℝ) → ℝ) (f : (Fin d → ℝ) → ℝ)
    (sb : (Fin d → ℝ → ℝ) × (ι → ℝ)) :
    sb ∈ integrableSuperhedgingStrategies ν φ f ↔
      (∀ j, Continuous (sb.1 j)) ∧ (∀ j, Integrable (sb.1 j) (ν j)) ∧
        ∀ x, f x ≤ unboundedStrategyPayoff φ sb.1 sb.2 x := by rfl
/-- Superhedging price over semi-static strategies with continuous `L¹(ν)` single-asset legs. -/
def integrableSuperhedgingPrice {d : ℕ} {ι : Type*} [Fintype ι]
    (ν : Fin d → Measure ℝ) (φ : ι → (Fin d → ℝ) → ℝ) (p : ι → ℝ)
    (f : (Fin d → ℝ) → ℝ) : ℝ :=
  sInf ((fun sb ↦ unboundedStrategyCost ν p sb.1 sb.2) ''
    integrableSuperhedgingStrategies ν φ f)
private lemma integrable_coord_of_map {d : ℕ} {μ : Measure (Fin d → ℝ)} {ν : Fin d → Measure ℝ}
    (hmarg : ∀ j, μ.map (Function.eval j) = ν j) {g : Fin d → ℝ → ℝ}
    (hg : ∀ j, Integrable (g j) (ν j)) (j : Fin d) : Integrable (fun x ↦ g j (x j)) μ := by
  have hj := hg j; rw [← hmarg j] at hj
  exact (integrable_map_measure hj.aestronglyMeasurable
    (measurable_pi_apply j).aemeasurable).mp hj
private lemma integrable_unboundedStrategyPayoff_of_mem {d : ℕ} {ι : Type*} [Fintype ι]
    {ν : Fin d → Measure ℝ} {φ : ι → (Fin d → ℝ) → ℝ} {p : ι → ℝ}
    {μ : Measure (Fin d → ℝ)} (hμ : μ ∈ integrableConsistentMeasures ν φ p)
    {ψ : Fin d → ℝ → ℝ} (hint_ψ : ∀ j, Integrable (ψ j) (ν j)) (b : ι → ℝ) :
    Integrable (unboundedStrategyPayoff φ ψ b) μ :=
  (integrable_finsetSum Finset.univ fun j _ ↦ integrable_coord_of_map hμ.2.1 hint_ψ j).add
    (integrable_finsetSum Finset.univ fun i _ ↦ (hμ.2.2.1 i).const_mul (b i))
private lemma integral_unboundedStrategyPayoff_of_mem {d : ℕ} {ι : Type*} [Fintype ι]
    {ν : Fin d → Measure ℝ} {φ : ι → (Fin d → ℝ) → ℝ} {p : ι → ℝ}
    {μ : Measure (Fin d → ℝ)} (hμ : μ ∈ integrableConsistentMeasures ν φ p)
    {ψ : Fin d → ℝ → ℝ} (hcont : ∀ j, Continuous (ψ j))
    (hint_ψ : ∀ j, Integrable (ψ j) (ν j)) (b : ι → ℝ) :
    ∫ x, unboundedStrategyPayoff φ ψ b x ∂μ = unboundedStrategyCost ν p ψ b := by
  have h1 := integrable_coord_of_map hμ.2.1 hint_ψ
  have h2 : ∀ i, Integrable (fun x ↦ b i * φ i x) μ := fun i ↦ (hμ.2.2.1 i).const_mul (b i)
  change ∫ x, (∑ j : Fin d, ψ j (x j)) + (∑ i : ι, b i * φ i x) ∂μ = _
  rw [integral_add (integrable_finsetSum Finset.univ fun j _ ↦ h1 j)
    (integrable_finsetSum Finset.univ fun i _ ↦ h2 i),
    integral_finsetSum Finset.univ fun j _ ↦ h1 j,
    integral_finsetSum Finset.univ fun i _ ↦ h2 i, unboundedStrategyCost]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hμ.2.1 j, integral_map (measurable_pi_apply j).aemeasurable
      (hcont j).aestronglyMeasurable]
  · refine Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, hμ.2.2.2 i]
/-- Weak duality inequality for unbounded payoffs: for any consistent measure `μ` making `f`
integrable and any integrable superhedging strategy `(ψ, b)`, `∫ f dμ ≤ cost(ψ, b)`. -/
theorem integral_le_unboundedStrategyCost_of_mem {d : ℕ} {ι : Type*} [Fintype ι]
    {ν : Fin d → Measure ℝ} {φ : ι → (Fin d → ℝ) → ℝ} {p : ι → ℝ} {f : (Fin d → ℝ) → ℝ}
    {μ : Measure (Fin d → ℝ)} (hμ : μ ∈ integrableConsistentMeasures ν φ p)
    (hf : Integrable f μ) {ψ : Fin d → ℝ → ℝ} {b : ι → ℝ}
    (hsb : (ψ, b) ∈ integrableSuperhedgingStrategies ν φ f) :
    ∫ x, f x ∂μ ≤ unboundedStrategyCost ν p ψ b := by
  rw [← integral_unboundedStrategyPayoff_of_mem hμ hsb.1 hsb.2.1 b]
  exact integral_mono hf (integrable_unboundedStrategyPayoff_of_mem hμ hsb.2.1 b) hsb.2.2
/-- Weak duality upper bound against a single integrable superhedging strategy. -/
theorem unboundedModelFreeBound_le_unboundedStrategyCost {d : ℕ} {ι : Type*} [Fintype ι]
    {ν : Fin d → Measure ℝ} {φ : ι → (Fin d → ℝ) → ℝ} {p : ι → ℝ} {f : (Fin d → ℝ) → ℝ}
    (h_ne : {μ ∈ integrableConsistentMeasures ν φ p | Integrable f μ}.Nonempty)
    {ψ : Fin d → ℝ → ℝ} {b : ι → ℝ}
    (hsb : (ψ, b) ∈ integrableSuperhedgingStrategies ν φ f) :
    unboundedModelFreeBound ν φ p f ≤ unboundedStrategyCost ν p ψ b :=
  csSup_le (h_ne.image _) fun _ ⟨_, ⟨hμ, hf⟩, h⟩ ↦
    h ▸ integral_le_unboundedStrategyCost_of_mem hμ hf hsb
/-- **Weak duality** between `unboundedModelFreeBound` and `integrableSuperhedgingPrice`. -/
theorem unboundedModelFreeBound_le_integrableSuperhedgingPrice {d : ℕ} {ι : Type*} [Fintype ι]
    {ν : Fin d → Measure ℝ} {φ : ι → (Fin d → ℝ) → ℝ} {p : ι → ℝ} {f : (Fin d → ℝ) → ℝ}
    (h_ne_meas : {μ ∈ integrableConsistentMeasures ν φ p | Integrable f μ}.Nonempty)
    (h_ne_strat : (integrableSuperhedgingStrategies ν φ f).Nonempty) :
    unboundedModelFreeBound ν φ p f ≤ integrableSuperhedgingPrice ν φ p f :=
  le_csInf (h_ne_strat.image _) fun _ ⟨⟨_, _⟩, hsb, h⟩ ↦
    h ▸ unboundedModelFreeBound_le_unboundedStrategyCost h_ne_meas hsb
/-- Nonemptiness of `integrableSuperhedgingStrategies` from a continuous `L¹(ν)` dominance bound. -/
theorem integrableSuperhedgingStrategies_nonempty_of_bound {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 0 < d) {ν : Fin d → Measure ℝ} [∀ j, IsFiniteMeasure (ν j)]
    (φ : ι → (Fin d → ℝ) → ℝ) {f : (Fin d → ℝ) → ℝ} {C : ℝ} {g : Fin d → ℝ → ℝ}
    (hg_cont : ∀ j, Continuous (g j)) (hg_int : ∀ j, Integrable (g j) (ν j))
    (hf_bound : ∀ x, |f x| ≤ C + ∑ j, g j (x j)) :
    (integrableSuperhedgingStrategies ν φ f).Nonempty := by
  refine ⟨(fun j t ↦ if j = ⟨0, hd⟩ then C + g j t else g j t, 0),
    fun j ↦ by dsimp only; split_ifs; exacts [continuous_const.add (hg_cont j), hg_cont j],
    fun j ↦ by dsimp only; split_ifs; exacts [(integrable_const C).add (hg_int j), hg_int j],
    fun x ↦ ?_⟩
  simp only [unboundedStrategyPayoff_apply, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero]
  have hsum : (∑ j : Fin d, if j = ⟨0, hd⟩ then C + g j (x j) else g j (x j)) =
      C + ∑ j : Fin d, g j (x j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hd⟩),
      ← Finset.add_sum_erase _ (fun j ↦ g j (x j)) (Finset.mem_univ ⟨0, hd⟩)]
    simp only [↓reduceIte, add_assoc]
    congr 2; exact Finset.sum_congr rfl fun j hj ↦ ite_eq_right_iff.mpr fun h ↦
      absurd h (Finset.mem_erase.mp hj).1
  rw [hsum]; exact (le_abs_self (f x)).trans (hf_bound x)
/-- If `f` is `AEStronglyMeasurable` under `μ ∈ integrableConsistentMeasures ν φ p` and
`|f x| ≤ C + ∑ j, g j (x j)` with `g j ∈ L¹(ν j)`, then `f` is `μ`-integrable. -/
theorem integrable_of_abs_le_sum_of_mem_integrableConsistentMeasures {d : ℕ} {ι : Type*}
    {ν : Fin d → Measure ℝ} {φ : ι → (Fin d → ℝ) → ℝ} {p : ι → ℝ} {f : (Fin d → ℝ) → ℝ}
    {μ : Measure (Fin d → ℝ)} (hμ : μ ∈ integrableConsistentMeasures ν φ p)
    (hf_meas : AEStronglyMeasurable f μ) {C : ℝ} {g : Fin d → ℝ → ℝ}
    (hg_int : ∀ j, Integrable (g j) (ν j)) (hf_bound : ∀ x, |f x| ≤ C + ∑ j, g j (x j)) :
    Integrable f μ := by
  have _ : IsProbabilityMeasure μ := hμ.1
  exact ((integrable_const C).add (integrable_finsetSum Finset.univ fun j _ ↦
    integrable_coord_of_map hμ.2.1 hg_int j)).mono' hf_meas
    (ae_of_all μ fun x ↦ by simpa only [Real.norm_eq_abs, Pi.add_apply] using hf_bound x)
/-- `BddAbove` for `unboundedModelFreeBound` when `|f x| ≤ C + ∑ j, g j (x j)` with
`g j ∈ L¹(ν j)`. -/
theorem bddAbove_unboundedModelFreeBound_of_bound {d : ℕ} {ι : Type*}
    (ν : Fin d → Measure ℝ) (φ : ι → (Fin d → ℝ) → ℝ) (p : ι → ℝ) (f : (Fin d → ℝ) → ℝ)
    {C : ℝ} {g : Fin d → ℝ → ℝ} (hg_int : ∀ j, Integrable (g j) (ν j))
    (hf_bound : ∀ x, |f x| ≤ C + ∑ j, g j (x j)) :
    BddAbove ((fun μ ↦ ∫ x, f x ∂μ) ''
      {μ ∈ integrableConsistentMeasures ν φ p | Integrable f μ}) := by
  refine ⟨C + ∑ j : Fin d, ∫ y, g j y ∂(ν j), ?_⟩
  rintro _ ⟨μ, ⟨hμ, hf⟩, rfl⟩
  have _ : IsProbabilityMeasure μ := hμ.1
  have hcoord := integrable_coord_of_map hμ.2.1 hg_int
  calc ∫ x, f x ∂μ ≤ ∫ x, (C + ∑ j, g j (x j)) ∂μ := integral_mono hf
        ((integrable_const C).add (integrable_finsetSum Finset.univ fun j _ ↦ hcoord j))
        fun x ↦ (le_abs_self (f x)).trans (hf_bound x)
    _ = C + ∑ j : Fin d, ∫ y, g j y ∂(ν j) := by
      rw [integral_add (integrable_const C) (integrable_finsetSum Finset.univ fun j _ ↦ hcoord j),
        integral_const, smul_eq_mul, MeasureTheory.measureReal_def, measure_univ,
        ENNReal.toReal_one, one_mul, integral_finsetSum Finset.univ fun j _ ↦ hcoord j]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj := hg_int j; rw [← hμ.2.1 j] at hj ⊢
      exact (integral_map (φ := Function.eval j) (measurable_pi_apply j).aemeasurable
        hj.aestronglyMeasurable).symm
/-- Consistent reference measure with integrable `f` lower-bounds `unboundedModelFreeBound`. -/
theorem reference_le_unboundedModelFreeBound {d : ℕ} {ι : Type*} (ν : Fin d → Measure ℝ)
    (φ : ι → (Fin d → ℝ) → ℝ) (p : ι → ℝ) (f : (Fin d → ℝ) → ℝ)
    (μ_ref : Measure (Fin d → ℝ)) (hμ : μ_ref ∈ integrableConsistentMeasures ν φ p)
    (hf : Integrable f μ_ref)
    (hbdd : BddAbove ((fun μ ↦ ∫ x, f x ∂μ) ''
      {μ ∈ integrableConsistentMeasures ν φ p | Integrable f μ})) :
    ∫ x, f x ∂μ_ref ≤ unboundedModelFreeBound ν φ p f :=
  le_csSup hbdd ⟨μ_ref, ⟨hμ, hf⟩, rfl⟩
/-- Reference lower bound for `unboundedModelFreeBound` under a coordinate `L¹(ν)` bound. -/
theorem reference_le_unboundedModelFreeBound_of_bound {d : ℕ} {ι : Type*} (ν : Fin d → Measure ℝ)
    (φ : ι → (Fin d → ℝ) → ℝ) (p : ι → ℝ) (f : (Fin d → ℝ) → ℝ)
    (μ_ref : Measure (Fin d → ℝ)) (hμ : μ_ref ∈ integrableConsistentMeasures ν φ p)
    (hf : Integrable f μ_ref) {C : ℝ} {g : Fin d → ℝ → ℝ}
    (hg_int : ∀ j, Integrable (g j) (ν j)) (hf_bound : ∀ x, |f x| ≤ C + ∑ j, g j (x j)) :
    ∫ x, f x ∂μ_ref ≤ unboundedModelFreeBound ν φ p f :=
  reference_le_unboundedModelFreeBound ν φ p f μ_ref hμ hf
    (bddAbove_unboundedModelFreeBound_of_bound ν φ p f hg_int hf_bound)
/-- Adding traded integrable options lowers `unboundedModelFreeBound` along `e : ι₁ ↪ ι₂`. -/
theorem unboundedModelFreeBound_anti_of_embed {d : ℕ} {ι₁ ι₂ : Type*} (e : ι₁ ↪ ι₂)
    (ν : Fin d → Measure ℝ) (φ : ι₂ → (Fin d → ℝ) → ℝ) (p : ι₂ → ℝ) (f : (Fin d → ℝ) → ℝ)
    (h_ne : {μ ∈ integrableConsistentMeasures ν φ p | Integrable f μ}.Nonempty)
    (h_bdd : BddAbove ((fun μ ↦ ∫ x, f x ∂μ) ''
      {μ ∈ integrableConsistentMeasures ν (φ ∘ e) (p ∘ e) | Integrable f μ})) :
    unboundedModelFreeBound ν φ p f ≤ unboundedModelFreeBound ν (φ ∘ e) (p ∘ e) f :=
  csSup_le_csSup h_bdd (h_ne.image _) fun _ ⟨μ, ⟨hμ, hf⟩, h⟩ ↦
    ⟨μ, ⟨integrableConsistentMeasures_anti_of_embed e ν φ p hμ, hf⟩, h⟩
/-- Subset anti-monotonicity of `unboundedModelFreeBound` over finite option sets `I₁ ⊆ I₂`. -/
theorem unboundedModelFreeBound_anti_of_subset {d : ℕ} {α : Type*} {I₁ I₂ : Finset α}
    (hsub : I₁ ⊆ I₂) (ν : Fin d → Measure ℝ) (φ : α → (Fin d → ℝ) → ℝ) (p : α → ℝ)
    (f : (Fin d → ℝ) → ℝ)
    (h_ne : {μ ∈ integrableConsistentMeasures ν (fun i : ↥I₂ ↦ φ i.1)
      (fun i : ↥I₂ ↦ p i.1) | Integrable f μ}.Nonempty)
    (h_bdd : BddAbove ((fun μ ↦ ∫ x, f x ∂μ) '' {μ ∈ integrableConsistentMeasures ν
      (fun i : ↥I₁ ↦ φ i.1) (fun i : ↥I₁ ↦ p i.1) | Integrable f μ})) :
    unboundedModelFreeBound ν (fun i : ↥I₂ ↦ φ i.1) (fun i : ↥I₂ ↦ p i.1) f ≤
      unboundedModelFreeBound ν (fun i : ↥I₁ ↦ φ i.1) (fun i : ↥I₁ ↦ p i.1) f :=
  unboundedModelFreeBound_anti_of_embed ⟨fun x ↦ ⟨x.1, hsub x.2⟩, fun _ _ h ↦ Subtype.ext
    (Subtype.mk.inj h)⟩ ν (fun i : ↥I₂ ↦ φ i.1) (fun i : ↥I₂ ↦ p i.1) f h_ne h_bdd
/-- Subset anti-monotonicity of `unboundedModelFreeBound` from a consistent reference measure. -/
theorem unboundedModelFreeBound_anti_of_subset_of_bound {d : ℕ} {α : Type*} {I₁ I₂ : Finset α}
    (hsub : I₁ ⊆ I₂) (ν : Fin d → Measure ℝ) (φ : α → (Fin d → ℝ) → ℝ) (p : α → ℝ)
    (f : (Fin d → ℝ) → ℝ) (μ_ref : Measure (Fin d → ℝ))
    (hμ : μ_ref ∈ integrableConsistentMeasures ν (fun i : ↥I₂ ↦ φ i.1) (fun i : ↥I₂ ↦ p i.1))
    (hf_int : Integrable f μ_ref) {C : ℝ} {g : Fin d → ℝ → ℝ}
    (hg_int : ∀ j, Integrable (g j) (ν j)) (hf_bound : ∀ x, |f x| ≤ C + ∑ j, g j (x j)) :
    unboundedModelFreeBound ν (fun i : ↥I₂ ↦ φ i.1) (fun i : ↥I₂ ↦ p i.1) f ≤
      unboundedModelFreeBound ν (fun i : ↥I₁ ↦ φ i.1) (fun i : ↥I₁ ↦ p i.1) f :=
  unboundedModelFreeBound_anti_of_subset hsub ν φ p f ⟨μ_ref, hμ, hf_int⟩
    (bddAbove_unboundedModelFreeBound_of_bound ν _ _ f hg_int hf_bound)
/-- For `∅ : Finset α`, `unboundedModelFreeBound` equals the `Empty`-indexed base bound. -/
theorem unboundedModelFreeBound_empty_finset_eq {d : ℕ} {α : Type*} (ν : Fin d → Measure ℝ)
    (φ : α → (Fin d → ℝ) → ℝ) (p : α → ℝ) (f : (Fin d → ℝ) → ℝ) :
    unboundedModelFreeBound ν (fun i : ↥(∅ : Finset α) ↦ φ i.1)
      (fun i : ↥(∅ : Finset α) ↦ p i.1) f =
      unboundedModelFreeBound ν (Empty.elim : Empty → (Fin d → ℝ) → ℝ) Empty.elim f := by
  rw [unboundedModelFreeBound, unboundedModelFreeBound]; congr 1; ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq, mem_integrableConsistentMeasures_iff]
  refine ⟨fun ⟨μ, ⟨⟨hp, hm, _, _⟩, hf⟩, h⟩ ↦ ⟨μ, ⟨⟨hp, hm, fun e ↦ e.elim, fun e ↦ e.elim⟩,
    hf⟩, h⟩, fun ⟨μ, ⟨⟨hp, hm, _, _⟩, hf⟩, h⟩ ↦ ⟨μ, ⟨⟨hp, hm,
    fun i ↦ (Finset.notMem_empty i.1 i.2).elim, fun i ↦ (Finset.notMem_empty i.1 i.2).elim⟩,
    hf⟩, h⟩⟩

/-! ### Multivariate Gaussian, Black–Scholes Benchmark Model, and Experiment 1 -/

/-- Multivariate Gaussian benchmark measure on `Fin d → ℝ` with mean `μ` and covariance `S`. -/
def gaussianBenchmarkMeasure {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) : Measure (Fin d → ℝ) :=
  (ProbabilityTheory.multivariateGaussian μ S).map (EuclideanSpace.equiv (Fin d) ℝ)
/-- `gaussianBenchmarkMeasure μ S` is a Borel probability measure on `Fin d → ℝ`. -/
instance instIsProbabilityMeasureGaussianBenchmark {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) : IsProbabilityMeasure (gaussianBenchmarkMeasure μ S) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
/-- `gaussianBenchmarkMeasure` belongs to `consistentMeasures` for its generated prices. -/
theorem gaussianBenchmarkMeasure_mem_consistentMeasures {d : ℕ} {ι : Type*}
    (μ : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) (φ : ι → (Fin d → ℝ) →ᵇ ℝ) :
    gaussianBenchmarkMeasure μ S ∈
      consistentMeasures (fun j ↦ (gaussianBenchmarkMeasure μ S).map (Function.eval j)) φ
        (fun i ↦ ∫ x, φ i x ∂gaussianBenchmarkMeasure μ S) :=
  mem_consistentMeasures_benchmarkMarginals (gaussianBenchmarkMeasure μ S) φ
/-- Scaling a positive semidefinite correlation matrix `R` by `T ≥ 0` and volatilities `σ`
yields a positive semidefinite covariance matrix. -/
theorem posSemidef_covariance_of_correlation {d : ℕ} {T : ℝ} (hT : 0 ≤ T) (σ : Fin d → ℝ)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.PosSemidef) :
    (Matrix.of fun i j ↦ T * σ i * σ j * R i j).PosSemidef := by
  have heq : (Matrix.of fun i j ↦ T * σ i * σ j * R i j) =
      T • ((Matrix.diagonal σ)ᴴ * R * Matrix.diagonal σ) := by
    ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_conjTranspose, star_trivial, Matrix.diagonal_mul, Matrix.mul_diagonal]; ring
  exact heq ▸ (hR.conjTranspose_mul_mul_same (Matrix.diagonal σ)).smul hT

/-- Risk-neutral Black–Scholes log-return drift vector `-(1/2) T σ_j²`. -/
def blackScholesLogReturnMean {d : ℕ} (T : ℝ) (σ : Fin d → ℝ) : Fin d → ℝ :=
  fun j ↦ -(1 / 2 : ℝ) * T * σ j ^ 2
/-- Black–Scholes log-return covariance matrix `Σ_{ij} = T σ_i σ_j ρ_{ij}`. -/
def blackScholesCovarianceMatrix {d : ℕ} (T : ℝ) (σ : Fin d → ℝ)
    (ρ : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ T * σ i * σ j * ρ i j
/-- Multivariate Gaussian log-return measure on `Fin d → ℝ` for the Black–Scholes benchmark. -/
def blackScholesLogReturnMeasure {d : ℕ} (T : ℝ) (σ : Fin d → ℝ)
    (ρ : Matrix (Fin d) (Fin d) ℝ) : Measure (Fin d → ℝ) :=
  gaussianBenchmarkMeasure
    ((EuclideanSpace.equiv (Fin d) ℝ).symm (blackScholesLogReturnMean T σ))
    (blackScholesCovarianceMatrix T σ ρ)
/-- `blackScholesLogReturnMeasure T σ ρ` is a Borel probability measure on `Fin d → ℝ`. -/
instance instIsProbabilityMeasureBlackScholesLogReturn {d : ℕ} (T : ℝ) (σ : Fin d → ℝ)
    (ρ : Matrix (Fin d) (Fin d) ℝ) : IsProbabilityMeasure (blackScholesLogReturnMeasure T σ ρ) :=
  instIsProbabilityMeasureGaussianBenchmark _ _
private lemma continuous_bsExp {d : ℕ} (S₀ : Fin d → ℝ) :
    Continuous (fun z : Fin d → ℝ ↦ fun j ↦ S₀ j * Real.exp (z j)) :=
  continuous_pi fun j ↦ continuous_const.mul (Real.continuous_exp.comp (continuous_apply j))
/-- Multivariate Black–Scholes terminal price measure `S_T = S_0 exp(Z)` on `Fin d → ℝ`. -/
def blackScholesBenchmarkMeasure {d : ℕ} (S₀ : Fin d → ℝ) (T : ℝ) (σ : Fin d → ℝ)
    (ρ : Matrix (Fin d) (Fin d) ℝ) : Measure (Fin d → ℝ) :=
  (blackScholesLogReturnMeasure T σ ρ).map (fun z j ↦ S₀ j * Real.exp (z j))
/-- `blackScholesBenchmarkMeasure S₀ T σ ρ` is a Borel probability measure on `Fin d → ℝ`. -/
instance instIsProbabilityMeasureBlackScholesBenchmark {d : ℕ} (S₀ : Fin d → ℝ) (T : ℝ)
    (σ : Fin d → ℝ) (ρ : Matrix (Fin d) (Fin d) ℝ) :
    IsProbabilityMeasure (blackScholesBenchmarkMeasure S₀ T σ ρ) :=
  (Measure.isProbabilityMeasure_map_iff (continuous_bsExp S₀).aemeasurable).mpr inferInstance
/-- `blackScholesBenchmarkMeasure` belongs to `consistentMeasures` for its generated market. -/
theorem blackScholesBenchmarkMeasure_mem_consistentMeasures {d : ℕ} {ι : Type*}
    (S₀ : Fin d → ℝ) (T : ℝ) (σ : Fin d → ℝ) (ρ : Matrix (Fin d) (Fin d) ℝ)
    (φ : ι → (Fin d → ℝ) →ᵇ ℝ) :
    blackScholesBenchmarkMeasure S₀ T σ ρ ∈
      consistentMeasures (benchmarkMarginals (blackScholesBenchmarkMeasure S₀ T σ ρ)) φ
        (fun i ↦ ∫ x, φ i x ∂blackScholesBenchmarkMeasure S₀ T σ ρ) :=
  mem_consistentMeasures_benchmarkMarginals (blackScholesBenchmarkMeasure S₀ T σ ρ) φ
/-- When `∀ j, 0 < S₀ j`, terminal prices under `blackScholesBenchmarkMeasure` are a.s. positive. -/
theorem ae_pos_blackScholesBenchmarkMeasure {d : ℕ} {S₀ : Fin d → ℝ}
    (hS₀ : ∀ j, 0 < S₀ j) (T : ℝ) (σ : Fin d → ℝ) (ρ : Matrix (Fin d) (Fin d) ℝ) :
    ∀ᵐ x ∂(blackScholesBenchmarkMeasure S₀ T σ ρ), ∀ j, 0 < x j := by
  have hmeas : MeasurableSet {x : Fin d → ℝ | ∀ j, 0 < x j} := by
    simpa only [Set.ofPred_forall] using
      MeasurableSet.iInter fun j ↦ measurableSet_lt measurable_const (measurable_pi_apply j)
  rw [blackScholesBenchmarkMeasure, ae_map_iff (continuous_bsExp S₀).aemeasurable hmeas]
  exact ae_of_all _ fun z j ↦ mul_pos (hS₀ j) (Real.exp_pos (z j))
/-- Each coordinate marginal of `blackScholesLogReturnMeasure` is `gaussianReal` when `T ≥ 0` and
`ρ` is positive semidefinite. -/
theorem map_eval_blackScholesLogReturnMeasure {d : ℕ} {T : ℝ} (hT : 0 ≤ T) (σ : Fin d → ℝ)
    {ρ : Matrix (Fin d) (Fin d) ℝ} (hρ : ρ.PosSemidef) (j : Fin d) :
    (blackScholesLogReturnMeasure T σ ρ).map (Function.eval j) =
      ProbabilityTheory.gaussianReal (-(1 / 2 : ℝ) * T * σ j ^ 2)
        (T * σ j ^ 2 * ρ j j).toNNReal := by
  have hS : (blackScholesCovarianceMatrix T σ ρ).PosSemidef :=
    posSemidef_covariance_of_correlation hT σ hρ
  rw [blackScholesLogReturnMeasure, gaussianBenchmarkMeasure,
    Measure.map_map (measurable_pi_apply j) (by fun_prop)]
  have hmp := (ProbabilityTheory.measurePreserving_eval_multivariateGaussian
    (μ := (EuclideanSpace.equiv (Fin d) ℝ).symm (blackScholesLogReturnMean T σ))
    hS (i := j)).map_eq
  rw [show (Function.eval j ∘ EuclideanSpace.equiv (Fin d) ℝ) = fun x ↦ x j from rfl, hmp]
  change ProbabilityTheory.gaussianReal (blackScholesLogReturnMean T σ j)
    (blackScholesCovarianceMatrix T σ ρ j j).toNNReal = _
  simp only [blackScholesLogReturnMean, blackScholesCovarianceMatrix, Matrix.of_apply]
  congr 2; ring
/-- Coordinate covariance of `blackScholesLogReturnMeasure` equals `T σ_i σ_j ρ_{ij}`. -/
theorem covariance_eval_blackScholesLogReturnMeasure {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (σ : Fin d → ℝ) {ρ : Matrix (Fin d) (Fin d) ℝ} (hρ : ρ.PosSemidef) (i j : Fin d) :
    cov[fun x ↦ x i, fun x ↦ x j; blackScholesLogReturnMeasure T σ ρ] =
      blackScholesCovarianceMatrix T σ ρ i j := by
  rw [blackScholesLogReturnMeasure, gaussianBenchmarkMeasure,
    ProbabilityTheory.covariance_map (measurable_pi_apply i).aestronglyMeasurable
      (measurable_pi_apply j).aestronglyMeasurable (by fun_prop)]
  exact ProbabilityTheory.covariance_eval_multivariateGaussian
    (posSemidef_covariance_of_correlation hT σ hρ) i j
/-- Coordinate variance of `blackScholesLogReturnMeasure` equals `T σ_i² ρ_{ii}`. -/
theorem variance_eval_blackScholesLogReturnMeasure {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (σ : Fin d → ℝ) {ρ : Matrix (Fin d) (Fin d) ℝ} (hρ : ρ.PosSemidef) (i : Fin d) :
    Var[fun x ↦ x i; blackScholesLogReturnMeasure T σ ρ] =
      blackScholesCovarianceMatrix T σ ρ i i := by
  rw [blackScholesLogReturnMeasure, gaussianBenchmarkMeasure,
    ProbabilityTheory.variance_map (measurable_pi_apply i).aemeasurable (by fun_prop)]
  exact ProbabilityTheory.variance_eval_multivariateGaussian
    (posSemidef_covariance_of_correlation hT σ hρ) i
/-- Each asset price coordinate is integrable under `blackScholesBenchmarkMeasure` when `T ≥ 0`
and `ρ` is positive semidefinite. -/
theorem integrable_eval_blackScholesBenchmarkMeasure {d : ℕ} (S₀ : Fin d → ℝ) {T : ℝ}
    (hT : 0 ≤ T) (σ : Fin d → ℝ) {ρ : Matrix (Fin d) (Fin d) ℝ} (hρ : ρ.PosSemidef) (j : Fin d) :
    Integrable (fun x ↦ x j) (blackScholesBenchmarkMeasure S₀ T σ ρ) := by
  refine (integrable_map_measure (measurable_pi_apply j).aestronglyMeasurable
    (continuous_bsExp S₀).aemeasurable).mpr ?_
  have h1 := ProbabilityTheory.integrable_exp_mul_gaussianReal
    (μ := -(1 / 2 : ℝ) * T * σ j ^ 2) (v := (T * σ j ^ 2 * ρ j j).toNNReal) 1
  rw [← map_eval_blackScholesLogReturnMeasure hT σ hρ j] at h1
  have h2 : Integrable (fun z : Fin d → ℝ ↦ Real.exp (z j))
      (blackScholesLogReturnMeasure T σ ρ) := by
    simpa only [one_mul, Function.comp_def] using (integrable_map_measure
      (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (1 * t)).aestronglyMeasurable
      (measurable_pi_apply j).aemeasurable).mp h1
  exact h2.const_mul (S₀ j)
/-- Expected terminal price of asset `j` under `blackScholesBenchmarkMeasure` equals `S₀ j` when
`T ≥ 0`, `ρ.PosSemidef`, and `ρ j j = 1`. -/
theorem integral_eval_blackScholesBenchmarkMeasure {d : ℕ} (S₀ : Fin d → ℝ) {T : ℝ}
    (hT : 0 ≤ T) (σ : Fin d → ℝ) {ρ : Matrix (Fin d) (Fin d) ℝ} (hρ : ρ.PosSemidef)
    (hρ_diag : ∀ j, ρ j j = 1) (j : Fin d) :
    ∫ x, x j ∂(blackScholesBenchmarkMeasure S₀ T σ ρ) = S₀ j := by
  rw [blackScholesBenchmarkMeasure,
    integral_map (continuous_bsExp S₀).aemeasurable (measurable_pi_apply j).aestronglyMeasurable]
  change ∫ z : Fin d → ℝ, S₀ j * Real.exp (z j) ∂(blackScholesLogReturnMeasure T σ ρ) = S₀ j
  rw [integral_const_mul]
  have hexp : ∫ z : Fin d → ℝ, Real.exp (z j) ∂(blackScholesLogReturnMeasure T σ ρ) =
      ∫ t : ℝ, Real.exp (1 * t) ∂((blackScholesLogReturnMeasure T σ ρ).map (Function.eval j)) := by
    rw [integral_map (measurable_pi_apply j).aemeasurable
      (continuous_const.mul continuous_id).rexp.aestronglyMeasurable]; simp [one_mul]
  rw [hexp, map_eval_blackScholesLogReturnMeasure hT σ hρ j]
  change S₀ j * ProbabilityTheory.mgf (fun t : ℝ ↦ t) (ProbabilityTheory.gaussianReal
    (-(1 / 2 : ℝ) * T * σ j ^ 2) (T * σ j ^ 2 * ρ j j).toNNReal) 1 = S₀ j
  rw [ProbabilityTheory.mgf_fun_id_gaussianReal, hρ_diag j, Real.coe_toNNReal _ (by positivity)]
  dsimp only
  rw [show -(1 / 2 : ℝ) * T * σ j ^ 2 * 1 + T * σ j ^ 2 * 1 * 1 ^ 2 / 2 = 0 by ring,
    Real.exp_zero, mul_one]
/-- `callOnMaxPayoff` is integrable under `blackScholesBenchmarkMeasure`. -/
theorem integrable_callOnMaxPayoff_blackScholesBenchmarkMeasure {d : ℕ} (S₀ : Fin d → ℝ)
    {T : ℝ} (hT : 0 ≤ T) (σ : Fin d → ℝ) {ρ : Matrix (Fin d) (Fin d) ℝ} (hρ : ρ.PosSemidef)
    (S : Finset (Fin d)) (hS : S.Nonempty) (K : ℝ) :
    Integrable (callOnMaxPayoff S hS K) (blackScholesBenchmarkMeasure S₀ T σ ρ) :=
  integrable_callOnMaxPayoff_of_integrable_eval _
    (integrable_eval_blackScholesBenchmarkMeasure S₀ hT σ hρ) S hS K
/-- `callOnMinPayoff` is integrable under `blackScholesBenchmarkMeasure`. -/
theorem integrable_callOnMinPayoff_blackScholesBenchmarkMeasure {d : ℕ} (S₀ : Fin d → ℝ)
    {T : ℝ} (hT : 0 ≤ T) (σ : Fin d → ℝ) {ρ : Matrix (Fin d) (Fin d) ℝ} (hρ : ρ.PosSemidef)
    (S : Finset (Fin d)) (hS : S.Nonempty) (K : ℝ) :
    Integrable (callOnMinPayoff S hS K) (blackScholesBenchmarkMeasure S₀ T σ ρ) :=
  integrable_callOnMinPayoff_of_integrable_eval _
    (integrable_eval_blackScholesBenchmarkMeasure S₀ hT σ hρ) S hS K
/-- `putOnMinPayoff` is integrable under `blackScholesBenchmarkMeasure`. -/
theorem integrable_putOnMinPayoff_blackScholesBenchmarkMeasure {d : ℕ} (S₀ : Fin d → ℝ)
    {T : ℝ} (hT : 0 ≤ T) (σ : Fin d → ℝ) {ρ : Matrix (Fin d) (Fin d) ℝ} (hρ : ρ.PosSemidef)
    (S : Finset (Fin d)) (hS : S.Nonempty) (K : ℝ) :
    Integrable (putOnMinPayoff S hS K) (blackScholesBenchmarkMeasure S₀ T σ ρ) :=
  integrable_putOnMinPayoff_of_integrable_eval _
    (integrable_eval_blackScholesBenchmarkMeasure S₀ hT σ hρ) S hS K
/-- `basketCallPayoff` is integrable under `blackScholesBenchmarkMeasure`. -/
theorem integrable_basketCallPayoff_blackScholesBenchmarkMeasure {d : ℕ} (S₀ : Fin d → ℝ)
    {T : ℝ} (hT : 0 ≤ T) (σ : Fin d → ℝ) {ρ : Matrix (Fin d) (Fin d) ℝ} (hρ : ρ.PosSemidef)
    (S : Finset (Fin d)) (K : ℝ) :
    Integrable (basketCallPayoff S K) (blackScholesBenchmarkMeasure S₀ T σ ρ) :=
  integrable_basketCallPayoff_of_integrable_eval _
    (integrable_eval_blackScholesBenchmarkMeasure S₀ hT σ hρ) S K

/-- Initial asset price vector `S_0 = (10, 10, 10)` in Experiment 1. -/
def exp1InitialPrices : Fin 3 → ℝ := ![10, 10, 10]
/-- Option maturity `T = 1.5` years in Experiment 1. -/
def exp1Maturity : ℝ := 3 / 2
/-- Volatility vector `σ = (0.3, 0.4, 0.5)` in Experiment 1. -/
def exp1Volatilities : Fin 3 → ℝ := ![3 / 10, 4 / 10, 5 / 10]
/-- Correlation matrix `ρ` with `1` on the diagonal and `0.5` off-diagonal in Experiment 1. -/
def exp1CorrelationMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else 1 / 2
/-- Covariance matrix `Σ_{ij} = T * σ_i * σ_j * ρ_{ij}` in Experiment 1. -/
def exp1CovarianceMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  blackScholesCovarianceMatrix exp1Maturity exp1Volatilities exp1CorrelationMatrix
/-- Three-asset Gaussian log-return measure for Experiment 1. -/
def exp1LogReturnMeasure : Measure (Fin 3 → ℝ) :=
  blackScholesLogReturnMeasure exp1Maturity exp1Volatilities exp1CorrelationMatrix
/-- Three-asset Black–Scholes log-normal benchmark measure for Experiment 1. -/
def exp1BlackScholesMeasure : Measure (Fin 3 → ℝ) :=
  blackScholesBenchmarkMeasure exp1InitialPrices exp1Maturity exp1Volatilities
    exp1CorrelationMatrix
/-- Three-asset Black–Scholes benchmark measure for Experiment 1 (`S_T = S_0 exp(Z)`). -/
def exp1GaussianMeasure : Measure (Fin 3 → ℝ) := exp1BlackScholesMeasure
/-- `exp1LogReturnMeasure` is a Borel probability measure on `Fin 3 → ℝ`. -/
instance instIsProbabilityMeasureExp1LogReturn : IsProbabilityMeasure exp1LogReturnMeasure :=
  instIsProbabilityMeasureBlackScholesLogReturn _ _ _
/-- `exp1GaussianMeasure` is a Borel probability measure on `Fin 3 → ℝ`. -/
instance instIsProbabilityMeasureExp1Gaussian : IsProbabilityMeasure exp1GaussianMeasure :=
  instIsProbabilityMeasureBlackScholesBenchmark _ _ _ _
/-- Positive semidefiniteness of `exp1CorrelationMatrix`. -/
theorem posSemidef_exp1CorrelationMatrix : exp1CorrelationMatrix.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [exp1CorrelationMatrix]) fun x ↦ ?_
  simp only [star_trivial, dotProduct, Matrix.mulVec, exp1CorrelationMatrix, Matrix.of_apply,
    Fin.sum_univ_three, Fin.isValue, ↓reduceIte, Fin.reduceEq]
  rw [show x 0 * (1 * x 0 + 1 / 2 * x 1 + 1 / 2 * x 2) +
    x 1 * (1 / 2 * x 0 + 1 * x 1 + 1 / 2 * x 2) + x 2 * (1 / 2 * x 0 + 1 / 2 * x 1 + 1 * x 2) =
    (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + (x 0 + x 1 + x 2) ^ 2) by ring]; positivity
/-- Positive semidefiniteness of `exp1CovarianceMatrix`. -/
theorem posSemidef_exp1CovarianceMatrix : exp1CovarianceMatrix.PosSemidef :=
  posSemidef_covariance_of_correlation (by norm_num [exp1Maturity]) exp1Volatilities
    posSemidef_exp1CorrelationMatrix
/-- Coordinate covariances and variances of `multivariateGaussian` for Experiment 1. -/
theorem covariance_and_variance_eval_exp1 (μ : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    cov[fun x ↦ x i, fun x ↦ x j;
      ProbabilityTheory.multivariateGaussian μ exp1CorrelationMatrix] =
      (if i = j then 1 else 1 / 2) ∧
    cov[fun x ↦ x i, fun x ↦ x j;
      ProbabilityTheory.multivariateGaussian μ exp1CovarianceMatrix] = exp1CovarianceMatrix i j ∧
    Var[fun x ↦ x i; ProbabilityTheory.multivariateGaussian μ exp1CovarianceMatrix] =
      exp1Maturity * exp1Volatilities i ^ 2 := by
  refine ⟨ProbabilityTheory.covariance_eval_multivariateGaussian posSemidef_exp1CorrelationMatrix
    i j, ProbabilityTheory.covariance_eval_multivariateGaussian posSemidef_exp1CovarianceMatrix i j,
    ?_⟩
  rw [ProbabilityTheory.variance_eval_multivariateGaussian posSemidef_exp1CovarianceMatrix i]
  simp only [exp1CovarianceMatrix, blackScholesCovarianceMatrix, exp1CorrelationMatrix,
    Matrix.of_apply, ↓reduceIte]; ring
/-- Coordinate covariances and variances of `exp1LogReturnMeasure`. -/
theorem covariance_and_variance_eval_exp1LogReturn (i j : Fin 3) :
    cov[fun x ↦ x i, fun x ↦ x j; exp1LogReturnMeasure] = exp1CovarianceMatrix i j ∧
    Var[fun x ↦ x i; exp1LogReturnMeasure] = exp1Maturity * exp1Volatilities i ^ 2 := by
  have hT : 0 ≤ exp1Maturity := by norm_num [exp1Maturity]
  refine ⟨covariance_eval_blackScholesLogReturnMeasure hT exp1Volatilities
    posSemidef_exp1CorrelationMatrix i j, ?_⟩
  rw [exp1LogReturnMeasure, variance_eval_blackScholesLogReturnMeasure hT exp1Volatilities
    posSemidef_exp1CorrelationMatrix i]
  simp only [blackScholesCovarianceMatrix, exp1CorrelationMatrix, Matrix.of_apply, ↓reduceIte]; ring
/-- Terminal asset prices under `exp1GaussianMeasure` are almost surely strictly positive. -/
theorem ae_pos_exp1GaussianMeasure : ∀ᵐ x ∂exp1GaussianMeasure, ∀ j, 0 < x j :=
  ae_pos_blackScholesBenchmarkMeasure (fun j ↦ by fin_cases j <;> norm_num [exp1InitialPrices])
    _ _ _
/-- Each coordinate price is integrable under `exp1GaussianMeasure`. -/
theorem integrable_eval_exp1GaussianMeasure (j : Fin 3) :
    Integrable (fun x ↦ x j) exp1GaussianMeasure :=
  integrable_eval_blackScholesBenchmarkMeasure exp1InitialPrices (by norm_num [exp1Maturity])
    exp1Volatilities posSemidef_exp1CorrelationMatrix j
/-- Expected terminal price of every asset under `exp1GaussianMeasure` equals `10`. -/
theorem integral_eval_exp1GaussianMeasure (j : Fin 3) :
    ∫ x, x j ∂exp1GaussianMeasure = 10 := by
  rw [exp1GaussianMeasure, exp1BlackScholesMeasure,
    integral_eval_blackScholesBenchmarkMeasure exp1InitialPrices (by norm_num [exp1Maturity])
      exp1Volatilities posSemidef_exp1CorrelationMatrix
      (fun k ↦ by simp [exp1CorrelationMatrix]) j]
  fin_cases j <;> norm_num [exp1InitialPrices]
/-- `exp1GaussianMeasure` belongs to `consistentMeasures` for bounded continuous payoffs. -/
theorem exp1GaussianMeasure_mem_consistentMeasures {ι : Type*} (φ : ι → (Fin 3 → ℝ) →ᵇ ℝ) :
    exp1GaussianMeasure ∈ consistentMeasures (benchmarkMarginals exp1GaussianMeasure) φ
      (fun i ↦ ∫ x, φ i x ∂exp1GaussianMeasure) :=
  mem_consistentMeasures_benchmarkMarginals exp1GaussianMeasure φ
/-- `exp1GaussianMeasure` belongs to `integrableConsistentMeasures` for integrable payoffs. -/
theorem exp1GaussianMeasure_mem_integrableConsistentMeasures {ι : Type*}
    (φ : ι → (Fin 3 → ℝ) → ℝ) (hφ : ∀ i, Integrable (φ i) exp1GaussianMeasure) :
    exp1GaussianMeasure ∈ integrableConsistentMeasures (benchmarkMarginals exp1GaussianMeasure) φ
      (fun i ↦ ∫ x, φ i x ∂exp1GaussianMeasure) :=
  mem_integrableConsistentMeasures_benchmarkMarginals exp1GaussianMeasure φ hφ
/-- The four multi-asset call-on-max payoff families `φ₁, φ₂, φ₃, φ₄` in Experiment 1. -/
inductive Exp1OptionFamily : Type | max12 | max23 | max13 | max123 deriving DecidableEq
/-- Bounded capped payoff in `(Fin 3 → ℝ) →ᵇ ℝ` for an Experiment 1 option `(family, strike)`. -/
def exp1OptionPayoff (M : ℝ) (hM : 0 ≤ M) : Exp1OptionFamily × ℕ → (Fin 3 → ℝ) →ᵇ ℝ
  | (.max12, K) => cappedCallOnMax {0, 1} ⟨0, by decide⟩ K M hM
  | (.max23, K) => cappedCallOnMax {1, 2} ⟨1, by decide⟩ K M hM
  | (.max13, K) => cappedCallOnMax {0, 2} ⟨0, by decide⟩ K M hM
  | (.max123, K) => cappedCallOnMax Finset.univ ⟨0, by decide⟩ K M hM
/-- Target 3-asset call-on-max payoff `(x₀ ∨ x₁ ∨ x₂ - K)^+` capped at `M` in Experiment 1. -/
def exp1TargetPayoff (K M : ℝ) (hM : 0 ≤ M) : (Fin 3 → ℝ) →ᵇ ℝ :=
  cappedCallOnMax Finset.univ ⟨0, by decide⟩ K M hM
/-- Traded option sets for the nine Experiment 1 information cases indexed by `Fin 9`. -/
def exp1CaseOptions : Fin 9 → Finset (Exp1OptionFamily × ℕ)
  | 0 => ∅
  | 1 => {(.max12, 6)}
  | 2 => {(.max12, 6), (.max23, 6)}
  | 3 => {(.max12, 6), (.max23, 6), (.max13, 5), (.max13, 6), (.max13, 7)}
  | 4 => {(.max12, 6), (.max23, 6), (.max13, 5), (.max13, 6), (.max13, 7), (.max123, 5),
      (.max123, 7)}
  | 5 => ({6, 9, 11, 13, 15} : Finset ℕ).image (.max12, ·)
  | 6 => (({6, 9, 11, 13, 15} : Finset ℕ).image (.max12, ·)) ∪
      (({6, 11, 13, 15} : Finset ℕ).image (.max23, ·))
  | 7 => (({6, 9, 11, 13, 15} : Finset ℕ).image (.max12, ·)) ∪
      (({6, 11, 13, 15} : Finset ℕ).image (.max23, ·)) ∪
      (({5, 6, 7, 11, 13} : Finset ℕ).image (.max13, ·))
  | 8 => (({6, 9, 11, 13, 15} : Finset ℕ).image (.max12, ·)) ∪
      (({6, 11, 13, 15} : Finset ℕ).image (.max23, ·)) ∪
      (({5, 6, 7, 11, 13} : Finset ℕ).image (.max13, ·)) ∪
      (({5, 7} : Finset ℕ).image (.max123, ·))
/-- Exact option counts `0, 1, 2, 5, 7, 5, 9, 14, 16` across the nine Experiment 1 cases. -/
theorem card_exp1CaseOptions :
    (fun c : Fin 9 ↦ (exp1CaseOptions c).card) = ![0, 1, 2, 5, 7, 5, 9, 14, 16] := by
  ext c; fin_cases c <;> decide
/-- Model-free superhedging upper bound in Experiment 1 case `c : Fin 9` under `μ_ref`. -/
def exp1CaseBound (μ_ref : Measure (Fin 3 → ℝ)) (M : ℝ) (hM : 0 ≤ M) (c : Fin 9)
    (f : (Fin 3 → ℝ) →ᵇ ℝ) : ℝ :=
  superhedgingPrice (benchmarkMarginals μ_ref)
    (fun i : ↥(exp1CaseOptions c) ↦ exp1OptionPayoff M hM i.1)
    (fun i : ↥(exp1CaseOptions c) ↦ ∫ x, exp1OptionPayoff M hM i.1 x ∂μ_ref) f
/-- Case `0` of `exp1CaseBound` coincides with the marginal-only base bound. -/
theorem exp1CaseBound_zero_eq_base (μ_ref : Measure (Fin 3 → ℝ)) (M : ℝ) (hM : 0 ≤ M)
    (f : (Fin 3 → ℝ) →ᵇ ℝ) :
    exp1CaseBound μ_ref M hM 0 f = superhedgingPrice (benchmarkMarginals μ_ref)
      (Empty.elim : Empty → (Fin 3 → ℝ) →ᵇ ℝ) Empty.elim f :=
  superhedgingPrice_empty_finset_eq _ (exp1OptionPayoff M hM)
    (fun i ↦ ∫ x, exp1OptionPayoff M hM i x ∂μ_ref) f
private lemma ref_le_exp1CaseBound (μ_ref : Measure (Fin 3 → ℝ)) [IsProbabilityMeasure μ_ref]
    (M : ℝ) (hM : 0 ≤ M) (c : Fin 9) (f : (Fin 3 → ℝ) →ᵇ ℝ) :
    ∫ x, f x ∂μ_ref ≤ exp1CaseBound μ_ref M hM c f :=
  reference_le_superhedgingPrice (by decide) _ _ _ f μ_ref
    (mem_consistentMeasures_benchmarkMarginals μ_ref _)
private lemma exp1CaseBound_le_of_subset (μ_ref : Measure (Fin 3 → ℝ))
    [IsProbabilityMeasure μ_ref] (M : ℝ) (hM : 0 ≤ M) {c₁ c₂ : Fin 9}
    (hsub : exp1CaseOptions c₁ ⊆ exp1CaseOptions c₂) (f : (Fin 3 → ℝ) →ᵇ ℝ) :
    exp1CaseBound μ_ref M hM c₂ f ≤ exp1CaseBound μ_ref M hM c₁ f :=
  superhedgingPrice_anti_of_subset (by decide) hsub (benchmarkMarginals μ_ref)
    (exp1OptionPayoff M hM) (fun i ↦ ∫ x, exp1OptionPayoff M hM i x ∂μ_ref)
    (noArbitrage_of_mem_consistentMeasures (mem_consistentMeasures_benchmarkMarginals μ_ref
      (fun i : ↥(exp1CaseOptions c₂) ↦ exp1OptionPayoff M hM i.1))) f
/-- Monotonicity chain `ref ≤ Case 4 ≤ Case 3 ≤ Case 2 ≤ Case 1 ≤ Base` in Experiment 1. -/
theorem exp1CaseBound_chain_one (μ_ref : Measure (Fin 3 → ℝ)) [IsProbabilityMeasure μ_ref]
    (M : ℝ) (hM : 0 ≤ M) (f : (Fin 3 → ℝ) →ᵇ ℝ) :
    ∫ x, f x ∂μ_ref ≤ exp1CaseBound μ_ref M hM 4 f ∧
    exp1CaseBound μ_ref M hM 4 f ≤ exp1CaseBound μ_ref M hM 3 f ∧
    exp1CaseBound μ_ref M hM 3 f ≤ exp1CaseBound μ_ref M hM 2 f ∧
    exp1CaseBound μ_ref M hM 2 f ≤ exp1CaseBound μ_ref M hM 1 f ∧
    exp1CaseBound μ_ref M hM 1 f ≤ exp1CaseBound μ_ref M hM 0 f := by
  have h {c₁ c₂} (hs : exp1CaseOptions c₁ ⊆ exp1CaseOptions c₂) :=
    exp1CaseBound_le_of_subset μ_ref M hM hs f
  exact ⟨ref_le_exp1CaseBound μ_ref M hM 4 f,
    h (by decide), h (by decide), h (by decide), h (by decide)⟩
/-- Monotonicity chain `ref ≤ Case 8 ≤ Case 7 ≤ Case 6 ≤ Case 5 ≤ Base` in Experiment 1. -/
theorem exp1CaseBound_chain_two (μ_ref : Measure (Fin 3 → ℝ)) [IsProbabilityMeasure μ_ref]
    (M : ℝ) (hM : 0 ≤ M) (f : (Fin 3 → ℝ) →ᵇ ℝ) :
    ∫ x, f x ∂μ_ref ≤ exp1CaseBound μ_ref M hM 8 f ∧
    exp1CaseBound μ_ref M hM 8 f ≤ exp1CaseBound μ_ref M hM 7 f ∧
    exp1CaseBound μ_ref M hM 7 f ≤ exp1CaseBound μ_ref M hM 6 f ∧
    exp1CaseBound μ_ref M hM 6 f ≤ exp1CaseBound μ_ref M hM 5 f ∧
    exp1CaseBound μ_ref M hM 5 f ≤ exp1CaseBound μ_ref M hM 0 f := by
  have h {c₁ c₂} (hs : exp1CaseOptions c₁ ⊆ exp1CaseOptions c₂) :=
    exp1CaseBound_le_of_subset μ_ref M hM hs f
  exact ⟨ref_le_exp1CaseBound μ_ref M hM 8 f,
    h (by decide), h (by decide), h (by decide), h (by decide)⟩
/-- Cross-chain refinement `Case 5 ≤ Case 1`, `Case 6 ≤ Case 2`, `Case 7 ≤ Case 3`, and
`Case 8 ≤ Case 4` showing the multi-strike hierarchy refines the initial Experiment 1 chain. -/
theorem exp1CaseBound_supersedes (μ_ref : Measure (Fin 3 → ℝ)) [IsProbabilityMeasure μ_ref]
    (M : ℝ) (hM : 0 ≤ M) (f : (Fin 3 → ℝ) →ᵇ ℝ) :
    exp1CaseBound μ_ref M hM 5 f ≤ exp1CaseBound μ_ref M hM 1 f ∧
    exp1CaseBound μ_ref M hM 6 f ≤ exp1CaseBound μ_ref M hM 2 f ∧
    exp1CaseBound μ_ref M hM 7 f ≤ exp1CaseBound μ_ref M hM 3 f ∧
    exp1CaseBound μ_ref M hM 8 f ≤ exp1CaseBound μ_ref M hM 4 f := by
  have h {c₁ c₂} (hs : exp1CaseOptions c₁ ⊆ exp1CaseOptions c₂) :=
    exp1CaseBound_le_of_subset μ_ref M hM hs f
  exact ⟨h (by decide), h (by decide), h (by decide), h (by decide)⟩

/-! ### Uncapped Experiment 1 Payoffs and Model-Free Bound Hierarchies -/

/-- Uncapped call-on-max payoff `(max_{j ∈ S} x_j - K)^+` for an Experiment 1 option. -/
def exp1UnboundedOptionPayoff : Exp1OptionFamily × ℕ → (Fin 3 → ℝ) → ℝ
  | (.max12, K) => callOnMaxPayoff {0, 1} ⟨0, by decide⟩ K
  | (.max23, K) => callOnMaxPayoff {1, 2} ⟨1, by decide⟩ K
  | (.max13, K) => callOnMaxPayoff {0, 2} ⟨0, by decide⟩ K
  | (.max123, K) => callOnMaxPayoff Finset.univ ⟨0, by decide⟩ K
/-- Uncapped target 3-asset call-on-max payoff `(x₀ ∨ x₁ ∨ x₂ - K)^+` in Experiment 1. -/
def exp1UnboundedTargetPayoff (K : ℝ) : (Fin 3 → ℝ) → ℝ :=
  callOnMaxPayoff Finset.univ ⟨0, by decide⟩ K
/-- Integrability of `exp1UnboundedOptionPayoff` under finite coordinate-integrable measures. -/
theorem integrable_exp1UnboundedOptionPayoff_of_integrable_eval (μ : Measure (Fin 3 → ℝ))
    [IsFiniteMeasure μ] (h_eval : ∀ j, Integrable (fun x ↦ x j) μ)
    (opt : Exp1OptionFamily × ℕ) : Integrable (exp1UnboundedOptionPayoff opt) μ := by
  rcases opt with ⟨fam, K⟩
  cases fam <;> exact integrable_callOnMaxPayoff_of_integrable_eval μ h_eval _ _ _
/-- Integrability of `exp1UnboundedTargetPayoff` under finite coordinate-integrable measures. -/
theorem integrable_exp1UnboundedTargetPayoff_of_integrable_eval (μ : Measure (Fin 3 → ℝ))
    [IsFiniteMeasure μ] (h_eval : ∀ j, Integrable (fun x ↦ x j) μ) (K : ℝ) :
    Integrable (exp1UnboundedTargetPayoff K) μ :=
  integrable_callOnMaxPayoff_of_integrable_eval μ h_eval _ _ K
/-- Integrability of `exp1UnboundedOptionPayoff` under `exp1GaussianMeasure`. -/
theorem integrable_exp1UnboundedOptionPayoff_exp1GaussianMeasure (opt : Exp1OptionFamily × ℕ) :
    Integrable (exp1UnboundedOptionPayoff opt) exp1GaussianMeasure :=
  integrable_exp1UnboundedOptionPayoff_of_integrable_eval _ integrable_eval_exp1GaussianMeasure opt
/-- Integrability of `exp1UnboundedTargetPayoff` under `exp1GaussianMeasure`. -/
theorem integrable_exp1UnboundedTargetPayoff_exp1GaussianMeasure (K : ℝ) :
    Integrable (exp1UnboundedTargetPayoff K) exp1GaussianMeasure :=
  integrable_exp1UnboundedTargetPayoff_of_integrable_eval _ integrable_eval_exp1GaussianMeasure K
/-- Uncapped model-free upper bound in Experiment 1 case `c : Fin 9` under `μ_ref`. -/
def exp1UnboundedCaseBound (μ_ref : Measure (Fin 3 → ℝ)) (c : Fin 9) (f : (Fin 3 → ℝ) → ℝ) : ℝ :=
  unboundedModelFreeBound (benchmarkMarginals μ_ref)
    (fun i : ↥(exp1CaseOptions c) ↦ exp1UnboundedOptionPayoff i.1)
    (fun i : ↥(exp1CaseOptions c) ↦ ∫ x, exp1UnboundedOptionPayoff i.1 x ∂μ_ref) f
/-- Case `0` of `exp1UnboundedCaseBound` coincides with the marginal-only unbounded base bound. -/
theorem exp1UnboundedCaseBound_zero_eq_base (μ_ref : Measure (Fin 3 → ℝ)) (f : (Fin 3 → ℝ) → ℝ) :
    exp1UnboundedCaseBound μ_ref 0 f = unboundedModelFreeBound (benchmarkMarginals μ_ref)
      (Empty.elim : Empty → (Fin 3 → ℝ) → ℝ) Empty.elim f :=
  unboundedModelFreeBound_empty_finset_eq _ exp1UnboundedOptionPayoff
    (fun i ↦ ∫ x, exp1UnboundedOptionPayoff i x ∂μ_ref) f
private lemma ref_le_exp1UnboundedCaseBound (μ_ref : Measure (Fin 3 → ℝ))
    [IsProbabilityMeasure μ_ref] (h_eval : ∀ j, Integrable (fun x ↦ x j) μ_ref)
    (c : Fin 9) {f : (Fin 3 → ℝ) → ℝ} (hf_int : Integrable f μ_ref) {C : ℝ}
    {g : Fin 3 → ℝ → ℝ} (hg_int : ∀ j, Integrable (g j) (benchmarkMarginals μ_ref j))
    (hf_bound : ∀ x, |f x| ≤ C + ∑ j, g j (x j)) :
    ∫ x, f x ∂μ_ref ≤ exp1UnboundedCaseBound μ_ref c f :=
  reference_le_unboundedModelFreeBound_of_bound _ _ _ f μ_ref
    (mem_integrableConsistentMeasures_benchmarkMarginals μ_ref _ fun i ↦
      integrable_exp1UnboundedOptionPayoff_of_integrable_eval μ_ref h_eval i.1)
    hf_int hg_int hf_bound
private lemma exp1UnboundedCaseBound_le_of_subset (μ_ref : Measure (Fin 3 → ℝ))
    [IsProbabilityMeasure μ_ref] (h_eval : ∀ j, Integrable (fun x ↦ x j) μ_ref)
    {c₁ c₂ : Fin 9} (hsub : exp1CaseOptions c₁ ⊆ exp1CaseOptions c₂)
    {f : (Fin 3 → ℝ) → ℝ} (hf_int : Integrable f μ_ref) {C : ℝ} {g : Fin 3 → ℝ → ℝ}
    (hg_int : ∀ j, Integrable (g j) (benchmarkMarginals μ_ref j))
    (hf_bound : ∀ x, |f x| ≤ C + ∑ j, g j (x j)) :
    exp1UnboundedCaseBound μ_ref c₂ f ≤ exp1UnboundedCaseBound μ_ref c₁ f :=
  unboundedModelFreeBound_anti_of_subset_of_bound hsub (benchmarkMarginals μ_ref)
    exp1UnboundedOptionPayoff (fun i ↦ ∫ x, exp1UnboundedOptionPayoff i x ∂μ_ref) f μ_ref
    (mem_integrableConsistentMeasures_benchmarkMarginals μ_ref _ fun i ↦
      integrable_exp1UnboundedOptionPayoff_of_integrable_eval μ_ref h_eval i.1)
    hf_int hg_int hf_bound
/-- Uncapped monotonicity chain `ref ≤ Case 4 ≤ Case 3 ≤ Case 2 ≤ Case 1 ≤ Base` for `μ_ref`. -/
theorem exp1UnboundedCaseBound_chain_one (μ_ref : Measure (Fin 3 → ℝ))
    [IsProbabilityMeasure μ_ref] (h_eval : ∀ j, Integrable (fun x ↦ x j) μ_ref)
    {f : (Fin 3 → ℝ) → ℝ} (hf_int : Integrable f μ_ref) {C : ℝ} {g : Fin 3 → ℝ → ℝ}
    (hg_int : ∀ j, Integrable (g j) (benchmarkMarginals μ_ref j))
    (hf_bound : ∀ x, |f x| ≤ C + ∑ j, g j (x j)) :
    ∫ x, f x ∂μ_ref ≤ exp1UnboundedCaseBound μ_ref 4 f ∧
    exp1UnboundedCaseBound μ_ref 4 f ≤ exp1UnboundedCaseBound μ_ref 3 f ∧
    exp1UnboundedCaseBound μ_ref 3 f ≤ exp1UnboundedCaseBound μ_ref 2 f ∧
    exp1UnboundedCaseBound μ_ref 2 f ≤ exp1UnboundedCaseBound μ_ref 1 f ∧
    exp1UnboundedCaseBound μ_ref 1 f ≤ exp1UnboundedCaseBound μ_ref 0 f := by
  have h {c₁ c₂} (hs : exp1CaseOptions c₁ ⊆ exp1CaseOptions c₂) :=
    exp1UnboundedCaseBound_le_of_subset μ_ref h_eval hs hf_int hg_int hf_bound
  exact ⟨ref_le_exp1UnboundedCaseBound μ_ref h_eval 4 hf_int hg_int hf_bound,
    h (by decide), h (by decide), h (by decide), h (by decide)⟩
/-- Uncapped monotonicity chain `ref ≤ Case 8 ≤ Case 7 ≤ Case 6 ≤ Case 5 ≤ Base` for `μ_ref`. -/
theorem exp1UnboundedCaseBound_chain_two (μ_ref : Measure (Fin 3 → ℝ))
    [IsProbabilityMeasure μ_ref] (h_eval : ∀ j, Integrable (fun x ↦ x j) μ_ref)
    {f : (Fin 3 → ℝ) → ℝ} (hf_int : Integrable f μ_ref) {C : ℝ} {g : Fin 3 → ℝ → ℝ}
    (hg_int : ∀ j, Integrable (g j) (benchmarkMarginals μ_ref j))
    (hf_bound : ∀ x, |f x| ≤ C + ∑ j, g j (x j)) :
    ∫ x, f x ∂μ_ref ≤ exp1UnboundedCaseBound μ_ref 8 f ∧
    exp1UnboundedCaseBound μ_ref 8 f ≤ exp1UnboundedCaseBound μ_ref 7 f ∧
    exp1UnboundedCaseBound μ_ref 7 f ≤ exp1UnboundedCaseBound μ_ref 6 f ∧
    exp1UnboundedCaseBound μ_ref 6 f ≤ exp1UnboundedCaseBound μ_ref 5 f ∧
    exp1UnboundedCaseBound μ_ref 5 f ≤ exp1UnboundedCaseBound μ_ref 0 f := by
  have h {c₁ c₂} (hs : exp1CaseOptions c₁ ⊆ exp1CaseOptions c₂) :=
    exp1UnboundedCaseBound_le_of_subset μ_ref h_eval hs hf_int hg_int hf_bound
  exact ⟨ref_le_exp1UnboundedCaseBound μ_ref h_eval 8 hf_int hg_int hf_bound,
    h (by decide), h (by decide), h (by decide), h (by decide)⟩
/-- Uncapped cross-chain refinement `Case 5 ≤ Case 1`, ..., `Case 8 ≤ Case 4` for `μ_ref`. -/
theorem exp1UnboundedCaseBound_supersedes (μ_ref : Measure (Fin 3 → ℝ))
    [IsProbabilityMeasure μ_ref] (h_eval : ∀ j, Integrable (fun x ↦ x j) μ_ref)
    {f : (Fin 3 → ℝ) → ℝ} (hf_int : Integrable f μ_ref) {C : ℝ} {g : Fin 3 → ℝ → ℝ}
    (hg_int : ∀ j, Integrable (g j) (benchmarkMarginals μ_ref j))
    (hf_bound : ∀ x, |f x| ≤ C + ∑ j, g j (x j)) :
    exp1UnboundedCaseBound μ_ref 5 f ≤ exp1UnboundedCaseBound μ_ref 1 f ∧
    exp1UnboundedCaseBound μ_ref 6 f ≤ exp1UnboundedCaseBound μ_ref 2 f ∧
    exp1UnboundedCaseBound μ_ref 7 f ≤ exp1UnboundedCaseBound μ_ref 3 f ∧
    exp1UnboundedCaseBound μ_ref 8 f ≤ exp1UnboundedCaseBound μ_ref 4 f := by
  have h {c₁ c₂} (hs : exp1CaseOptions c₁ ⊆ exp1CaseOptions c₂) :=
    exp1UnboundedCaseBound_le_of_subset μ_ref h_eval hs hf_int hg_int hf_bound
  exact ⟨h (by decide), h (by decide), h (by decide), h (by decide)⟩
private lemma integrable_abs_benchmarkMarginals {d : ℕ} (μ_ref : Measure (Fin d → ℝ))
    (h_eval : ∀ j, Integrable (fun x ↦ x j) μ_ref) (j : Fin d) :
    Integrable (fun y : ℝ ↦ |y|) (benchmarkMarginals μ_ref j) :=
  (integrable_map_measure continuous_abs.aestronglyMeasurable
    (measurable_pi_apply j).aemeasurable).mpr (h_eval j).abs
/-- Uncapped monotonicity chain `ref ≤ Case 4 ≤ Case 3 ≤ Case 2 ≤ Case 1 ≤ Base` for
`exp1GaussianMeasure` and `exp1UnboundedTargetPayoff K`. -/
theorem exp1UnboundedCaseBound_exp1Gaussian_chain_one (K : ℝ) :
    ∫ x, exp1UnboundedTargetPayoff K x ∂exp1GaussianMeasure ≤
      exp1UnboundedCaseBound exp1GaussianMeasure 4 (exp1UnboundedTargetPayoff K) ∧
    exp1UnboundedCaseBound exp1GaussianMeasure 4 (exp1UnboundedTargetPayoff K) ≤
      exp1UnboundedCaseBound exp1GaussianMeasure 3 (exp1UnboundedTargetPayoff K) ∧
    exp1UnboundedCaseBound exp1GaussianMeasure 3 (exp1UnboundedTargetPayoff K) ≤
      exp1UnboundedCaseBound exp1GaussianMeasure 2 (exp1UnboundedTargetPayoff K) ∧
    exp1UnboundedCaseBound exp1GaussianMeasure 2 (exp1UnboundedTargetPayoff K) ≤
      exp1UnboundedCaseBound exp1GaussianMeasure 1 (exp1UnboundedTargetPayoff K) ∧
    exp1UnboundedCaseBound exp1GaussianMeasure 1 (exp1UnboundedTargetPayoff K) ≤
      exp1UnboundedCaseBound exp1GaussianMeasure 0 (exp1UnboundedTargetPayoff K) :=
  exp1UnboundedCaseBound_chain_one exp1GaussianMeasure integrable_eval_exp1GaussianMeasure
    (integrable_exp1UnboundedTargetPayoff_exp1GaussianMeasure K)
    (integrable_abs_benchmarkMarginals exp1GaussianMeasure integrable_eval_exp1GaussianMeasure)
    (fun x ↦ abs_callOnMaxPayoff_le Finset.univ ⟨0, by decide⟩ K x)
/-- Uncapped monotonicity chain `ref ≤ Case 8 ≤ Case 7 ≤ Case 6 ≤ Case 5 ≤ Base` for
`exp1GaussianMeasure` and `exp1UnboundedTargetPayoff K`. -/
theorem exp1UnboundedCaseBound_exp1Gaussian_chain_two (K : ℝ) :
    ∫ x, exp1UnboundedTargetPayoff K x ∂exp1GaussianMeasure ≤
      exp1UnboundedCaseBound exp1GaussianMeasure 8 (exp1UnboundedTargetPayoff K) ∧
    exp1UnboundedCaseBound exp1GaussianMeasure 8 (exp1UnboundedTargetPayoff K) ≤
      exp1UnboundedCaseBound exp1GaussianMeasure 7 (exp1UnboundedTargetPayoff K) ∧
    exp1UnboundedCaseBound exp1GaussianMeasure 7 (exp1UnboundedTargetPayoff K) ≤
      exp1UnboundedCaseBound exp1GaussianMeasure 6 (exp1UnboundedTargetPayoff K) ∧
    exp1UnboundedCaseBound exp1GaussianMeasure 6 (exp1UnboundedTargetPayoff K) ≤
      exp1UnboundedCaseBound exp1GaussianMeasure 5 (exp1UnboundedTargetPayoff K) ∧
    exp1UnboundedCaseBound exp1GaussianMeasure 5 (exp1UnboundedTargetPayoff K) ≤
      exp1UnboundedCaseBound exp1GaussianMeasure 0 (exp1UnboundedTargetPayoff K) :=
  exp1UnboundedCaseBound_chain_two exp1GaussianMeasure integrable_eval_exp1GaussianMeasure
    (integrable_exp1UnboundedTargetPayoff_exp1GaussianMeasure K)
    (integrable_abs_benchmarkMarginals exp1GaussianMeasure integrable_eval_exp1GaussianMeasure)
    (fun x ↦ abs_callOnMaxPayoff_le Finset.univ ⟨0, by decide⟩ K x)
/-- Uncapped cross-chain refinement for `exp1GaussianMeasure` and `exp1UnboundedTargetPayoff K`. -/
theorem exp1UnboundedCaseBound_exp1Gaussian_supersedes (K : ℝ) :
    exp1UnboundedCaseBound exp1GaussianMeasure 5 (exp1UnboundedTargetPayoff K) ≤
      exp1UnboundedCaseBound exp1GaussianMeasure 1 (exp1UnboundedTargetPayoff K) ∧
    exp1UnboundedCaseBound exp1GaussianMeasure 6 (exp1UnboundedTargetPayoff K) ≤
      exp1UnboundedCaseBound exp1GaussianMeasure 2 (exp1UnboundedTargetPayoff K) ∧
    exp1UnboundedCaseBound exp1GaussianMeasure 7 (exp1UnboundedTargetPayoff K) ≤
      exp1UnboundedCaseBound exp1GaussianMeasure 3 (exp1UnboundedTargetPayoff K) ∧
    exp1UnboundedCaseBound exp1GaussianMeasure 8 (exp1UnboundedTargetPayoff K) ≤
      exp1UnboundedCaseBound exp1GaussianMeasure 4 (exp1UnboundedTargetPayoff K) :=
  exp1UnboundedCaseBound_supersedes exp1GaussianMeasure integrable_eval_exp1GaussianMeasure
    (integrable_exp1UnboundedTargetPayoff_exp1GaussianMeasure K)
    (integrable_abs_benchmarkMarginals exp1GaussianMeasure integrable_eval_exp1GaussianMeasure)
    (fun x ↦ abs_callOnMaxPayoff_le Finset.univ ⟨0, by decide⟩ K x)

/-! ### Concrete Multi-Asset Market Witnesses and Non-Additivity Counterexamples -/

/-- Two-point marginal distribution `(1/2) δ_8 + (1/2) δ_{12}` on `ℝ` at the `S₀ = 10` scale. -/
def twoPointMarginal : Measure ℝ :=
  ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 8 + ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 12
/-- `twoPointMarginal` is a Borel probability measure on `ℝ`. -/
instance instIsProbabilityMeasureTwoPointMarginal : IsProbabilityMeasure twoPointMarginal := by
  refine ⟨?_⟩; simp only [twoPointMarginal, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  exact_mod_cast (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1)
/-- Closed-form integral of a bounded continuous function against `twoPointMarginal`. -/
theorem integral_twoPointMarginal (g : ℝ →ᵇ ℝ) :
    ∫ t, g t ∂twoPointMarginal = (1 / 2 : ℝ) * g 8 + (1 / 2 : ℝ) * g 12 := by
  let μ₁ : Measure ℝ := ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (8 : ℝ)
  let μ₂ : Measure ℝ := ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (12 : ℝ)
  have _ : IsFiniteMeasure μ₁ := ⟨by simp [μ₁]⟩; have _ : IsFiniteMeasure μ₂ := ⟨by simp [μ₂]⟩
  change ∫ t, g t ∂(μ₁ + μ₂) = _; rw [integral_add_measure (g.integrable _) (g.integrable _)]
  simp [μ₁, μ₂, integral_dirac, NNReal.smul_def]
/-- Integral of a bounded continuous function against a finite weighted sum of Dirac masses. -/
theorem integral_finsetSum_dirac {d n : ℕ} (c : Fin n → ℝ≥0) (pt : Fin n → Fin d → ℝ)
    (g : (Fin d → ℝ) →ᵇ ℝ) :
    ∫ x, g x ∂(∑ k : Fin n, (c k : ℝ≥0∞) • Measure.dirac (pt k)) =
      ∑ k : Fin n, (c k : ℝ) * g (pt k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let m₁ : Measure (Fin d → ℝ) := (c 0 : ℝ≥0∞) • Measure.dirac (pt 0)
    let m₂ : Measure (Fin d → ℝ) := ∑ k : Fin n, (c k.succ : ℝ≥0∞) • Measure.dirac (pt k.succ)
    have _ : IsFiniteMeasure m₁ := ⟨by simp [m₁]⟩
    have _ : IsFiniteMeasure m₂ := ⟨by simp [m₂, ENNReal.sum_lt_top]⟩
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; change ∫ x, g x ∂(m₁ + m₂) = _
    rw [integral_add_measure (g.integrable _) (g.integrable _), show ∫ x, g x ∂m₂ =
      ∑ k : Fin n, (c k.succ : ℝ) * g (pt k.succ) from ih (fun k ↦ c k.succ) (fun k ↦ pt k.succ)]
    simp [m₁, integral_dirac, NNReal.smul_def]
private lemma map_eval_finsetSum_dirac {d n : ℕ} (c : Fin n → ℝ≥0) (pt : Fin n → Fin d → ℝ)
    (j : Fin d) :
    Measure.map (fun y : Fin d → ℝ ↦ y j) (∑ k : Fin n, (c k : ℝ≥0∞) • Measure.dirac (pt k)) =
      ∑ k : Fin n, (c k : ℝ≥0∞) • Measure.dirac (pt k j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hd : Measure.map (fun y : Fin d → ℝ ↦ y j) ((c 0 : ℝ≥0∞) • Measure.dirac (pt 0)) =
        (c 0 : ℝ≥0∞) • Measure.dirac (pt 0 j) := by
      rw [Measure.map_smul, Measure.map_dirac]; exact (measurable_pi_apply j).aemeasurable
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Measure.map_add _ _ (measurable_pi_apply j), hd,
      ih (fun k ↦ c k.succ) (fun k ↦ pt k.succ)]
/-- Criterion for a finite weighted sum of `{8, 12}^d` Dirac masses to belong to
`consistentMeasures (fun _ ↦ twoPointMarginal) φ p`. -/
theorem mem_consistentMeasures_twoPoint_dirac {d n : ℕ} {ι : Type*} (c : Fin n → ℝ≥0)
    (pt : Fin n → Fin d → ℝ) (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (p : ι → ℝ)
    (hc : ∑ k : Fin n, c k = 1) (hpt : ∀ k j, pt k j = 8 ∨ pt k j = 12)
    (hc8 : ∀ j, ∑ k : Fin n, (if pt k j = 8 then c k else 0) = 1 / 2)
    (hc12 : ∀ j, ∑ k : Fin n, (if pt k j = 12 then c k else 0) = 1 / 2)
    (hopt : ∀ i, ∑ k : Fin n, (c k : ℝ) * φ i (pt k) = p i) :
    (∑ k : Fin n, (c k : ℝ≥0∞) • Measure.dirac (pt k)) ∈
      consistentMeasures (fun _ ↦ twoPointMarginal) φ p := by
  refine ⟨⟨?_⟩, fun j ↦ ?_, fun i ↦ (integral_finsetSum_dirac c pt (φ i)).trans (hopt i)⟩
  · simp only [Measure.coe_nnreal_smul, sum_apply, smul_apply, measure_univ, ENNReal.smul_one]
    exact_mod_cast hc
  · change Measure.map (fun y : Fin d → ℝ ↦ y j) _ = twoPointMarginal
    rw [map_eval_finsetSum_dirac]; ext s _
    have h812 : (8 : ℝ) ≠ 12 := by norm_num
    have h128 : (12 : ℝ) ≠ 8 := by norm_num
    have hsplit : ∀ k : Fin n, ((c k : ℝ≥0∞) • Measure.dirac (pt k j)) s =
        ((if pt k j = 8 then c k else 0 : ℝ≥0) : ℝ≥0∞) * Measure.dirac 8 s +
          ((if pt k j = 12 then c k else 0 : ℝ≥0) : ℝ≥0∞) * Measure.dirac 12 s := fun k ↦ by
      rcases hpt k j with h | h <;> simp only [h, h812, h128, smul_apply, smul_eq_mul, ↓reduceIte,
        ENNReal.coe_zero, zero_mul, add_zero, zero_add]
    simp only [sum_apply, hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, twoPointMarginal,
      add_apply, smul_apply, smul_eq_mul]
    rw [show (∑ k : Fin n, ((if pt k j = 8 then c k else 0 : ℝ≥0) : ℝ≥0∞)) =
          ((1 / 2 : ℝ≥0) : ℝ≥0∞) by exact_mod_cast hc8 j,
      show (∑ k : Fin n, ((if pt k j = 12 then c k else 0 : ℝ≥0) : ℝ≥0∞)) =
          ((1 / 2 : ℝ≥0) : ℝ≥0∞) by exact_mod_cast hc12 j]
/-- Primal-dual saddle-point certificate pinning `superhedgingPrice ν φ p f = c` from a matching
superhedging strategy `(ψ, b)` and consistent pricing measure `μ`. -/
theorem superhedgingPrice_eq_of_witness {d : ℕ} {ι : Type*} [Fintype ι] (hd : 0 < d)
    {ν : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)] {φ : ι → (Fin d → ℝ) →ᵇ ℝ}
    {p : ι → ℝ} {f : (Fin d → ℝ) →ᵇ ℝ} {c : ℝ} {μ : Measure (Fin d → ℝ)}
    {ψ : Fin d → (ℝ →ᵇ ℝ)} {b : ι → ℝ} (hμ : μ ∈ consistentMeasures ν φ p)
    (hsb : (ψ, b) ∈ superhedgingStrategies φ f) (hcost : strategyCost ν p ψ b = c)
    (hint : ∫ x, f x ∂μ = c) : superhedgingPrice ν φ p f = c := by
  refine le_antisymm ?_ (hint ▸ reference_le_superhedgingPrice hd ν φ p f μ hμ)
  rw [superhedgingPrice_def, ← hcost]
  exact csInf_le (bddBelow_strategyCost_image hd (noArbitrage_of_mem_consistentMeasures hμ) f)
    ⟨(ψ, b), hsb, rfl⟩
/-- Packages a nonnegative continuous single-asset payoff on `ℝ` capped at `M ≥ 0` into BCF. -/
def capped1DBCF (g : ℝ → ℝ) (hg : Continuous g) (h0 : ∀ t, 0 ≤ g t) (M : ℝ)
    (hM : 0 ≤ M) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun t ↦ min M (g t), continuous_const.min hg⟩ M fun s t ↦ by
    rw [Real.dist_eq]; change |min M (g s) - min M (g t)| ≤ M
    have := le_min hM (h0 s); have := min_le_left M (g s)
    have := le_min hM (h0 t); have := min_le_left M (g t)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
@[simp, grind =] theorem capped1DBCF_apply (g : ℝ → ℝ) (hg : Continuous g) (h0 : ∀ t, 0 ≤ g t)
    (M : ℝ) (hM : 0 ≤ M) (t : ℝ) : capped1DBCF g hg h0 M hM t = min M (g t) := by rfl
private def rampPayoffBCF : ℝ →ᵇ ℝ :=
  capped1DBCF (fun t ↦ max (t - 9) 0) (by fun_prop) (fun _ ↦ le_max_right _ 0) 10 (by norm_num)
private lemma monotone_rampPayoffBCF : Monotone rampPayoffBCF :=
  fun _ _ hab ↦ min_le_min_left 10 (max_le_max_right 0 (sub_le_sub_right hab 9))
private def threeAssetBasePsi : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.const ℝ 1 + (9 : ℝ) • capped1DBCF (fun t ↦ max (t - 12) 0)
    (by fun_prop) (fun _ ↦ le_max_right _ 0) 1 zero_le_one
private lemma monotone_threeAssetBasePsi : Monotone threeAssetBasePsi := fun _ _ hab ↦
  add_le_add_right (mul_le_mul_of_nonneg_left
    (min_le_min_left 1 (max_le_max_right 0 (sub_le_sub_right hab 12))) (by norm_num)) 1
/-- Marginal family `ν₃ : Fin 3 → Measure ℝ` for the 3-asset call-on-max market witness. -/
def threeAssetMarginal : Fin 3 → Measure ℝ := fun _ ↦ twoPointMarginal
/-- Traded 2-asset call-on-max options capped at `10` in the 3-asset market witness. -/
def threeAssetTradedPayoffs : Fin 3 → (Fin 3 → ℝ) →ᵇ ℝ
  | 0 => cappedCallOnMax {0, 1} ⟨0, by decide⟩ 9 10 (by norm_num)
  | 1 => cappedCallOnMax {1, 2} ⟨1, by decide⟩ 9 10 (by norm_num)
  | 2 => cappedCallOnMax {0, 2} ⟨0, by decide⟩ 9 10 (by norm_num)
/-- Traded option prices `p₃ i = 2` for the 3-asset call-on-max market witness. -/
def threeAssetTradedPrices : Fin 3 → ℝ := fun _ ↦ 2
/-- Target 3-asset call-on-max payoff `(x₀ ∨ x₁ ∨ x₂ - 9)⁺` capped at `10`. -/
def threeAssetTargetPayoff : (Fin 3 → ℝ) →ᵇ ℝ :=
  cappedCallOnMax Finset.univ ⟨0, by decide⟩ 9 10 (by norm_num)
private def threeAssetRefPts : Fin 5 → Fin 3 → ℝ
  | 0 => ![12, 12, 12] | 1 => ![12, 8, 8] | 2 => ![8, 12, 8] | 3 => ![8, 8, 12] | 4 => ![8, 8, 8]
private def threeAssetRefWeights : Fin 5 → ℝ≥0
  | 0 => 1 / 3 | 1 => 1 / 6 | 2 => 1 / 6 | 3 => 1 / 6 | 4 => 1 / 6
/-- Explicit 3-asset consistent pricing measure matching `threeAssetMarginal` and prices `2`. -/
def threeAssetRefMeasure : Measure (Fin 3 → ℝ) :=
  ∑ k : Fin 5, (threeAssetRefWeights k : ℝ≥0∞) • Measure.dirac (threeAssetRefPts k)
private lemma eval_sup_pair (a b : Fin 3) (hab : a ≠ b)
    (hS : ({a, b} : Finset (Fin 3)).Nonempty) (x : Fin 3 → ℝ) :
    ({a, b} : Finset (Fin 3)).sup' hS x = max (x a) (x b) :=
  (Finset.sup'_congr hS (show ({a, b} : Finset (Fin 3)) = Finset.cons a {b} (by simp [hab]) by
    ext; simp) fun _ _ ↦ rfl).trans
    (by rw [Finset.sup'_cons (Finset.singleton_nonempty b), Finset.sup'_singleton])
private lemma threeAssetTradedPayoffs_eval (x : Fin 3 → ℝ) :
    threeAssetTradedPayoffs 0 x = min 10 (max (max (x 0) (x 1) - 9) 0) ∧
    threeAssetTradedPayoffs 1 x = min 10 (max (max (x 1) (x 2) - 9) 0) ∧
    threeAssetTradedPayoffs 2 x = min 10 (max (max (x 0) (x 2) - 9) 0) :=
  ⟨congrArg (fun u ↦ min 10 (max (u - 9) 0)) (eval_sup_pair 0 1 (by decide) _ x),
   congrArg (fun u ↦ min 10 (max (u - 9) 0)) (eval_sup_pair 1 2 (by decide) _ x),
   congrArg (fun u ↦ min 10 (max (u - 9) 0)) (eval_sup_pair 0 2 (by decide) _ x)⟩
private lemma threeAssetTargetPayoff_apply (x : Fin 3 → ℝ) :
    threeAssetTargetPayoff x = min 10 (max (max (x 0) (max (x 1) (x 2)) - 9) 0) := by
  have huniv : (Finset.univ : Finset (Fin 3)) =
      Finset.cons 0 (Finset.cons 1 ({2} : Finset (Fin 3)) (by decide)) (by decide) := by decide
  refine congrArg (fun u ↦ min 10 (max (u - 9) 0))
    ((Finset.sup'_congr _ huniv fun _ _ ↦ rfl).trans ?_)
  rw [Finset.sup'_cons (Finset.cons_nonempty (by decide)),
    Finset.sup'_cons (Finset.singleton_nonempty 2), Finset.sup'_singleton]

/-- `threeAssetRefMeasure` belongs to `consistentMeasures` for the 3-asset market witness. -/
theorem threeAssetRefMeasure_mem_consistentMeasures :
    threeAssetRefMeasure ∈
      consistentMeasures threeAssetMarginal threeAssetTradedPayoffs threeAssetTradedPrices := by
  have hz := fun x ↦ (threeAssetTradedPayoffs_eval x).1
  have ho := fun x ↦ (threeAssetTradedPayoffs_eval x).2.1
  have ht := fun x ↦ (threeAssetTradedPayoffs_eval x).2.2
  refine mem_consistentMeasures_twoPoint_dirac threeAssetRefWeights threeAssetRefPts
    threeAssetTradedPayoffs threeAssetTradedPrices
    (by norm_num [Fin.sum_univ_five, threeAssetRefWeights])
    (fun k j ↦ by fin_cases k <;> fin_cases j <;> simp [threeAssetRefPts])
    (fun j ↦ by
      fin_cases j <;> norm_num [Fin.sum_univ_five, threeAssetRefPts, threeAssetRefWeights])
    (fun j ↦ by
      fin_cases j <;> norm_num [Fin.sum_univ_five, threeAssetRefPts, threeAssetRefWeights])
    fun i ↦ ?_
  fin_cases i <;> norm_num [Fin.sum_univ_five, threeAssetRefPts, threeAssetRefWeights, hz, ho, ht,
    threeAssetTradedPrices]

/-- Concrete 3-asset call-on-max market witness verifying joint consistency, absence of uniform
strong arbitrage, exact superhedging price `5 / 2`, and strict improvement over Base `3`. -/
theorem threeAssetCallOnMaxWitness :
    (∀ j, IsProbabilityMeasure (threeAssetMarginal j)) ∧
    (consistentMeasures threeAssetMarginal threeAssetTradedPayoffs
      threeAssetTradedPrices).Nonempty ∧
    ¬ ExistsUniformStrongArbitrage threeAssetMarginal threeAssetTradedPayoffs
      threeAssetTradedPrices ∧
    superhedgingPrice threeAssetMarginal threeAssetTradedPayoffs threeAssetTradedPrices
      threeAssetTargetPayoff = 5 / 2 ∧
    superhedgingPrice threeAssetMarginal (Empty.elim : Empty → (Fin 3 → ℝ) →ᵇ ℝ) Empty.elim
      threeAssetTargetPayoff = 3 := by
  have hprob : ∀ j, IsProbabilityMeasure (threeAssetMarginal j) :=
    fun _ ↦ instIsProbabilityMeasureTwoPointMarginal
  refine ⟨hprob, ⟨threeAssetRefMeasure, threeAssetRefMeasure_mem_consistentMeasures⟩,
    noArbitrage_of_mem_consistentMeasures threeAssetRefMeasure_mem_consistentMeasures, ?_, ?_⟩
  · refine superhedgingPrice_eq_of_witness (by decide) threeAssetRefMeasure_mem_consistentMeasures
      (ψ := fun _ ↦ (-(1 / 3 : ℝ)) • rampPayoffBCF) (b := fun _ ↦ 2 / 3) (fun x ↦ ?_) ?_ ?_
    · obtain ⟨hz, ho, ht⟩ := threeAssetTradedPayoffs_eval x; rw [threeAssetTargetPayoff_apply]
      simp only [strategyPayoff_apply, Fin.sum_univ_three, smul_apply, smul_eq_mul, hz, ho, ht]
      change rampPayoffBCF (max (x 0) (max (x 1) (x 2))) ≤
        -(1 / 3) * rampPayoffBCF (x 0) + -(1 / 3) * rampPayoffBCF (x 1) +
          -(1 / 3) * rampPayoffBCF (x 2) + (2 / 3 * rampPayoffBCF (max (x 0) (x 1)) +
          2 / 3 * rampPayoffBCF (max (x 1) (x 2)) + 2 / 3 * rampPayoffBCF (max (x 0) (x 2)))
      simp_rw [monotone_rampPayoffBCF.map_max]
      set u := rampPayoffBCF (x 0); set v := rampPayoffBCF (x 1); set w := rampPayoffBCF (x 2)
      simp only [max_def]; split_ifs <;> linarith
    · simp only [strategyCost_def, Fin.sum_univ_three, threeAssetMarginal, threeAssetTradedPrices]
      rw [integral_twoPointMarginal]; simp [rampPayoffBCF]; norm_num
    · rw [threeAssetRefMeasure, integral_finsetSum_dirac]
      norm_num [Fin.sum_univ_five, threeAssetRefPts, threeAssetRefWeights,
        threeAssetTargetPayoff_apply]
  · let bPts : Fin 4 → Fin 3 → ℝ :=
      fun | 0 => ![12, 12, 12] | 1 => ![12, 8, 8] | 2 => ![8, 12, 8] | 3 => ![8, 8, 12]
    have hb_mem : (∑ k : Fin 4, ((1 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (bPts k)) ∈
        consistentMeasures threeAssetMarginal (Empty.elim : Empty → (Fin 3 → ℝ) →ᵇ ℝ) Empty.elim :=
      mem_consistentMeasures_twoPoint_dirac (fun _ ↦ 1 / 4) bPts _ Empty.elim
        (by norm_num [Fin.sum_univ_four]) (fun k j ↦ by fin_cases k <;> fin_cases j <;> simp [bPts])
        (fun j ↦ by fin_cases j <;> norm_num [Fin.sum_univ_four, bPts])
        (fun j ↦ by fin_cases j <;> norm_num [Fin.sum_univ_four, bPts]) fun i ↦ i.elim
    refine superhedgingPrice_eq_of_witness (by decide) hb_mem
      (ψ := fun _ ↦ threeAssetBasePsi) (b := 0) (fun x ↦ ?_) ?_ ?_
    · rw [threeAssetTargetPayoff_apply]
      simp only [strategyPayoff_apply, Fin.sum_univ_three, Fintype.sum_empty, add_zero]
      have hge : ∀ t : ℝ, 1 ≤ threeAssetBasePsi t := fun t ↦ by
        change 1 ≤ 1 + 9 * min 1 (max (t - 12) 0)
        linarith [le_min zero_le_one (le_max_right (t - 12) 0)]
      set m := max (x 0) (max (x 1) (x 2))
      have hbound : min 10 (max (m - 9) 0) ≤ threeAssetBasePsi m + 2 := by
        change min 10 (max (m - 9) 0) ≤ (1 + 9 * min 1 (max (m - 12) 0)) + 2
        simp only [min_def, max_def]; split_ifs <;> linarith
      have hsum : threeAssetBasePsi m + 2 ≤
          threeAssetBasePsi (x 0) + threeAssetBasePsi (x 1) + threeAssetBasePsi (x 2) := by
        rw [(monotone_threeAssetBasePsi.map_max).trans
          (congrArg _ monotone_threeAssetBasePsi.map_max)]
        have := hge (x 0); have := hge (x 1); have := hge (x 2)
        simp only [max_def]; split_ifs <;> linarith
      linarith
    · simp only [strategyCost_def, Fin.sum_univ_three, threeAssetMarginal, Fintype.sum_empty,
        add_zero]; rw [integral_twoPointMarginal]; simp [threeAssetBasePsi]; norm_num
    · rw [integral_finsetSum_dirac]
      norm_num [Fin.sum_univ_four, bPts, threeAssetTargetPayoff_apply]
/-- Counterexample showing `superhedgingPrice` is strictly subadditive: in the 3-asset Base
market, `Φ(f + -f) = 0 < 3 / 2 ≤ Φ(f) + Φ(-f)` for `f = threeAssetTargetPayoff`. -/
theorem superhedgingPrice_not_additive_witness :
    (∀ j, IsProbabilityMeasure (threeAssetMarginal j)) ∧
    ¬ ExistsUniformStrongArbitrage (ι := Empty) threeAssetMarginal Empty.elim Empty.elim ∧
    superhedgingPrice (ι := Empty) threeAssetMarginal Empty.elim Empty.elim
      (threeAssetTargetPayoff + -threeAssetTargetPayoff) = 0 ∧
    3 / 2 ≤ superhedgingPrice (ι := Empty) threeAssetMarginal Empty.elim Empty.elim
        threeAssetTargetPayoff + superhedgingPrice (ι := Empty) threeAssetMarginal Empty.elim
        Empty.elim (-threeAssetTargetPayoff) ∧
    superhedgingPrice (ι := Empty) threeAssetMarginal Empty.elim Empty.elim
      (threeAssetTargetPayoff + -threeAssetTargetPayoff) <
      superhedgingPrice (ι := Empty) threeAssetMarginal Empty.elim Empty.elim
        threeAssetTargetPayoff + superhedgingPrice (ι := Empty) threeAssetMarginal Empty.elim
        Empty.elim (-threeAssetTargetPayoff) := by
  have hprob : ∀ j, IsProbabilityMeasure (threeAssetMarginal j) :=
    fun _ ↦ instIsProbabilityMeasureTwoPointMarginal
  let cPts : Fin 2 → Fin 3 → ℝ := fun | 0 => ![8, 8, 8] | 1 => ![12, 12, 12]
  have hc_mem : (∑ k : Fin 2, ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (cPts k)) ∈
      consistentMeasures threeAssetMarginal (Empty.elim : Empty → (Fin 3 → ℝ) →ᵇ ℝ) Empty.elim :=
    mem_consistentMeasures_twoPoint_dirac (fun _ ↦ 1 / 2) cPts _ Empty.elim
      (by norm_num [Fin.sum_univ_two]) (fun k j ↦ by fin_cases k <;> fin_cases j <;> simp [cPts])
      (fun j ↦ by fin_cases j <;> norm_num [Fin.sum_univ_two, cPts])
      (fun j ↦ by fin_cases j <;> norm_num [Fin.sum_univ_two, cPts]) fun i ↦ i.elim
  have hNA := noArbitrage_of_mem_consistentMeasures hc_mem
  have h0 : superhedgingPrice (ι := Empty) threeAssetMarginal Empty.elim Empty.elim
      (threeAssetTargetPayoff + -threeAssetTargetPayoff) = 0 := by
    rw [show threeAssetTargetPayoff + -threeAssetTargetPayoff =
      BoundedContinuousFunction.const (Fin 3 → ℝ) 0 by ext; simp,
      superhedgingPrice_const (by decide) hNA 0]
  have hint_neg : ∫ x, (-threeAssetTargetPayoff) x
      ∂(∑ k : Fin 2, ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (cPts k)) = -(3 / 2 : ℝ) := by
    rw [integral_finsetSum_dirac]; norm_num [Fin.sum_univ_two, cPts, threeAssetTargetPayoff_apply]
  have hneg := hint_neg ▸ reference_le_superhedgingPrice (by decide) threeAssetMarginal Empty.elim
    Empty.elim (-threeAssetTargetPayoff) _ hc_mem
  have hf := threeAssetCallOnMaxWitness.2.2.2.2; exact ⟨hprob, hNA, h0, by linarith, by linarith⟩
/-- Counterexample showing `superhedgingStrategies` is not additive: `(0, 0)` belongs to
`Θ(f + -f) \ (Θ(f) + Θ(-f))` for `f = threeAssetTargetPayoff`. -/
theorem superhedgingStrategies_not_additive_witness :
    ((0 : Fin 3 → (ℝ →ᵇ ℝ)), (0 : Empty → ℝ)) ∈
      superhedgingStrategies (ι := Empty) Empty.elim
        (threeAssetTargetPayoff + -threeAssetTargetPayoff) \
      (superhedgingStrategies (ι := Empty) Empty.elim threeAssetTargetPayoff +
        superhedgingStrategies (ι := Empty) Empty.elim (-threeAssetTargetPayoff)) ∧
    superhedgingStrategies (ι := Empty) Empty.elim
        (threeAssetTargetPayoff + -threeAssetTargetPayoff) ≠
      superhedgingStrategies (ι := Empty) Empty.elim threeAssetTargetPayoff +
        superhedgingStrategies (ι := Empty) Empty.elim (-threeAssetTargetPayoff) := by
  obtain ⟨hprob, hNA, _, h32, _⟩ := superhedgingPrice_not_additive_witness
  have hmem : ((0 : Fin 3 → (ℝ →ᵇ ℝ)), (0 : Empty → ℝ)) ∈
      superhedgingStrategies (ι := Empty) Empty.elim
        (threeAssetTargetPayoff + -threeAssetTargetPayoff) := fun x ↦ by simp
  have hnot : ((0 : Fin 3 → (ℝ →ᵇ ℝ)), (0 : Empty → ℝ)) ∉
      superhedgingStrategies (ι := Empty) Empty.elim threeAssetTargetPayoff +
        superhedgingStrategies (ι := Empty) Empty.elim (-threeAssetTargetPayoff) := by
    rintro ⟨⟨ψ₁, b₁⟩, h₁, ⟨ψ₂, b₂⟩, h₂, hsum⟩
    have hc1 : superhedgingPrice (ι := Empty) threeAssetMarginal Empty.elim Empty.elim
        threeAssetTargetPayoff ≤ strategyCost threeAssetMarginal Empty.elim ψ₁ b₁ := by
      rw [superhedgingPrice_def]
      exact csInf_le (bddBelow_strategyCost_image (by decide) hNA _) ⟨(ψ₁, b₁), h₁, rfl⟩
    have hc2 : superhedgingPrice (ι := Empty) threeAssetMarginal Empty.elim Empty.elim
        (-threeAssetTargetPayoff) ≤ strategyCost threeAssetMarginal Empty.elim ψ₂ b₂ := by
      rw [superhedgingPrice_def]
      exact csInf_le (bddBelow_strategyCost_image (by decide) hNA _) ⟨(ψ₂, b₂), h₂, rfl⟩
    have h1 : ψ₁ + ψ₂ = 0 := congrArg Prod.fst hsum; have h2 : b₁ + b₂ = 0 := congrArg Prod.snd hsum
    have hcost0 : strategyCost threeAssetMarginal Empty.elim (ψ₁ + ψ₂) (b₁ + b₂) = 0 := by
      rw [h1, h2]; simp [strategyCost_def]
    rw [strategyCost_add] at hcost0; linarith
  exact ⟨⟨hmem, hnot⟩, fun heq ↦ hnot (heq ▸ hmem)⟩
/-- Marginal family `ν₂ : Fin 2 → Measure ℝ` for the 2-asset multi-asset option witness. -/
def twoAssetMarginal : Fin 2 → Measure ℝ := fun _ ↦ twoPointMarginal
/-- Traded 2-asset call-on-max option `(x₀ ∨ x₁ - 9)⁺` (capped at `10`) with price `2`. -/
def twoAssetTradedPayoff : Unit → (Fin 2 → ℝ) →ᵇ ℝ :=
  fun _ ↦ cappedCallOnMax Finset.univ ⟨0, by decide⟩ 9 10 (by norm_num)
/-- Traded price `2` for the 2-asset call-on-max option. -/
def twoAssetTradedPrice : Unit → ℝ := fun _ ↦ 2
/-- Target 2-asset call-on-min option `(x₀ ∧ x₁ - 9)⁺` (capped at `10`). -/
def twoAssetTargetPayoff : (Fin 2 → ℝ) →ᵇ ℝ :=
  cappedCallOnMin Finset.univ ⟨0, by decide⟩ 9 10 (by norm_num)
/-- Concrete 2-asset market witness verifying joint consistency, absence of uniform strong
arbitrage, and exact superhedging price `1` for call-on-min given call-on-max price `2`. -/
theorem twoAssetCallOnMaxWitness :
    (∀ j, IsProbabilityMeasure (twoAssetMarginal j)) ∧
    (consistentMeasures twoAssetMarginal twoAssetTradedPayoff twoAssetTradedPrice).Nonempty ∧
    ¬ ExistsUniformStrongArbitrage twoAssetMarginal twoAssetTradedPayoff twoAssetTradedPrice ∧
    superhedgingPrice twoAssetMarginal twoAssetTradedPayoff twoAssetTradedPrice
      twoAssetTargetPayoff = 1 := by
  have hprob : ∀ j, IsProbabilityMeasure (twoAssetMarginal j) :=
    fun _ ↦ instIsProbabilityMeasureTwoPointMarginal
  have huniv : (Finset.univ : Finset (Fin 2)) =
      Finset.cons 0 ({1} : Finset (Fin 2)) (by decide) := by decide
  have htr : ∀ u x, twoAssetTradedPayoff u x = min 10 (max (max (x 0) (x 1) - 9) 0) := fun _ x ↦
    congrArg (fun z ↦ min 10 (max (z - 9) 0)) ((Finset.sup'_congr _ huniv fun _ _ ↦ rfl).trans
      (by rw [Finset.sup'_cons (Finset.singleton_nonempty 1), Finset.sup'_singleton]))
  have htg : ∀ x, twoAssetTargetPayoff x = min 10 (max (min (x 0) (x 1) - 9) 0) := fun x ↦
    congrArg (fun z ↦ min 10 (max (z - 9) 0)) ((Finset.inf'_congr _ huniv fun _ _ ↦ rfl).trans
      (by rw [Finset.inf'_cons (Finset.singleton_nonempty 1), Finset.inf'_singleton]))
  let rPts : Fin 4 → Fin 2 → ℝ :=
    fun | 0 => ![12, 12] | 1 => ![12, 8] | 2 => ![8, 12] | 3 => ![8, 8]
  let rW : Fin 4 → ℝ≥0 := fun | 0 => 1 / 3 | 1 => 1 / 6 | 2 => 1 / 6 | 3 => 1 / 3
  have hμ : (∑ k : Fin 4, (rW k : ℝ≥0∞) • Measure.dirac (rPts k)) ∈
      consistentMeasures twoAssetMarginal twoAssetTradedPayoff twoAssetTradedPrice :=
    mem_consistentMeasures_twoPoint_dirac rW rPts twoAssetTradedPayoff twoAssetTradedPrice
      (by norm_num [Fin.sum_univ_four, rW])
      (fun k j ↦ by fin_cases k <;> fin_cases j <;> simp [rPts])
      (fun j ↦ by fin_cases j <;> norm_num [Fin.sum_univ_four, rPts, rW])
      (fun j ↦ by fin_cases j <;> norm_num [Fin.sum_univ_four, rPts, rW])
      fun _ ↦ by norm_num [Fin.sum_univ_four, rPts, rW, htr, twoAssetTradedPrice]
  refine ⟨hprob, ⟨_, hμ⟩, noArbitrage_of_mem_consistentMeasures hμ, ?_⟩
  refine superhedgingPrice_eq_of_witness (by decide) hμ
    (ψ := fun _ ↦ rampPayoffBCF) (b := fun _ ↦ -1) (fun x ↦ ?_) ?_ ?_
  · rw [htg]; simp only [strategyPayoff_apply, Fin.sum_univ_two, Finset.univ_unique,
      Finset.sum_singleton, htr]
    change rampPayoffBCF (min (x 0) (x 1)) ≤
      rampPayoffBCF (x 0) + rampPayoffBCF (x 1) + -1 * rampPayoffBCF (max (x 0) (x 1))
    simp_rw [monotone_rampPayoffBCF.map_min, monotone_rampPayoffBCF.map_max]
    set u := rampPayoffBCF (x 0); set v := rampPayoffBCF (x 1)
    simp only [min_def, max_def]; split_ifs <;> linarith
  · simp only [strategyCost_def, Fin.sum_univ_two, Finset.univ_unique, Finset.sum_singleton,
      twoAssetMarginal, twoAssetTradedPrice]
    rw [integral_twoPointMarginal]; simp [rampPayoffBCF]; norm_num
  · rw [integral_finsetSum_dirac]; norm_num [Fin.sum_univ_four, rPts, rW, htg]

end Papers.arxiv_2404_02343

end
