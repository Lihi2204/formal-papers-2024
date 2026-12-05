module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thibaut Mastrolia, Tianrui Xu, "Clearing
   time randomization and transaction fees for auction market design", arXiv:2405.09764 (v1),
   https://arxiv.org/abs/2405.09764. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09764.ClearingPrice
public import Papers.arxiv_2405_09764.MarketModel
public import TauCeti.Probability.Distributions.Poisson.Basic

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Optimal Arrival Time and Conditional Expected Payoff

This module formalizes the strategic seller's conditional expected payoff kernel, its
Poisson-mixture and Gaussian-integral expansion, the compact-domain optimal submission mean
selector, and the monotonicity of the strategic seller's optimal value function in the arrival
time (`Theorem \ref{thm:discretetra}`).

## Main declarations

* **Future law and conditional payoff kernel**: `futureArrivalLaw`, `condStratPayoff`,
  `integrable_condStratPayoff_integrand`, `stratArrivalValue`, `condExp_stratPayoff_ae_eq`,
  `stratArrivalValue_eq_integral_condStratPayoff`.
* **Poisson-mixture and Gaussian integral expansion**: `condStratPayoff_eq_tsum_gaussian`.
* **Continuity and optimal mean selector**: `continuous_condStratPayoff_prod`,
  `continuous_condStratPayoff`, `optMeanOn`, `optMeanBox`, `optMeanOn_mem_Icc`,
  `condStratPayoff_le_optMeanOn`, `optMeanOn_le_of_isMaxOn`, `measurable_optMeanOn_history`.
* **Arrival-time monotonicity (`Theorem \ref{thm:discretetra}`)**:
  `stratArrivalValue_mono_of_dom`, `stratOptimalValueOn`, `stratOptimalValueOn_mono`,
  `stratOptimalValueOn_le_terminal`, `stratOptimalValueBox`, `stratOptimalValueBox_mono`,
  `stratOptimalValueBox_le_terminal`.

## Source correspondence

Anchored to `main-final-arxiv.tex` (`arXiv:2405.09764v1`):

* Section 2.3.1 (`\eqref{eq:choosemu_basic}`, `\eqref{Eq:discretetrader}`, Remark 2.2, and
  `Theorem \ref{thm:discretetra}`): `futureArrivalLaw`, `condStratPayoff`, `stratArrivalValue`,
  `condExp_stratPayoff_ae_eq`, `stratArrivalValue_eq_integral_condStratPayoff`, `optMeanOn`,
  `stratArrivalValue_mono_of_dom`, `stratOptimalValueOn`, `stratOptimalValueOn_mono`,
  `stratOptimalValueOn_le_terminal`.
* Section 2.4 (bounded submission-mean domain `[\mu_g^* - 4\sigma, \mu_g^* + 4\sigma]`):
  `optMeanBox`, `stratOptimalValueBox`, `stratOptimalValueBox_mono`,
  `stratOptimalValueBox_le_terminal`.
* Appendix A.1 (`\label{appendix:discrete}`): `condStratPayoff_eq_tsum_gaussian`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2405_09764

/-! ### Section 1: Future Law, Conditional Expected Payoff, and Markov Representation -/

section ConditionalPayoff

/-- Joint law of post-`t` auction randomness on `(t, T]` under subjective means `muGStar` and
`muGMM`: Poisson future arrival count `m ~ Po((Λ (t, T]).toNNReal)`, i.i.d. Gaussian future
market-maker prices `(P_{N_t + j})`, efficient price `P^*`, and submission noise `Z`. -/
def futureArrivalLaw (Λ : Measure ℝ≥0) (t T : ℝ≥0) (muGStar muGMM sigma : ℝ) :
    Measure (ℕ × (ℕ → ℝ) × ℝ × ℝ) :=
  (poissonMeasure (Λ (Ioc t T)).toNNReal).prod
    ((Measure.infinitePi (fun _ : ℕ ↦ gaussianReal muGMM (sigmaSq sigma))).prod
      ((gaussianReal muGStar (sigmaSq sigma)).prod (gaussianReal 0 (sigmaSq sigma))))

/-- Definitional unfolding of `futureArrivalLaw`. -/
theorem futureArrivalLaw_def (Λ : Measure ℝ≥0) (t T : ℝ≥0) (muGStar muGMM sigma : ℝ) :
    futureArrivalLaw Λ t T muGStar muGMM sigma =
      (poissonMeasure (Λ (Ioc t T)).toNNReal).prod
        ((Measure.infinitePi (fun _ : ℕ ↦ gaussianReal muGMM (sigmaSq sigma))).prod
          ((gaussianReal muGStar (sigmaSq sigma)).prod (gaussianReal 0 (sigmaSq sigma)))) := by
  rfl

/-- Conditional expected payoff of the strategic seller arriving at time `t` with current count
`n`, cumulative limit-price sum `S`, and target submission mean `μ`. -/
def condStratPayoff (Λ : Measure ℝ≥0) (t T : ℝ≥0) (K muGStar muGMM sigma : ℝ)
    (n : ℕ) (S μ : ℝ) : ℝ :=
  ∫ y : ℕ × (ℕ → ℝ) × ℝ × ℝ,
    stratPayoffOfSum K (n + y.1) (S + ∑ j ∈ Finset.range y.1, y.2.1 j) y.2.2.1 (μ + y.2.2.2)
    ∂(futureArrivalLaw Λ t T muGStar muGMM sigma)

/-- Definitional unfolding of `condStratPayoff`. -/
theorem condStratPayoff_def (Λ : Measure ℝ≥0) (t T : ℝ≥0) (K muGStar muGMM sigma : ℝ)
    (n : ℕ) (S μ : ℝ) :
    condStratPayoff Λ t T K muGStar muGMM sigma n S μ =
      ∫ y : ℕ × (ℕ → ℝ) × ℝ × ℝ,
        stratPayoffOfSum K (n + y.1) (S + ∑ j ∈ Finset.range y.1, y.2.1 j) y.2.2.1 (μ + y.2.2.2)
        ∂(futureArrivalLaw Λ t T muGStar muGMM sigma) := by
  rfl

private lemma measurable_stratPayoffOfSum (K : ℝ) :
    Measurable (fun q : ℕ × ℝ × ℝ × ℝ ↦ stratPayoffOfSum K q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  refine measurable_from_prod_countable_right fun n ↦ ?_
  dsimp only [stratPayoffOfSum_def]
  refine Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_lt (measurable_snd.comp measurable_snd)
      (measurable_fst.div_const (n : ℝ))
  · fun_prop

private lemma measurable_futurePayoffIntegrand (K : ℝ) (n : ℕ) (S μ : ℝ) :
    Measurable (fun y : ℕ × (ℕ → ℝ) × ℝ × ℝ ↦
      stratPayoffOfSum K (n + y.1) (S + ∑ j ∈ Finset.range y.1, y.2.1 j)
        y.2.2.1 (μ + y.2.2.2)) := by
  have hsum : Measurable (fun z : ℕ × (ℕ → ℝ) ↦ ∑ j ∈ Finset.range z.1, z.2 j) := by
    refine measurable_from_prod_countable_right fun m ↦ ?_
    dsimp only
    exact Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
  have hmap : Measurable (fun y : ℕ × (ℕ → ℝ) × ℝ × ℝ ↦
      (n + y.1, S + ∑ j ∈ Finset.range y.1, y.2.1 j, y.2.2.1, μ + y.2.2.2)) :=
    (measurable_const.add measurable_fst).prodMk
      ((measurable_const.add
          (hsum.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))).prodMk
        ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
          (measurable_const.add (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
  exact (measurable_stratPayoffOfSum K).comp hmap

private lemma sq_sum_abs_le_mul_sum_sq (m : ℕ) (p : ℕ → ℝ) :
    (∑ j ∈ Finset.range m, |p j|) ^ 2 ≤ (m : ℝ) * ∑ j ∈ Finset.range m, (p j) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hdiff : 0 ≤ ∑ j ∈ Finset.range m, (|p j| - |p m|) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : ∑ j ∈ Finset.range m, (|p j| - |p m|) ^ 2 =
        (∑ j ∈ Finset.range m, (p j) ^ 2) -
          2 * (∑ j ∈ Finset.range m, |p j|) * |p m| + (m : ℝ) * (p m) ^ 2 := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, sq_abs,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    push_cast
    have hpm : |p m| ^ 2 = p m ^ 2 := sq_abs (p m)
    nlinarith

private lemma sq_add_four_le (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

private lemma payoff_uniform_bound (K : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {S S₀ μ μ₀ Cμ : ℝ} (hCμ : 0 ≤ Cμ) (hS : |S - S₀| ≤ 1) (hμ : |μ - μ₀| ≤ Cμ)
    (y : ℕ × (ℕ → ℝ) × ℝ × ℝ) :
    ‖stratPayoffOfSum K (n + y.1) (S + ∑ j ∈ Finset.range y.1, y.2.1 j)
      y.2.2.1 (μ + y.2.2.2)‖ ≤
      4 * |K| * ((|S₀| + |μ₀| + 1 + Cμ) ^ 2 +
        (y.1 : ℝ) * ∑ j ∈ Finset.range y.1, (y.2.1 j) ^ 2 +
        y.2.2.2 ^ 2 + y.2.2.1 ^ 2) := by
  rw [Real.norm_eq_abs]
  have hpos : 0 < n + y.1 := by omega
  have hge1 : (1 : ℝ) ≤ (n + y.1 : ℕ) := by exact_mod_cast (show 1 ≤ n + y.1 by omega)
  set F := ∑ j ∈ Finset.range y.1, y.2.1 j
  have hS_abs : |S| ≤ |S₀| + 1 := by
    have := abs_add_le (S - S₀) S₀; rw [sub_add_cancel] at this; linarith
  have hμ_abs : |μ| ≤ |μ₀| + Cμ := by
    have := abs_add_le (μ - μ₀) μ₀; rw [sub_add_cancel] at this; linarith
  have hdiv : |(S + F) / (n + y.1 : ℕ)| ≤ |S| + |F| := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n + y.1 : ℕ))]
    exact (div_le_self (abs_nonneg _) hge1).trans (abs_add_le S F)
  have h1 : |(S + F) / (n + y.1 : ℕ) - (μ + y.2.2.2)| ≤
      (|S₀| + |μ₀| + 1 + Cμ) + |F| + |y.2.2.2| + |y.2.2.1| := by
    have hsub := abs_sub ((S + F) / (n + y.1 : ℕ)) (μ + y.2.2.2)
    have hadd := abs_add_le μ y.2.2.2
    have hx := abs_nonneg y.2.2.1
    linarith
  have h2 : |(S + F) / (n + y.1 : ℕ)| + |μ + y.2.2.2| + |y.2.2.1| ≤
      (|S₀| + |μ₀| + 1 + Cμ) + |F| + |y.2.2.2| + |y.2.2.1| := by
    have hadd := abs_add_le μ y.2.2.2
    linarith
  have hF_sq : |F| ^ 2 ≤ (y.1 : ℝ) * ∑ j ∈ Finset.range y.1, (y.2.1 j) ^ 2 :=
    (pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) 2).trans
      (sq_sum_abs_le_mul_sum_sq y.1 y.2.1)
  have hprod : |(S + F) / (n + y.1 : ℕ) - (μ + y.2.2.2)| *
      (|(S + F) / (n + y.1 : ℕ)| + |μ + y.2.2.2| + |y.2.2.1|) ≤
      ((|S₀| + |μ₀| + 1 + Cμ) + |F| + |y.2.2.2| + |y.2.2.1|) ^ 2 := by
    rw [sq]; exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hsq4 := sq_add_four_le (|S₀| + |μ₀| + 1 + Cμ) |F| |y.2.2.2| |y.2.2.1|
  simp only [sq_abs] at hsq4
  have h4 : 4 * ((|S₀| + |μ₀| + 1 + Cμ) ^ 2 + |F| ^ 2 + y.2.2.2 ^ 2 + y.2.2.1 ^ 2) ≤
      4 * ((|S₀| + |μ₀| + 1 + Cμ) ^ 2 +
        (y.1 : ℝ) * ∑ j ∈ Finset.range y.1, y.2.1 j ^ 2 + y.2.2.2 ^ 2 + y.2.2.1 ^ 2) := by
    linarith
  have hsq_eq : F ^ 2 = |F| ^ 2 := (sq_abs F).symm
  rw [hsq_eq] at hsq4
  have hb := stratPayoffOfSum_bound K hpos (S + F) y.2.2.1 (μ + y.2.2.2)
  have hstep : |K| * (|(S + F) / (n + y.1 : ℕ) - (μ + y.2.2.2)| *
      (|(S + F) / (n + y.1 : ℕ)| + |μ + y.2.2.2| + |y.2.2.1|)) ≤
      4 * |K| * ((|S₀| + |μ₀| + 1 + Cμ) ^ 2 +
        (y.1 : ℝ) * ∑ j ∈ Finset.range y.1, y.2.1 j ^ 2 + y.2.2.2 ^ 2 + y.2.2.1 ^ 2) := by
    calc
      |K| * (|(S + F) / (n + y.1 : ℕ) - (μ + y.2.2.2)| *
          (|(S + F) / (n + y.1 : ℕ)| + |μ + y.2.2.2| + |y.2.2.1|))
          ≤ |K| * (4 * ((|S₀| + |μ₀| + 1 + Cμ) ^ 2 +
              (y.1 : ℝ) * ∑ j ∈ Finset.range y.1, y.2.1 j ^ 2 + y.2.2.2 ^ 2 + y.2.2.1 ^ 2)) :=
            mul_le_mul_of_nonneg_left (hprod.trans (hsq4.trans h4)) (abs_nonneg _)
      _ = 4 * |K| * ((|S₀| + |μ₀| + 1 + Cμ) ^ 2 +
            (y.1 : ℝ) * ∑ j ∈ Finset.range y.1, y.2.1 j ^ 2 + y.2.2.2 ^ 2 + y.2.2.1 ^ 2) := by
          ring
  exact hb.trans hstep

private lemma integrable_comp_of_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hmp : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : Measurable g) (hint : Integrable g ν) :
    Integrable (fun x ↦ g (f x)) μ :=
  (integrable_map_measure hg.aestronglyMeasurable hmp.measurable.aemeasurable).mp
    (hmp.map_eq.symm ▸ hint)

private lemma integrable_dominant_future (Λ : Measure ℝ≥0) (t T : ℝ≥0)
    (K muGStar muGMM sigma C : ℝ) :
    Integrable
      (fun y : ℕ × (ℕ → ℝ) × ℝ × ℝ ↦
        4 * |K| * (C + (y.1 : ℝ) * ∑ j ∈ Finset.range y.1, (y.2.1 j) ^ 2 +
          y.2.2.2 ^ 2 + y.2.2.1 ^ 2))
      (futureArrivalLaw Λ t T muGStar muGMM sigma) := by
  let r := (Λ (Ioc t T)).toNNReal
  let νM := poissonMeasure r
  let νP := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal muGMM (sigmaSq sigma))
  let νStar := gaussianReal muGStar (sigmaSq sigma)
  let νZ := gaussianReal 0 (sigmaSq sigma)
  have hsum_meas : Measurable (fun z : ℕ × (ℕ → ℝ) ↦
      (z.1 : ℝ) * ∑ j ∈ Finset.range z.1, (z.2 j) ^ 2) := by
    refine measurable_from_prod_countable_right fun m ↦ ?_
    dsimp only
    exact measurable_const.mul
      (Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).pow_const 2)
  have hP_sq (j : ℕ) : Integrable (fun p : ℕ → ℝ ↦ (p j) ^ 2) νP :=
    integrable_comp_of_mp
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal muGMM (sigmaSq sigma)) j)
      (measurable_id.pow_const 2) (memLp_id_gaussianReal 2).integrable_sq
  have hP_sum_int (m : ℕ) : Integrable (fun p : ℕ → ℝ ↦ ∑ j ∈ Finset.range m, (p j) ^ 2) νP := by
    induction m with
    | zero => simp
    | succ m ih => simp_rw [Finset.sum_range_succ]; exact ih.add (hP_sq m)
  have hP_int (m : ℕ) : Integrable (fun p : ℕ → ℝ ↦
      (m : ℝ) * ∑ j ∈ Finset.range m, (p j) ^ 2) νP :=
    (hP_sum_int m).const_mul _
  have hP_eval (m : ℕ) :
      ∫ p : ℕ → ℝ, (m : ℝ) * ∑ j ∈ Finset.range m, (p j) ^ 2 ∂νP =
        (m : ℝ) ^ 2 * ∫ x : ℝ, x ^ 2 ∂gaussianReal muGMM (sigmaSq sigma) := by
    rw [integral_const_mul]
    have hsum_eq : ∫ p : ℕ → ℝ, ∑ j ∈ Finset.range m, (p j) ^ 2 ∂νP =
        (m : ℝ) * ∫ x : ℝ, x ^ 2 ∂gaussianReal muGMM (sigmaSq sigma) := by
      induction m with
      | zero => simp
      | succ m ih =>
        simp_rw [Finset.sum_range_succ]
        rw [integral_add (hP_sum_int m) (hP_sq m), ih]
        have hterm : ∫ p : ℕ → ℝ, (p m) ^ 2 ∂νP =
            ∫ x : ℝ, x ^ 2 ∂gaussianReal muGMM (sigmaSq sigma) := by
          have hlaw_m : HasLaw (fun p : ℕ → ℝ ↦ (p m) ^ 2)
              ((gaussianReal muGMM (sigmaSq sigma)).map (fun x : ℝ ↦ x ^ 2)) νP :=
            ⟨((measurable_pi_apply m).pow_const 2).aemeasurable, by
              rw [show (fun p : ℕ → ℝ ↦ (p m) ^ 2) = (fun x : ℝ ↦ x ^ 2) ∘ Function.eval m by rfl,
                ← Measure.map_map (by fun_prop : Measurable (fun x : ℝ ↦ x ^ 2))
                  (measurable_pi_apply m),
                (measurePreserving_eval_infinitePi
                  (fun _ : ℕ ↦ gaussianReal muGMM (sigmaSq sigma)) m).map_eq]⟩
          exact hlaw_m.integral_eq.trans
            (integral_map (by fun_prop : Measurable (fun x : ℝ ↦ x ^ 2)).aemeasurable
              aestronglyMeasurable_id)
        rw [hterm]
        push_cast
        ring
    rw [hsum_eq]
    ring
  have hMP_int : Integrable (fun z : ℕ × (ℕ → ℝ) ↦
      (z.1 : ℝ) * ∑ j ∈ Finset.range z.1, (z.2 j) ^ 2) (νM.prod νP) := by
    rw [integrable_prod_iff hsum_meas.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall hP_int, ?_⟩
    simp_rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)), hP_eval]
    have hp2 : Integrable (fun m : ℕ ↦ (m : ℝ) ^ 2) νM := by
      simpa [Real.rpow_natCast] using
        TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r (p := 2) zero_le_two
    exact hp2.mul_const _
  change Integrable _ (νM.prod (νP.prod (νStar.prod νZ)))
  have hy1_int : Integrable (fun y : ℕ × (ℕ → ℝ) × ℝ × ℝ ↦
      (y.1 : ℝ) * ∑ j ∈ Finset.range y.1, (y.2.1 j) ^ 2) (νM.prod (νP.prod (νStar.prod νZ))) :=
    integrable_comp_of_mp ((MeasurePreserving.id νM).prod measurePreserving_fst) hsum_meas hMP_int
  have hyStar_int : Integrable (fun y : ℕ × (ℕ → ℝ) × ℝ × ℝ ↦ y.2.2.1 ^ 2)
      (νM.prod (νP.prod (νStar.prod νZ))) :=
    integrable_comp_of_mp
      (measurePreserving_fst.comp (measurePreserving_snd.comp measurePreserving_snd))
      (measurable_id.pow_const 2) (memLp_id_gaussianReal 2).integrable_sq
  have hyZ_int : Integrable (fun y : ℕ × (ℕ → ℝ) × ℝ × ℝ ↦ y.2.2.2 ^ 2)
      (νM.prod (νP.prod (νStar.prod νZ))) :=
    integrable_comp_of_mp
      (measurePreserving_snd.comp (measurePreserving_snd.comp measurePreserving_snd))
      (measurable_id.pow_const 2) (memLp_id_gaussianReal 2).integrable_sq
  exact (((integrable_const C).add hy1_int).add hyZ_int).add hyStar_int |>.const_mul (4 * |K|)

/-- The future payoff integrand defining `condStratPayoff` is integrable whenever `1 ≤ n`. -/
theorem integrable_condStratPayoff_integrand (Λ : Measure ℝ≥0) (t T : ℝ≥0)
    (K muGStar muGMM sigma : ℝ) {n : ℕ} (hn : 1 ≤ n) (S μ : ℝ) :
    Integrable
      (fun y : ℕ × (ℕ → ℝ) × ℝ × ℝ ↦
        stratPayoffOfSum K (n + y.1) (S + ∑ j ∈ Finset.range y.1, y.2.1 j) y.2.2.1 (μ + y.2.2.2))
      (futureArrivalLaw Λ t T muGStar muGMM sigma) := by
  refine (integrable_dominant_future Λ t T K muGStar muGMM sigma ((|S| + |μ| + 1 + 1) ^ 2)).mono'
    (measurable_futurePayoffIntegrand K n S μ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ ?_)
  exact payoff_uniform_bound K hn zero_le_one (by simp) (by simp) y

/-- Unconditional expected payoff of the strategic seller arriving at time `T` (or submitting at
an earlier time with strategy `μ`) under probability measure `P`. -/
def stratArrivalValue {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (𝒜 : AuctionSpace Ω)
    (T : ℝ≥0) (K : ℝ) (μ : Ω → ℝ) : ℝ :=
  ∫ ω, stratPayoff K (𝒜.N T ω) (fun i ↦ 𝒜.P i ω) (𝒜.PStar ω) (μ ω + 𝒜.Z ω) ∂P

/-- Definitional unfolding of `stratArrivalValue`. -/
theorem stratArrivalValue_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (𝒜 : AuctionSpace Ω) (T : ℝ≥0) (K : ℝ) (μ : Ω → ℝ) :
    stratArrivalValue P 𝒜 T K μ =
      ∫ ω, stratPayoff K (𝒜.N T ω) (fun i ↦ 𝒜.P i ω) (𝒜.PStar ω) (μ ω + 𝒜.Z ω) ∂P := by
  rfl

private def futureCountMap (t T : ℝ≥0) :
    Measure ℝ≥0 × (ℕ → ℝ) × ℝ × ℝ → ℕ × (ℕ → ℝ) × ℝ × ℝ :=
  fun u ↦ (⌊(u.1 (Ioc t T)).toNNReal⌋₊, u.2)

private lemma measurable_futureCountMap (t T : ℝ≥0) : Measurable (futureCountMap t T) :=
  (((Measure.measurable_coe measurableSet_Ioc).comp
    measurable_fst).ennreal_toNNReal.nat_floor).prodMk measurable_snd

private lemma map_futureCoord_futureCountMap {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {𝒜 : AuctionSpace Ω} {Λ : Measure ℝ≥0} [IsLocallyFiniteMeasure Λ]
    {muGStar muGMM sigma : ℝ} (hLaw : IsAuctionLaw P 𝒜 Λ muGStar muGMM sigma) (t T : ℝ≥0) :
    (P.map (futureCoord 𝒜 t)).map (futureCountMap t T) =
      futureArrivalLaw Λ t T muGStar muGMM sigma := by
  have := hLaw.isProbability
  let countOf : Measure ℝ≥0 → ℕ := fun m ↦ ⌊(m (Ioc t T)).toNNReal⌋₊
  have hcountOf : Measurable countOf :=
    ((Measure.measurable_coe measurableSet_Ioc).comp measurable_id).ennreal_toNNReal.nat_floor
  have hfut_meas : Measurable (fun ω ↦ (𝒜.M ω).restrict (Ioi t)) :=
    Measure.measurable_measure.mpr fun A hA ↦ by
      simp only [Measure.restrict_apply hA]
      exact (Measure.measurable_coe (hA.inter measurableSet_Ioi)).comp 𝒜.measurable_M
  have hmap_count :
      (P.map (fun ω ↦ (𝒜.M ω).restrict (Ioi t))).map countOf =
        poissonMeasure (Λ (Ioc t T)).toNNReal := by
    rw [Measure.map_map hcountOf hfut_meas]
    have hcomp : countOf ∘ (fun ω ↦ (𝒜.M ω).restrict (Ioi t)) =
        fun ω ↦ ⌊(𝒜.M ω (Ioc t T)).toNNReal⌋₊ := by
      funext ω
      simp [countOf, Measure.restrict_apply measurableSet_Ioc,
        inter_eq_left.mpr Ioc_subset_Ioi_self]
    rw [hcomp, (hLaw.isPoissonRM.hasLaw_nat_count_Ioc t T).map_eq]
  rw [map_futureCoord hLaw t, futureArrivalLaw_def]
  have hprod_map :
      ((P.map (fun ω ↦ (𝒜.M ω).restrict (Ioi t))).prod
        ((Measure.infinitePi (fun _ : ℕ ↦ gaussianReal muGMM (sigmaSq sigma))).prod
          ((gaussianReal muGStar (sigmaSq sigma)).prod (gaussianReal 0 (sigmaSq sigma))))).map
        (Prod.map countOf id) =
      ((P.map (fun ω ↦ (𝒜.M ω).restrict (Ioi t))).map countOf).prod
        (((Measure.infinitePi (fun _ : ℕ ↦ gaussianReal muGMM (sigmaSq sigma))).prod
          ((gaussianReal muGStar (sigmaSq sigma)).prod (gaussianReal 0 (sigmaSq sigma)))).map id) :=
    (Measure.map_prod_map _ _ hcountOf measurable_id).symm
  rw [show futureCountMap t T = Prod.map countOf id by rfl, hprod_map, Measure.map_id, hmap_count]

/-- Markov/tower representation of the conditional expected strategic payoff given the history
filtration `\mathcal{F}_t`: conditioning freezes `(N_t, \sum_{i=1}^{N_t} P_i, \mu)` and
integrates future arrivals, unrevealed prices, `P^*`, and `Z` against `futureArrivalLaw`. -/
theorem condExp_stratPayoff_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {𝒜 : AuctionSpace Ω} {Λ : Measure ℝ≥0} [IsLocallyFiniteMeasure Λ]
    {muGStar muGMM sigma : ℝ} (hLaw : IsAuctionLaw P 𝒜 Λ muGStar muGMM sigma)
    {t T : ℝ≥0} (htT : t ≤ T) (K : ℝ) {μ : Ω → ℝ}
    (hμ : Measurable[historyFiltration 𝒜 t] μ)
    (hint : Integrable
      (fun ω ↦ stratPayoff K (𝒜.N T ω) (fun i ↦ 𝒜.P i ω) (𝒜.PStar ω) (μ ω + 𝒜.Z ω)) P) :
    P[fun ω ↦ stratPayoff K (𝒜.N T ω) (fun i ↦ 𝒜.P i ω) (𝒜.PStar ω) (μ ω + 𝒜.Z ω) |
        historyFiltration 𝒜 t] =ᵐ[P]
      fun ω ↦ condStratPayoff Λ t T K muGStar muGMM sigma
        (𝒜.N t ω) (𝒜.currentPriceSum t ω) (μ ω) := by
  let X : Ω → ℕ × ℝ × ℝ := fun ω ↦ (𝒜.N t ω, 𝒜.currentPriceSum t ω, μ ω)
  have hX : Measurable[historyFiltration 𝒜 t] X :=
    (measurable_N_history 𝒜 t).prodMk ((measurable_currentPriceSum_history 𝒜 t).prodMk hμ)
  let g : (ℕ × ℝ × ℝ) × (ℕ × (ℕ → ℝ) × ℝ × ℝ) → ℝ := fun p ↦
    stratPayoffOfSum K (p.1.1 + p.2.1) (p.1.2.1 + ∑ j ∈ Finset.range p.2.1, p.2.2.1 j)
      p.2.2.2.1 (p.1.2.2 + p.2.2.2.2)
  have hg : Measurable g := by
    have hsum : Measurable (fun z : ℕ × (ℕ → ℝ) ↦ ∑ j ∈ Finset.range z.1, z.2 j) := by
      refine measurable_from_prod_countable_right fun m ↦ ?_
      dsimp only
      exact Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
    have hmap : Measurable (fun p : (ℕ × ℝ × ℝ) × (ℕ × (ℕ → ℝ) × ℝ × ℝ) ↦
        (p.1.1 + p.2.1, p.1.2.1 + ∑ j ∈ Finset.range p.2.1, p.2.2.1 j,
          p.2.2.2.1, p.1.2.2 + p.2.2.2.2)) :=
      ((measurable_fst.comp measurable_fst).add (measurable_fst.comp measurable_snd)).prodMk
        (((measurable_fst.comp (measurable_snd.comp measurable_fst)).add
            (hsum.comp ((measurable_fst.comp measurable_snd).prodMk
              (measurable_fst.comp (measurable_snd.comp measurable_snd))))).prodMk
          ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).prodMk
            ((measurable_snd.comp (measurable_snd.comp measurable_fst)).add
              (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))))
    exact (measurable_stratPayoffOfSum K).comp hmap
  let f : (ℕ × ℝ × ℝ) × (Measure ℝ≥0 × (ℕ → ℝ) × ℝ × ℝ) → ℝ :=
    fun p ↦ g (p.1, futureCountMap t T p.2)
  have hf : StronglyMeasurable f :=
    (hg.comp
      (measurable_fst.prodMk
        ((measurable_futureCountMap t T).comp measurable_snd))).stronglyMeasurable
  have hae : (fun ω ↦ stratPayoff K (𝒜.N T ω) (fun i ↦ 𝒜.P i ω) (𝒜.PStar ω) (μ ω + 𝒜.Z ω)) =ᵐ[P]
      (fun ω ↦ f (X ω, futureCoord 𝒜 t ω)) := by
    filter_upwards [ae_N_add_futureCount hLaw htT, ae_currentPriceSum_add_futureSum hLaw htT]
      with ω hN hS
    rw [stratPayoff_eq_stratPayoffOfSum, ← AuctionSpace.priceSum_def,
      ← AuctionSpace.currentPriceSum_def, hN, hS]
    dsimp only [f, g, X, futureCountMap]
    rw [futureCoord_def]
  have hce := condExp_comp_futureCoord_ae_eq hLaw t hX hf (hint.congr hae)
  refine (condExp_congr_ae hae).trans (hce.trans (Filter.Eventually.of_forall fun ω ↦ ?_))
  dsimp only
  rw [condStratPayoff_def, ← map_futureCoord_futureCountMap hLaw t T,
    integral_map (measurable_futureCountMap t T).aemeasurable
      (measurable_futurePayoffIntegrand K _ _ _).aestronglyMeasurable]

/-- Tower-property expression for the strategic seller's value `stratArrivalValue` at time `t`
in terms of the conditional expected payoff kernel `condStratPayoff`. -/
theorem stratArrivalValue_eq_integral_condStratPayoff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {𝒜 : AuctionSpace Ω} {Λ : Measure ℝ≥0} [IsLocallyFiniteMeasure Λ]
    {muGStar muGMM sigma : ℝ} (hLaw : IsAuctionLaw P 𝒜 Λ muGStar muGMM sigma)
    {t T : ℝ≥0} (htT : t ≤ T) (K : ℝ) {μ : Ω → ℝ}
    (hμ : Measurable[historyFiltration 𝒜 t] μ)
    (hint : Integrable
      (fun ω ↦ stratPayoff K (𝒜.N T ω) (fun i ↦ 𝒜.P i ω) (𝒜.PStar ω) (μ ω + 𝒜.Z ω)) P) :
    stratArrivalValue P 𝒜 T K μ =
      ∫ ω, condStratPayoff Λ t T K muGStar muGMM sigma
        (𝒜.N t ω) (𝒜.currentPriceSum t ω) (μ ω) ∂P := by
  have := hLaw.isProbability
  rw [stratArrivalValue_def, ← integral_condExp (historyFiltration_le_ambient 𝒜 t)]
  exact integral_congr_ae (condExp_stratPayoff_ae_eq hLaw htT K hμ hint)

private lemma integrable_stratPayoff_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {𝒜 : AuctionSpace Ω} {Λ : Measure ℝ≥0} [IsLocallyFiniteMeasure Λ]
    {muGStar muGMM sigma : ℝ} (hLaw : IsAuctionLaw P 𝒜 Λ muGStar muGMM sigma)
    {t T : ℝ≥0} (K : ℝ) {μ : Ω → ℝ} (hμ : Measurable[historyFiltration 𝒜 t] μ)
    {a b : ℝ} (hmem : ∀ ω, μ ω ∈ Icc a b) :
    Integrable
      (fun ω ↦ stratPayoff K (𝒜.N T ω) (fun i ↦ 𝒜.P i ω) (𝒜.PStar ω) (μ ω + 𝒜.Z ω)) P := by
  have := hLaw.isProbability
  have hμ_amb : Measurable μ := hμ.mono (historyFiltration_le_ambient 𝒜 t) le_rfl
  have hmeas : Measurable
      (fun ω ↦ stratPayoff K (𝒜.N T ω) (fun i ↦ 𝒜.P i ω) (𝒜.PStar ω) (μ ω + 𝒜.Z ω)) := by
    have hcomp :
        (fun ω ↦ stratPayoff K (𝒜.N T ω) (fun i ↦ 𝒜.P i ω) (𝒜.PStar ω) (μ ω + 𝒜.Z ω)) =
          fun ω ↦ stratPayoffOfSum K (𝒜.N T ω) (𝒜.currentPriceSum T ω)
            (𝒜.PStar ω) (μ ω + 𝒜.Z ω) := by
      funext ω
      rw [stratPayoff_eq_stratPayoffOfSum, ← AuctionSpace.priceSum_def,
        ← AuctionSpace.currentPriceSum_def]
    rw [hcomp]
    exact (measurable_stratPayoffOfSum K).comp
      ((𝒜.measurable_N T).prodMk
        ((𝒜.measurable_currentPriceSum T).prodMk
          (𝒜.measurable_PStar.prodMk (hμ_amb.add 𝒜.measurable_Z))))
  let Mμ := max |a| |b|
  have hM : 0 ≤ Mμ := le_trans (abs_nonneg a) (le_max_left _ _)
  let dom : ℕ × (ℕ → ℝ) × ℝ × ℝ → ℝ := fun y ↦
    4 * |K| * ((1 + Mμ) ^ 2 + (y.1 : ℝ) * ∑ j ∈ Finset.range y.1, (y.2.1 j) ^ 2 +
      y.2.2.2 ^ 2 + y.2.2.1 ^ 2)
  have hdom_meas : Measurable dom := by
    have hsum : Measurable (fun z : ℕ × (ℕ → ℝ) ↦
        (z.1 : ℝ) * ∑ j ∈ Finset.range z.1, (z.2 j) ^ 2) := by
      refine measurable_from_prod_countable_right fun m ↦ ?_
      dsimp only
      exact measurable_const.mul
        (Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).pow_const 2)
    have hmap : Measurable (fun y : ℕ × (ℕ → ℝ) × ℝ × ℝ ↦
        (y.1 : ℝ) * ∑ j ∈ Finset.range y.1, (y.2.1 j) ^ 2) :=
      hsum.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    exact (((measurable_const.add hmap).add
      ((measurable_snd.comp (measurable_snd.comp measurable_snd)).pow_const 2)).add
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).pow_const 2)).const_mul _
  have hdom_int : Integrable (fun ω ↦ dom (futureCountMap 0 T (futureCoord 𝒜 0 ω))) P := by
    have hcomp_meas : Measurable (dom ∘ futureCountMap 0 T) :=
      hdom_meas.comp (measurable_futureCountMap 0 T)
    change Integrable ((dom ∘ futureCountMap 0 T) ∘ futureCoord 𝒜 0) P
    rw [← integrable_map_measure hcomp_meas.aestronglyMeasurable
      (measurable_futureCoord 𝒜 0).aemeasurable,
      ← integrable_map_measure hdom_meas.aestronglyMeasurable
        (measurable_futureCountMap 0 T).aemeasurable,
      map_futureCoord_futureCountMap hLaw 0 T]
    exact integrable_dominant_future Λ 0 T K muGStar muGMM sigma ((1 + Mμ) ^ 2)
  have hP0_sq :
      Integrable (fun ω ↦ 4 * |K| * ((𝒜.P 0 ω) ^ 2 + 2 * |𝒜.P 0 ω| * (1 + Mμ))) P := by
    have h1 : Integrable (fun ω ↦ (𝒜.P 0 ω) ^ 2) P := (hLaw.memLp_P 0 2).integrable_sq
    have h2 : Integrable (fun ω ↦ |𝒜.P 0 ω|) P := (hLaw.integrable_P 0).abs
    exact (h1.add (h2.mul_const (2 * (1 + Mμ)) |>.congr
      (Filter.Eventually.of_forall fun _ ↦ by ring))).const_mul (4 * |K|)
  refine (hdom_int.add hP0_sq).mono' hmeas.aestronglyMeasurable ?_
  have ht0 : (0 : ℝ≥0) ≤ T := bot_le
  filter_upwards [ae_N_add_futureCount hLaw ht0,
    ae_currentPriceSum_add_futureSum hLaw ht0] with ω hN hS
  rw [stratPayoff_eq_stratPayoffOfSum, ← AuctionSpace.priceSum_def,
    ← AuctionSpace.currentPriceSum_def, hN, hS]
  simp only [AuctionSpace.N_zero, AuctionSpace.currentPriceSum_def, AuctionSpace.priceSum_def,
    Finset.range_one, Finset.sum_singleton]
  have hμ_le : |μ ω| ≤ Mμ := by
    rcases hmem ω with ⟨ha, hb⟩
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have : -Mμ ≤ -|a| := neg_le_neg (le_max_left _ _)
      linarith [neg_abs_le a]
    · exact hb.trans ((le_abs_self b).trans (le_max_right _ _))
  let y₀ : ℕ × (ℕ → ℝ) × ℝ × ℝ :=
    (⌊((𝒜.M ω).restrict (Ioi 0) (Ioc 0 T)).toNNReal⌋₊,
      (fun j ↦ 𝒜.P (1 + j) ω), 𝒜.PStar ω, 𝒜.Z ω)
  have hb := payoff_uniform_bound K (le_refl 1) (S := 𝒜.P 0 ω) (S₀ := 𝒜.P 0 ω)
    (μ := μ ω) (μ₀ := 0) (Cμ := Mμ) hM (by simp) (by simpa using hμ_le) y₀
  have hsq_bound : (|𝒜.P 0 ω| + |0| + 1 + Mμ) ^ 2 ≤
      (1 + Mμ) ^ 2 + ((𝒜.P 0 ω) ^ 2 + 2 * |𝒜.P 0 ω| * (1 + Mμ)) := by
    simp only [abs_zero, add_zero]
    have hsq : |𝒜.P 0 ω| ^ 2 = (𝒜.P 0 ω) ^ 2 := sq_abs _
    nlinarith [abs_nonneg (𝒜.P 0 ω)]
  have hdom_eq : dom (futureCountMap 0 T (futureCoord 𝒜 0 ω)) =
      4 * |K| * ((1 + Mμ) ^ 2 + (y₀.1 : ℝ) * ∑ j ∈ Finset.range y₀.1, (y₀.2.1 j) ^ 2 +
        y₀.2.2.2 ^ 2 + y₀.2.2.1 ^ 2) := by
    simp [dom, futureCountMap, futureCoord_def, y₀]
  have hK_nonneg : 0 ≤ 4 * |K| := by positivity
  refine hb.trans ?_
  dsimp only [Pi.add_apply]
  rw [hdom_eq]
  have hmul := mul_le_mul_of_nonneg_left hsq_bound hK_nonneg
  linarith

end ConditionalPayoff

/-! ### Section 2: Poisson-Mixture and Gaussian-Integral Expansion (Appendix A.1) -/

section PoissonGaussianExpansion

private lemma hasLaw_sum_range_infinitePi_gaussian (muGMM sigma : ℝ) (m : ℕ) :
    HasLaw (fun p : ℕ → ℝ ↦ ∑ j ∈ Finset.range m, p j)
      (gaussianReal (m * muGMM) (m * sigmaSq sigma))
      (Measure.infinitePi (fun _ : ℕ ↦ gaussianReal muGMM (sigmaSq sigma))) := by
  let coord : ℕ → (ℕ → ℝ) → ℝ := fun i p ↦ p i
  have hind_pi : iIndepFun coord
      (Measure.infinitePi (fun _ : ℕ ↦ gaussianReal muGMM (sigmaSq sigma))) :=
    iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (by fun_prop)
  induction m with
  | zero =>
    simpa using hasLaw_dirac_of_ae_eq
      (P := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal muGMM (sigmaSq sigma)))
      (X := fun p : ℕ → ℝ ↦ ∑ j ∈ Finset.range 0, p j)
      (Filter.Eventually.of_forall fun _ ↦ by simp)
  | succ m ih =>
    let S : Set ℕ := {i | i < m}
    let T : Set ℕ := {m}
    have hST : Disjoint S T := Set.disjoint_singleton_right.mpr (by simp [S])
    have hsum_meas : Measurable[TauCeti.Probability.blockSigma coord S]
        (fun p : ℕ → ℝ ↦ ∑ j ∈ Finset.range m, coord j p) :=
      Finset.measurable_sum _ fun j hj ↦ TauCeti.Probability.measurable_blockSigma_of_mem
        (show j ∈ S from Finset.mem_range.mp hj)
    have hnext_meas : Measurable[TauCeti.Probability.blockSigma coord T] (coord m) :=
      TauCeti.Probability.measurable_blockSigma_of_mem (by simp [T])
    have hind : IndepFun (fun p : ℕ → ℝ ↦ ∑ j ∈ Finset.range m, coord j p) (coord m)
        (Measure.infinitePi (fun _ : ℕ ↦ gaussianReal muGMM (sigmaSq sigma))) :=
      TauCeti.Probability.indepFun_of_measurable_blockSigma
        (hind_pi.precomp Subtype.val_injective) (fun i _ ↦ measurable_pi_apply i)
        hST hsum_meas hnext_meas
    have hPm : HasLaw (coord m) (gaussianReal muGMM (sigmaSq sigma))
        (Measure.infinitePi (fun _ : ℕ ↦ gaussianReal muGMM (sigmaSq sigma))) :=
      (measurePreserving_eval_infinitePi
        (fun _ : ℕ ↦ gaussianReal muGMM (sigmaSq sigma)) m).hasLaw
    have hmap := gaussianReal_add_gaussianReal_of_indepFun hind ih hPm
    have hmeas : Measurable (fun p : ℕ → ℝ ↦ ∑ j ∈ Finset.range (m + 1), p j) :=
      Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
    refine ⟨hmeas.aemeasurable, ?_⟩
    have hfun : (fun p : ℕ → ℝ ↦ ∑ j ∈ Finset.range (m + 1), p j) =
        (fun p : ℕ → ℝ ↦ ∑ j ∈ Finset.range m, coord j p) + coord m := by
      funext p; simp [coord, Finset.sum_range_succ]
    rw [hfun, hmap]
    congr 1 <;> · push_cast; ring

private lemma map_prod_assoc_triple {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μA : Measure A) (μB : Measure B) (μC : Measure C)
    [IsProbabilityMeasure μA] [IsProbabilityMeasure μB] [IsProbabilityMeasure μC] :
    ((μA.prod μB).prod μC).map (fun x : (A × B) × C ↦ (x.1.1, x.1.2, x.2)) =
      μA.prod (μB.prod μC) := by
  let f : (A × B) × C → A × B × C := fun x ↦ (x.1.1, x.1.2, x.2)
  have hf : Measurable f := by fun_prop
  refine (Measure.prod_eq fun S T hS hT ↦ ?_).symm
  let gS : A → ℝ≥0∞ := S.indicator (1 : A → ℝ≥0∞)
  let gT : B × C → ℝ≥0∞ := T.indicator (1 : B × C → ℝ≥0∞)
  have hmS : Measurable gS := measurable_const.indicator hS
  have hmT : Measurable gT := measurable_const.indicator hT
  have hm_prod : Measurable (fun x : (A × B) × C ↦ gS x.1.1 * gT (x.1.2, x.2)) := by fun_prop
  have hsplit : (f ⁻¹' (S ×ˢ T)).indicator (1 : ((A × B) × C) → ℝ≥0∞) =
      fun x ↦ gS x.1.1 * gT (x.1.2, x.2) := by
    funext ⟨⟨a, b⟩, c⟩
    by_cases h1 : a ∈ S <;> by_cases h2 : (b, c) ∈ T <;> simp [gS, gT, f, h1, h2]
  rw [Measure.map_apply hf (hS.prod hT), ← lintegral_indicator_one (hf (hS.prod hT)), hsplit,
    lintegral_prod _ hm_prod.aemeasurable]
  have h_c (ab : A × B) :
      (∫⁻ c, gS ab.1 * gT (ab.2, c) ∂μC) = gS ab.1 * ∫⁻ c, gT (ab.2, c) ∂μC :=
    lintegral_const_mul _ (by fun_prop)
  simp_rw [h_c]
  rw [lintegral_prod_mul hmS.aemeasurable hmT.lintegral_prod_right'.aemeasurable]
  congr 1
  · exact lintegral_indicator_one hS
  · rw [← lintegral_prod _ hmT.aemeasurable]; exact lintegral_indicator_one hT

private lemma map_futureRest_threeGaussian (muGStar muGMM sigma μ : ℝ) (m : ℕ) :
    ((Measure.infinitePi (fun _ : ℕ ↦ gaussianReal muGMM (sigmaSq sigma))).prod
      ((gaussianReal muGStar (sigmaSq sigma)).prod (gaussianReal 0 (sigmaSq sigma)))).map
      (fun u : (ℕ → ℝ) × ℝ × ℝ ↦ (μ + u.2.2, u.2.1, ∑ j ∈ Finset.range m, u.1 j)) =
      (gaussianReal μ (sigmaSq sigma)).prod
        ((gaussianReal muGStar (sigmaSq sigma)).prod
          (gaussianReal (m * muGMM) (m * sigmaSq sigma))) := by
  let νP := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal muGMM (sigmaSq sigma))
  let νStar := gaussianReal muGStar (sigmaSq sigma)
  let νZ := gaussianReal 0 (sigmaSq sigma)
  let f1 : (ℕ → ℝ) → ℝ := fun p ↦ ∑ j ∈ Finset.range m, p j
  let shiftZ : ℝ → ℝ := fun w ↦ μ + w
  have hshiftZ : Measurable shiftZ := measurable_const.add measurable_id
  let f2 : ℝ × ℝ → ℝ × ℝ := fun xz ↦ (μ + xz.2, xz.1)
  have hf1 : Measurable f1 := Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
  have hf2 : Measurable f2 := (measurable_const.add measurable_snd).prodMk measurable_fst
  have hmap1 : νP.map f1 = gaussianReal (m * muGMM) (m * sigmaSq sigma) :=
    (hasLaw_sum_range_infinitePi_gaussian muGMM sigma m).map_eq
  have hmap2 : (νStar.prod νZ).map f2 = (gaussianReal μ (sigmaSq sigma)).prod νStar := by
    have hswap : (νStar.prod νZ).map Prod.swap = νZ.prod νStar := Measure.prod_swap
    have hadd : (νZ.prod νStar).map (Prod.map shiftZ id) =
        (νZ.map shiftZ).prod (νStar.map id) :=
      (Measure.map_prod_map νZ νStar hshiftZ measurable_id).symm
    have hZ : νZ.map shiftZ = gaussianReal μ (sigmaSq sigma) := by
      simpa [νZ, shiftZ] using gaussianReal_map_const_add (μ := 0) (v := sigmaSq sigma) μ
    have hcomp : f2 = Prod.map shiftZ id ∘ Prod.swap := by
      funext ⟨x, z⟩; rfl
    rw [hcomp, ← Measure.map_map (hshiftZ.prodMap measurable_id) measurable_swap,
      hswap, hadd, hZ, Measure.map_id]
  let swapOuter : ℝ × (ℝ × ℝ) → ℝ × ℝ × ℝ := fun q ↦ (q.2.1, q.2.2, q.1)
  have hswapOuter : Measurable swapOuter := by fun_prop
  have houter : ((gaussianReal (m * muGMM) (m * sigmaSq sigma)).prod
      ((gaussianReal μ (sigmaSq sigma)).prod νStar)).map swapOuter =
      (gaussianReal μ (sigmaSq sigma)).prod
        (νStar.prod (gaussianReal (m * muGMM) (m * sigmaSq sigma))) := by
    have h1 : ((gaussianReal (m * muGMM) (m * sigmaSq sigma)).prod
        ((gaussianReal μ (sigmaSq sigma)).prod νStar)).map Prod.swap =
        ((gaussianReal μ (sigmaSq sigma)).prod νStar).prod
          (gaussianReal (m * muGMM) (m * sigmaSq sigma)) := Measure.prod_swap
    have h2 : (((gaussianReal μ (sigmaSq sigma)).prod νStar).prod
        (gaussianReal (m * muGMM) (m * sigmaSq sigma))).map
        (fun x : (ℝ × ℝ) × ℝ ↦ (x.1.1, x.1.2, x.2)) =
        (gaussianReal μ (sigmaSq sigma)).prod
          (νStar.prod (gaussianReal (m * muGMM) (m * sigmaSq sigma))) :=
      map_prod_assoc_triple _ _ _
    have hcomp : swapOuter = (fun x : (ℝ × ℝ) × ℝ ↦ (x.1.1, x.1.2, x.2)) ∘ Prod.swap := by
      funext ⟨a, b, c⟩; rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) measurable_swap, h1, h2]
  have hmain : (fun u : (ℕ → ℝ) × ℝ × ℝ ↦ (μ + u.2.2, u.2.1, ∑ j ∈ Finset.range m, u.1 j)) =
      swapOuter ∘ Prod.map f1 f2 := by
    funext ⟨p, x, z⟩; rfl
  rw [hmain, ← Measure.map_map hswapOuter (hf1.prodMap hf2),
    ← Measure.map_prod_map νP (νStar.prod νZ) hf1 hf2, hmap1, hmap2, houter]

/-- Appendix A.1 Poisson-mixture and 3-dimensional Gaussian-integral expansion of the
conditional expected strategic payoff `condStratPayoff`. -/
theorem condStratPayoff_eq_tsum_gaussian (Λ : Measure ℝ≥0) (t T : ℝ≥0)
    (K muGStar muGMM sigma : ℝ) {n : ℕ} (hn : 1 ≤ n) (hsigma : 0 < sigma) (S μ : ℝ) :
    let r := (Λ (Ioc t T)).toNNReal
    condStratPayoff Λ t T K muGStar muGMM sigma n S μ =
      ∑' m : ℕ, Real.exp (-r) * (r : ℝ) ^ m / m ! *
        ∫ z : ℝ × ℝ × ℝ,
          (if z.1 ≤ (S + z.2.2) / (n + m) then
            (-K * z.1 ^ 2 * ((n + m : ℝ) / ((n + m : ℝ) + 1) ^ 2) +
              K * z.1 * ((S + z.2.2) * (1 - (n + m : ℝ)) / ((n + m : ℝ) + 1) ^ 2 +
                z.2.1 * ((n + m : ℝ) / ((n + m : ℝ) + 1))) +
              K * (S + z.2.2) ^ 2 / ((n + m : ℝ) + 1) ^ 2 -
              K * z.2.1 * ((S + z.2.2) / ((n + m : ℝ) + 1)))
          else 0)
          ∂((gaussianReal μ (sigmaSq sigma)).prod
            ((gaussianReal muGStar (sigmaSq sigma)).prod
              (gaussianReal (m * muGMM) (m * sigmaSq sigma)))) := by
  intro r
  let νP := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal muGMM (sigmaSq sigma))
  let νStar := gaussianReal muGStar (sigmaSq sigma)
  let νZ := gaussianReal 0 (sigmaSq sigma)
  let νRest := νP.prod (νStar.prod νZ)
  have hint := integrable_condStratPayoff_integrand Λ t T K muGStar muGMM sigma hn S μ
  rw [condStratPayoff_def, futureArrivalLaw_def, integral_prod _ hint, integral_poissonMeasure]
  refine tsum_congr fun m ↦ ?_
  rw [smul_eq_mul]
  congr 1
  let proj3 : (ℕ → ℝ) × ℝ × ℝ → ℝ × ℝ × ℝ :=
    fun u ↦ (μ + u.2.2, u.2.1, ∑ j ∈ Finset.range m, u.1 j)
  have hproj3 : Measurable proj3 :=
    (measurable_const.add (measurable_snd.comp measurable_snd)).prodMk
      ((measurable_fst.comp measurable_snd).prodMk
        (Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).comp measurable_fst))
  let μ3 := (gaussianReal μ (sigmaSq sigma)).prod
    ((gaussianReal muGStar (sigmaSq sigma)).prod (gaussianReal (m * muGMM) (m * sigmaSq sigma)))
  have hmeas3 : Measurable (fun z : ℝ × ℝ × ℝ ↦
      stratPayoffOfSum K (n + m) (S + z.2.2) z.2.1 z.1) := by
    have hmap : Measurable (fun z : ℝ × ℝ × ℝ ↦
        (n + m, S + z.2.2, z.2.1, z.1)) :=
      measurable_const.prodMk
        ((measurable_const.add (measurable_snd.comp measurable_snd)).prodMk
          ((measurable_fst.comp measurable_snd).prodMk measurable_fst))
    exact (measurable_stratPayoffOfSum K).comp hmap
  have hchange :
      (∫ u : (ℕ → ℝ) × ℝ × ℝ,
        stratPayoffOfSum K (n + m) (S + ∑ j ∈ Finset.range m, u.1 j) u.2.1 (μ + u.2.2) ∂νRest) =
      ∫ z : ℝ × ℝ × ℝ, stratPayoffOfSum K (n + m) (S + z.2.2) z.2.1 z.1 ∂μ3 := by
    dsimp only [μ3]
    rw [← map_futureRest_threeGaussian muGStar muGMM sigma μ m,
      integral_map hproj3.aemeasurable hmeas3.aestronglyMeasurable]
  rw [hchange]
  refine integral_congr_ae ?_
  have hnoatom : NullSingletonClass (gaussianReal μ (sigmaSq sigma)) :=
    nullSingletonClass_gaussianReal (sigmaSq_ne_zero hsigma)
  let diag : Set (ℝ × ℝ × ℝ) := {z : ℝ × ℝ × ℝ | z.1 = (S + z.2.2) / ((n : ℝ) + (m : ℝ))}
  have hdiag_meas : MeasurableSet diag :=
    measurableSet_eq_fun measurable_fst
      ((measurable_const.add (measurable_snd.comp measurable_snd)).div_const
        ((n : ℝ) + (m : ℝ)))
  have hdiag_null : μ3 diag = 0 := by
    have hswap : μ3 diag =
        (((gaussianReal muGStar (sigmaSq sigma)).prod
            (gaussianReal (m * muGMM) (m * sigmaSq sigma))).prod
          (gaussianReal μ (sigmaSq sigma))) (Prod.swap ⁻¹' diag) := by
      dsimp only [μ3]
      rw [← Measure.prod_swap, Measure.map_apply measurable_swap hdiag_meas]
    rw [hswap, Measure.prod_apply (measurable_swap hdiag_meas)]
    refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun yz ↦ ?_)
    have hsec : Prod.mk yz ⁻¹' (Prod.swap ⁻¹' diag) = {(S + yz.2) / ((n : ℝ) + (m : ℝ))} := by
      ext x; simp [diag]
    simp [hsec, measure_singleton]
  filter_upwards [compl_mem_ae_iff.mpr hdiag_null] with z hz
  have hne : z.1 ≠ (S + z.2.2) / ((n : ℝ) + (m : ℝ)) := hz
  by_cases hlt : z.1 < (S + z.2.2) / ((n : ℝ) + (m : ℝ))
  · have hle : z.1 ≤ (S + z.2.2) / ((n : ℝ) + (m : ℝ)) := hlt.le
    have hlt' : z.1 < (S + z.2.2) / ((n + m : ℕ) : ℝ) := by push_cast; exact hlt
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h),
      stratPayoffOfSum_eq_quadratic K (n + m) (S + z.2.2) z.2.1 z.1 hlt']
    push_cast
    ring
  · have hnle : ¬ z.1 ≤ (S + z.2.2) / ((n : ℝ) + (m : ℝ)) :=
      fun h ↦ hne (le_antisymm h (not_lt.mp hlt))
    have hnlt' : ¬ z.1 < (S + z.2.2) / ((n + m : ℕ) : ℝ) := by push_cast; exact hlt
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnle), stratPayoffOfSum_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnlt')]

end PoissonGaussianExpansion

/-! ### Section 3: Continuity and Compact-Domain Optimal Mean Selector -/

section OptimalMeanSelector

private lemma stratPayoffOfSum_eq_max_mul (K : ℝ) {n : ℕ} (hn : 1 ≤ n) (S xStar s : ℝ) :
    stratPayoffOfSum K n S xStar s =
      K * max (S / n - s) 0 * ((n : ℝ) / ((n : ℝ) + 1)) * ((S + s) / (n + 1) - xStar) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [stratPayoffOfSum_def]
  split_ifs with hlt
  · rw [max_eq_left (sub_nonneg.mpr hlt.le)]
    field_simp
    ring
  · rw [max_eq_right (sub_nonpos.mpr (not_lt.mp hlt))]
    simp

/-- Joint continuity of `condStratPayoff` in `(S, μ)` whenever `1 ≤ n`. -/
theorem continuous_condStratPayoff_prod (Λ : Measure ℝ≥0) (t T : ℝ≥0)
    (K muGStar muGMM sigma : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Continuous (fun p : ℝ × ℝ ↦ condStratPayoff Λ t T K muGStar muGMM sigma n p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨S₀, μ₀⟩
  let g : (ℝ × ℝ) → (ℕ × (ℕ → ℝ) × ℝ × ℝ) → ℝ := fun p y ↦
    stratPayoffOfSum K (n + y.1) (p.1 + ∑ j ∈ Finset.range y.1, y.2.1 j) y.2.2.1 (p.2 + y.2.2.2)
  have hnhds : Ioo (S₀ - 1) (S₀ + 1) ×ˢ Ioo (μ₀ - 1) (μ₀ + 1) ∈ 𝓝 (S₀, μ₀) :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  refine continuousAt_of_dominated
    (Filter.Eventually.of_forall fun p ↦
      (measurable_futurePayoffIntegrand K n p.1 p.2).aestronglyMeasurable)
    (Filter.eventually_of_mem hnhds fun p hp ↦ Filter.Eventually.of_forall fun y ↦ ?_)
    (integrable_dominant_future Λ t T K muGStar muGMM sigma ((|S₀| + |μ₀| + 1 + 1) ^ 2))
    (Filter.Eventually.of_forall fun y ↦ ?_)
  · have hS : |p.1 - S₀| ≤ 1 := abs_le.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
    have hμ : |p.2 - μ₀| ≤ 1 := abs_le.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
    exact payoff_uniform_bound K hn zero_le_one hS hμ y
  · have hpos : 1 ≤ n + y.1 := by omega
    have heq : (fun p : ℝ × ℝ ↦ g p y) = fun p : ℝ × ℝ ↦
        K * max ((p.1 + ∑ j ∈ Finset.range y.1, y.2.1 j) / (n + y.1 : ℕ) - (p.2 + y.2.2.2)) 0 *
          (((n + y.1 : ℕ) : ℝ) / (((n + y.1 : ℕ) : ℝ) + 1)) *
          ((p.1 + ∑ j ∈ Finset.range y.1, y.2.1 j + (p.2 + y.2.2.2)) /
            (((n + y.1 : ℕ) : ℝ) + 1) - y.2.2.1) := by
      funext p; exact stratPayoffOfSum_eq_max_mul K hpos _ _ _
    rw [heq]
    fun_prop

/-- Continuity of `μ ↦ condStratPayoff Λ t T K muGStar muGMM sigma n S μ` whenever `1 ≤ n`. -/
theorem continuous_condStratPayoff (Λ : Measure ℝ≥0) (t T : ℝ≥0)
    (K muGStar muGMM sigma : ℝ) {n : ℕ} (hn : 1 ≤ n) (S : ℝ) :
    Continuous (fun μ : ℝ ↦ condStratPayoff Λ t T K muGStar muGMM sigma n S μ) :=
  (continuous_condStratPayoff_prod Λ t T K muGStar muGMM sigma hn).comp
    (continuous_const.prodMk continuous_id)

/-- Minimal maximizer of the conditional expected payoff over the compact interval `[a, b]`
(`\eqref{eq:choosemu_basic}` and Remark 2.2). -/
def optMeanOn (Λ : Measure ℝ≥0) (t T : ℝ≥0) (K muGStar muGMM sigma a b : ℝ)
    (n : ℕ) (S : ℝ) : ℝ :=
  sInf {μ ∈ Icc a b | ∀ μ' ∈ Icc a b,
    condStratPayoff Λ t T K muGStar muGMM sigma n S μ' ≤
      condStratPayoff Λ t T K muGStar muGMM sigma n S μ}

/-- Definitional unfolding of `optMeanOn`. -/
theorem optMeanOn_def (Λ : Measure ℝ≥0) (t T : ℝ≥0) (K muGStar muGMM sigma a b : ℝ)
    (n : ℕ) (S : ℝ) :
    optMeanOn Λ t T K muGStar muGMM sigma a b n S =
      sInf {μ ∈ Icc a b | ∀ μ' ∈ Icc a b,
        condStratPayoff Λ t T K muGStar muGMM sigma n S μ' ≤
          condStratPayoff Λ t T K muGStar muGMM sigma n S μ} := by
  rfl

/-- Canonical bounded submission-mean selector over `[muGStar - 4 * sigma, muGStar + 4 * sigma]`
(Section 2.4). -/
def optMeanBox (Λ : Measure ℝ≥0) (t T : ℝ≥0) (K muGStar muGMM sigma : ℝ)
    (n : ℕ) (S : ℝ) : ℝ :=
  optMeanOn Λ t T K muGStar muGMM sigma (muGStar - 4 * sigma) (muGStar + 4 * sigma) n S

/-- Definitional unfolding of `optMeanBox`. -/
theorem optMeanBox_def (Λ : Measure ℝ≥0) (t T : ℝ≥0) (K muGStar muGMM sigma : ℝ)
    (n : ℕ) (S : ℝ) :
    optMeanBox Λ t T K muGStar muGMM sigma n S =
      optMeanOn Λ t T K muGStar muGMM sigma (muGStar - 4 * sigma) (muGStar + 4 * sigma) n S := by
  rfl

private lemma isClosed_argmaxSet {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    IsClosed {μ ∈ Icc a b | ∀ μ' ∈ Icc a b, f μ' ≤ f μ} := by
  have heq : {μ ∈ Icc a b | ∀ μ' ∈ Icc a b, f μ' ≤ f μ} =
      Icc a b ∩ ⋂ μ' ∈ Icc a b, {μ | f μ' ≤ f μ} := by
    ext μ; simp
  rw [heq]
  exact isClosed_Icc.inter (isClosed_biInter fun μ' _ ↦ isClosed_le continuous_const hf)

private lemma nonempty_argmaxSet {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b) :
    {μ ∈ Icc a b | ∀ μ' ∈ Icc a b, f μ' ≤ f μ}.Nonempty := by
  obtain ⟨μ₀, hμ₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hf.continuousOn
  exact ⟨μ₀, hμ₀, fun μ' hμ' ↦ hmax hμ'⟩

private lemma bddBelow_argmaxSet (f : ℝ → ℝ) (a b : ℝ) :
    BddBelow {μ ∈ Icc a b | ∀ μ' ∈ Icc a b, f μ' ≤ f μ} :=
  ⟨a, fun _ h ↦ h.1.1⟩

private lemma sInf_mem_argmaxSet {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b) :
    sInf {μ ∈ Icc a b | ∀ μ' ∈ Icc a b, f μ' ≤ f μ} ∈
      {μ ∈ Icc a b | ∀ μ' ∈ Icc a b, f μ' ≤ f μ} :=
  (isClosed_argmaxSet hf a b).csInf_mem (nonempty_argmaxSet hf hab) (bddBelow_argmaxSet f a b)

/-- The optimal mean selector `optMeanOn` lies inside the compact domain `[a, b]`. -/
theorem optMeanOn_mem_Icc (Λ : Measure ℝ≥0) (t T : ℝ≥0) (K muGStar muGMM sigma : ℝ)
    {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 1 ≤ n) (S : ℝ) :
    optMeanOn Λ t T K muGStar muGMM sigma a b n S ∈ Icc a b :=
  (sInf_mem_argmaxSet (continuous_condStratPayoff Λ t T K muGStar muGMM sigma hn S) hab).1

/-- `optMeanOn` maximizes `condStratPayoff` over all candidate means `μ' ∈ [a, b]`. -/
theorem condStratPayoff_le_optMeanOn (Λ : Measure ℝ≥0) (t T : ℝ≥0)
    (K muGStar muGMM sigma : ℝ) {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 1 ≤ n)
    (S : ℝ) {μ' : ℝ} (hμ' : μ' ∈ Icc a b) :
    condStratPayoff Λ t T K muGStar muGMM sigma n S μ' ≤
      condStratPayoff Λ t T K muGStar muGMM sigma n S
        (optMeanOn Λ t T K muGStar muGMM sigma a b n S) :=
  (sInf_mem_argmaxSet (continuous_condStratPayoff Λ t T K muGStar muGMM sigma hn S) hab).2 μ' hμ'

/-- Among all maximizers on `[a, b]`, `optMeanOn` is the minimal one. -/
theorem optMeanOn_le_of_isMaxOn (Λ : Measure ℝ≥0) (t T : ℝ≥0)
    (K muGStar muGMM sigma a b : ℝ) (n : ℕ) (S : ℝ) {μ : ℝ} (hμ : μ ∈ Icc a b)
    (hmax : ∀ μ' ∈ Icc a b,
      condStratPayoff Λ t T K muGStar muGMM sigma n S μ' ≤
        condStratPayoff Λ t T K muGStar muGMM sigma n S μ) :
    optMeanOn Λ t T K muGStar muGMM sigma a b n S ≤ μ :=
  csInf_le (bddBelow_argmaxSet _ a b) ⟨hμ, hmax⟩

private lemma measurable_optMeanOn_real (Λ : Measure ℝ≥0) (t T : ℝ≥0)
    (K muGStar muGMM sigma : ℝ) {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    Measurable (fun S : ℝ ↦ optMeanOn Λ t T K muGStar muGMM sigma a b n S) := by
  refine measurable_of_Iic fun c ↦ ?_
  change MeasurableSet {S : ℝ | optMeanOn Λ t T K muGStar muGMM sigma a b n S ≤ c}
  by_cases hca : c < a
  · have hemp : {S : ℝ | optMeanOn Λ t T K muGStar muGMM sigma a b n S ≤ c} = ∅ := by
      ext S; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact hca.trans_le (optMeanOn_mem_Icc Λ t T K muGStar muGMM sigma hab hn S).1
    rw [hemp]; exact MeasurableSet.empty
  · by_cases hbc : b ≤ c
    · have huniv : {S : ℝ | optMeanOn Λ t T K muGStar muGMM sigma a b n S ≤ c} = univ := by
        ext S; simp only [mem_ofPred_eq, mem_univ, iff_true]
        exact (optMeanOn_mem_Icc Λ t T K muGStar muGMM sigma hab hn S).2.trans hbc
      rw [huniv]; exact MeasurableSet.univ
    · have hac : a ≤ c := not_lt.mp hca
      have hcb : c ≤ b := (not_le.mp hbc).le
      let Φ : ℝ × ℝ → ℝ := fun p ↦ condStratPayoff Λ t T K muGStar muGMM sigma n p.1 p.2
      have hΦ : Continuous Φ := continuous_condStratPayoff_prod Λ t T K muGStar muGMM sigma hn
      let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | ∀ μ' ∈ Icc a b, Φ (p.1, μ') ≤ Φ p}
      have hE_closed : IsClosed E := by
        have heq : E = ⋂ μ' ∈ Icc a b, {p : ℝ × ℝ | Φ (p.1, μ') ≤ Φ p} := by
          ext p; simp [E]
        rw [heq]
        exact isClosed_biInter fun μ' _ ↦
          isClosed_le (hΦ.comp (continuous_fst.prodMk continuous_const)) hΦ
      have hchar : {S : ℝ | optMeanOn Λ t T K muGStar muGMM sigma a b n S ≤ c} =
          Prod.fst '' (E ∩ (univ ×ˢ Icc a c)) := by
        ext S
        simp only [mem_ofPred_eq, mem_image, mem_inter_iff, mem_prod, mem_univ, true_and,
          Prod.exists, exists_and_right, exists_eq_right]
        constructor
        · intro hle
          have hmem := optMeanOn_mem_Icc Λ t T K muGStar muGMM sigma hab hn S
          exact ⟨optMeanOn Λ t T K muGStar muGMM sigma a b n S,
            ⟨fun μ' hμ' ↦ condStratPayoff_le_optMeanOn Λ t T K muGStar muGMM sigma hab hn S hμ',
              ⟨hmem.1, hle⟩⟩⟩
        · rintro ⟨μ, hmax, hμ_ac⟩
          exact (optMeanOn_le_of_isMaxOn Λ t T K muGStar muGMM sigma a b n S
            ⟨hμ_ac.1, hμ_ac.2.trans hcb⟩ hmax).trans hμ_ac.2
      rw [hchar]
      refine IsClosed.measurableSet ?_
      rw [← isSeqClosed_iff_isClosed]
      rintro u S hu hlim
      simp only [mem_image, mem_inter_iff, mem_prod, mem_univ, true_and,
        Prod.exists, exists_and_right, exists_eq_right] at hu
      choose μ hμE hμ_ac using hu
      obtain ⟨μ₀, hμ₀_ac, psi, hpsi_mono, hpsi_lim⟩ := isCompact_Icc.tendsto_subseq hμ_ac
      have hpair_lim :
          Filter.Tendsto (fun k ↦ (u (psi k), μ (psi k))) Filter.atTop (nhds (S, μ₀)) :=
        (hlim.comp hpsi_mono.tendsto_atTop).prodMk_nhds hpsi_lim
      have hpair_mem : (S, μ₀) ∈ E :=
        hE_closed.mem_of_tendsto hpair_lim (Filter.Eventually.of_forall fun k ↦ hμE (psi k))
      exact ⟨(S, μ₀), ⟨hpair_mem, ⟨trivial, hμ₀_ac⟩⟩, rfl⟩

/-- The feedback policy `ω ↦ optMeanOn ... (𝒜.N t ω) (𝒜.currentPriceSum t ω)` is measurable
with respect to the history `σ`-algebra `historyFiltration 𝒜 t`. -/
theorem measurable_optMeanOn_history {Ω : Type*} [MeasurableSpace Ω] (𝒜 : AuctionSpace Ω)
    (Λ : Measure ℝ≥0) (t T : ℝ≥0) (K muGStar muGMM sigma : ℝ) {a b : ℝ} (hab : a ≤ b) :
    Measurable[historyFiltration 𝒜 t]
      (fun ω ↦ optMeanOn Λ t T K muGStar muGMM sigma a b (𝒜.N t ω) (𝒜.currentPriceSum t ω)) := by
  let g : ℕ × ℝ → ℝ := fun z ↦
    if 1 ≤ z.1 then optMeanOn Λ t T K muGStar muGMM sigma a b z.1 z.2 else a
  have hg : Measurable g := by
    refine measurable_from_prod_countable_right fun n ↦ ?_
    by_cases hn : 1 ≤ n
    · simp only [g, hn, ↓reduceIte]
      exact measurable_optMeanOn_real Λ t T K muGStar muGMM sigma hab hn
    · simp [g, hn]
  have hcomp :
      (fun ω ↦ optMeanOn Λ t T K muGStar muGMM sigma a b (𝒜.N t ω) (𝒜.currentPriceSum t ω)) =
        g ∘ (fun ω ↦ (𝒜.N t ω, 𝒜.currentPriceSum t ω)) := by
    funext ω
    simp [g, 𝒜.one_le_N t ω]
  rw [hcomp]
  exact hg.comp ((measurable_N_history 𝒜 t).prodMk (measurable_currentPriceSum_history 𝒜 t))

end OptimalMeanSelector

/-! ### Section 4: Arrival-Time Monotonicity (`Theorem \ref{thm:discretetra}`) -/

section ArrivalMonotonicity

/-- Comparison principle for strategic arrival policies: if `0 ≤ s ≤ t ≤ T` and `μt` dominates
`μs` pointwise in conditional expected payoff at time `t`, then `μt` achieves at least the
unconditional arrival value of `μs`. -/
theorem stratArrivalValue_mono_of_dom {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {𝒜 : AuctionSpace Ω} {Λ : Measure ℝ≥0} [IsLocallyFiniteMeasure Λ]
    {muGStar muGMM sigma : ℝ} (hLaw : IsAuctionLaw P 𝒜 Λ muGStar muGMM sigma)
    {s t T : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) (K : ℝ) {μs μt : Ω → ℝ}
    (hμs : Measurable[historyFiltration 𝒜 s] μs)
    (hμt : Measurable[historyFiltration 𝒜 t] μt)
    (hints : Integrable
      (fun ω ↦ stratPayoff K (𝒜.N T ω) (fun i ↦ 𝒜.P i ω) (𝒜.PStar ω) (μs ω + 𝒜.Z ω)) P)
    (hintt : Integrable
      (fun ω ↦ stratPayoff K (𝒜.N T ω) (fun i ↦ 𝒜.P i ω) (𝒜.PStar ω) (μt ω + 𝒜.Z ω)) P)
    (hdom : ∀ ω,
      condStratPayoff Λ t T K muGStar muGMM sigma (𝒜.N t ω) (𝒜.currentPriceSum t ω) (μs ω) ≤
        condStratPayoff Λ t T K muGStar muGMM sigma (𝒜.N t ω) (𝒜.currentPriceSum t ω) (μt ω)) :
    stratArrivalValue P 𝒜 T K μs ≤ stratArrivalValue P 𝒜 T K μt := by
  have := hLaw.isProbability
  have hμs_t : Measurable[historyFiltration 𝒜 t] μs := hμs.mono (historyFiltration_le 𝒜 hst) le_rfl
  rw [stratArrivalValue_eq_integral_condStratPayoff hLaw htT K hμs_t hints,
    stratArrivalValue_eq_integral_condStratPayoff hLaw htT K hμt hintt]
  have hint_cs : Integrable (fun ω ↦ condStratPayoff Λ t T K muGStar muGMM sigma
      (𝒜.N t ω) (𝒜.currentPriceSum t ω) (μs ω)) P :=
    integrable_condExp.congr (condExp_stratPayoff_ae_eq hLaw htT K hμs_t hints)
  have hint_ct : Integrable (fun ω ↦ condStratPayoff Λ t T K muGStar muGMM sigma
      (𝒜.N t ω) (𝒜.currentPriceSum t ω) (μt ω)) P :=
    integrable_condExp.congr (condExp_stratPayoff_ae_eq hLaw htT K hμt hintt)
  exact integral_mono hint_cs hint_ct hdom

/-- Strategic seller's optimal expected payoff `V^\circ(t)` when arriving at deterministic time
`t` and selecting the optimal submission mean in `[a, b]`. -/
def stratOptimalValueOn {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (𝒜 : AuctionSpace Ω)
    (Λ : Measure ℝ≥0) (t T : ℝ≥0) (K muGStar muGMM sigma a b : ℝ) : ℝ :=
  stratArrivalValue P 𝒜 T K
    (fun ω ↦ optMeanOn Λ t T K muGStar muGMM sigma a b (𝒜.N t ω) (𝒜.currentPriceSum t ω))

/-- Definitional unfolding of `stratOptimalValueOn`. -/
theorem stratOptimalValueOn_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (𝒜 : AuctionSpace Ω) (Λ : Measure ℝ≥0) (t T : ℝ≥0) (K muGStar muGMM sigma a b : ℝ) :
    stratOptimalValueOn P 𝒜 Λ t T K muGStar muGMM sigma a b =
      stratArrivalValue P 𝒜 T K
        (fun ω ↦ optMeanOn Λ t T K muGStar muGMM sigma a b (𝒜.N t ω) (𝒜.currentPriceSum t ω)) := by
  rfl

/-- `Theorem \ref{thm:discretetra}`: the strategic seller's optimal expected payoff `V^\circ(t)`
is monotonically nondecreasing in the arrival time `t ∈ [0, T]`. -/
theorem stratOptimalValueOn_mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {𝒜 : AuctionSpace Ω} {Λ : Measure ℝ≥0} [IsLocallyFiniteMeasure Λ]
    {muGStar muGMM sigma : ℝ} (hLaw : IsAuctionLaw P 𝒜 Λ muGStar muGMM sigma)
    {s t T : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) (K : ℝ) {a b : ℝ} (hab : a ≤ b) :
    stratOptimalValueOn P 𝒜 Λ s T K muGStar muGMM sigma a b ≤
      stratOptimalValueOn P 𝒜 Λ t T K muGStar muGMM sigma a b := by
  let μs : Ω → ℝ :=
    fun ω ↦ optMeanOn Λ s T K muGStar muGMM sigma a b (𝒜.N s ω) (𝒜.currentPriceSum s ω)
  let μt : Ω → ℝ :=
    fun ω ↦ optMeanOn Λ t T K muGStar muGMM sigma a b (𝒜.N t ω) (𝒜.currentPriceSum t ω)
  have hμs : Measurable[historyFiltration 𝒜 s] μs :=
    measurable_optMeanOn_history 𝒜 Λ s T K muGStar muGMM sigma hab
  have hμt : Measurable[historyFiltration 𝒜 t] μt :=
    measurable_optMeanOn_history 𝒜 Λ t T K muGStar muGMM sigma hab
  have hmems : ∀ ω, μs ω ∈ Icc a b :=
    fun ω ↦ optMeanOn_mem_Icc Λ s T K muGStar muGMM sigma hab (𝒜.one_le_N s ω) _
  have hmemt : ∀ ω, μt ω ∈ Icc a b :=
    fun ω ↦ optMeanOn_mem_Icc Λ t T K muGStar muGMM sigma hab (𝒜.one_le_N t ω) _
  exact stratArrivalValue_mono_of_dom hLaw hst htT K hμs hμt
    (integrable_stratPayoff_of_mem_Icc hLaw K hμs hmems)
    (integrable_stratPayoff_of_mem_Icc hLaw K hμt hmemt)
    fun ω ↦ condStratPayoff_le_optMeanOn Λ t T K muGStar muGMM sigma hab (𝒜.one_le_N t ω) _
      (hmems ω)

/-- Arriving at the closing time `T` dominates any earlier arrival time `t ≤ T`. -/
theorem stratOptimalValueOn_le_terminal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {𝒜 : AuctionSpace Ω} {Λ : Measure ℝ≥0} [IsLocallyFiniteMeasure Λ]
    {muGStar muGMM sigma : ℝ} (hLaw : IsAuctionLaw P 𝒜 Λ muGStar muGMM sigma)
    {t T : ℝ≥0} (htT : t ≤ T) (K : ℝ) {a b : ℝ} (hab : a ≤ b) :
    stratOptimalValueOn P 𝒜 Λ t T K muGStar muGMM sigma a b ≤
      stratOptimalValueOn P 𝒜 Λ T T K muGStar muGMM sigma a b :=
  stratOptimalValueOn_mono hLaw htT le_rfl K hab

/-- Strategic seller's optimal expected payoff on the canonical bounded domain
`[muGStar - 4 * sigma, muGStar + 4 * sigma]` (Section 2.4). -/
def stratOptimalValueBox {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (𝒜 : AuctionSpace Ω)
    (Λ : Measure ℝ≥0) (t T : ℝ≥0) (K muGStar muGMM sigma : ℝ) : ℝ :=
  stratOptimalValueOn P 𝒜 Λ t T K muGStar muGMM sigma (muGStar - 4 * sigma) (muGStar + 4 * sigma)

/-- Definitional unfolding of `stratOptimalValueBox`. -/
theorem stratOptimalValueBox_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (𝒜 : AuctionSpace Ω) (Λ : Measure ℝ≥0) (t T : ℝ≥0) (K muGStar muGMM sigma : ℝ) :
    stratOptimalValueBox P 𝒜 Λ t T K muGStar muGMM sigma =
      stratOptimalValueOn P 𝒜 Λ t T K muGStar muGMM sigma
        (muGStar - 4 * sigma) (muGStar + 4 * sigma) := by
  rfl

/-- Arrival-time monotonicity of `stratOptimalValueBox` for `0 ≤ s ≤ t ≤ T` and `0 ≤ sigma`. -/
theorem stratOptimalValueBox_mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {𝒜 : AuctionSpace Ω} {Λ : Measure ℝ≥0} [IsLocallyFiniteMeasure Λ]
    {muGStar muGMM sigma : ℝ} (hLaw : IsAuctionLaw P 𝒜 Λ muGStar muGMM sigma)
    {s t T : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) (K : ℝ) (hsigma : 0 ≤ sigma) :
    stratOptimalValueBox P 𝒜 Λ s T K muGStar muGMM sigma ≤
      stratOptimalValueBox P 𝒜 Λ t T K muGStar muGMM sigma :=
  stratOptimalValueOn_mono hLaw hst htT K (by linarith)

/-- Terminal arrival at `T` dominates any earlier arrival time `t ≤ T` for
`stratOptimalValueBox`. -/
theorem stratOptimalValueBox_le_terminal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {𝒜 : AuctionSpace Ω} {Λ : Measure ℝ≥0} [IsLocallyFiniteMeasure Λ]
    {muGStar muGMM sigma : ℝ} (hLaw : IsAuctionLaw P 𝒜 Λ muGStar muGMM sigma)
    {t T : ℝ≥0} (htT : t ≤ T) (K : ℝ) (hsigma : 0 ≤ sigma) :
    stratOptimalValueBox P 𝒜 Λ t T K muGStar muGMM sigma ≤
      stratOptimalValueBox P 𝒜 Λ T T K muGStar muGMM sigma :=
  stratOptimalValueBox_mono hLaw htT le_rfl K hsigma

end ArrivalMonotonicity

end Papers.arxiv_2405_09764

end
