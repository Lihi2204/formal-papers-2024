module

/- Source paper attribution (adapted work):
   Adapted from: Wei-Kuo Chen, Heejune Kim, and Arnab Sen, "Disorder Chaos in Short-Range,
   Diluted, and Lévy Spin Glasses", arXiv:2404.09409v2 (2025-04-09),
   https://arxiv.org/abs/2404.09409v2. Original paper copyright (c) 2025 Wei-Kuo Chen,
   Heejune Kim, and Arnab Sen, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2404_09409.VanishingCoeffs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Disorder Chaos in Mixed Even p-Spin Short-Range Models

This module formalizes the short-range disorder-chaos results of Chen, Kim, and Sen
(`arXiv:2404.09409`) for mixed even $p$-spin models under both continuous Gaussian
Ornstein–Uhlenbeck perturbations and discrete Bernoulli resampling perturbations across all
inverse temperatures $\beta \in [0, \infty]$ under standard Lean axioms.

## Main declarations

- **Unperturbed overlap bounds and perturbation monotonicity**: `unperturbedOverlapSq_nonneg`,
  `unperturbedOverlapSq_le_one`, `contPerturbedOverlapSq_anti`, `discPerturbedOverlapSq_anti`.
- **Pairwise two-spin correlation exponential decay**:
  `integral_twoSpinCorr_mul_contPerturb_le`, `integral_twoSpinCorr_mul_discPerturb_le`.
- **General and retained-overlap ball bounds**: `maxBallCard`, `maxBallCard_def`,
  `card_ball_le_maxBallCard`, `maxBallCard_le_of_polyGrowth`, `maxBallCard_le_of_expGrowth`,
  `contPerturbedOverlapSq_le_retained`, `discPerturbedOverlapSq_le_retained`,
  `contPerturbedOverlapSq_le_general`, `discPerturbedOverlapSq_le_general`.
- **Polynomial and exponential ball-growth chaos bounds**:
  `contPerturbedOverlapSq_le_of_polyGrowth`, `discPerturbedOverlapSq_le_of_polyGrowth`,
  `contPerturbedOverlapSq_le_of_expGrowth`, `discPerturbedOverlapSq_le_of_expGrowth`,
  `contPerturbedOverlapSq_le_retained_of_expGrowth`,
  `discPerturbedOverlapSq_le_retained_of_expGrowth`.

## Source correspondence

In `output.tex` (`arXiv:2404.09409`, 2025-04-08):
- Section 1.1 (`\label{thm: mixed p spin disorder chaos}`, `\label{eq:general_bd}`,
  `\label{eq: result for condition (i)}`, `\label{eq: result for condition (ii)}`,
  `\label{rem:Theorem_1.3}` item 1): `contPerturbedOverlapSq_anti`,
  `discPerturbedOverlapSq_anti`, `contPerturbedOverlapSq_le_general`,
  `discPerturbedOverlapSq_le_general`, `contPerturbedOverlapSq_le_of_polyGrowth`,
  `discPerturbedOverlapSq_le_of_polyGrowth`, `contPerturbedOverlapSq_le_of_expGrowth`,
  `discPerturbedOverlapSq_le_of_expGrowth`.
- Section 3 (`\label{sec: proof of generalized short-range model}`, `\label{eq:intermediate_bd}`,
  `\label{eq:intermediate_bd:2}`, `\label{eq: polynomial}`, and the retained-overlap remark):
  `integral_twoSpinCorr_mul_contPerturb_le`, `integral_twoSpinCorr_mul_discPerturb_le`,
  `contPerturbedOverlapSq_le_retained`, `discPerturbedOverlapSq_le_retained`,
  `contPerturbedOverlapSq_le_retained_of_expGrowth`,
  `discPerturbedOverlapSq_le_retained_of_expGrowth`.
-/

@[expose] public section

namespace Papers.arxiv_2404_09409

open Finset Filter Hypergraph MeasureTheory ProbabilityTheory
open scoped ENNReal Hypergraph NNReal Topology

section UnperturbedBoundsAndMonotonicity

/-- Nonnegativity of `unperturbedOverlapSq`. -/
theorem unperturbedOverlapSq_nonneg {N : ℕ} (E : Finset (Finset (Fin N)))
    (ρ : ℕ → ℝ → ℝ) (β : ℝ≥0∞) : 0 ≤ unperturbedOverlapSq E ρ β :=
  integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

/-- Upper bound `unperturbedOverlapSq E ρ β ≤ 1`. -/
theorem unperturbedOverlapSq_le_one {N : ℕ} (E : Finset (Finset (Fin N)))
    (ρ : ℕ → ℝ → ℝ) (β : ℝ≥0∞) : unperturbedOverlapSq E ρ β ≤ 1 := by
  have hinner : ∀ J : E → ℝ,
      ∫ q : (Fin N → Bool) × (Fin N → Bool), spinOverlap q.1 q.2 ^ 2
        ∂((mixedGibbsMeasure β (mixedSpinHamiltonian E ρ J)).prod
          (mixedGibbsMeasure β (mixedSpinHamiltonian E ρ J))) ≤ 1 := fun J ↦ by
    rw [integral_spinOverlap_sq_eq_sum_twoSpinCorr]
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · have hsum_le : ∑ i : Fin N, ∑ j : Fin N,
          twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j *
            twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j ≤ (N : ℝ) ^ 2 := by
        calc ∑ i : Fin N, ∑ j : Fin N,
              twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j *
                twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j
            ≤ ∑ _i : Fin N, ∑ _j : Fin N, (1 : ℝ) := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              simpa [← sq, sq_le_one_iff_abs_le_one] using
                abs_twoSpinCorr_le_one β (mixedSpinHamiltonian E ρ J) i j
          _ = (N : ℝ) ^ 2 := by simp [sq]
      have hNpos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
      calc ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
            twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j *
              twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j
          ≤ ((N : ℝ) ^ 2)⁻¹ * (N : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hNpos.le)
        _ = 1 := inv_mul_cancel₀ hNpos.ne'
  rw [unperturbedOverlapSq_def]
  by_cases hint : Integrable (fun J : E → ℝ ↦
      ∫ q : (Fin N → Bool) × (Fin N → Bool), spinOverlap q.1 q.2 ^ 2
        ∂((mixedGibbsMeasure β (mixedSpinHamiltonian E ρ J)).prod
          (mixedGibbsMeasure β (mixedSpinHamiltonian E ρ J)))) (gaussianPi E)
  · exact (integral_mono hint (integrable_const 1) hinner).trans (by simp)
  · rw [integral_undef hint]; exact zero_le_one

private lemma integral_discPerturb_prod_eq {N : ℕ} (E : Finset (Finset (Fin N)))
    {ρ : ℕ → ℝ → ℝ} (hρ : ∀ p, Measurable (ρ p)) (β : ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t)
    (i j : Fin N) :
    (∫ p : (E → Bool) × (E → ℝ) × (E → ℝ),
        twoSpinCorr β (mixedSpinHamiltonian E ρ p.2.1) i j *
          twoSpinCorr β (mixedSpinHamiltonian E ρ (discPerturb p.1 p.2.1 p.2.2)) i j
        ∂((bernoulliHomMeasure E (expNegUnitInterval t ht)).prod
          ((gaussianPi E).prod (gaussianPi E)))) =
      ∫ b : E → Bool, ∫ q : (E → ℝ) × (E → ℝ),
        twoSpinCorr β (mixedSpinHamiltonian E ρ q.1) i j *
          twoSpinCorr β (mixedSpinHamiltonian E ρ (fun e ↦ if b e then q.1 e else q.2 e)) i j
        ∂((Measure.pi fun _ : E ↦ (gaussianReal 0 1 : Measure ℝ)).prod
          (Measure.pi fun _ : E ↦ (gaussianReal 0 1 : Measure ℝ)))
        ∂(bernoulliHomMeasure E
          ⟨Real.exp (-t), (Real.exp_pos (-t)).le, Real.exp_le_one_iff.mpr (by linarith)⟩) := by
  have hmeas₁ : Measurable (fun p : (E → Bool) × (E → ℝ) × (E → ℝ) ↦ p.2.1) :=
    measurable_fst.comp measurable_snd
  have hint : Integrable (fun p : (E → Bool) × (E → ℝ) × (E → ℝ) ↦
      twoSpinCorr β (mixedSpinHamiltonian E ρ p.2.1) i j *
        twoSpinCorr β (mixedSpinHamiltonian E ρ (discPerturb p.1 p.2.1 p.2.2)) i j)
      ((bernoulliHomMeasure E (expNegUnitInterval t ht)).prod
        ((gaussianPi E).prod (gaussianPi E))) := by
    refine Integrable.of_bound
      ((((measurable_twoSpinCorr E hρ β i j).comp hmeas₁).mul
        ((measurable_twoSpinCorr E hρ β i j).comp measurable_discPerturb)).aestronglyMeasurable)
      1 (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (abs_twoSpinCorr_le_one _ _ _ _)
      (abs_twoSpinCorr_le_one _ _ _ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  rw [integral_prod _ hint]; rfl

/-- Antitonicity of `contPerturbedOverlapSq E ρ β t` in perturbation time `0 ≤ s ≤ t`
(Remark 1.4(1) of `arXiv:2404.09409`). -/
theorem contPerturbedOverlapSq_anti {N : ℕ} (E : Finset (Finset (Fin N)))
    {ρ : ℕ → ℝ → ℝ} (hρ : ∀ p, Measurable (ρ p)) (β : ℝ≥0∞)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    contPerturbedOverlapSq E ρ β t ≤ contPerturbedOverlapSq E ρ β s := by
  rw [contPerturbedOverlapSq_eq_sum_twoSpinCorr E hρ β t,
    contPerturbedOverlapSq_eq_sum_twoSpinCorr E hρ β s]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
    Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
  exact integral_mul_contPerturb_mono hs hst (memLp_two_twoSpinCorr E hρ β i j)

/-- Antitonicity of `discPerturbedOverlapSq E ρ β t` in perturbation time `0 ≤ s ≤ t`
(Remark 1.4(1) of `arXiv:2404.09409`). -/
theorem discPerturbedOverlapSq_anti {N : ℕ} (E : Finset (Finset (Fin N)))
    {ρ : ℕ → ℝ → ℝ} (hρ : ∀ p, Measurable (ρ p)) (β : ℝ≥0∞)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    discPerturbedOverlapSq E ρ β t ≤ discPerturbedOverlapSq E ρ β s := by
  have ht : 0 ≤ t := hs.trans hst
  rw [discPerturbedOverlapSq_eq_sum_twoSpinCorr E hρ β ht,
    discPerturbedOverlapSq_eq_sum_twoSpinCorr E hρ β hs]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
    Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
  rw [integral_discPerturb_prod_eq E hρ β ht i j, integral_discPerturb_prod_eq E hρ β hs i j]
  exact integral_mul_discPerturb_mono hs hst (memLp_two_twoSpinCorr E hρ β i j)

end UnperturbedBoundsAndMonotonicity

section PairwiseCorrelationDecay

private lemma tsum_weight_mul_hermiteCoeff_sq_le {N : ℕ} {E : Finset (Finset (Fin N))}
    {ρ : ℕ → ℝ → ℝ} (hρ_odd : ∀ p, Function.Odd (ρ p))
    (hρ_meas : ∀ p, Measurable (ρ p)) (hEven : ∀ e ∈ E, Even e.card)
    (β : ℝ≥0∞) (i j : Fin N) {t : ℝ} {w : (E → ℕ) → ℝ}
    (hw_nn : ∀ n, 0 ≤ w n) (hw_le_one : ∀ n, w n ≤ 1)
    (hw_le_exp : ∀ n : E → ℕ,
      hermiteCoeff (fun J : E → ℝ ↦ twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j) n ≠ 0 →
      (toHypergraph E).VertReachable i j →
      w n ≤ Real.exp (-t * ((toHypergraph E).dist i j : ℝ))) :
    (∑' n : E → ℕ, w n *
        hermiteCoeff (fun J : E → ℝ ↦ twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j) n ^ 2) ≤
      @ite ℝ ((toHypergraph E).VertReachable i j) (Classical.propDecidable _)
        (Real.exp (-t * ((toHypergraph E).dist i j : ℝ)) *
          ∫ J : E → ℝ, twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j ^ 2 ∂gaussianPi E) 0 := by
  classical
  let φ : (E → ℝ) → ℝ := fun J ↦ twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j
  have hφ : MemLp φ 2 (gaussianPi E) := memLp_two_twoSpinCorr E hρ_meas β i j
  have hsumm_sq : Summable (fun n : E → ℕ ↦ hermiteCoeff φ n ^ 2) := summable_hermiteCoeff_sq hφ
  have hsumm_w : Summable (fun n : E → ℕ ↦ w n * hermiteCoeff φ n ^ 2) :=
    hsumm_sq.of_nonneg_of_le (fun n ↦ mul_nonneg (hw_nn n) (sq_nonneg _))
      (fun n ↦ (mul_le_mul_of_nonneg_right (hw_le_one n) (sq_nonneg _)).trans_eq (one_mul _))
  split_ifs with hreach
  · have hparseval : (∑' n : E → ℕ, hermiteCoeff φ n ^ 2) = ∫ J : E → ℝ, φ J ^ 2 ∂gaussianPi E :=
      tsum_hermiteCoeff_sq_eq_integral_sq hφ
    change (∑' n : E → ℕ, w n * hermiteCoeff φ n ^ 2) ≤
      Real.exp (-t * ((toHypergraph E).dist i j : ℝ)) * ∫ J : E → ℝ, φ J ^ 2 ∂gaussianPi E
    rw [← hparseval, ← tsum_mul_left]
    refine hsumm_w.tsum_le_tsum (fun n ↦ ?_) (hsumm_sq.mul_left _)
    by_cases hne : hermiteCoeff φ n = 0
    · simp [hne]
    · exact mul_le_mul_of_nonneg_right (hw_le_exp n hne hreach) (sq_nonneg _)
  · have hij : i ≠ j := fun h ↦ hreach (h ▸ VertReachable.refl (Set.mem_univ i))
    have hzero : ∀ n : E → ℕ, w n * hermiteCoeff φ n ^ 2 = 0 := fun n ↦ by
      have hc0 : hermiteCoeff φ n = 0 := by
        by_contra hne
        exact hreach (lowfrequency_vanish_of_even hρ_odd hρ_meas hEven hij hne).2.2.2.1
      simp [hc0]
    change (∑' n : E → ℕ, w n * hermiteCoeff φ n ^ 2) ≤ 0
    simp [hzero]

/-- Exponential decay in hypergraph distance of the two-spin correlation overlap under the
continuous Gaussian perturbation for mixed even $p$-spin models. -/
theorem integral_twoSpinCorr_mul_contPerturb_le {N : ℕ} (E : Finset (Finset (Fin N)))
    {ρ : ℕ → ℝ → ℝ} (hρ_odd : ∀ p, Function.Odd (ρ p))
    (hρ_meas : ∀ p, Measurable (ρ p)) (hEven : ∀ e ∈ E, Even e.card)
    (β : ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t) (i j : Fin N) :
    (∫ p : (E → ℝ) × (E → ℝ),
        twoSpinCorr β (mixedSpinHamiltonian E ρ p.1) i j *
          twoSpinCorr β (mixedSpinHamiltonian E ρ (contPerturb t p.1 p.2)) i j
        ∂((gaussianPi E).prod (gaussianPi E))) ≤
      @ite ℝ ((toHypergraph E).VertReachable i j) (Classical.propDecidable _)
        (Real.exp (-t * ((toHypergraph E).dist i j : ℝ)) *
          ∫ J : E → ℝ, twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j ^ 2 ∂gaussianPi E) 0 := by
  let φ : (E → ℝ) → ℝ := fun J ↦ twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j
  rw [show (∫ p : (E → ℝ) × (E → ℝ), φ p.1 * φ (contPerturb t p.1 p.2)
      ∂((gaussianPi E).prod (gaussianPi E))) =
      ∑' n : E → ℕ, Real.exp (-(∑ e : E, n e : ℝ) * t) * hermiteCoeff φ n ^ 2 from
    integral_mul_contPerturb_eq_tsum ht (memLp_two_twoSpinCorr E hρ_meas β i j)]
  refine tsum_weight_mul_hermiteCoeff_sq_le hρ_odd hρ_meas hEven β i j
    (fun _ ↦ (Real.exp_pos _).le)
    (fun n ↦ Real.exp_le_one_iff.mpr (by
      have hsum : 0 ≤ ∑ e : E, (n e : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
      nlinarith))
    (fun n hne _ ↦ Real.exp_le_exp.mpr ?_)
  by_cases hij : i = j
  · subst hij; rw [(toHypergraph E).dist_self i, Nat.cast_zero, mul_zero]
    have hsum : 0 ≤ ∑ e : E, (n e : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    nlinarith
  · have hdist : (toHypergraph E).dist i j ≤ (edgeSupport n).card :=
      (lowfrequency_vanish_of_even hρ_odd hρ_meas hEven hij hne).2.2.2.2.2
    have hdeg : (toHypergraph E).dist i j ≤ ∑ e : E, n e :=
      hdist.trans ((card_edgeSupport_le_multiDeg n).trans_eq (multiDeg_def n))
    have hdegR : ((toHypergraph E).dist i j : ℝ) ≤ ∑ e : E, (n e : ℝ) := by exact_mod_cast hdeg
    nlinarith

/-- Exponential decay in hypergraph distance of the two-spin correlation overlap under the
discrete Bernoulli perturbation for mixed even $p$-spin models. -/
theorem integral_twoSpinCorr_mul_discPerturb_le {N : ℕ} (E : Finset (Finset (Fin N)))
    {ρ : ℕ → ℝ → ℝ} (hρ_odd : ∀ p, Function.Odd (ρ p))
    (hρ_meas : ∀ p, Measurable (ρ p)) (hEven : ∀ e ∈ E, Even e.card)
    (β : ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t) (i j : Fin N) :
    (∫ p : (E → Bool) × (E → ℝ) × (E → ℝ),
        twoSpinCorr β (mixedSpinHamiltonian E ρ p.2.1) i j *
          twoSpinCorr β (mixedSpinHamiltonian E ρ (discPerturb p.1 p.2.1 p.2.2)) i j
        ∂((bernoulliHomMeasure E (expNegUnitInterval t ht)).prod
          ((gaussianPi E).prod (gaussianPi E)))) ≤
      @ite ℝ ((toHypergraph E).VertReachable i j) (Classical.propDecidable _)
        (Real.exp (-t * ((toHypergraph E).dist i j : ℝ)) *
          ∫ J : E → ℝ, twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j ^ 2 ∂gaussianPi E) 0 := by
  let φ : (E → ℝ) → ℝ := fun J ↦ twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j
  rw [integral_discPerturb_prod_eq E hρ_meas β ht i j,
    show (∫ b : E → Bool, ∫ q : (E → ℝ) × (E → ℝ),
        φ q.1 * φ (fun e ↦ if b e then q.1 e else q.2 e)
        ∂((Measure.pi fun _ : E ↦ (gaussianReal 0 1 : Measure ℝ)).prod
          (Measure.pi fun _ : E ↦ (gaussianReal 0 1 : Measure ℝ)))
        ∂(bernoulliHomMeasure E
          ⟨Real.exp (-t), (Real.exp_pos (-t)).le, Real.exp_le_one_iff.mpr (by linarith)⟩)) =
      ∑' n : E → ℕ, Real.exp (-((Finset.univ.filter (fun e : E ↦ 0 < n e)).card : ℝ) * t) *
        hermiteCoeff φ n ^ 2 from
    integral_mul_discPerturb_eq_tsum ht (memLp_two_twoSpinCorr E hρ_meas β i j)]
  refine tsum_weight_mul_hermiteCoeff_sq_le hρ_odd hρ_meas hEven β i j
    (fun _ ↦ (Real.exp_pos _).le)
    (fun n ↦ Real.exp_le_one_iff.mpr (by
      have hcard : 0 ≤ ((Finset.univ.filter (fun e : E ↦ 0 < n e)).card : ℝ) := Nat.cast_nonneg _
      nlinarith))
    (fun n hne _ ↦ Real.exp_le_exp.mpr ?_)
  by_cases hij : i = j
  · subst hij; rw [(toHypergraph E).dist_self i, Nat.cast_zero, mul_zero]
    have hcard : 0 ≤ ((Finset.univ.filter (fun e : E ↦ 0 < n e)).card : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have hdist : (toHypergraph E).dist i j ≤ (edgeSupport n).card :=
      (lowfrequency_vanish_of_even hρ_odd hρ_meas hEven hij hne).2.2.2.2.2
    rw [edgeSupport_def] at hdist
    have hdistR : ((toHypergraph E).dist i j : ℝ) ≤
        ((Finset.univ.filter (fun e : E ↦ 0 < n e)).card : ℝ) := by exact_mod_cast hdist
    nlinarith

end PairwiseCorrelationDecay

section GeneralAndRetainedBounds

/-- Maximum closed Berge ball cardinality `max_{i ∈ [N]} |B_r(i)|` in `toHypergraph E`
(`0` when `N = 0`). -/
noncomputable def maxBallCard {N : ℕ} (E : Finset (Finset (Fin N))) (r : ℕ) : ℕ :=
  Finset.univ.sup fun i : Fin N ↦ (ball (toHypergraph E) i r).card

/-- Definitional unfolding of `maxBallCard`. -/
lemma maxBallCard_def {N : ℕ} (E : Finset (Finset (Fin N))) (r : ℕ) :
    maxBallCard E r = Finset.univ.sup fun i : Fin N ↦ (ball (toHypergraph E) i r).card := rfl

/-- Every closed Berge ball of radius `r` has cardinality at most `maxBallCard E r`. -/
theorem card_ball_le_maxBallCard {N : ℕ} (E : Finset (Finset (Fin N))) (i : Fin N) (r : ℕ) :
    (ball (toHypergraph E) i r).card ≤ maxBallCard E r :=
  Finset.le_sup (f := fun j : Fin N ↦ (ball (toHypergraph E) j r).card) (Finset.mem_univ i)

/-- Under polynomial ball growth, `maxBallCard E r ≤ A * r ^ θ` for all `r ≥ 1`. -/
theorem maxBallCard_le_of_polyGrowth {N : ℕ} {E : Finset (Finset (Fin N))} {A θ : ℝ}
    (h : HasPolyBallGrowth N (toHypergraph E) A θ) {r : ℕ} (hr : 1 ≤ r) :
    (maxBallCard E r : ℝ) ≤ A * (r : ℝ) ^ θ := by
  rcases eq_or_ne N 0 with rfl | hN
  · have h0 : (maxBallCard E r : ℝ) = 0 := by simp [maxBallCard_def]
    rw [h0]; exact mul_nonneg h.1.le (Real.rpow_nonneg (Nat.cast_nonneg r) θ)
  · have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hN⟩, Finset.mem_univ _⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne
      (fun j : Fin N ↦ (ball (toHypergraph E) j r).card)
    rw [maxBallCard_def, hi]; exact h.card_ball_le hr i

/-- Under exponential ball growth, `maxBallCard E r ≤ A * γ ^ r` for all `r ≥ 1`. -/
theorem maxBallCard_le_of_expGrowth {N : ℕ} {E : Finset (Finset (Fin N))} {A γ : ℝ}
    (h : HasExpBallGrowth N (toHypergraph E) A γ) {r : ℕ} (hr : 1 ≤ r) :
    (maxBallCard E r : ℝ) ≤ A * γ ^ r := by
  rcases eq_or_ne N 0 with rfl | hN
  · have h0 : (maxBallCard E r : ℝ) = 0 := by simp [maxBallCard_def]
    rw [h0]; exact mul_nonneg h.1.le (pow_nonneg (by linarith [h.2.1]) r)
  · have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hN⟩, Finset.mem_univ _⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne
      (fun j : Fin N ↦ (ball (toHypergraph E) j r).card)
    rw [maxBallCard_def, hi]; exact h.card_ball_le hr i

private lemma twoSpinCorr_sq_integral_nonneg {N : ℕ} (E : Finset (Finset (Fin N)))
    (ρ : ℕ → ℝ → ℝ) (β : ℝ≥0∞) (i j : Fin N) :
    0 ≤ ∫ J : E → ℝ, twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j ^ 2 ∂gaussianPi E :=
  integral_nonneg fun _ ↦ sq_nonneg _

private lemma twoSpinCorr_sq_integral_le_one {N : ℕ} (E : Finset (Finset (Fin N)))
    {ρ : ℕ → ℝ → ℝ} (hρ : ∀ p, Measurable (ρ p)) (β : ℝ≥0∞) (i j : Fin N) :
    ∫ J : E → ℝ, twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j ^ 2 ∂gaussianPi E ≤ 1 := by
  have hint : Integrable (fun J : E → ℝ ↦
      twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j ^ 2) (gaussianPi E) :=
    (memLp_two_twoSpinCorr E hρ β i j).integrable_sq
  refine (integral_mono hint (integrable_const 1) fun J ↦ ?_).trans (by simp)
  simpa [sq_le_one_iff_abs_le_one] using
    abs_twoSpinCorr_le_one β (mixedSpinHamiltonian E ρ J) i j

private lemma overlapSq_le_retained_of_pointwise {N : ℕ} (E : Finset (Finset (Fin N)))
    {ρ : ℕ → ℝ → ℝ} (hρ : ∀ p, Measurable (ρ p)) (β : ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t) (r : ℕ)
    {F : Fin N → Fin N → ℝ}
    (hF : ∀ i j : Fin N, F i j ≤
      @ite ℝ ((toHypergraph E).VertReachable i j) (Classical.propDecidable _)
        (Real.exp (-t * ((toHypergraph E).dist i j : ℝ)) *
          ∫ J : E → ℝ, twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j ^ 2 ∂gaussianPi E) 0) :
    ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, F i j ≤
      (N : ℝ)⁻¹ * (maxBallCard E r : ℝ) +
        Real.exp (-t * (r : ℝ)) * unperturbedOverlapSq E ρ β := by
  classical
  rcases eq_or_ne N 0 with rfl | hN
  · simp [unperturbedOverlapSq_eq_sum_twoSpinCorr E hρ β]
  · let c : Fin N → Fin N → ℝ := fun i j ↦
      ∫ J : E → ℝ, twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j ^ 2 ∂gaussianPi E
    have hc_nn : ∀ i j, 0 ≤ c i j := fun i j ↦ twoSpinCorr_sq_integral_nonneg E ρ β i j
    have hc_le : ∀ i j, c i j ≤ 1 := fun i j ↦ twoSpinCorr_sq_integral_le_one E hρ β i j
    have hrow : ∀ i : Fin N, (∑ j : Fin N, F i j) ≤
        (maxBallCard E r : ℝ) + Real.exp (-t * (r : ℝ)) * ∑ j : Fin N, c i j := fun i ↦ by
      let B : Finset (Fin N) := ball (toHypergraph E) i r
      rw [← Finset.sum_add_sum_compl B (fun j ↦ F i j)]
      have hB : ∑ j ∈ B, F i j ≤ (maxBallCard E r : ℝ) := by
        calc ∑ j ∈ B, F i j
            ≤ ∑ _j ∈ B, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
              refine (hF i j).trans ?_
              split_ifs
              · have hexp : Real.exp (-t * ((toHypergraph E).dist i j : ℝ)) ≤ 1 :=
                  Real.exp_le_one_iff.mpr (by
                    have hd : 0 ≤ ((toHypergraph E).dist i j : ℝ) := Nat.cast_nonneg _
                    nlinarith)
                exact (mul_le_mul hexp (hc_le i j) (hc_nn i j) zero_le_one).trans_eq (one_mul 1)
              · exact zero_le_one
          _ = (B.card : ℝ) := by simp
          _ ≤ (maxBallCard E r : ℝ) := by exact_mod_cast card_ball_le_maxBallCard E i r
      have hBc : ∑ j ∈ Bᶜ, F i j ≤ Real.exp (-t * (r : ℝ)) * ∑ j : Fin N, c i j := by
        rw [Finset.mul_sum]
        calc ∑ j ∈ Bᶜ, F i j
            ≤ ∑ j ∈ Bᶜ, Real.exp (-t * (r : ℝ)) * c i j := Finset.sum_le_sum fun j hj ↦ by
              refine (hF i j).trans ?_
              split_ifs with hreach
              · have hnot : ¬ ((toHypergraph E).edist i j ≤ r) := fun hle ↦
                  (Finset.mem_compl.mp hj) (mem_ball_iff.mpr ⟨Set.mem_univ j, hle⟩)
                have hlt : (r : ℕ∞) < (toHypergraph E).edist i j := lt_of_not_ge hnot
                rw [(toHypergraph E).edist_eq_coe_dist hreach] at hlt
                have hr_le : (r : ℝ) ≤ ((toHypergraph E).dist i j : ℝ) := by
                  exact_mod_cast (Nat.cast_lt.mp hlt).le
                exact mul_le_mul_of_nonneg_right
                  (Real.exp_le_exp.mpr (by nlinarith)) (hc_nn i j)
              · exact mul_nonneg (Real.exp_pos _).le (hc_nn i j)
          _ ≤ ∑ j : Fin N, Real.exp (-t * (r : ℝ)) * c i j :=
              Finset.sum_le_univ_sum_of_nonneg fun j ↦ mul_nonneg (Real.exp_pos _).le (hc_nn i j)
      exact add_le_add hB hBc
    have hsum : (∑ i : Fin N, ∑ j : Fin N, F i j) ≤
        (N : ℝ) * (maxBallCard E r : ℝ) +
          Real.exp (-t * (r : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, c i j := by
      calc ∑ i : Fin N, ∑ j : Fin N, F i j
          ≤ ∑ i : Fin N, ((maxBallCard E r : ℝ) +
              Real.exp (-t * (r : ℝ)) * ∑ j : Fin N, c i j) :=
            Finset.sum_le_sum fun i _ ↦ hrow i
        _ = (N : ℝ) * (maxBallCard E r : ℝ) +
              Real.exp (-t * (r : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, c i j := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [unperturbedOverlapSq_eq_sum_twoSpinCorr E hρ β]
    calc ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, F i j
        ≤ ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * (maxBallCard E r : ℝ) +
            Real.exp (-t * (r : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, c i j) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (N : ℝ)⁻¹ * (maxBallCard E r : ℝ) +
            Real.exp (-t * (r : ℝ)) * (((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, c i j) := by
          field_simp

/-- Retained-overlap ball bound (Eq. `(3.3)` of `arXiv:2404.09409`) for the continuous
perturbation. -/
theorem contPerturbedOverlapSq_le_retained {N : ℕ} (E : Finset (Finset (Fin N)))
    {ρ : ℕ → ℝ → ℝ} (hρ_odd : ∀ p, Function.Odd (ρ p))
    (hρ_meas : ∀ p, Measurable (ρ p)) (hEven : ∀ e ∈ E, Even e.card)
    (β : ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t) (r : ℕ) :
    contPerturbedOverlapSq E ρ β t ≤
      (N : ℝ)⁻¹ * (maxBallCard E r : ℝ) +
        Real.exp (-t * (r : ℝ)) * unperturbedOverlapSq E ρ β := by
  rw [contPerturbedOverlapSq_eq_sum_twoSpinCorr E hρ_meas β t]
  exact overlapSq_le_retained_of_pointwise E hρ_meas β ht r fun i j ↦
    integral_twoSpinCorr_mul_contPerturb_le E hρ_odd hρ_meas hEven β ht i j

/-- Retained-overlap ball bound (Eq. `(3.3)` of `arXiv:2404.09409`) for the discrete
perturbation. -/
theorem discPerturbedOverlapSq_le_retained {N : ℕ} (E : Finset (Finset (Fin N)))
    {ρ : ℕ → ℝ → ℝ} (hρ_odd : ∀ p, Function.Odd (ρ p))
    (hρ_meas : ∀ p, Measurable (ρ p)) (hEven : ∀ e ∈ E, Even e.card)
    (β : ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t) (r : ℕ) :
    discPerturbedOverlapSq E ρ β t ≤
      (N : ℝ)⁻¹ * (maxBallCard E r : ℝ) +
        Real.exp (-t * (r : ℝ)) * unperturbedOverlapSq E ρ β := by
  rw [discPerturbedOverlapSq_eq_sum_twoSpinCorr E hρ_meas β ht]
  exact overlapSq_le_retained_of_pointwise E hρ_meas β ht r fun i j ↦
    integral_twoSpinCorr_mul_discPerturb_le E hρ_odd hρ_meas hEven β ht i j

/-- General ball bound (Theorem 1.3, Eq. `(1.5)` of `arXiv:2404.09409`) for the continuous
perturbation. -/
theorem contPerturbedOverlapSq_le_general {N : ℕ} (E : Finset (Finset (Fin N)))
    {ρ : ℕ → ℝ → ℝ} (hρ_odd : ∀ p, Function.Odd (ρ p))
    (hρ_meas : ∀ p, Measurable (ρ p)) (hEven : ∀ e ∈ E, Even e.card)
    (β : ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t) (r : ℕ) :
    contPerturbedOverlapSq E ρ β t ≤
      (N : ℝ)⁻¹ * (maxBallCard E r : ℝ) + Real.exp (-t * (r : ℝ)) :=
  (contPerturbedOverlapSq_le_retained E hρ_odd hρ_meas hEven β ht r).trans
    (add_le_add_right ((mul_le_mul_of_nonneg_left (unperturbedOverlapSq_le_one E ρ β)
      (Real.exp_pos _).le).trans_eq (mul_one _)) _)

/-- General ball bound (Theorem 1.3, Eq. `(1.5)` of `arXiv:2404.09409`) for the discrete
perturbation. -/
theorem discPerturbedOverlapSq_le_general {N : ℕ} (E : Finset (Finset (Fin N)))
    {ρ : ℕ → ℝ → ℝ} (hρ_odd : ∀ p, Function.Odd (ρ p))
    (hρ_meas : ∀ p, Measurable (ρ p)) (hEven : ∀ e ∈ E, Even e.card)
    (β : ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t) (r : ℕ) :
    discPerturbedOverlapSq E ρ β t ≤
      (N : ℝ)⁻¹ * (maxBallCard E r : ℝ) + Real.exp (-t * (r : ℝ)) :=
  (discPerturbedOverlapSq_le_retained E hρ_odd hρ_meas hEven β ht r).trans
    (add_le_add_right ((mul_le_mul_of_nonneg_left (unperturbedOverlapSq_le_one E ρ β)
      (Real.exp_pos _).le).trans_eq (mul_one _)) _)

end GeneralAndRetainedBounds

section PolynomialBallGrowthChaos

private lemma summable_exp_neg_mul_rpow {A θ : ℝ} (hA : 0 < A) :
    Summable (fun k : ℕ ↦ Real.exp (-(k : ℝ)) * A * ((k : ℝ) + 1) ^ θ) := by
  let m : ℕ := Nat.ceil θ
  have hm_ge : θ ≤ (m : ℝ) := Nat.le_ceil θ
  have hr_norm : ‖Real.exp (-1)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos (-1)).le, Real.exp_lt_one_iff]; norm_num
  have hpow : Summable (fun k : ℕ ↦ (k : ℝ) ^ m * (Real.exp (-1)) ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one m hr_norm
  have hshift : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ m * (Real.exp (-1)) ^ (k + 1)) :=
    (summable_nat_add_iff 1).mpr hpow
  have hdom : Summable (fun k : ℕ ↦ Real.exp (-(k : ℝ)) * A * ((k : ℝ) + 1) ^ m) := by
    refine (hshift.mul_left (A / Real.exp (-1))).congr fun k ↦ ?_
    have hexp_k : (Real.exp (-1)) ^ k = Real.exp (-(k : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [pow_succ, hexp_k, Nat.cast_add, Nat.cast_one]
    have hne : Real.exp (-1) ≠ 0 := (Real.exp_pos (-1)).ne'
    field_simp
  refine hdom.of_nonneg_of_le
    (fun k ↦ mul_nonneg (mul_nonneg (Real.exp_pos _).le hA.le)
      (Real.rpow_nonneg (by positivity) θ))
    (fun k ↦ ?_)
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.exp_pos _).le hA.le)
  have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  calc ((k : ℝ) + 1) ^ θ
      ≤ ((k : ℝ) + 1) ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 hm_ge
    _ = ((k : ℝ) + 1) ^ m := Real.rpow_natCast _ m

private lemma polyGrowth_const_pos {A θ : ℝ} :
    0 < @ite ℝ (0 < A ∧ 0 < θ) (Classical.propDecidable _)
      (∑' k : ℕ, Real.exp (-(k : ℝ)) * A * ((k : ℝ) + 1) ^ θ) 1 := by
  classical
  split_ifs with h
  · have h0 : 0 < Real.exp (-(0 : ℕ) : ℝ) * A * (((0 : ℕ) : ℝ) + 1) ^ θ := by simpa using h.1
    exact h0.trans_le ((summable_exp_neg_mul_rpow (θ := θ) h.1).le_tsum 0 fun k _ ↦
      mul_nonneg (mul_nonneg (Real.exp_pos _).le h.1.le) (Real.rpow_nonneg (by positivity) θ))
  · exact zero_lt_one

private lemma sum_exp_neg_dist_le_of_polyGrowth {N : ℕ} {E : Finset (Finset (Fin N))}
    {A θ t : ℝ} (ht : 0 < t) (hPoly : HasPolyBallGrowth N (toHypergraph E) A θ)
    {F : Fin N → Fin N → ℝ}
    (hF : ∀ i j : Fin N, F i j ≤
      @ite ℝ ((toHypergraph E).VertReachable i j) (Classical.propDecidable _)
        (Real.exp (-t * ((toHypergraph E).dist i j : ℝ))) 0) :
    ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, F i j ≤
      (N : ℝ)⁻¹ +
        (∑' k : ℕ, Real.exp (-(k : ℝ)) * A * ((k : ℝ) + 1) ^ θ) / ((N : ℝ) * t ^ θ) := by
  classical
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hA : 0 < A := hPoly.1
    have hθ : 0 < θ := hPoly.2.1
    have hsumm := summable_exp_neg_mul_rpow (θ := θ) hA
    let C : ℝ := ∑' k : ℕ, Real.exp (-(k : ℝ)) * A * ((k : ℝ) + 1) ^ θ
    have hrow : ∀ i : Fin N, (∑ j : Fin N, F i j) ≤ 1 + C / t ^ θ := fun i ↦ by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ F i j) (Finset.mem_univ i)]
      have hii : F i i ≤ 1 := by
        refine (hF i i).trans ?_
        have hrr : (toHypergraph E).VertReachable i i := VertReachable.refl (Set.mem_univ i)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hrr h, (toHypergraph E).dist_self i,
          Nat.cast_zero, mul_zero, Real.exp_zero]
      let Fi : Finset (Fin N) :=
        (Finset.univ.erase i).filter (fun j ↦ (toHypergraph E).VertReachable i j)
      let M : ℕ := Fi.sup fun j ↦ Nat.floor (t * ((toHypergraph E).dist i j : ℝ))
      have hdecomp : (∑ j ∈ Finset.univ.erase i, F i j) ≤ ∑ k ∈ Finset.range (M + 1),
          ∑ j ∈ Fi.filter (fun j ↦ Nat.floor (t * ((toHypergraph E).dist i j : ℝ)) = k),
            Real.exp (-t * ((toHypergraph E).dist i j : ℝ)) := by
        calc ∑ j ∈ Finset.univ.erase i, F i j
            ≤ ∑ j ∈ Finset.univ.erase i,
                if (toHypergraph E).VertReachable i j then
                  Real.exp (-t * ((toHypergraph E).dist i j : ℝ))
                else 0 := Finset.sum_le_sum fun j _ ↦ hF i j
          _ = ∑ j ∈ Fi, Real.exp (-t * ((toHypergraph E).dist i j : ℝ)) := by
              simp [Fi, Finset.sum_ite]
          _ = ∑ k ∈ Finset.range (M + 1),
                ∑ j ∈ Fi.filter (fun j ↦ Nat.floor (t * ((toHypergraph E).dist i j : ℝ)) = k),
                  Real.exp (-t * ((toHypergraph E).dist i j : ℝ)) := by
              symm; refine Finset.sum_fiberwise_of_maps_to (fun j hj ↦ ?_) _
              exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup
                (f := fun j ↦ Nat.floor (t * ((toHypergraph E).dist i j : ℝ))) hj))
      have hk_bd : ∀ k : ℕ,
          (∑ j ∈ Fi.filter (fun j ↦ Nat.floor (t * ((toHypergraph E).dist i j : ℝ)) = k),
              Real.exp (-t * ((toHypergraph E).dist i j : ℝ))) ≤
            (Real.exp (-(k : ℝ)) * A * ((k : ℝ) + 1) ^ θ) / t ^ θ := fun k ↦ by
        let S := Fi.filter (fun j ↦ Nat.floor (t * ((toHypergraph E).dist i j : ℝ)) = k)
        have hterm : ∑ j ∈ S, Real.exp (-t * ((toHypergraph E).dist i j : ℝ)) ≤
            (S.card : ℝ) * Real.exp (-(k : ℝ)) := by
          calc ∑ j ∈ S, Real.exp (-t * ((toHypergraph E).dist i j : ℝ))
              ≤ ∑ _j ∈ S, Real.exp (-(k : ℝ)) := Finset.sum_le_sum fun j hj ↦ by
                have hfloor : (k : ℝ) ≤ t * ((toHypergraph E).dist i j : ℝ) :=
                  (Finset.mem_filter.mp hj).2 ▸
                    Nat.floor_le (mul_nonneg ht.le (Nat.cast_nonneg _))
                exact Real.exp_le_exp.mpr (by linarith)
            _ = (S.card : ℝ) * Real.exp (-(k : ℝ)) := by simp
        have hcard : (S.card : ℝ) ≤ A * ((k : ℝ) + 1) ^ θ / t ^ θ := by
          by_cases hratio : ((k : ℝ) + 1) / t ≤ 1
          · have hS_empty : S = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]; intro j hj
              have hj' := Finset.mem_filter.mp hj
              have hFi : j ∈ (Finset.univ.erase i).filter
                  (fun j ↦ (toHypergraph E).VertReachable i j) := hj'.1
              have hmem := Finset.mem_filter.mp hFi
              have hne : j ≠ i := (Finset.mem_erase.mp hmem.1).1
              have hreach : (toHypergraph E).VertReachable i j := hmem.2
              have hd_pos : 1 ≤ (toHypergraph E).dist i j := by
                have hd0 : (toHypergraph E).dist i j ≠ 0 := by
                  rw [ne_eq, (toHypergraph E).dist_eq_zero_iff_of_vertReachable hreach]
                  exact hne.symm
                omega
              have hlt : t * ((toHypergraph E).dist i j : ℝ) < (k : ℝ) + 1 := by
                rw [← hj'.2]; exact Nat.lt_floor_add_one _
              have hd1 : (1 : ℝ) ≤ ((toHypergraph E).dist i j : ℝ) := by exact_mod_cast hd_pos
              have hmul : t ≤ t * ((toHypergraph E).dist i j : ℝ) := by nlinarith
              have hratio_gt : 1 < ((k : ℝ) + 1) / t := (one_lt_div ht).mpr (by linarith)
              linarith
            rw [hS_empty, Finset.card_empty, Nat.cast_zero]
            exact div_nonneg (mul_nonneg hA.le (Real.rpow_nonneg (by positivity) θ))
              (Real.rpow_nonneg ht.le θ)
          · push Not at hratio
            let r₀ : ℕ := Nat.floor (((k : ℝ) + 1) / t)
            have hr₀_ge : 1 ≤ r₀ := Nat.le_floor (by linarith : ((1 : ℕ) : ℝ) ≤ ((k : ℝ) + 1) / t)
            have hS_sub : S ⊆ ball (toHypergraph E) i r₀ := fun j hj ↦ by
              have hj' := Finset.mem_filter.mp hj
              have hFi : j ∈ (Finset.univ.erase i).filter
                  (fun j ↦ (toHypergraph E).VertReachable i j) := hj'.1
              have hreach : (toHypergraph E).VertReachable i j := (Finset.mem_filter.mp hFi).2
              have hlt : t * ((toHypergraph E).dist i j : ℝ) < (k : ℝ) + 1 := by
                rw [← hj'.2]; exact Nat.lt_floor_add_one _
              have hd_le : (toHypergraph E).dist i j ≤ r₀ :=
                Nat.le_floor ((lt_div_iff₀ ht).mpr (by linarith)).le
              refine mem_ball_iff.mpr ⟨Set.mem_univ j, ?_⟩
              rw [(toHypergraph E).edist_eq_coe_dist hreach]
              exact Nat.cast_le.mpr hd_le
            have hr₀_le : (r₀ : ℝ) ≤ ((k : ℝ) + 1) / t :=
              Nat.floor_le (div_nonneg (by positivity) ht.le)
            calc (S.card : ℝ)
                ≤ ((ball (toHypergraph E) i r₀).card : ℝ) := by
                  exact_mod_cast Finset.card_le_card hS_sub
              _ ≤ A * (r₀ : ℝ) ^ θ := hPoly.card_ball_le hr₀_ge i
              _ ≤ A * (((k : ℝ) + 1) / t) ^ θ := mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (Nat.cast_nonneg r₀) hr₀_le hθ.le) hA.le
              _ = A * ((k : ℝ) + 1) ^ θ / t ^ θ := by
                  rw [Real.div_rpow (by positivity) ht.le, mul_div_assoc']
        calc ∑ j ∈ S, Real.exp (-t * ((toHypergraph E).dist i j : ℝ))
            ≤ (S.card : ℝ) * Real.exp (-(k : ℝ)) := hterm
          _ ≤ (A * ((k : ℝ) + 1) ^ θ / t ^ θ) * Real.exp (-(k : ℝ)) :=
              mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
          _ = (Real.exp (-(k : ℝ)) * A * ((k : ℝ) + 1) ^ θ) / t ^ θ := by ring
      have htail : (∑ j ∈ Finset.univ.erase i, F i j) ≤ C / t ^ θ := by
        calc ∑ j ∈ Finset.univ.erase i, F i j
            ≤ (∑ k ∈ Finset.range (M + 1),
                Real.exp (-(k : ℝ)) * A * ((k : ℝ) + 1) ^ θ) / t ^ θ := by
              rw [Finset.sum_div]
              exact hdecomp.trans (Finset.sum_le_sum fun k _ ↦ hk_bd k)
          _ ≤ C / t ^ θ := div_le_div_of_nonneg_right (hsumm.sum_le_tsum _ fun k _ ↦
              mul_nonneg (mul_nonneg (Real.exp_pos _).le hA.le)
                (Real.rpow_nonneg (by positivity) θ)) (Real.rpow_nonneg ht.le θ)
      exact add_le_add hii htail
    have hsum : (∑ i : Fin N, ∑ j : Fin N, F i j) ≤ (N : ℝ) * (1 + C / t ^ θ) := by
      calc ∑ i : Fin N, ∑ j : Fin N, F i j
          ≤ ∑ _i : Fin N, (1 + C / t ^ θ) := Finset.sum_le_sum fun i _ ↦ hrow i
        _ = (N : ℝ) * (1 + C / t ^ θ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    calc ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, F i j
        ≤ ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * (1 + C / t ^ θ)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (N : ℝ)⁻¹ + C / ((N : ℝ) * t ^ θ) := by field_simp

/-- Polynomial ball-growth disorder-chaos bound (Theorem 1.3(1) of `arXiv:2404.09409`) for the
continuous perturbation. -/
theorem contPerturbedOverlapSq_le_of_polyGrowth {A θ : ℝ} :
    ∃ C > 0, ∀ (N : ℕ) (E : Finset (Finset (Fin N))) (ρ : ℕ → ℝ → ℝ) (t : ℝ) (β : ℝ≥0∞),
      (∀ e ∈ E, Even e.card) → (∀ p, Function.Odd (ρ p)) → (∀ p, Measurable (ρ p)) →
      0 < t → HasPolyBallGrowth N (toHypergraph E) A θ →
      contPerturbedOverlapSq E ρ β t ≤ (N : ℝ)⁻¹ + C / ((N : ℝ) * t ^ θ) := by
  classical
  refine ⟨_, polyGrowth_const_pos (A := A) (θ := θ),
    fun N E ρ t β hEven hρ_odd hρ_meas ht hPoly ↦ ?_⟩
  have hAθ : 0 < A ∧ 0 < θ := ⟨hPoly.1, hPoly.2.1⟩
  split_ifs
  rw [contPerturbedOverlapSq_eq_sum_twoSpinCorr E hρ_meas β t]
  refine sum_exp_neg_dist_le_of_polyGrowth ht hPoly fun i j ↦ ?_
  refine (integral_twoSpinCorr_mul_contPerturb_le E hρ_odd hρ_meas hEven β ht.le i j).trans ?_
  split_ifs
  · exact (mul_le_mul_of_nonneg_left (twoSpinCorr_sq_integral_le_one E hρ_meas β i j)
      (Real.exp_pos _).le).trans_eq (mul_one _)
  · exact le_rfl

/-- Polynomial ball-growth disorder-chaos bound (Theorem 1.3(1) of `arXiv:2404.09409`) for the
discrete perturbation. -/
theorem discPerturbedOverlapSq_le_of_polyGrowth {A θ : ℝ} :
    ∃ C > 0, ∀ (N : ℕ) (E : Finset (Finset (Fin N))) (ρ : ℕ → ℝ → ℝ) (t : ℝ) (β : ℝ≥0∞),
      (∀ e ∈ E, Even e.card) → (∀ p, Function.Odd (ρ p)) → (∀ p, Measurable (ρ p)) →
      0 < t → HasPolyBallGrowth N (toHypergraph E) A θ →
      discPerturbedOverlapSq E ρ β t ≤ (N : ℝ)⁻¹ + C / ((N : ℝ) * t ^ θ) := by
  classical
  refine ⟨_, polyGrowth_const_pos (A := A) (θ := θ),
    fun N E ρ t β hEven hρ_odd hρ_meas ht hPoly ↦ ?_⟩
  have hAθ : 0 < A ∧ 0 < θ := ⟨hPoly.1, hPoly.2.1⟩
  split_ifs
  rw [discPerturbedOverlapSq_eq_sum_twoSpinCorr E hρ_meas β ht.le]
  refine sum_exp_neg_dist_le_of_polyGrowth ht hPoly fun i j ↦ ?_
  refine (integral_twoSpinCorr_mul_discPerturb_le E hρ_odd hρ_meas hEven β ht.le i j).trans ?_
  split_ifs
  · exact (mul_le_mul_of_nonneg_left (twoSpinCorr_sq_integral_le_one E hρ_meas β i j)
      (Real.exp_pos _).le).trans_eq (mul_one _)
  · exact le_rfl

end PolynomialBallGrowthChaos

section ExponentialBallGrowthChaos

private lemma expGrowth_retained_step {N : ℕ} {E : Finset (Finset (Fin N))}
    {A γ t U : ℝ} (hN : 1 ≤ N) (hU : 0 < U) (hNU : 1 < (N : ℝ) * U) (ht : 0 < t)
    (hExp : HasExpBallGrowth N (toHypergraph E) A γ) :
    let r : ℕ := Nat.ceil (Real.log ((N : ℝ) * U) / (t + Real.log γ))
    (N : ℝ)⁻¹ * (maxBallCard E r : ℝ) + Real.exp (-t * (r : ℝ)) * U ≤
      (A * γ + 1) * ((N : ℝ) * U) ^ (-t / (t + Real.log γ)) * U := by
  have hA : 0 < A := hExp.1
  have hγ : 1 < γ := hExp.2.1
  have hlogγ : 0 < Real.log γ := Real.log_pos hγ
  have hden : 0 < t + Real.log γ := add_pos ht hlogγ
  have hx_pos : 0 < Real.log ((N : ℝ) * U) / (t + Real.log γ) :=
    div_pos (Real.log_pos hNU) hden
  set x : ℝ := Real.log ((N : ℝ) * U) / (t + Real.log γ)
  set r : ℕ := Nat.ceil x
  have hr_ge : 1 ≤ r := Nat.ceil_pos.mpr hx_pos
  have hx_le : x ≤ (r : ℝ) := Nat.le_ceil x
  have hr_lt : (r : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_pos.le
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNUpos : 0 < (N : ℝ) * U := mul_pos hNpos hU
  have hrpow_eq : Real.exp (Real.log ((N : ℝ) * U) * (-t / (t + Real.log γ))) =
      ((N : ℝ) * U) ^ (-t / (t + Real.log γ)) :=
    (Real.rpow_def_of_pos hNUpos _).symm
  have hball : (N : ℝ)⁻¹ * (maxBallCard E r : ℝ) ≤
      (A * γ) * ((N : ℝ) * U) ^ (-t / (t + Real.log γ)) * U := by
    have hmc : (maxBallCard E r : ℝ) ≤ A * γ ^ r := maxBallCard_le_of_expGrowth hExp hr_ge
    have hγpow : γ ^ r ≤ γ * Real.exp (Real.log γ * x) := by
      rw [← Real.rpow_natCast γ r]
      calc γ ^ (r : ℝ) ≤ γ ^ (x + 1) := Real.rpow_le_rpow_of_exponent_le hγ.le hr_lt.le
        _ = γ * γ ^ x := by rw [Real.rpow_add (by linarith), Real.rpow_one, mul_comm]
        _ = γ * Real.exp (Real.log γ * x) := by rw [Real.rpow_def_of_pos (by linarith)]
    have hNinv : (N : ℝ)⁻¹ = Real.exp (-Real.log ((N : ℝ) * U)) * U := by
      rw [Real.exp_neg, Real.exp_log hNUpos]; field_simp [hNpos.ne', hU.ne']
    have hexp_comb : Real.exp (-Real.log ((N : ℝ) * U)) * Real.exp (Real.log γ * x) =
        ((N : ℝ) * U) ^ (-t / (t + Real.log γ)) := by
      rw [← Real.exp_add, ← hrpow_eq]; congr 1; dsimp only [x]; field_simp [hden.ne']; ring
    calc (N : ℝ)⁻¹ * (maxBallCard E r : ℝ)
        ≤ (N : ℝ)⁻¹ * (A * (γ * Real.exp (Real.log γ * x))) :=
          mul_le_mul_of_nonneg_left (hmc.trans (mul_le_mul_of_nonneg_left hγpow hA.le))
            (by positivity)
      _ = (A * γ) * ((Real.exp (-Real.log ((N : ℝ) * U)) * Real.exp (Real.log γ * x)) * U) := by
          rw [hNinv]; ring
      _ = (A * γ) * ((N : ℝ) * U) ^ (-t / (t + Real.log γ)) * U := by
          rw [hexp_comb]; ring
  have hexp_tail : Real.exp (-t * (r : ℝ)) * U ≤
      1 * ((N : ℝ) * U) ^ (-t / (t + Real.log γ)) * U := by
    have htx : -t * (r : ℝ) ≤ Real.log ((N : ℝ) * U) * (-t / (t + Real.log γ)) := by
      have h1 : -t * (r : ℝ) ≤ -t * x := by nlinarith
      exact h1.trans_eq (by dsimp only [x]; ring)
    have hexp1 : Real.exp (-t * (r : ℝ)) ≤ ((N : ℝ) * U) ^ (-t / (t + Real.log γ)) := by
      rw [← hrpow_eq]; exact Real.exp_le_exp.mpr htx
    simpa [one_mul] using mul_le_mul_of_nonneg_right hexp1 hU.le
  calc (N : ℝ)⁻¹ * (maxBallCard E r : ℝ) + Real.exp (-t * (r : ℝ)) * U
      ≤ (A * γ) * ((N : ℝ) * U) ^ (-t / (t + Real.log γ)) * U +
          1 * ((N : ℝ) * U) ^ (-t / (t + Real.log γ)) * U := add_le_add hball hexp_tail
    _ = (A * γ + 1) * ((N : ℝ) * U) ^ (-t / (t + Real.log γ)) * U := by ring

private lemma expGrowth_unit_bound {N : ℕ} {E : Finset (Finset (Fin N))}
    {A γ t : ℝ} (hN : 1 ≤ N) (ht : 0 < t) (hExp : HasExpBallGrowth N (toHypergraph E) A γ)
    {S : ℝ} (hS1 : S ≤ 1)
    (hSgen : ∀ r : ℕ, S ≤ (N : ℝ)⁻¹ * (maxBallCard E r : ℝ) + Real.exp (-t * (r : ℝ))) :
    S ≤ max 1 (A * γ + 1) / (N : ℝ) ^ (t / (t + Real.log γ)) := by
  rcases eq_or_lt_of_le hN with rfl | hN_gt
  · simp only [Nat.cast_one, Real.one_rpow, div_one]; exact hS1.trans (le_max_left 1 _)
  · have hN2 : (1 : ℝ) < (N : ℝ) * 1 := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN_gt
      linarith
    let r : ℕ := Nat.ceil (Real.log ((N : ℝ) * 1) / (t + Real.log γ))
    have hS : S ≤ (A * γ + 1) * (N : ℝ) ^ (-t / (t + Real.log γ)) := by
      refine (hSgen r).trans ?_
      simpa [r] using expGrowth_retained_step hN zero_lt_one hN2 ht hExp
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hrpow : (N : ℝ) ^ (-t / (t + Real.log γ)) = ((N : ℝ) ^ (t / (t + Real.log γ)))⁻¹ := by
      rw [neg_div, Real.rpow_neg hNpos.le]
    rw [hrpow, ← div_eq_mul_inv] at hS
    exact hS.trans (div_le_div_of_nonneg_right (le_max_right 1 _) (Real.rpow_nonneg hNpos.le _))

private lemma expGrowth_retained_bound {N : ℕ} {E : Finset (Finset (Fin N))}
    {A γ t U : ℝ} (hN : 1 ≤ N) (hU : 0 < U) (ht : 0 < t)
    (hExp : HasExpBallGrowth N (toHypergraph E) A γ)
    {S : ℝ} (hSU : S ≤ U)
    (hSret : ∀ r : ℕ, S ≤ (N : ℝ)⁻¹ * (maxBallCard E r : ℝ) + Real.exp (-t * (r : ℝ)) * U) :
    S ≤ max 1 (A * γ + 1) * ((N : ℝ) * U) ^ (-t / (t + Real.log γ)) * U := by
  let C : ℝ := max 1 (A * γ + 1)
  have hlogγ : 0 < Real.log γ := Real.log_pos hExp.2.1
  have hNUpos : 0 < (N : ℝ) * U := mul_pos (Nat.cast_pos.mpr hN) hU
  by_cases hNU : (N : ℝ) * U ≤ 1
  · have hexp_nn : 0 ≤ t / (t + Real.log γ) := div_nonneg ht.le (add_pos ht hlogγ).le
    have hrpow_ge : 1 ≤ ((N : ℝ) * U) ^ (-t / (t + Real.log γ)) := by
      rw [neg_div, Real.rpow_neg hNUpos.le]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos hNUpos _)).mpr
        (Real.rpow_le_one hNUpos.le hNU hexp_nn)
    calc S ≤ 1 * 1 * U := by simpa using hSU
      _ ≤ C * ((N : ℝ) * U) ^ (-t / (t + Real.log γ)) * U :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (le_max_left 1 _) hrpow_ge zero_le_one (by positivity)) hU.le
  · push Not at hNU
    let r : ℕ := Nat.ceil (Real.log ((N : ℝ) * U) / (t + Real.log γ))
    have hrpow_nn : 0 ≤ ((N : ℝ) * U) ^ (-t / (t + Real.log γ)) := Real.rpow_nonneg hNUpos.le _
    calc S ≤ (A * γ + 1) * ((N : ℝ) * U) ^ (-t / (t + Real.log γ)) * U :=
          (hSret r).trans (expGrowth_retained_step hN hU hNU ht hExp)
      _ ≤ C * ((N : ℝ) * U) ^ (-t / (t + Real.log γ)) * U :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right 1 _) hrpow_nn) hU.le

/-- Exponential ball-growth disorder-chaos bound (Theorem 1.3(2), Eq. `(1.6)` of
`arXiv:2404.09409`) for the continuous perturbation. -/
theorem contPerturbedOverlapSq_le_of_expGrowth {A γ : ℝ} :
    ∃ C > 0, ∀ (N : ℕ) (E : Finset (Finset (Fin N))) (ρ : ℕ → ℝ → ℝ) (t : ℝ) (β : ℝ≥0∞),
      1 ≤ N → (∀ e ∈ E, Even e.card) → (∀ p, Function.Odd (ρ p)) →
      (∀ p, Measurable (ρ p)) → 0 < t → HasExpBallGrowth N (toHypergraph E) A γ →
      contPerturbedOverlapSq E ρ β t ≤ C / (N : ℝ) ^ (t / (t + Real.log γ)) := by
  refine ⟨max 1 (A * γ + 1), lt_of_lt_of_le zero_lt_one (le_max_left 1 _),
    fun N E ρ t β hN hEven hρ_odd hρ_meas ht hExp ↦ ?_⟩
  exact expGrowth_unit_bound hN ht hExp (contPerturbedOverlapSq_le_one E ρ β t) fun r ↦
    contPerturbedOverlapSq_le_general E hρ_odd hρ_meas hEven β ht.le r

/-- Exponential ball-growth disorder-chaos bound (Theorem 1.3(2), Eq. `(1.6)` of
`arXiv:2404.09409`) for the discrete perturbation. -/
theorem discPerturbedOverlapSq_le_of_expGrowth {A γ : ℝ} :
    ∃ C > 0, ∀ (N : ℕ) (E : Finset (Finset (Fin N))) (ρ : ℕ → ℝ → ℝ) (t : ℝ) (β : ℝ≥0∞),
      1 ≤ N → (∀ e ∈ E, Even e.card) → (∀ p, Function.Odd (ρ p)) →
      (∀ p, Measurable (ρ p)) → 0 < t → HasExpBallGrowth N (toHypergraph E) A γ →
      discPerturbedOverlapSq E ρ β t ≤ C / (N : ℝ) ^ (t / (t + Real.log γ)) := by
  refine ⟨max 1 (A * γ + 1), lt_of_lt_of_le zero_lt_one (le_max_left 1 _),
    fun N E ρ t β hN hEven hρ_odd hρ_meas ht hExp ↦ ?_⟩
  exact expGrowth_unit_bound hN ht hExp (discPerturbedOverlapSq_le_one E ρ β t) fun r ↦
    discPerturbedOverlapSq_le_general E hρ_odd hρ_meas hEven β ht.le r

/-- Retained-overlap exponential ball-growth bound (Section 3 remark of `arXiv:2404.09409`) for
the continuous perturbation. -/
theorem contPerturbedOverlapSq_le_retained_of_expGrowth {A γ : ℝ} :
    ∃ C > 0, ∀ (N : ℕ) (E : Finset (Finset (Fin N))) (ρ : ℕ → ℝ → ℝ) (t : ℝ) (β : ℝ≥0∞),
      1 ≤ N → 0 < unperturbedOverlapSq E ρ β → (∀ e ∈ E, Even e.card) →
      (∀ p, Function.Odd (ρ p)) → (∀ p, Measurable (ρ p)) → 0 < t →
      HasExpBallGrowth N (toHypergraph E) A γ →
      contPerturbedOverlapSq E ρ β t ≤
        C * ((N : ℝ) * unperturbedOverlapSq E ρ β) ^ (-t / (t + Real.log γ)) *
          unperturbedOverlapSq E ρ β := by
  refine ⟨max 1 (A * γ + 1), lt_of_lt_of_le zero_lt_one (le_max_left 1 _),
    fun N E ρ t β hN hU hEven hρ_odd hρ_meas ht hExp ↦ ?_⟩
  have hSU : contPerturbedOverlapSq E ρ β t ≤ unperturbedOverlapSq E ρ β := by
    rw [← contPerturbedOverlapSq_zero E hρ_meas β]
    exact contPerturbedOverlapSq_anti E hρ_meas β le_rfl ht.le
  exact expGrowth_retained_bound hN hU ht hExp hSU fun r ↦
    contPerturbedOverlapSq_le_retained E hρ_odd hρ_meas hEven β ht.le r

/-- Retained-overlap exponential ball-growth bound (Section 3 remark of `arXiv:2404.09409`) for
the discrete perturbation. -/
theorem discPerturbedOverlapSq_le_retained_of_expGrowth {A γ : ℝ} :
    ∃ C > 0, ∀ (N : ℕ) (E : Finset (Finset (Fin N))) (ρ : ℕ → ℝ → ℝ) (t : ℝ) (β : ℝ≥0∞),
      1 ≤ N → 0 < unperturbedOverlapSq E ρ β → (∀ e ∈ E, Even e.card) →
      (∀ p, Function.Odd (ρ p)) → (∀ p, Measurable (ρ p)) → 0 < t →
      HasExpBallGrowth N (toHypergraph E) A γ →
      discPerturbedOverlapSq E ρ β t ≤
        C * ((N : ℝ) * unperturbedOverlapSq E ρ β) ^ (-t / (t + Real.log γ)) *
          unperturbedOverlapSq E ρ β := by
  refine ⟨max 1 (A * γ + 1), lt_of_lt_of_le zero_lt_one (le_max_left 1 _),
    fun N E ρ t β hN hU hEven hρ_odd hρ_meas ht hExp ↦ ?_⟩
  have hSU : discPerturbedOverlapSq E ρ β t ≤ unperturbedOverlapSq E ρ β := by
    rw [← discPerturbedOverlapSq_zero E hρ_meas β]
    exact discPerturbedOverlapSq_anti E hρ_meas β le_rfl ht.le
  exact expGrowth_retained_bound hN hU ht hExp hSU fun r ↦
    discPerturbedOverlapSq_le_retained E hρ_odd hρ_meas hEven β ht.le r

end ExponentialBallGrowthChaos

end Papers.arxiv_2404_09409
