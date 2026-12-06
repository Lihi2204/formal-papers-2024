module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maddalena Donà, Pieter Trapman, "Possible
   counter-intuitive impact of local vaccine mandates for vaccine-preventable infectious
   diseases", arXiv:2403.18859 (v1), https://arxiv.org/abs/2403.18859v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2403_18859.Model
public import PaperLib.LinearAlgebra.Matrix.MetzlerSpectral
public import PaperLib.Probability.Distributions.SizeBias
public import Mathlib.Probability.Distributions.Poisson.Basic

import PaperLib.LinearAlgebra.Matrix.PerronReducible
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Probability.Distributions.Poisson.SizeBias

/-!
# Extensions: Random Class Sizes and Non-Trivial Local Infection Probabilities

Formalizes Appendices A and B of Maddalena Donà and Pieter Trapman, *Possible counter-intuitive
impact of local vaccine mandates for vaccine-preventable infectious diseases*
(`arXiv:2403.18859v1`), under standard Lean axioms:

1. **Random class sizes (Appendix A)**: count size-biased class size
   `ProbabilityTheory.natSizeBias`, expected secondary infections per primary case
   `𝔼[\bar{N}_c - 1] = 𝔼[N_c (N_c - 1)] / 𝔼[N_c]`, the Poisson(`m`) specialization
   (`λ_G = R_0^2 / (R_0 + m)`), conditional binomial size-biasing
   `l * binomMass k l u = k * u * condSizeBiasedMass k l u`, the repaired mixture formula for
   `Eq. (Xbar)` with size-biased class weights in finite (`sizeBiased_unvacc_mixture_eq`),
   countable `tsum` (`sizeBiased_unvacc_mixture_tsum_eq`), general discrete measure
   (`sizeBiased_unvacc_mixture_measure_eq`), and `Poisson(m)`
   (`sizeBiased_unvacc_mixture_poisson_eq`) forms, plus an explicit counterexample
   (`paper_eq_Xbar_counterexample`) showing that the un-size-biased formula in `Paper.tex:328`
   fails.
2. **Non-trivial local infection probabilities `p_L < 1` (Appendix B)**: two-step classmate
   avoidance probability `(1 - p_L)(1 - p_L^2)^{n_c - 2}` and Boole's union bound, the `3 × 3`
   two-generation next-generation matrices `A_{1/m}` (`m = 2, 3, 5`), characteristic polynomial,
   Perron–Frobenius dominant eigenvalue `= R_0`, calibration `lambdaGOfR0TwoGen`, and comparison
   `lambdaGOfR0 n_c R_0 < lambdaGOfR0TwoGen n_c m R_0` for `R_0 > 1` and `m > 1`. (The
   Andersson–Britton SIR final-size system `sirFinalSizeProb`, general-`p_L` PGF
   `gwPGFGeneralLocal`, least fixed point `barQGeneralLocal`, escape probability `pMeGeneralLocal`,
   and `R_0 = 15` `p_L`-comparisons live in `SIRFinalSize.lean`, `GeneralLocal.lean`, and
   `GeneralLocalBenchmarks.lean`.)

## Main declarations

* `Papers.arxiv_2403_18859.expected_secondary_natSizeBias`,
  `Papers.arxiv_2403_18859.natSizeBias_poissonMeasure_eq_map_succ`,
  `Papers.arxiv_2403_18859.expected_secondary_natSizeBias_poissonMeasure`,
  `Papers.arxiv_2403_18859.lambdaGOfRandomClass`,
  `Papers.arxiv_2403_18859.binomMass`, `Papers.arxiv_2403_18859.condSizeBiasedMass`,
  `Papers.arxiv_2403_18859.natCast_mul_binomMass_eq`,
  `Papers.arxiv_2403_18859.sizeBiased_unvacc_mixture_eq`,
  `Papers.arxiv_2403_18859.sizeBiased_unvacc_mixture_tsum_eq`,
  `Papers.arxiv_2403_18859.sizeBiased_unvacc_mixture_measure_eq`,
  `Papers.arxiv_2403_18859.sizeBiased_unvacc_mixture_poisson_eq`,
  `Papers.arxiv_2403_18859.paper_eq_Xbar_counterexample`.
* `Papers.arxiv_2403_18859.twoStepAvoidProb`,
  `Papers.arxiv_2403_18859.union_bound_twoStepAvoidProb`,
  `Papers.arxiv_2403_18859.nextGenMatrixTwoGen`,
  `Papers.arxiv_2403_18859.lambdaGOfR0TwoGen`,
  `Papers.arxiv_2403_18859.charpoly_nextGenMatrixTwoGen`,
  `Papers.arxiv_2403_18859.perronRoot_nextGenMatrixTwoGen_eq`,
  `Papers.arxiv_2403_18859.isDominantEigenvalue_nextGenMatrixTwoGen`,
  `Papers.arxiv_2403_18859.lambdaGOfR0_lt_lambdaGOfR0TwoGen`.

## Source correspondence

* `Paper.tex` (`arXiv:2403.18859v1`), Appendix A (`Random class sizes`, lines 311–335,
  Equation (8)) and Appendix B (`Non trivial local infection probabilities`, lines 336–429,
  Equation (9)).

## Formalization Notes

* `Paper.tex:328` (`Eq. (Xbar)`): states
  `ℙ(\bar{X} = l) = ∑_k ℙ(\bar{X} = l | N_c = k) ℙ(N_c = k)` instead of weighting by the
  size-biased class-size probability `ℙ(\bar{N}_c = k) = k ℙ(N_c = k) / 𝔼[N_c]`; counterexample
  formalized in `paper_eq_Xbar_counterexample` and repaired identities in
  `sizeBiased_unvacc_mixture_eq`, `sizeBiased_unvacc_mixture_tsum_eq`,
  `sizeBiased_unvacc_mixture_measure_eq`, and `sizeBiased_unvacc_mixture_poisson_eq`.
* `Paper.tex:342`: prose states "at least `24 × (1/2)(1 - 1/4)^23`" for the union-bound upper
  bound; the true Boole inequality (`≤`) is formalized in `union_bound_twoStepAvoidProb` and
  `twoStepSomeAvoidProb_le_union_bound`, with strict `<` disproofs at `n_c = 25, p_L = 1/2` in
  `twoStepAvoidProb_union_bound_strict_lt_twentyfive_half` and
  `twoStepSomeAvoidProb_lt_twentyfive_half`.
-/

public section

namespace Papers.arxiv_2403_18859

open MeasureTheory Matrix Polynomial
open scoped BigOperators ENNReal NNReal

/-! ### Appendix A: Random class sizes -/

private lemma integrable_natCast_of_sq {μ : Measure ℕ}
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) μ := by
  refine h2.mono' Measurable.of_discrete.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun k ↦ ?_
  rw [Real.norm_of_nonneg (Nat.cast_nonneg k)]
  have hk : k ≤ k ^ 2 := Nat.le_self_pow (by decide) k
  exact_mod_cast hk

private lemma isProbabilityMeasure_natSizeBias_of_integrable {μ : Measure ℕ}
    (hpos : 0 < ∫ k : ℕ, (k : ℝ) ∂μ) (h1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) :
    IsProbabilityMeasure (ProbabilityTheory.natSizeBias μ) := by
  have hfun : (fun k : ℕ ↦ (k : ℝ≥0∞)) = fun k : ℕ ↦ ENNReal.ofReal (k : ℝ) := by
    funext k
    simp
  have hlin : (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ) = ENNReal.ofReal (∫ k : ℕ, (k : ℝ) ∂μ) := by
    rw [hfun, ← ofReal_integral_eq_lintegral_ofReal h1
      (Filter.Eventually.of_forall fun k ↦ Nat.cast_nonneg k)]
  refine ProbabilityTheory.isProbabilityMeasure_natSizeBias ?_ ?_
  · rw [hlin, ENNReal.ofReal_pos]
    exact hpos
  · rw [hlin]
    exact ENNReal.ofReal_ne_top

/-- Expected number of secondary infections per primary case in a random class size `N_c ~ μ_Nc`
(`Paper.tex:318`): `𝔼[\bar{N}_c - 1] = 𝔼[N_c (N_c - 1)] / 𝔼[N_c]`. -/
theorem expected_secondary_natSizeBias {μ_Nc : Measure ℕ}
    (hpos : 0 < ∫ k : ℕ, (k : ℝ) ∂μ_Nc)
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ_Nc) :
    ∫ k : ℕ, ((k : ℝ) - 1) ∂(ProbabilityTheory.natSizeBias μ_Nc) =
      (∫ k : ℕ, (k : ℝ) * ((k : ℝ) - 1) ∂μ_Nc) / (∫ k : ℕ, (k : ℝ) ∂μ_Nc) := by
  have h1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ_Nc := integrable_natCast_of_sq h2
  have : IsProbabilityMeasure (ProbabilityTheory.natSizeBias μ_Nc) :=
    isProbabilityMeasure_natSizeBias_of_integrable hpos h1
  have h1_sb : Integrable (fun k : ℕ ↦ (k : ℝ)) (ProbabilityTheory.natSizeBias μ_Nc) :=
    ProbabilityTheory.integrable_natCast_natSizeBias hpos h2
  have hsub : ∫ k : ℕ, ((k : ℝ) - 1) ∂(ProbabilityTheory.natSizeBias μ_Nc) =
      (∫ k : ℕ, (k : ℝ) ∂(ProbabilityTheory.natSizeBias μ_Nc)) -
        ∫ _ : ℕ, (1 : ℝ) ∂(ProbabilityTheory.natSizeBias μ_Nc) :=
    integral_sub h1_sb (integrable_const (1 : ℝ))
  have hk_sb : ∫ k : ℕ, (k : ℝ) ∂(ProbabilityTheory.natSizeBias μ_Nc) =
      (∫ k : ℕ, (k : ℝ) ∂μ_Nc)⁻¹ * ∫ k : ℕ, (k : ℝ) * (k : ℝ) ∂μ_Nc :=
    ProbabilityTheory.integral_natSizeBias_of_integrable h1 (fun k : ℕ ↦ (k : ℝ))
  have h1_sb_val : ∫ _ : ℕ, (1 : ℝ) ∂(ProbabilityTheory.natSizeBias μ_Nc) =
      (∫ k : ℕ, (k : ℝ) ∂μ_Nc)⁻¹ * ∫ k : ℕ, (k : ℝ) * 1 ∂μ_Nc :=
    ProbabilityTheory.integral_natSizeBias_of_integrable h1 (fun _ : ℕ ↦ (1 : ℝ))
  have h2_mul : Integrable (fun k : ℕ ↦ (k : ℝ) * (k : ℝ)) μ_Nc := by
    simpa [sq] using h2
  have hdiff : (∫ k : ℕ, (k : ℝ) * (k : ℝ) ∂μ_Nc) - (∫ k : ℕ, (k : ℝ) ∂μ_Nc) =
      ∫ k : ℕ, (k : ℝ) * ((k : ℝ) - 1) ∂μ_Nc := by
    rw [← integral_sub h2_mul h1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
    ring
  rw [hsub, hk_sb, h1_sb_val]
  simp only [mul_one]
  rw [← mul_sub, hdiff, div_eq_inv_mul]

/-- Size-biasing `Poisson(m)` (`m > 0`) shifts the distribution by `+1` (`Paper.tex:320`):
`natSizeBias (poissonMeasure m) = (poissonMeasure m).map Nat.succ`. -/
theorem natSizeBias_poissonMeasure_eq_map_succ {m : ℝ≥0} (hm : 0 < m) :
    ProbabilityTheory.natSizeBias (ProbabilityTheory.poissonMeasure m) =
      (ProbabilityTheory.poissonMeasure m).map Nat.succ :=
  ProbabilityTheory.natSizeBias_poissonMeasure_of_ne_zero (ne_of_gt hm)

/-- Mean of `ProbabilityTheory.poissonMeasure m` (`Paper.tex:320`): `𝔼[N_c] = m`. -/
theorem integral_natCast_poissonMeasure (m : ℝ≥0) :
    ∫ k : ℕ, (k : ℝ) ∂(ProbabilityTheory.poissonMeasure m) = (m : ℝ) := by
  have hlint : ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂(ProbabilityTheory.poissonMeasure m) = m :=
    TauCeti.Probability.lintegral_natCast_poissonMeasure m
  have hnn : ∫⁻ k : ℕ, ‖(k : ℝ)‖ₑ ∂(ProbabilityTheory.poissonMeasure m) < ∞ := by
    have hfun : (fun k : ℕ ↦ ‖(k : ℝ)‖ₑ) = fun k : ℕ ↦ (k : ℝ≥0∞) := by
      funext k
      simp
    rw [hfun, hlint]
    exact ENNReal.coe_lt_top
  have hint : Integrable (fun k : ℕ ↦ (k : ℝ)) (ProbabilityTheory.poissonMeasure m) :=
    ⟨Measurable.of_discrete.aestronglyMeasurable, hnn⟩
  have hfun : (fun k : ℕ ↦ (k : ℝ≥0∞)) = fun k : ℕ ↦ ENNReal.ofReal (k : ℝ) := by
    funext k
    simp
  have hlin2 : (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂(ProbabilityTheory.poissonMeasure m)) =
      ENNReal.ofReal (∫ k : ℕ, (k : ℝ) ∂(ProbabilityTheory.poissonMeasure m)) := by
    rw [hfun, ← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun k ↦ Nat.cast_nonneg k)]
  have heq : ENNReal.ofReal (∫ k : ℕ, (k : ℝ) ∂(ProbabilityTheory.poissonMeasure m)) =
      ENNReal.ofReal (m : ℝ) := by
    rw [← hlin2, hlint, ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun k ↦ Nat.cast_nonneg k) m.coe_nonneg).mp heq

/-- For `N_c ~ Poisson(m)` with `m > 0`, the expected number of secondary infections per primary
case equals `m` (`Paper.tex:320`): `𝔼[\bar{N}_c - 1] = m`. -/
theorem expected_secondary_natSizeBias_poissonMeasure {m : ℝ≥0} (hm : 0 < m) :
    ∫ k : ℕ, ((k : ℝ) - 1) ∂(ProbabilityTheory.natSizeBias (ProbabilityTheory.poissonMeasure m)) =
      (m : ℝ) := by
  rw [natSizeBias_poissonMeasure_eq_map_succ hm,
    integral_map Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
  have hsimp : (fun k : ℕ ↦ ((Nat.succ k : ℕ) : ℝ) - 1) = fun k : ℕ ↦ (k : ℝ) := by
    funext k
    push_cast
    ring
  rw [hsimp]
  exact integral_natCast_poissonMeasure m

/-- Global infection rate `λ_G = R_0^2 / (R_0 + m)` for random class sizes with
`𝔼[\bar{N}_c - 1] = m` (`Paper.tex:320`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def lambdaGOfRandomClass (m R_0 : ℝ) : ℝ :=
  R_0 ^ 2 / (R_0 + m)

theorem lambdaGOfRandomClass_def (m R_0 : ℝ) :
    lambdaGOfRandomClass m R_0 = R_0 ^ 2 / (R_0 + m) := rfl

/-- Numerical evaluation for `N_c ~ Poisson(25)` and `R_0 = 15` (`Paper.tex:320`):
`λ_G = 225 / 40 = 45 / 8 = 5.625` (`≈ 5.6`). -/
theorem lambdaGOfRandomClass_poisson_measles :
    lambdaGOfRandomClass 25 15 = 45 / 8 := by
  norm_num [lambdaGOfRandomClass]

/-- For equal mean class size `m = n_c`, `Poisson(n_c)` yields a strictly smaller `λ_G` than
deterministic class size `n_c` when `R_0 > 0` (`Paper.tex:320`). -/
theorem lambdaGOfRandomClass_lt_lambdaGOfR0 {n_c : ℕ} (hn : 1 ≤ n_c) {R_0 : ℝ} (hR : 0 < R_0) :
    lambdaGOfRandomClass (n_c : ℝ) R_0 < lambdaGOfR0 n_c R_0 := by
  have hn1 : (1 : ℝ) ≤ n_c := Nat.one_le_cast.mpr hn
  have hden1 : 0 < R_0 + ((n_c : ℝ) - 1) := by linarith
  have hden2 : 0 < R_0 + (n_c : ℝ) := by linarith
  rw [lambdaGOfRandomClass_def, lambdaGOfR0_def]
  exact div_lt_div_of_pos_left (sq_pos_of_pos hR) hden1 (by linarith)

/-- Binomial probability mass `ℙ(X = l | N_c = k) = C(k, l) u^l (1 - u)^{k - l}`
(`Paper.tex:322`). -/
@[expose, nolint defsWithUnderscore]
def binomMass (k l : ℕ) (u : ℝ) : ℝ :=
  (k.choose l : ℝ) * u ^ l * (1 - u) ^ (k - l)

theorem binomMass_def (k l : ℕ) (u : ℝ) :
    binomMass k l u = (k.choose l : ℝ) * u ^ l * (1 - u) ^ (k - l) := rfl

@[simp]
theorem binomMass_eq_zero_of_lt {k l : ℕ} (hlt : k < l) (u : ℝ) :
    binomMass k l u = 0 := by
  simp [binomMass, Nat.choose_eq_zero_of_lt hlt]

/-- Conditional size-biased unvaccinated mass `ℙ(\bar{X} = l | N_c = k)` for `1 + Bin(k - 1, u)`
(`Paper.tex:332–334`). -/
@[expose, nolint defsWithUnderscore]
def condSizeBiasedMass (k l : ℕ) (u : ℝ) : ℝ :=
  if 1 ≤ l ∧ l ≤ k then
    ((k - 1).choose (l - 1) : ℝ) * u ^ (l - 1) * (1 - u) ^ (k - l)
  else 0

theorem condSizeBiasedMass_def (k l : ℕ) (u : ℝ) :
    condSizeBiasedMass k l u =
      if 1 ≤ l ∧ l ≤ k then
        ((k - 1).choose (l - 1) : ℝ) * u ^ (l - 1) * (1 - u) ^ (k - l)
      else 0 := rfl

theorem condSizeBiasedMass_zero_right (k : ℕ) (u : ℝ) :
    condSizeBiasedMass k 0 u = 0 := by
  simp [condSizeBiasedMass]

@[simp]
theorem condSizeBiasedMass_of_mem {k l : ℕ} (hl1 : 1 ≤ l) (hlk : l ≤ k) (u : ℝ) :
    condSizeBiasedMass k l u =
      ((k - 1).choose (l - 1) : ℝ) * u ^ (l - 1) * (1 - u) ^ (k - l) :=
  ite_eq_left_iff.mpr fun h ↦ absurd ⟨hl1, hlk⟩ h

@[simp]
theorem condSizeBiasedMass_of_not_mem {k l : ℕ} (h : ¬ (1 ≤ l ∧ l ≤ k)) (u : ℝ) :
    condSizeBiasedMass k l u = 0 :=
  ite_eq_right_iff.mpr fun h' ↦ absurd h' h

/-- Binomial size-bias identity (`Paper.tex:332–334`):
`l * ℙ(X = l | N_c = k) = k * u * ℙ(\bar{X} = l | N_c = k)`. -/
theorem natCast_mul_binomMass_eq (k l : ℕ) (u : ℝ) :
    (l : ℝ) * binomMass k l u = (k : ℝ) * u * condSizeBiasedMass k l u := by
  by_cases hmem : 1 ≤ l ∧ l ≤ k
  · rcases hmem with ⟨hl1, hlk⟩
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one
      (hl1.trans hlk)))
    obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hl1)
    have hchoose : k'.succ * k'.choose l' = k'.succ.choose l'.succ * l'.succ :=
      Nat.add_one_mul_choose_eq k' l'
    have hchooseR : (k'.succ : ℝ) * (k'.choose l' : ℝ) =
        (k'.succ.choose l'.succ : ℝ) * (l'.succ : ℝ) := by
      exact_mod_cast hchoose
    rw [binomMass, condSizeBiasedMass_of_mem hl1 hlk]
    simp only [Nat.succ_sub_succ_eq_sub, pow_succ', Nat.cast_succ] at *
    linear_combination (u * u ^ l' * (1 - u) ^ (k' - l')) * hchooseR.symm
  · rw [condSizeBiasedMass_of_not_mem hmem, mul_zero]
    rcases Nat.eq_zero_or_pos l with rfl | hlpos
    · simp
    · have hlt : k < l := by omega
      rw [binomMass_eq_zero_of_lt hlt, mul_zero]

/-- Repaired mixture identity for `Eq. (Xbar)` (`Paper.tex:328`): the unconditional
size-biased distribution `ℙ(\bar{X} = l) = l ℙ(X = l) / 𝔼[X]` mixes the conditional size-biased
distributions `ℙ(\bar{X} = l | N_c = k)` against the **size-biased** class-size weights
`ℙ(\bar{N}_c = k) = k p_k / 𝔼[N_c]`. -/
theorem sizeBiased_unvacc_mixture_eq {K : ℕ} (p : Fin (K + 1) → ℝ) (l : ℕ) {u : ℝ} (hu : u ≠ 0) :
    (l : ℝ) * (∑ k : Fin (K + 1), binomMass k l u * p k) /
        (u * ∑ k : Fin (K + 1), (k : ℝ) * p k) =
      ∑ k : Fin (K + 1),
        condSizeBiasedMass k l u * ((k : ℝ) * p k / ∑ j : Fin (K + 1), (j : ℝ) * p j) := by
  set μN : ℝ := ∑ k : Fin (K + 1), (k : ℝ) * p k
  have hnum : (l : ℝ) * (∑ k : Fin (K + 1), binomMass k l u * p k) =
      (∑ k : Fin (K + 1), condSizeBiasedMass k l u * ((k : ℝ) * p k)) * u := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hid := natCast_mul_binomMass_eq (k : ℕ) l u
    linear_combination p k * hid
  rw [hnum, mul_comm u μN, mul_div_mul_right _ _ hu, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

theorem binomMass_nonneg {k l : ℕ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ binomMass k l u := by
  rw [binomMass]
  have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1
  positivity

theorem binomMass_le_one {k l : ℕ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    binomMass k l u ≤ 1 := by
  by_cases hl : l ≤ k
  · have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1
    have hbin := add_pow u (1 - u) k
    rw [add_sub_cancel, one_pow] at hbin
    have hmem : l ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hl)
    have hle := Finset.single_le_sum (f := fun m ↦ u ^ m * (1 - u) ^ (k - m) * (k.choose m : ℝ))
      (fun m _ ↦ by positivity) hmem
    rw [← hbin] at hle
    simpa [binomMass, mul_comm, mul_left_comm, mul_assoc] using hle
  · rw [binomMass_eq_zero_of_lt (Nat.lt_of_not_le hl)]
    norm_num

theorem condSizeBiasedMass_nonneg {k l : ℕ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ condSizeBiasedMass k l u := by
  rw [condSizeBiasedMass]
  split_ifs
  · have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1
    positivity
  · rfl

theorem condSizeBiasedMass_le_one {k l : ℕ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    condSizeBiasedMass k l u ≤ 1 := by
  by_cases h : 1 ≤ l ∧ l ≤ k
  · rw [condSizeBiasedMass_of_mem h.1 h.2]
    have hsub : k - l = (k - 1) - (l - 1) := by omega
    rw [hsub]
    exact binomMass_le_one hu0 hu1
  · rw [condSizeBiasedMass_of_not_mem h]
    norm_num

/-- Countable-support repaired mixture identity for `Eq. (Xbar)` (`Paper.tex:328`):
for any nonnegative class-size weights `p : ℕ → ℝ` with finite nonzero mean `∑' k, k * p k`,
`l * (∑' k, binomMass k l u * p k) / (u * ∑' k, k * p k) =
  ∑' k, condSizeBiasedMass k l u * (k * p k / ∑' j, j * p j)`. -/
theorem sizeBiased_unvacc_mixture_tsum_eq (p : ℕ → ℝ) (l : ℕ) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1) (hp0 : ∀ k : ℕ, 0 ≤ p k)
    (hsum : Summable (fun k : ℕ ↦ (k : ℝ) * p k))
    (_hmean : ∑' k : ℕ, (k : ℝ) * p k ≠ 0) :
    (l : ℝ) * (∑' k : ℕ, binomMass k l u * p k) / (u * ∑' k : ℕ, (k : ℝ) * p k) =
      ∑' k : ℕ, condSizeBiasedMass k l u * ((k : ℝ) * p k / ∑' j : ℕ, (j : ℝ) * p j) := by
  rcases Nat.eq_zero_or_pos l with rfl | hlpos
  · simp
  · set μN : ℝ := ∑' k : ℕ, (k : ℝ) * p k
    have hcond_nn : ∀ k : ℕ, 0 ≤ condSizeBiasedMass k l u * ((k : ℝ) * p k) := fun k ↦
      mul_nonneg (condSizeBiasedMass_nonneg hu0.le hu1) (mul_nonneg (Nat.cast_nonneg k) (hp0 k))
    have hcond_le : ∀ k : ℕ, condSizeBiasedMass k l u * ((k : ℝ) * p k) ≤ (k : ℝ) * p k :=
      fun k ↦ mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg k) (hp0 k))
        (condSizeBiasedMass_le_one hu0.le hu1)
    have hsum_cond : Summable (fun k : ℕ ↦ condSizeBiasedMass k l u * ((k : ℝ) * p k)) :=
      Summable.of_nonneg_of_le hcond_nn hcond_le hsum
    have hpt : ∀ k : ℕ, (l : ℝ) * (binomMass k l u * p k) =
        u * (condSizeBiasedMass k l u * ((k : ℝ) * p k)) := fun k ↦ by
      have hid := natCast_mul_binomMass_eq k l u
      linear_combination p k * hid
    have hnum : (l : ℝ) * (∑' k : ℕ, binomMass k l u * p k) =
        u * ∑' k : ℕ, condSizeBiasedMass k l u * ((k : ℝ) * p k) := by
      rw [← tsum_mul_left, ← tsum_mul_left]
      exact tsum_congr hpt
    have hrhs : ∑' k : ℕ, condSizeBiasedMass k l u * ((k : ℝ) * p k / μN) =
        (∑' k : ℕ, condSizeBiasedMass k l u * ((k : ℝ) * p k)) / μN := by
      rw [← tsum_div_const]
      refine tsum_congr fun k ↦ ?_
      ring
    rw [hrhs]
    calc
      (l : ℝ) * (∑' k : ℕ, binomMass k l u * p k) / (u * μN)
        = (u * ∑' k : ℕ, condSizeBiasedMass k l u * ((k : ℝ) * p k)) / (u * μN) := by rw [hnum]
      _ = (∑' k : ℕ, condSizeBiasedMass k l u * ((k : ℝ) * p k)) / μN :=
          mul_div_mul_left _ _ hu0.ne'

/-- Measure-theoretic repaired mixture identity for `Eq. (Xbar)` (`Paper.tex:328`) valid for
any countable class-size law `μ_Nc : Measure ℕ` with finite nonzero mean (including `Poisson(m)`):
`l * (∫ k, binomMass k l u ∂μ_Nc) / (u * ∫ k, (k : ℝ) ∂μ_Nc) =
  ∫ k, condSizeBiasedMass k l u ∂(ProbabilityTheory.natSizeBias μ_Nc)`. -/
theorem sizeBiased_unvacc_mixture_measure_eq (μ_Nc : Measure ℕ) (l : ℕ) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1) (h1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ_Nc)
    (hmean : ∫ k : ℕ, (k : ℝ) ∂μ_Nc ≠ 0) :
    (l : ℝ) * (∫ k : ℕ, binomMass k l u ∂μ_Nc) / (u * ∫ k : ℕ, (k : ℝ) ∂μ_Nc) =
      ∫ k : ℕ, condSizeBiasedMass k l u ∂(ProbabilityTheory.natSizeBias μ_Nc) := by
  rw [ProbabilityTheory.integral_natSizeBias_of_integrable h1 (fun k ↦ condSizeBiasedMass k l u)]
  rcases Nat.eq_zero_or_pos l with rfl | hlpos
  · simp
  · have hbin_int : Integrable (fun k : ℕ ↦ binomMass k l u) μ_Nc := by
      refine h1.mono' Measurable.of_discrete.aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall fun k ↦ ?_
      rw [Real.norm_of_nonneg (binomMass_nonneg hu0.le hu1)]
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [binomMass_eq_zero_of_lt hlpos]
        simp
      · exact (binomMass_le_one hu0.le hu1).trans (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hk0))
    have hkc_int : Integrable (fun k : ℕ ↦ (k : ℝ) * condSizeBiasedMass k l u) μ_Nc := by
      refine h1.mono' Measurable.of_discrete.aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall fun k ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg k)
          (condSizeBiasedMass_nonneg hu0.le hu1))]
      exact mul_le_of_le_one_right (Nat.cast_nonneg k) (condSizeBiasedMass_le_one hu0.le hu1)
    have hnum : (l : ℝ) * ∫ k : ℕ, binomMass k l u ∂μ_Nc =
        u * ∫ k : ℕ, (k : ℝ) * condSizeBiasedMass k l u ∂μ_Nc := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
      have hid := natCast_mul_binomMass_eq k l u
      linear_combination hid
    rw [hnum]
    field_simp [hu0.ne', hmean]

/-- `Poisson(m)` specialization of `Eq. (Xbar)` (`Paper.tex:320, 328`): for `N_c ~ Poisson(m)`
with `m > 0`, the unconditional size-biased unvaccinated distribution mixes
`condSizeBiasedMass (k + 1) l u` against `Poisson(m)`. -/
theorem sizeBiased_unvacc_mixture_poisson_eq {m : ℝ≥0} (hm : 0 < m) (l : ℕ) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1) :
    (l : ℝ) * (∫ k : ℕ, binomMass k l u ∂(ProbabilityTheory.poissonMeasure m)) /
        (u * (m : ℝ)) =
      ∫ k : ℕ, condSizeBiasedMass (k + 1) l u ∂(ProbabilityTheory.poissonMeasure m) := by
  have hnn : ∫⁻ k : ℕ, ‖(k : ℝ)‖ₑ ∂(ProbabilityTheory.poissonMeasure m) < ∞ := by
    have hfun : (fun k : ℕ ↦ ‖(k : ℝ)‖ₑ) = fun k : ℕ ↦ (k : ℝ≥0∞) := by
      funext k; simp
    rw [hfun, TauCeti.Probability.lintegral_natCast_poissonMeasure m]
    exact ENNReal.coe_lt_top
  have h1 : Integrable (fun k : ℕ ↦ (k : ℝ)) (ProbabilityTheory.poissonMeasure m) :=
    ⟨Measurable.of_discrete.aestronglyMeasurable, hnn⟩
  have hmean_val : ∫ k : ℕ, (k : ℝ) ∂(ProbabilityTheory.poissonMeasure m) = (m : ℝ) :=
    integral_natCast_poissonMeasure m
  have hm_pos : (0 : ℝ) < (m : ℝ) := hm
  have hmix := sizeBiased_unvacc_mixture_measure_eq (ProbabilityTheory.poissonMeasure m) l
    hu0 hu1 h1 (by rw [hmean_val]; exact hm_pos.ne')
  rw [hmean_val] at hmix
  rw [hmix, natSizeBias_poissonMeasure_eq_map_succ hm,
    integral_map Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]

/-- Counterexample to the un-size-biased mixture formula written in `Paper.tex:328`
(`Eq. (Xbar)`): for `ℙ(N_c = 1) = 1/2`, `ℙ(N_c = 2) = 1/2`, `u = 1/2`, and `l = 2`, the true
size-biased probability `ℙ(\bar{X} = 2)` is `1 / 3`, whereas `∑_k ℙ(\bar{X} = 2 | N_c = k) p_k`
equals `1 / 4 ≠ 1 / 3`. -/
theorem paper_eq_Xbar_counterexample :
    let p : Fin 3 → ℝ := ![0, 1 / 2, 1 / 2]
    (∑ k : Fin 3, p k = 1) ∧
    (∀ k : Fin 3, 0 ≤ p k) ∧
    (∑ k : Fin 3, (k : ℝ) * p k = 3 / 2) ∧
    ((2 : ℝ) * (∑ k : Fin 3, binomMass k 2 (1 / 2) * p k) /
      ((1 / 2) * (∑ k : Fin 3, (k : ℝ) * p k)) = 1 / 3) ∧
    (∑ k : Fin 3, condSizeBiasedMass k 2 (1 / 2) * p k = 1 / 4) ∧
    ((2 : ℝ) * (∑ k : Fin 3, binomMass k 2 (1 / 2) * p k) /
      ((1 / 2) * (∑ k : Fin 3, (k : ℝ) * p k)) ≠
      ∑ k : Fin 3, condSizeBiasedMass k 2 (1 / 2) * p k) := by
  intro p
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [p, Fin.sum_univ_three]
    norm_num
  · intro k
    fin_cases k <;> simp [p]
  · simp [p, Fin.sum_univ_three]
    norm_num
  · simp [p, Fin.sum_univ_three, binomMass]
    norm_num
  · simp [p, Fin.sum_univ_three, condSizeBiasedMass]
    norm_num
  · simp [p, Fin.sum_univ_three, binomMass, condSizeBiasedMass]
    norm_num

/-! ### Appendix B: Non-trivial local infection probabilities `p_L < 1` -/

/-- Probability `(1 - p_L) (1 - p_L^2)^{n_c - 2}` that a fixed classmate of an index case avoids
infection within two generations of local spread (`Paper.tex:342`). -/
@[expose, nolint defsWithUnderscore]
def twoStepAvoidProb (n_c : ℕ) (p_L : ℝ) : ℝ :=
  (1 - p_L) * (1 - p_L ^ 2) ^ (n_c - 2)

theorem twoStepAvoidProb_def (n_c : ℕ) (p_L : ℝ) :
    twoStepAvoidProb n_c p_L = (1 - p_L) * (1 - p_L ^ 2) ^ (n_c - 2) := rfl

theorem twoStepAvoidProb_nonneg {n_c : ℕ} {p_L : ℝ} (hp0 : 0 ≤ p_L) (hp1 : p_L ≤ 1) :
    0 ≤ twoStepAvoidProb n_c p_L := by
  have h1 : 0 ≤ 1 - p_L := sub_nonneg.mpr hp1
  have h2 : 0 ≤ 1 - p_L ^ 2 := by nlinarith
  exact mul_nonneg h1 (pow_nonneg h2 _)

theorem twoStepAvoidProb_le_one {n_c : ℕ} {p_L : ℝ} (hp0 : 0 ≤ p_L) (hp1 : p_L ≤ 1) :
    twoStepAvoidProb n_c p_L ≤ 1 := by
  have h1 : 0 ≤ 1 - p_L := sub_nonneg.mpr hp1
  have h1le : 1 - p_L ≤ 1 := by linarith
  have h2 : 0 ≤ 1 - p_L ^ 2 := by nlinarith
  have h2le : 1 - p_L ^ 2 ≤ 1 := by nlinarith
  calc
    (1 - p_L) * (1 - p_L ^ 2) ^ (n_c - 2) ≤ 1 * 1 ^ (n_c - 2) :=
      mul_le_mul h1le (pow_le_pow_left₀ h2 h2le _) (pow_nonneg h2 _) zero_le_one
    _ = 1 := by ring

/-- Exact numerical evaluation at `n_c = 25` and `p_L = 1 / 2` (`Paper.tex:342`):
`(1 / 2) * (1 - 1 / 4) ^ 23`. -/
theorem twoStepAvoidProb_twentyfive_half :
    twoStepAvoidProb 25 (1 / 2) = (1 / 2) * (1 - 1 / 4) ^ 23 := by
  norm_num [twoStepAvoidProb]

private lemma one_sub_pow_le_mul {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m : ℕ) :
    1 - (1 - q) ^ m ≤ (m : ℝ) * q := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1q0 : 0 ≤ 1 - q := sub_nonneg.mpr hq1
    have h1q1 : 1 - q ≤ 1 := by linarith
    have hpow : (1 - q) ^ m ≤ 1 := pow_le_one₀ h1q0 h1q1
    have hstep : q * (1 - q) ^ m ≤ q * 1 := mul_le_mul_of_nonneg_left hpow hq0
    calc
      1 - (1 - q) ^ (m + 1) = (1 - (1 - q) ^ m) + q * (1 - q) ^ m := by ring
      _ ≤ (m : ℝ) * q + q * 1 := add_le_add ih hstep
      _ = ((m + 1 : ℕ) : ℝ) * q := by push_cast; ring

/-- Boole's union bound (`Paper.tex:342`): the probability `1 - (1 - q)^{n_c - 1}` that at least
one of the `n_c - 1` classmates avoids infection within two generations is **at most**
`(n_c - 1) * q`, where `q = twoStepAvoidProb n_c p_L`. -/
theorem union_bound_twoStepAvoidProb {n_c : ℕ} (hn : 1 ≤ n_c) {p_L : ℝ}
    (hp0 : 0 ≤ p_L) (hp1 : p_L ≤ 1) :
    1 - (1 - twoStepAvoidProb n_c p_L) ^ (n_c - 1) ≤
      ((n_c : ℝ) - 1) * twoStepAvoidProb n_c p_L := by
  have hb := one_sub_pow_le_mul (q := twoStepAvoidProb n_c p_L)
    (twoStepAvoidProb_nonneg hp0 hp1) (twoStepAvoidProb_le_one hp0 hp1) (n_c - 1)
  have hcast : ((n_c - 1 : ℕ) : ℝ) = (n_c : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  rwa [hcast] at hb

/-- Strict counterexample to `Paper.tex:342` ("the probability that at least one of the
classmates avoids infection is at least `24 × (1/2)(1 - 1/4)^23`"): even under independent
single-classmate avoidance probabilities `q = twoStepAvoidProb 25 (1/2)`, the probability
`1 - (1 - q)^24` is strictly less than `24 * q`. -/
theorem twoStepAvoidProb_union_bound_strict_lt_twentyfive_half :
    1 - (1 - twoStepAvoidProb 25 (1 / 2)) ^ 24 < 24 * twoStepAvoidProb 25 (1 / 2) := by
  have hq : twoStepAvoidProb 25 (1 / 2) = (1 / 2) * (3 / 4 : ℝ) ^ 23 := by
    norm_num [twoStepAvoidProb]
  have hq0 : 0 < twoStepAvoidProb 25 (1 / 2) := by rw [hq]; positivity
  have hq1 : twoStepAvoidProb 25 (1 / 2) < 1 := by rw [hq]; norm_num
  set q := twoStepAvoidProb 25 (1 / 2)
  have h2 : 1 - (1 - q) ^ 2 < 2 * q := by nlinarith
  have hstep : ∀ m : ℕ, 2 ≤ m → 1 - (1 - q) ^ m < (m : ℝ) * q := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hm with heq | hgt
      · have hm1 : m = 1 := by omega
        subst hm1
        simpa using h2
      · have ih' := ih (by omega)
        have hpow : (1 - q) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        have hmul : q * (1 - q) ^ m ≤ q := mul_le_of_le_one_right hq0.le hpow
        have hid : 1 - (1 - q) ^ (m + 1) = (1 - (1 - q) ^ m) + q * (1 - q) ^ m := by ring
        rw [hid]
        push_cast
        linarith
  exact hstep 24 (by decide)

/-- Exact probability that at least one of the `n_c - 1` classmates of an index case avoids
infection within two steps under independent directed infection trials with probability `p_L`:
conditioning on the `k` classmates infected in step 1, each of the remaining `n_c - 1 - k`
classmates avoids all `k` first-step infectives independently with probability `(1 - p_L)^k`. -/
@[expose, nolint defsWithUnderscore]
def twoStepSomeAvoidProb (n_c : ℕ) (p_L : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n_c,
    (((n_c - 1).choose k : ℝ) * p_L ^ k * (1 - p_L) ^ (n_c - 1 - k)) *
      (1 - (1 - (1 - p_L) ^ k) ^ (n_c - 1 - k))

theorem twoStepSomeAvoidProb_def (n_c : ℕ) (p_L : ℝ) :
    twoStepSomeAvoidProb n_c p_L =
      ∑ k ∈ Finset.range n_c,
        (((n_c - 1).choose k : ℝ) * p_L ^ k * (1 - p_L) ^ (n_c - 1 - k)) *
          (1 - (1 - (1 - p_L) ^ k) ^ (n_c - 1 - k)) := rfl

private lemma sum_binom_choose_mul_pow_mul_one_sub {m : ℕ} (p q r : ℝ) :
    ∑ k ∈ Finset.range (m + 1),
      ((m.choose k : ℝ) * p ^ k * q ^ (m - k)) * r ^ k = (p * r + q) ^ m := by
  have h := add_pow (p * r) q m
  rw [h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_pow]
  ring

/-- Marginal probability that a fixed classmate of the index case avoids two-step infection
equals `twoStepAvoidProb n_c p_L` when `n_c ≥ 2`. -/
private lemma twoStepMarginalAvoid_eq {n_c : ℕ} (hn : 2 ≤ n_c) (p_L : ℝ) :
    ∑ k ∈ Finset.range (n_c - 1),
      (((n_c - 2).choose k : ℝ) * p_L ^ k * (1 - p_L) ^ (n_c - 2 - k)) *
        ((1 - p_L) * (1 - p_L) ^ k) = twoStepAvoidProb n_c p_L := by
  have hm : n_c - 1 = (n_c - 2) + 1 := by omega
  rw [hm]
  have hpull :
      ∑ k ∈ Finset.range ((n_c - 2) + 1),
        (((n_c - 2).choose k : ℝ) * p_L ^ k * (1 - p_L) ^ (n_c - 2 - k)) *
          ((1 - p_L) * (1 - p_L) ^ k) =
      (1 - p_L) * ∑ k ∈ Finset.range ((n_c - 2) + 1),
        (((n_c - 2).choose k : ℝ) * p_L ^ k * (1 - p_L) ^ (n_c - 2 - k)) *
          (1 - p_L) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hpull, sum_binom_choose_mul_pow_mul_one_sub, twoStepAvoidProb_def]
  have hid : p_L * (1 - p_L) + (1 - p_L) = 1 - p_L ^ 2 := by ring
  rw [hid]

/-- True Boole union bound on the exact two-step non-full-infection probability (`Paper.tex:342`):
`twoStepSomeAvoidProb n_c p_L ≤ (n_c - 1) * twoStepAvoidProb n_c p_L`, strictly correcting
`"at least 24 × (1/2)(1 - 1/4)^23"` in `Paper.tex:342`. -/
theorem twoStepSomeAvoidProb_le_union_bound {n_c : ℕ} (hn : 2 ≤ n_c) {p_L : ℝ}
    (hp0 : 0 ≤ p_L) (hp1 : p_L ≤ 1) :
    twoStepSomeAvoidProb n_c p_L ≤ ((n_c : ℝ) - 1) * twoStepAvoidProb n_c p_L := by
  have hterm : ∀ k ∈ Finset.range n_c,
      (((n_c - 1).choose k : ℝ) * p_L ^ k * (1 - p_L) ^ (n_c - 1 - k)) *
        (1 - (1 - (1 - p_L) ^ k) ^ (n_c - 1 - k)) ≤
      (((n_c - 1).choose k : ℝ) * p_L ^ k * (1 - p_L) ^ (n_c - 1 - k)) *
        (((n_c - 1 - k : ℕ) : ℝ) * (1 - p_L) ^ k) := by
    intro k _
    have h1p0 : 0 ≤ 1 - p_L := sub_nonneg.mpr hp1
    have hq0 : 0 ≤ (1 - p_L) ^ k := pow_nonneg h1p0 k
    have hq1 : (1 - p_L) ^ k ≤ 1 := pow_le_one₀ h1p0 (by linarith)
    have hwt : 0 ≤ ((n_c - 1).choose k : ℝ) * p_L ^ k * (1 - p_L) ^ (n_c - 1 - k) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _)) (pow_nonneg h1p0 _)
    exact mul_le_mul_of_nonneg_left (one_sub_pow_le_mul hq0 hq1 _) hwt
  have hsum_le : twoStepSomeAvoidProb n_c p_L ≤
      ∑ k ∈ Finset.range n_c,
        (((n_c - 1).choose k : ℝ) * p_L ^ k * (1 - p_L) ^ (n_c - 1 - k)) *
          (((n_c - 1 - k : ℕ) : ℝ) * (1 - p_L) ^ k) :=
    Finset.sum_le_sum hterm
  have hsplit : n_c = (n_c - 1) + 1 := by omega
  have hid : ∑ k ∈ Finset.range n_c,
      (((n_c - 1).choose k : ℝ) * p_L ^ k * (1 - p_L) ^ (n_c - 1 - k)) *
        (((n_c - 1 - k : ℕ) : ℝ) * (1 - p_L) ^ k) =
      ((n_c : ℝ) - 1) * twoStepAvoidProb n_c p_L := by
    conv_lhs => rw [hsplit, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel]
    have hzero : (((n_c - 1).choose (n_c - 1) : ℝ) * p_L ^ (n_c - 1) *
        (1 - p_L) ^ (n_c - 1 - (n_c - 1))) *
        (((n_c - 1 - (n_c - 1) : ℕ) : ℝ) * (1 - p_L) ^ (n_c - 1)) = 0 := by
      simp
    rw [hzero, add_zero]
    have hbinom : ∀ k ∈ Finset.range (n_c - 1),
        (((n_c - 1).choose k : ℝ) * p_L ^ k * (1 - p_L) ^ (n_c - 1 - k)) *
          (((n_c - 1 - k : ℕ) : ℝ) * (1 - p_L) ^ k) =
        ((n_c : ℝ) - 1) *
          ((((n_c - 2).choose k : ℝ) * p_L ^ k * (1 - p_L) ^ (n_c - 2 - k)) *
            ((1 - p_L) * (1 - p_L) ^ k)) := by
      intro k hk
      have hk_lt : k < n_c - 1 := Finset.mem_range.mp hk
      have hchoose : (n_c - 1 - k) * (n_c - 1).choose k =
          (n_c - 1) * (n_c - 2).choose k := by
        have hnat := Nat.add_one_mul_choose_eq (n_c - 2) (n_c - 2 - k)
        have hsub2 : (n_c - 2) + 1 = n_c - 1 := by omega
        have hsub3 : (n_c - 2 - k) + 1 = n_c - 1 - k := by omega
        rw [hsub2, hsub3] at hnat
        have hsym' : (n_c - 1).choose (n_c - 1 - k) = (n_c - 1).choose k :=
          Nat.choose_symm (by omega)
        have hsym2' : (n_c - 2).choose (n_c - 2 - k) = (n_c - 2).choose k :=
          Nat.choose_symm (by omega)
        rw [hsym', hsym2'] at hnat
        linarith
      have hchooseR : ((n_c - 1 - k : ℕ) : ℝ) * ((n_c - 1).choose k : ℝ) =
          ((n_c : ℝ) - 1) * ((n_c - 2).choose k : ℝ) := by
        have hcast : ((n_c - 1 : ℕ) : ℝ) = (n_c : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n_c), Nat.cast_one]
        have hnatR : (((n_c - 1 - k) * (n_c - 1).choose k : ℕ) : ℝ) =
            (((n_c - 1) * (n_c - 2).choose k : ℕ) : ℝ) := by
          exact_mod_cast hchoose
        push_cast at hnatR
        rw [hnatR, hcast]
      have hpow : (1 - p_L) ^ (n_c - 1 - k) = (1 - p_L) ^ (n_c - 2 - k) * (1 - p_L) := by
        have hsub : n_c - 1 - k = (n_c - 2 - k) + 1 := by omega
        rw [hsub, pow_succ]
      rw [hpow]
      calc
        (((n_c - 1).choose k : ℝ) * p_L ^ k * ((1 - p_L) ^ (n_c - 2 - k) * (1 - p_L))) *
            (((n_c - 1 - k : ℕ) : ℝ) * (1 - p_L) ^ k)
          = (((n_c - 1 - k : ℕ) : ℝ) * ((n_c - 1).choose k : ℝ)) *
              (p_L ^ k * (1 - p_L) ^ (n_c - 2 - k) * ((1 - p_L) * (1 - p_L) ^ k)) := by ring
        _ = (((n_c : ℝ) - 1) * ((n_c - 2).choose k : ℝ)) *
              (p_L ^ k * (1 - p_L) ^ (n_c - 2 - k) * ((1 - p_L) * (1 - p_L) ^ k)) := by
            rw [hchooseR]
        _ = ((n_c : ℝ) - 1) *
              ((((n_c - 2).choose k : ℝ) * p_L ^ k * (1 - p_L) ^ (n_c - 2 - k)) *
                ((1 - p_L) * (1 - p_L) ^ k)) := by ring
    rw [Finset.sum_congr rfl hbinom, ← Finset.mul_sum, twoStepMarginalAvoid_eq hn p_L]
  exact hsum_le.trans_eq hid

/-- Strict inequality witness for the exact two-step avoidance probability at `n_c = 25` and
`p_L = 1 / 2` (`Paper.tex:342`): `twoStepSomeAvoidProb 25 (1/2) < 24 * twoStepAvoidProb 25 (1/2)`,
disproving `"at least 24 × (1/2)(1 - 1/4)^23"`. -/
theorem twoStepSomeAvoidProb_lt_twentyfive_half :
    twoStepSomeAvoidProb 25 (1 / 2) < 24 * twoStepAvoidProb 25 (1 / 2) := by
  let f : ℕ → ℝ := fun k ↦
    (((24 : ℕ).choose k : ℝ) * (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ (24 - k)) *
      (1 - (1 - (1 - 1 / 2 : ℝ) ^ k) ^ (24 - k))
  let g : ℕ → ℝ := fun k ↦
    (((24 : ℕ).choose k : ℝ) * (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ (24 - k)) *
      (((24 - k : ℕ) : ℝ) * (1 - 1 / 2 : ℝ) ^ k)
  have hle_pt : ∀ k ∈ Finset.range 25, f k ≤ g k := by
    intro k _
    have hq0 : 0 ≤ (1 - 1 / 2 : ℝ) ^ k := by positivity
    have hq1 : (1 - 1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hwt : 0 ≤ ((24 : ℕ).choose k : ℝ) * (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ (24 - k) := by
      positivity
    exact mul_le_mul_of_nonneg_left (one_sub_pow_le_mul hq0 hq1 _) hwt
  have hf0 : f 0 < g 0 := by
    dsimp [f, g]
    norm_num
  have hf_lt : ∑ k ∈ Finset.range 25, f k < ∑ k ∈ Finset.range 25, g k :=
    Finset.sum_lt_sum hle_pt ⟨0, Finset.mem_range.mpr (by decide), hf0⟩
  have hsum_g : ∑ k ∈ Finset.range 25, g k ≤ 24 * twoStepAvoidProb 25 (1 / 2) := by
    have hge := twoStepSomeAvoidProb_le_union_bound (n_c := 25) (by decide)
      (p_L := 1 / 2) (by norm_num) (by norm_num)
    have hid : ∑ k ∈ Finset.range 25, g k = ((25 : ℝ) - 1) * twoStepAvoidProb 25 (1 / 2) := by
      have hsplit : (25 : ℕ) = 24 + 1 := rfl
      rw [hsplit, Finset.sum_range_succ]
      have hg24 : g 24 = 0 := by dsimp [g]; simp
      rw [hg24, add_zero, ← twoStepMarginalAvoid_eq (by decide) (1 / 2), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk24 : k < 24 := Finset.mem_range.mp hk
      have hch : (24 - k) * (24 : ℕ).choose k = 24 * (23 : ℕ).choose k := by
        have hnat := Nat.add_one_mul_choose_eq 23 (23 - k)
        have hs1 : 23 + 1 = 24 := rfl
        have hs2 : 23 - k + 1 = 24 - k := by omega
        rw [hs1, hs2, Nat.choose_symm (by omega), Nat.choose_symm (by omega)] at hnat
        linarith
      have hchR : ((24 - k : ℕ) : ℝ) * ((24 : ℕ).choose k : ℝ) =
          ((25 : ℝ) - 1) * ((23 : ℕ).choose k : ℝ) := by
        have hnatR : (((24 - k) * (24 : ℕ).choose k : ℕ) : ℝ) =
            ((24 * (23 : ℕ).choose k : ℕ) : ℝ) := by
          exact_mod_cast hch
        push_cast at hnatR
        rw [hnatR]
        ring
      have hpow : (1 - 1 / 2 : ℝ) ^ (24 - k) = (1 - 1 / 2 : ℝ) ^ (23 - k) * (1 - 1 / 2 : ℝ) := by
        have hs : 24 - k = (23 - k) + 1 := by omega
        rw [hs, pow_succ]
      dsimp [g]
      rw [hpow]
      calc
        ((24 : ℕ).choose k : ℝ) * (1 / 2 : ℝ) ^ k *
            ((1 - 1 / 2 : ℝ) ^ (23 - k) * (1 - 1 / 2 : ℝ)) *
            (((24 - k : ℕ) : ℝ) * (1 - 1 / 2 : ℝ) ^ k)
          = (((24 - k : ℕ) : ℝ) * ((24 : ℕ).choose k : ℝ)) *
              ((1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ (23 - k) *
                ((1 - 1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) ^ k)) := by ring
        _ = (((25 : ℝ) - 1) * ((23 : ℕ).choose k : ℝ)) *
              ((1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ (23 - k) *
                ((1 - 1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) ^ k)) := by rw [hchR]
        _ = ((25 : ℝ) - 1) *
              ((((23 : ℕ).choose k : ℝ) * (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ (23 - k)) *
                ((1 - 1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) ^ k)) := by ring
    linarith
  have hdef : twoStepSomeAvoidProb 25 (1 / 2) = ∑ k ∈ Finset.range 25, f k := rfl
  linarith

/-- Two-generation `3 × 3` next-generation matrix `A_{1/m}` for local infection probability
`p_L = 1 / m` (`Paper.tex:345, 398, 405`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def nextGenMatrixTwoGen (n_c : ℕ) (m lamG : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![lamG, ((n_c : ℝ) - 1) / m, 0;
     lamG, 0, m - 1;
     lamG, 0, 0]

@[simp]
theorem nextGenMatrixTwoGen_zero_zero (n_c : ℕ) (m lamG : ℝ) :
    nextGenMatrixTwoGen n_c m lamG 0 0 = lamG := rfl

@[simp]
theorem nextGenMatrixTwoGen_zero_one (n_c : ℕ) (m lamG : ℝ) :
    nextGenMatrixTwoGen n_c m lamG 0 1 = ((n_c : ℝ) - 1) / m := rfl

@[simp]
theorem nextGenMatrixTwoGen_zero_two (n_c : ℕ) (m lamG : ℝ) :
    nextGenMatrixTwoGen n_c m lamG 0 2 = 0 := rfl

@[simp]
theorem nextGenMatrixTwoGen_one_zero (n_c : ℕ) (m lamG : ℝ) :
    nextGenMatrixTwoGen n_c m lamG 1 0 = lamG := rfl

@[simp]
theorem nextGenMatrixTwoGen_one_one (n_c : ℕ) (m lamG : ℝ) :
    nextGenMatrixTwoGen n_c m lamG 1 1 = 0 := rfl

@[simp]
theorem nextGenMatrixTwoGen_one_two (n_c : ℕ) (m lamG : ℝ) :
    nextGenMatrixTwoGen n_c m lamG 1 2 = m - 1 := rfl

@[simp]
theorem nextGenMatrixTwoGen_two_zero (n_c : ℕ) (m lamG : ℝ) :
    nextGenMatrixTwoGen n_c m lamG 2 0 = lamG := rfl

@[simp]
theorem nextGenMatrixTwoGen_two_one (n_c : ℕ) (m lamG : ℝ) :
    nextGenMatrixTwoGen n_c m lamG 2 1 = 0 := rfl

@[simp]
theorem nextGenMatrixTwoGen_two_two (n_c : ℕ) (m lamG : ℝ) :
    nextGenMatrixTwoGen n_c m lamG 2 2 = 0 := rfl

/-- Characteristic polynomial of `nextGenMatrixTwoGen n_c m lamG` (`Paper.tex:353`):
`X^3 - λ_G X^2 - λ_G ((n_c - 1)/m) X - λ_G (m - 1) ((n_c - 1)/m)`. -/
theorem charpoly_nextGenMatrixTwoGen (n_c : ℕ) (m lamG : ℝ) :
    (nextGenMatrixTwoGen n_c m lamG).charpoly =
      X ^ 3 - C lamG * X ^ 2 - C (lamG * (((n_c : ℝ) - 1) / m)) * X -
        C (lamG * (m - 1) * (((n_c : ℝ) - 1) / m)) := by
  let M := nextGenMatrixTwoGen n_c m lamG
  change M.charpoly = _
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne (M := M) (i := (0 : Fin 3)) (j := 1) (by decide),
    Matrix.charmatrix_apply_ne (M := M) (i := (0 : Fin 3)) (j := 2) (by decide),
    Matrix.charmatrix_apply_ne (M := M) (i := (1 : Fin 3)) (j := 0) (by decide),
    Matrix.charmatrix_apply_ne (M := M) (i := (1 : Fin 3)) (j := 2) (by decide),
    Matrix.charmatrix_apply_ne (M := M) (i := (2 : Fin 3)) (j := 0) (by decide),
    Matrix.charmatrix_apply_ne (M := M) (i := (2 : Fin 3)) (j := 1) (by decide),
    M, nextGenMatrixTwoGen_zero_zero, nextGenMatrixTwoGen_zero_one, nextGenMatrixTwoGen_zero_two,
    nextGenMatrixTwoGen_one_zero, nextGenMatrixTwoGen_one_one, nextGenMatrixTwoGen_one_two,
    nextGenMatrixTwoGen_two_zero, nextGenMatrixTwoGen_two_one, nextGenMatrixTwoGen_two_two,
    map_zero, map_mul, map_sub]
  ring

/-- Global infection rate calibration `λ_G(R_0)` for the two-generation `3 × 3` model `A_{1/m}`
(`Paper.tex:357, 410`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def lambdaGOfR0TwoGen (n_c : ℕ) (m R_0 : ℝ) : ℝ :=
  R_0 ^ 3 / (R_0 ^ 2 + R_0 * (((n_c : ℝ) - 1) / m) + (m - 1) * (((n_c : ℝ) - 1) / m))

theorem lambdaGOfR0TwoGen_def (n_c : ℕ) (m R_0 : ℝ) :
    lambdaGOfR0TwoGen n_c m R_0 =
      R_0 ^ 3 / (R_0 ^ 2 + R_0 * (((n_c : ℝ) - 1) / m) + (m - 1) * (((n_c : ℝ) - 1) / m)) := rfl

theorem lambdaGOfR0TwoGen_pos {n_c : ℕ} (hn : 1 ≤ n_c) {m R_0 : ℝ} (hm : 1 ≤ m) (hR : 0 < R_0) :
    0 < lambdaGOfR0TwoGen n_c m R_0 := by
  have hn1 : (1 : ℝ) ≤ n_c := Nat.one_le_cast.mpr hn
  have h1 : 0 ≤ ((n_c : ℝ) - 1) / m := div_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ R_0 * (((n_c : ℝ) - 1) / m) := mul_nonneg (le_of_lt hR) h1
  have h3 : 0 ≤ (m - 1) * (((n_c : ℝ) - 1) / m) := mul_nonneg (by linarith) h1
  have hden : 0 < R_0 ^ 2 + R_0 * (((n_c : ℝ) - 1) / m) + (m - 1) * (((n_c : ℝ) - 1) / m) := by
    have hR2 : 0 < R_0 ^ 2 := sq_pos_of_pos hR
    linarith
  exact div_pos (pow_pos hR 3) hden

/-- `R_0` is a root of the characteristic polynomial of `nextGenMatrixTwoGen n_c m lamG` iff
`lamG = lambdaGOfR0TwoGen n_c m R_0` (`Paper.tex:353–357`). -/
theorem charpoly_nextGenMatrixTwoGen_eval_eq_zero_iff {n_c : ℕ} (hn : 1 ≤ n_c) {m R_0 : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R_0) (lamG : ℝ) :
    (nextGenMatrixTwoGen n_c m lamG).charpoly.eval R_0 = 0 ↔
      lamG = lambdaGOfR0TwoGen n_c m R_0 := by
  have hn1 : (1 : ℝ) ≤ n_c := Nat.one_le_cast.mpr hn
  have h1 : 0 ≤ ((n_c : ℝ) - 1) / m := div_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ R_0 * (((n_c : ℝ) - 1) / m) := mul_nonneg (le_of_lt hR) h1
  have h3 : 0 ≤ (m - 1) * (((n_c : ℝ) - 1) / m) := mul_nonneg (by linarith) h1
  have hden : R_0 ^ 2 + R_0 * (((n_c : ℝ) - 1) / m) + (m - 1) * (((n_c : ℝ) - 1) / m) ≠ 0 := by
    have hR2 : 0 < R_0 ^ 2 := sq_pos_of_pos hR
    linarith
  rw [charpoly_nextGenMatrixTwoGen, lambdaGOfR0TwoGen]
  simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_C]
  constructor
  · intro h
    rw [eq_div_iff hden]
    linarith
  · intro h
    rw [h]
    field_simp [hden]
    ring

private theorem isIrreducible_fin_three_twoGen {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (!![a, b, 0; a, 0, c; a, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ).IsIrreducible := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![a, b, 0; a, 0, c; a, 0, 0]
  have h00 : M 0 0 = a := rfl
  have h01 : M 0 1 = b := rfl
  have h02 : M 0 2 = 0 := rfl
  have h10 : M 1 0 = a := rfl
  have h11 : M 1 1 = 0 := rfl
  have h12 : M 1 2 = c := rfl
  have h20 : M 2 0 = a := rfl
  have h21 : M 2 1 = 0 := rfl
  have h22 : M 2 2 = 0 := rfl
  change M.IsIrreducible
  rw [Matrix.isIrreducible_iff_exists_pow_pos]
  · intro i j
    refine ⟨3, by decide, ?_⟩
    have hpow3 : (M ^ 3) i j = ((M * M) * M) i j := by rw [pow_succ, sq]
    rw [hpow3]
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.zero_eta, Fin.isValue, Fin.mk_one,
        Fin.reduceFinMk, h00, h01, h02, h10, h11, h12, h20, h21, h22] <;>
      positivity
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h02, h10, h11, h12, h20, h21, h22,
      le_of_lt ha, le_of_lt hb, le_of_lt hc]

/-- For `n_c ≥ 2`, `m > 1`, and `R_0 > 0`, the Perron root of
`nextGenMatrixTwoGen n_c m (lambdaGOfR0TwoGen n_c m R_0)` equals `R_0` (`Paper.tex:345, 398`). -/
theorem perronRoot_nextGenMatrixTwoGen_eq {n_c : ℕ} (hn : 2 ≤ n_c) {m R_0 : ℝ}
    (hm : 1 < m) (hR : 0 < R_0) :
    (nextGenMatrixTwoGen n_c m (lambdaGOfR0TwoGen n_c m R_0)).perronRoot = R_0 := by
  have hn1 : 1 ≤ n_c := by omega
  have hn2 : (2 : ℝ) ≤ n_c := by exact_mod_cast hn
  set lamG := lambdaGOfR0TwoGen n_c m R_0
  have hlam : 0 < lamG := lambdaGOfR0TwoGen_pos hn1 (le_of_lt hm) hR
  have hb : 0 < ((n_c : ℝ) - 1) / m := div_pos (by linarith) (by linarith)
  have hc : 0 < m - 1 := by linarith
  have hirr : (nextGenMatrixTwoGen n_c m lamG).IsIrreducible := by
    simpa [nextGenMatrixTwoGen] using isIrreducible_fin_three_twoGen hlam hb hc
  let u : Fin 3 → ℝ := ![R_0 ^ 2, lamG * (R_0 + m - 1), lamG * R_0]
  have hu : ∀ i, 0 < u i := by
    intro i
    fin_cases i
    · dsimp [u]; positivity
    · dsimp [u]; exact mul_pos hlam (by linarith)
    · dsimp [u]; exact mul_pos hlam hR
  have hAu : nextGenMatrixTwoGen n_c m lamG *ᵥ u = R_0 • u := by
    ext i
    fin_cases i
    · have hchar :=
        (charpoly_nextGenMatrixTwoGen_eval_eq_zero_iff hn1 (le_of_lt hm) hR lamG).mpr rfl
      rw [charpoly_nextGenMatrixTwoGen] at hchar
      simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_C] at hchar
      simp [mulVec, dotProduct, Fin.sum_univ_three, u]
      linarith
    · simp [mulVec, dotProduct, Fin.sum_univ_three, u]
      ring
    · simp [mulVec, dotProduct, Fin.sum_univ_three, u]
      ring
  exact Matrix.perronRoot_eq_of_isIrreducible_mulVec hirr (le_of_lt hR) hu hAu

/-- `R_0` is the dominant eigenvalue of `nextGenMatrixTwoGen n_c m (lambdaGOfR0TwoGen n_c m R_0)`
(`Paper.tex:345, 398`). -/
theorem isDominantEigenvalue_nextGenMatrixTwoGen {n_c : ℕ} (hn : 2 ≤ n_c) {m R_0 : ℝ}
    (hm : 1 < m) (hR : 0 < R_0) :
    (nextGenMatrixTwoGen n_c m (lambdaGOfR0TwoGen n_c m R_0)).IsDominantEigenvalue R_0 := by
  have hn1 : 1 ≤ n_c := by omega
  have hn2 : (2 : ℝ) ≤ n_c := by exact_mod_cast hn
  set lamG := lambdaGOfR0TwoGen n_c m R_0
  have hlam : 0 < lamG := lambdaGOfR0TwoGen_pos hn1 (le_of_lt hm) hR
  have hb : 0 < ((n_c : ℝ) - 1) / m := div_pos (by linarith) (by linarith)
  have hc : 0 < m - 1 := by linarith
  have hirr : (nextGenMatrixTwoGen n_c m lamG).IsIrreducible := by
    simpa [nextGenMatrixTwoGen] using isIrreducible_fin_three_twoGen hlam hb hc
  have hroot : (nextGenMatrixTwoGen n_c m lamG).perronRoot = R_0 :=
    perronRoot_nextGenMatrixTwoGen_eq hn hm hR
  convert hirr.perronFrobenius_real.2.1 using 1
  exact hroot.symm

/-- For supercritical `R_0 > 1` and `m > 1` (`p_L = 1/m < 1`), the calibrated global infection rate
`lambdaGOfR0TwoGen n_c m R_0` is strictly larger than `lambdaGOfR0 n_c R_0` (`p_L = 1`)
(`Paper.tex:359, 410`). -/
theorem lambdaGOfR0_lt_lambdaGOfR0TwoGen {n_c : ℕ} (hn : 2 ≤ n_c) {m R_0 : ℝ}
    (hm : 1 < m) (hR : 1 < R_0) :
    lambdaGOfR0 n_c R_0 < lambdaGOfR0TwoGen n_c m R_0 := by
  have hn2 : (2 : ℝ) ≤ n_c := by exact_mod_cast hn
  have hR0 : 0 < R_0 := by linarith
  have hm0 : 0 < m := by linarith
  have h1 : 0 ≤ ((n_c : ℝ) - 1) / m := div_nonneg (by linarith) (le_of_lt hm0)
  have hden2 : 0 < R_0 ^ 2 + R_0 * (((n_c : ℝ) - 1) / m) + (m - 1) * (((n_c : ℝ) - 1) / m) := by
    have hR2 : 0 < R_0 ^ 2 := sq_pos_of_pos hR0
    have h2 : 0 ≤ R_0 * (((n_c : ℝ) - 1) / m) := mul_nonneg (le_of_lt hR0) h1
    have h3 : 0 ≤ (m - 1) * (((n_c : ℝ) - 1) / m) := mul_nonneg (by linarith) h1
    linarith
  have hden1 : 0 < R_0 ^ 2 + R_0 * ((n_c : ℝ) - 1) := by
    have hR2 : 0 < R_0 ^ 2 := sq_pos_of_pos hR0
    have h2 : 0 < R_0 * ((n_c : ℝ) - 1) := mul_pos hR0 (by linarith)
    linarith
  have hdiff : (R_0 ^ 2 + R_0 * ((n_c : ℝ) - 1)) -
      (R_0 ^ 2 + R_0 * (((n_c : ℝ) - 1) / m) + (m - 1) * (((n_c : ℝ) - 1) / m)) =
      ((n_c : ℝ) - 1) * (m - 1) * (R_0 - 1) / m := by
    field_simp [ne_of_gt hm0]
    ring
  have hdiff_pos : 0 < ((n_c : ℝ) - 1) * (m - 1) * (R_0 - 1) / m := by
    have ha : 0 < (n_c : ℝ) - 1 := by linarith
    have hb : 0 < m - 1 := by linarith
    have hc : 0 < R_0 - 1 := by linarith
    positivity
  have heq1 : lambdaGOfR0 n_c R_0 = R_0 ^ 3 / (R_0 ^ 2 + R_0 * ((n_c : ℝ) - 1)) := by
    rw [lambdaGOfR0_def]
    have hden0 : R_0 + ((n_c : ℝ) - 1) ≠ 0 := by linarith
    field_simp [hden0, ne_of_gt hR0]
  rw [heq1, lambdaGOfR0TwoGen]
  exact div_lt_div_of_pos_left (pow_pos hR0 3) hden2 (by linarith)

/-- Numerical calibrations for `R_0 = 15`, `n_c = 25`, and `m = 2, 3, 5` (`Paper.tex:357, 410`):
`λ_G ≈ 8.1` (`1125 / 139`), `λ_G ≈ 9.3` (`3375 / 361`), and `λ_G ≈ 10.7` (`5625 / 527`). -/
theorem lambdaGOfR0TwoGen_measles_cases :
    lambdaGOfR0TwoGen 25 2 15 = 1125 / 139 ∧
    lambdaGOfR0TwoGen 25 3 15 = 3375 / 361 ∧
    lambdaGOfR0TwoGen 25 5 15 = 5625 / 527 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [lambdaGOfR0TwoGen]

end Papers.arxiv_2403_18859
