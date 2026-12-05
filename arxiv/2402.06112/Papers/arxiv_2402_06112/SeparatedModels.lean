module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Clare, "A universal robust bound
   for the intrinsic Bayes factor", arXiv:2402.06112, https://arxiv.org/abs/2402.06112. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2402_06112.Defs
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms

/-!
# Separated Hypothesis Testing: Poisson vs. Geometric and Negative Binomial

Exact marginals, Bayes factors, Fisher information, empirical and theoretical IBF bounds,
counterexamples, and repaired bounds for the separated discrete hypothesis tests in Chapter 8 of
`arXiv:2402.06112`.

## Main declarations

- **Shared discrete-sample utilities**: `NatSample`, `singleNatSample`, `natTrainingDomain`,
  `gammaShiftDivFact`, `gammaShiftDivFact_pos`, `gammaShiftDivFact_zero`,
  `gammaShiftDivFact_succ`, `gammaShiftDivFact_strictMono`,
  `pi_div_four_mul_le_gammaShiftDivFact_sq`, `tendsto_gammaShiftDivFact_atTop`.
- **Poisson vs. Geometric**: `poissonSampleLik`, `poissonSampleLik_eq`, `geometricSampleLik`,
  `geometricSampleLik_eq`, `poissonJeffreysPrior`, `geometricJeffreysPrior`, `poissonMarginal`,
  `geometricMarginal`, `poissonMarginal_eq`, `isProperTrainingSample_poisson`,
  `geometricMarginal_eq`, `isProperTrainingSample_geometric`, `poissonGeomBF01`,
  `poissonGeomBF10`, `poissonGeomBF01_eq`, `poissonGeomBF01_single_eq`,
  `poissonGeomBF10_single_eq`, `poissonGeom_mts_erratum_counterexample`,
  `poissonGeomBF01_single_strictMono`, `not_bddAbove_poissonGeomBF01_single`,
  `sInf_poissonGeomBF10_single`, `poissonGeomBF10_single_strictAnti`,
  `sSup_poissonGeomBF10_single`, `poissonMarginalS`, `geometricMarginalS`,
  `poissonGeomRevIbfUpperBound_eq`, `poissonGeomRevIbfLowerBound_eq`,
  `poissonGeomRevEmpIbfUpperBound_eq`, `poissonGeomRevEmpIbfLowerBound_eq`,
  `poissonGeomEmpIbfUpperBound_eq`.
- **Negative Binomial vs. Poisson**: `choose_mul_factorial_eq_div`,
  `negativeBinomialWeightReal_nat_eq`, `nbSampleLik`, `nbSampleLik_eq`, `nb_logLik_hasDerivAt`,
  `nb_logLik_secondDeriv_eq`, `nb_fisherInfo_eq`, `nb_fisherInfo_erratum_counterexample`,
  `nbStatedPrior`, `nbStatedMarginal`, `nbStatedMarginal_eq`, `not_integrableOn_nbStated_zero`,
  `not_isProperTrainingSample_nbStated_zero`, `nbStatedBF10`, `nbStatedBF01`, `nbStatedBF10_eq`,
  `nbMtsRatio`, `nbMtsRatio_pos`, `nbStatedBF01_single_eq`, `nbMtsRatio_succ`,
  `nbMtsRatio_strictMonoOn`, `one_lt_nbMtsRatio`, `le_nbMtsRatio_sq`, `not_bddAbove_nbMtsRatio`,
  `sInf_inv_nbMtsRatio`, `nbStated_empLower_erratum_counterexample`,
  `nbStated_theoLower_erratum_counterexample`, `nbStatedMarginalS`,
  `nbStatedEmpIbfUpperBound_eq`, `nbStatedEmpIbfLowerBound_eq`, `nbTrueJeffreysPrior`,
  `nbTrueMarginal`, `nbTrueMarginal_eq`, `nbTrueMarginal_one_eq_geometricMarginal`,
  `isProperTrainingSample_nbTrue`, `nbTrueBF10`, `nbTrueBF01`, `nbTrueBF10_eq`,
  `nbTrueBF10_single_eq`, `nbTrueBF10_single_strictAnti`, `sSup_nbTrueBF10_single`,
  `nbTrueMarginalS`, `nbTrueRevIbfUpperBound_eq`, `nbTrueRevIbfLowerBound_eq`.

## Source correspondence

From `Paper_2024.tex` (`arXiv:2402.06112`):
- Chapter 8, §8.1 (lines 1604--1637): $\mathrm{Poisson}(\lambda)$ vs. $\mathrm{Geometric}(\theta)$
  on canonical `poissonMeasure` and `geometricMeasure`.
- Chapter 8, §8.2 (lines 1953--2041): $\mathrm{NB}(r, \theta)$ vs. $\mathrm{Poisson}(\lambda)$ on
  canonical `negativeBinomialWeightReal` and `negativeBinomialMeasure`.

## Source discrepancies

Five discrepancies in Chapter 8 of `arXiv:2402.06112` are repaired and backed by counterexamples
(see `README.md#formalization-notes`):
1. §8.1 (lines 1625--1637): $B^N_{01}((y)) = (c_0/c_1)\Gamma(y+3/2)/y!$ (divergent), not
   $(c_0/c_1)/\Gamma(y+3/2)$; swapping null/alternative yields finite bounds
   (`poissonGeom_mts_erratum_counterexample`, `poissonGeomRevIbfUpperBound_eq`).
2. §8.2 (line 1961): $I(\theta) = r/(\theta^2(1-\theta))$, not $r/(\theta(1-\theta)^2)$
   (`nb_fisherInfo_eq`, `nb_fisherInfo_erratum_counterexample`).
3. §8.2 (lines 1963--1995): the stated prior
   $\pi_1(\theta) \propto r^{1/2}\theta^{-1/2}(1-\theta)^{-1}$ diverges at $y = 0$
   (`not_integrableOn_nbStated_zero`,
   `not_isProperTrainingSample_nbStated_zero`).
4. §8.2 (line 2002): the empirical lower bound uses $y_{(1)}$ instead of $y_{(n)}$
   (`nbStated_empLower_erratum_counterexample`, `nbStatedEmpIbfLowerBound_eq`).
5. §8.2 (line 2005): the stated-prior theoretical lower-bound factor has infimum $0$, not
   $\Gamma(r)/\Gamma(1/2)$ (`nbStated_theoLower_erratum_counterexample`); under the true Jeffreys
   prior in the reversed orientation, finite exact bounds exist (`nbTrueRevIbfUpperBound_eq`,
   `nbTrueRevIbfLowerBound_eq`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped Finset NNReal Nat Topology

namespace Papers.arxiv_2402_06112

/-! ### Shared Sample Wrapper and the Ratio $\Gamma(y + 3/2) / y!$ -/

section SharedHelpers

/-- Count sample of arbitrary size unifying full and size-1 training samples in `Defs`. -/
abbrev NatSample : Type := Σ n : ℕ, Fin n → ℕ

/-- Embed a single count `k` as a size-1 sample `⟨1, ![k]⟩`. -/
def singleNatSample (k : ℕ) : NatSample := ⟨1, ![k]⟩

/-- Imaginary minimal training sample space $D = \{(k) : k \in \mathbb{N}\}$. -/
def natTrainingDomain : Set NatSample := Set.range singleNatSample

private lemma betaIntegral_Ioo {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in Ioo (0 : ℝ) 1, t ^ (a - 1) * (1 - t) ^ (b - 1) =
      Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  have h := TauCeti.integral_rpow_mul_one_sub_rpow ha hb
  rwa [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at h

private lemma Gamma_three_halves : Real.Gamma (3 / 2 : ℝ) = √Real.pi / 2 := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]; ring

private lemma Gamma_five_halves : Real.Gamma (5 / 2 : ℝ) = 3 * √Real.pi / 4 := by
  rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Gamma_three_halves]; ring

private lemma Gamma_seven_halves : Real.Gamma (7 / 2 : ℝ) = 15 * √Real.pi / 8 := by
  rw [show (7 / 2 : ℝ) = 5 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Gamma_five_halves]; ring

private lemma sup'_comp_antitone {n : ℕ} {hT : (Finset.univ : Finset (Fin n)).Nonempty}
    {f : ℕ → ℝ} (hf : Antitone f) (y : Fin n → ℕ) :
    Finset.univ.sup' hT (fun i ↦ f (y i)) = f (Finset.univ.inf' hT y) := by
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ hf (Finset.inf'_le y (Finset.mem_univ i))) ?_
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_mem_eq_inf' hT y
  exact hmin ▸ Finset.le_sup' (f := fun i ↦ f (y i)) hi₀

private lemma sup'_comp_monotone {n : ℕ} {hT : (Finset.univ : Finset (Fin n)).Nonempty}
    {f : ℕ → ℝ} (hf : Monotone f) (y : Fin n → ℕ) :
    Finset.univ.sup' hT (fun i ↦ f (y i)) = f (Finset.univ.sup' hT y) := by
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ hf (Finset.le_sup' y (Finset.mem_univ i))) ?_
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup' hT y
  exact hmax ▸ Finset.le_sup' (f := fun i ↦ f (y i)) hi₀

private lemma sSup_antitone_nat {f : ℕ → ℝ} (hf : Antitone f) : sSup (f '' Set.univ) = f 0 :=
  le_antisymm
    (csSup_le ⟨_, ⟨0, Set.mem_univ 0, rfl⟩⟩ (by rintro _ ⟨y, _, rfl⟩; exact hf (Nat.zero_le y)))
    (le_csSup ⟨f 0, by rintro _ ⟨y, _, rfl⟩; exact hf (Nat.zero_le y)⟩ ⟨0, Set.mem_univ 0, rfl⟩)

private lemma ibfLowerBound_nat_eq_inv (m₀ m₁ : NatSample → ℝ) {n : ℕ} (y : Fin n → ℕ)
    (hpos : ∀ k : ℕ, 0 < bayesFactor m₀ m₁ (singleNatSample k))
    (hanti : Antitone (fun k : ℕ ↦ bayesFactor m₀ m₁ (singleNatSample k))) :
    ibfLowerBound m₀ m₁ natTrainingDomain ⟨n, y⟩ =
      (ibfUpperBound m₀ m₁ natTrainingDomain ⟨n, y⟩)⁻¹ :=
  ibfLowerBound_eq_inv_ibfUpperBound ⟨singleNatSample 0, ⟨0, rfl⟩⟩
    (by rintro _ ⟨k, rfl⟩; exact hpos k)
    ⟨_, by rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩; exact hanti (Nat.zero_le k)⟩

private lemma sInf_inv_eq_zero_of_unbounded {f : ℕ → ℝ} {S : Set ℕ} (hS : S.Nonempty)
    (hf : ∀ y ∈ S, 0 < f y) (hunb : ∀ M : ℝ, ∃ y ∈ S, M < f y) :
    sInf ((fun y ↦ (f y)⁻¹) '' S) = 0 := by
  have hlb : ∀ z ∈ (fun y ↦ (f y)⁻¹) '' S, 0 ≤ z := by
    rintro _ ⟨y, hy, rfl⟩; exact (inv_pos.mpr (hf y hy)).le
  refine le_antisymm ?_ (le_csInf (hS.image _) hlb)
  by_contra hpos; push Not at hpos
  obtain ⟨y, hy, hbig⟩ := hunb (sInf ((fun y ↦ (f y)⁻¹) '' S))⁻¹
  linarith [csInf_le ⟨0, hlb⟩ ⟨y, hy, rfl⟩, (inv_lt_comm₀ (hf y hy) hpos).mpr hbig]

/-- The Gamma-over-factorial ratio $g(y) = \Gamma(y + 3/2) / y!$. -/
def gammaShiftDivFact (y : ℕ) : ℝ := Real.Gamma ((y : ℝ) + 3 / 2) / (y ! : ℝ)

/-- Positivity of $\Gamma(y + 3/2) / y!$ for every `y : ℕ`. -/
theorem gammaShiftDivFact_pos (y : ℕ) : 0 < gammaShiftDivFact y :=
  div_pos (Real.Gamma_pos_of_pos (by positivity)) (Nat.cast_pos.mpr (Nat.factorial_pos y))

/-- Base value $\Gamma(3/2) / 0! = \sqrt{\pi} / 2$. -/
@[simp]
theorem gammaShiftDivFact_zero : gammaShiftDivFact 0 = √Real.pi / 2 := by
  simp [gammaShiftDivFact, Gamma_three_halves]

/-- Recurrence $g(y + 1) = \frac{y + 3/2}{y + 1} g(y)$. -/
theorem gammaShiftDivFact_succ (y : ℕ) :
    gammaShiftDivFact (y + 1) = ((y : ℝ) + 3 / 2) / ((y : ℝ) + 1) * gammaShiftDivFact y := by
  rw [gammaShiftDivFact, gammaShiftDivFact, Nat.cast_add, Nat.cast_one,
    show (y : ℝ) + 1 + 3 / 2 = ((y : ℝ) + 3 / 2) + 1 by ring,
    Real.Gamma_add_one (by positivity), Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]; field_simp

/-- The ratio $y \mapsto \Gamma(y + 3/2) / y!$ is strictly increasing on $\mathbb{N}$. -/
theorem gammaShiftDivFact_strictMono : StrictMono gammaShiftDivFact :=
  strictMono_nat_of_lt_succ fun y ↦ by
    rw [gammaShiftDivFact_succ]
    exact lt_mul_of_one_lt_left (gammaShiftDivFact_pos y)
      ((one_lt_div (by positivity)).mpr (by linarith))

/-- Quadratic lower bound $(\pi / 4)(y + 1) \le (\Gamma(y + 3/2) / y!)^2$ for all `y : ℕ`. -/
theorem pi_div_four_mul_le_gammaShiftDivFact_sq (y : ℕ) :
    (Real.pi / 4) * ((y : ℝ) + 1) ≤ (gammaShiftDivFact y) ^ 2 := by
  induction y with
  | zero =>
    rw [gammaShiftDivFact_zero, Nat.cast_zero, zero_add, mul_one, div_pow,
      Real.sq_sqrt Real.pi_pos.le]; norm_num
  | succ y ih =>
    rw [gammaShiftDivFact_succ, mul_pow, Nat.cast_add, Nat.cast_one]
    have hy1 : (0 : ℝ) < (y : ℝ) + 1 := by positivity
    have hstep : (y : ℝ) + 1 + 1 ≤ ((y : ℝ) + 3 / 2) ^ 2 / ((y : ℝ) + 1) :=
      (le_div_iff₀ hy1).mpr (by nlinarith)
    calc (Real.pi / 4) * ((y : ℝ) + 1 + 1)
        ≤ (Real.pi / 4) * (((y : ℝ) + 3 / 2) ^ 2 / ((y : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = (((y : ℝ) + 3 / 2) / ((y : ℝ) + 1)) ^ 2 * ((Real.pi / 4) * ((y : ℝ) + 1)) := by
          field_simp [hy1.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (sq_nonneg _)

/-- Divergence $\Gamma(y + 3/2) / y! \to +\infty$ as $y \to \infty$. -/
theorem tendsto_gammaShiftDivFact_atTop : Tendsto gammaShiftDivFact atTop atTop := by
  rw [tendsto_atTop_atTop]; intro M
  refine ⟨Nat.ceil (4 * (max M 0) ^ 2 / Real.pi), fun y hy ↦ ?_⟩
  have hceil : 4 * (max M 0) ^ 2 ≤ (y : ℝ) * Real.pi :=
    (div_le_iff₀ Real.pi_pos).mp (le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hy))
  have hsq : (max M 0) ^ 2 ≤ (gammaShiftDivFact y) ^ 2 :=
    le_trans (by nlinarith [Real.pi_pos]) (pi_div_four_mul_le_gammaShiftDivFact_sq y)
  exact le_trans (le_max_left M 0) (by nlinarith [le_max_right M 0, gammaShiftDivFact_pos y])

end SharedHelpers

/-! ### Chapter 8, Section 8.1: Poisson vs. Geometric Separated Hypothesis Test -/

section PoissonVsGeometric

/-- Joint i.i.d. Poisson likelihood on canonical `ProbabilityTheory.poissonMeasure`. -/
def poissonSampleLik {n : ℕ} (y : Fin n → ℕ) (lam : ℝ≥0) : ℝ :=
  ∏ i : Fin n, (poissonMeasure lam).real {y i}

/-- Closed form of the i.i.d. Poisson sample likelihood. -/
theorem poissonSampleLik_eq {n : ℕ} (y : Fin n → ℕ) (lam : ℝ≥0) :
    poissonSampleLik y lam =
      Real.exp (-(n : ℝ) * (lam : ℝ)) * (lam : ℝ) ^ (∑ i : Fin n, y i) /
        ∏ i : Fin n, ((y i)! : ℝ) := by
  unfold poissonSampleLik
  simp_rw [poissonMeasure_real_singleton, Finset.prod_div_distrib, Finset.prod_mul_distrib,
    ← Real.exp_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.prod_pow_eq_pow_sum]
  rw [show (n : ℝ) * -(lam : ℝ) = -(n : ℝ) * (lam : ℝ) by ring]

/-- Joint i.i.d. Geometric likelihood on canonical `ProbabilityTheory.geometricMeasure`. -/
def geometricSampleLik {n : ℕ} (y : Fin n → ℕ) (θ : unitInterval) : ℝ :=
  ∏ i : Fin n, (geometricMeasure θ).real {y i}

/-- Closed form of the i.i.d. Geometric sample likelihood for $\theta \neq 0$. -/
theorem geometricSampleLik_eq {n : ℕ} (y : Fin n → ℕ) {θ : unitInterval} (hθ : θ ≠ 0) :
    geometricSampleLik y θ = (θ : ℝ) ^ n * (1 - (θ : ℝ)) ^ (∑ i : Fin n, y i) := by
  unfold geometricSampleLik
  simp_rw [geometricMeasure_real_singleton hθ, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum]; ring

/-- Jeffreys prior $\pi_0^J(\lambda) = c_0 \lambda^{-1/2}$ for $\mathrm{Poisson}(\lambda)$. -/
def poissonJeffreysPrior (c₀ lam : ℝ) : ℝ := c₀ * lam ^ (-(1 : ℝ) / 2)

/-- Jeffreys prior $\pi_1^J(\theta) = c_1 \theta^{-1}(1-\theta)^{-1/2}$ for Geometric. -/
def geometricJeffreysPrior (c₁ θ : ℝ) : ℝ := c₁ * θ⁻¹ * (1 - θ) ^ (-(1 : ℝ) / 2)

/-- Marginal $m_0(\mathbf{y})$ of $\mathrm{Poisson}(\lambda)$ under the Jeffreys prior $\pi_0^J$. -/
def poissonMarginal {n : ℕ} (c₀ : ℝ) (y : Fin n → ℕ) : ℝ :=
  marginal (volume.restrict (Ioi (0 : ℝ)))
    (fun y (lam : ℝ) ↦ poissonSampleLik y lam.toNNReal) (poissonJeffreysPrior c₀) y

/-- Marginal $m_1(\mathbf{y})$ of $\mathrm{Geometric}(\theta)$ under the Jeffreys prior
$\pi_1^J$. -/
def geometricMarginal {n : ℕ} (c₁ : ℝ) (y : Fin n → ℕ) : ℝ :=
  marginal (volume.restrict (Ioo (0 : ℝ) 1))
    (fun y (θ : ℝ) ↦ geometricSampleLik y (Set.projIcc (0 : ℝ) 1 zero_le_one θ))
    (geometricJeffreysPrior c₁) y

private lemma poissonIntegrand_eq_on_Ioi {n : ℕ} (c₀ : ℝ) (y : Fin n → ℕ) {lam : ℝ}
    (hlam : lam ∈ Ioi (0 : ℝ)) :
    poissonSampleLik y lam.toNNReal * poissonJeffreysPrior c₀ lam =
      (c₀ / ∏ i : Fin n, ((y i)! : ℝ)) *
        (lam ^ (((∑ i : Fin n, y i : ℕ) : ℝ) + 1 / 2 - 1) * Real.exp (-((n : ℝ) * lam))) := by
  have hpos : 0 < lam := hlam
  rw [poissonSampleLik_eq, poissonJeffreysPrior, Real.coe_toNNReal lam hpos.le,
    ← Real.rpow_natCast lam (∑ i : Fin n, y i), show -(n : ℝ) * lam = -((n : ℝ) * lam) by ring,
    show lam ^ (((∑ i : Fin n, y i : ℕ) : ℝ) + 1 / 2 - 1) =
      lam ^ ((∑ i : Fin n, y i : ℕ) : ℝ) * lam ^ (-(1 : ℝ) / 2) by
        rw [← Real.rpow_add hpos]; congr 1; ring]; ring

/-- Exact Gamma marginal for an i.i.d. Poisson sample under the Jeffreys prior. -/
theorem poissonMarginal_eq {n : ℕ} (hn : 1 ≤ n) (c₀ : ℝ) (y : Fin n → ℕ) :
    poissonMarginal c₀ y =
      c₀ * Real.Gamma (((∑ i : Fin n, y i : ℕ) : ℝ) + 1 / 2) /
        ((∏ i : Fin n, ((y i)! : ℝ)) * (n : ℝ) ^ (((∑ i : Fin n, y i : ℕ) : ℝ) + 1 / 2)) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [poissonMarginal, marginal_def,
    setIntegral_congr_fun measurableSet_Ioi (fun _ h ↦ poissonIntegrand_eq_on_Ioi c₀ y h),
    integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) hn0, one_div,
    Real.inv_rpow hn0.le]; ring

/-- Every sample of size `n ≥ 1` is proper for Poisson (`c₀ > 0`). -/
theorem isProperTrainingSample_poisson {n : ℕ} (hn : 1 ≤ n) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (y : Fin n → ℕ) :
    IsProperTrainingSample (volume.restrict (Ioi (0 : ℝ)))
      (fun y (lam : ℝ) ↦ poissonSampleLik y lam.toNNReal) (poissonJeffreysPrior c₀) y := by
  have ha : (0 : ℝ) < ((∑ i : Fin n, y i : ℕ) : ℝ) + 1 / 2 := by positivity
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨IntegrableOn.congr_fun
    ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi ha hn0).const_mul
      (c₀ / ∏ i : Fin n, ((y i)! : ℝ)))
    (fun _ h ↦ (poissonIntegrand_eq_on_Ioi c₀ y h).symm) measurableSet_Ioi, ?_⟩
  change 0 < poissonMarginal c₀ y; rw [poissonMarginal_eq hn c₀ y]
  exact div_pos (mul_pos hc₀ (Real.Gamma_pos_of_pos ha))
    (mul_pos (Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos (y i)))
      (Real.rpow_pos_of_pos hn0 _))

private lemma geometricIntegrand_eq_on_Ioo {n : ℕ} (c₁ : ℝ) (y : Fin n → ℕ) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    geometricSampleLik y (Set.projIcc (0 : ℝ) 1 zero_le_one θ) * geometricJeffreysPrior c₁ θ =
      c₁ * (θ ^ ((n : ℝ) - 1) * (1 - θ) ^ (((∑ i : Fin n, y i : ℕ) : ℝ) + 1 / 2 - 1)) := by
  have hcoe : ((Set.projIcc (0 : ℝ) 1 zero_le_one θ : unitInterval) : ℝ) = θ :=
    congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hθ.1.le, hθ.2.le⟩)
  have hne : Set.projIcc (0 : ℝ) 1 zero_le_one θ ≠ 0 := fun h ↦
    hθ.1.ne' (hcoe ▸ congrArg Subtype.val h)
  rw [geometricSampleLik_eq y hne, hcoe, geometricJeffreysPrior, ← Real.rpow_natCast θ n,
    ← Real.rpow_natCast (1 - θ) (∑ i : Fin n, y i),
    show θ ^ ((n : ℝ) - 1) = θ ^ (n : ℝ) * θ⁻¹ by
      rw [← Real.rpow_neg_one θ, ← Real.rpow_add hθ.1, sub_eq_add_neg],
    show (1 - θ) ^ (((∑ i : Fin n, y i : ℕ) : ℝ) + 1 / 2 - 1) =
      (1 - θ) ^ ((∑ i : Fin n, y i : ℕ) : ℝ) * (1 - θ) ^ (-(1 : ℝ) / 2) by
        rw [← Real.rpow_add (sub_pos.mpr hθ.2)]; congr 1; ring]; ring

/-- Exact Beta marginal for an i.i.d. Geometric sample under the Jeffreys prior. -/
theorem geometricMarginal_eq {n : ℕ} (hn : 1 ≤ n) (c₁ : ℝ) (y : Fin n → ℕ) :
    geometricMarginal c₁ y =
      c₁ * Real.Gamma (n : ℝ) * Real.Gamma (((∑ i : Fin n, y i : ℕ) : ℝ) + 1 / 2) /
        Real.Gamma ((n : ℝ) + ((∑ i : Fin n, y i : ℕ) : ℝ) + 1 / 2) := by
  rw [geometricMarginal, marginal_def,
    setIntegral_congr_fun measurableSet_Ioo (fun _ h ↦ geometricIntegrand_eq_on_Ioo c₁ y h),
    integral_const_mul, betaIntegral_Ioo (Nat.cast_pos.mpr (by omega)) (by positivity),
    ← add_assoc]; ring

/-- Every sample of size `n ≥ 1` is proper for Geometric (`c₁ > 0`). -/
theorem isProperTrainingSample_geometric {n : ℕ} (hn : 1 ≤ n) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (y : Fin n → ℕ) :
    IsProperTrainingSample (volume.restrict (Ioo (0 : ℝ) 1))
      (fun y (θ : ℝ) ↦ geometricSampleLik y (Set.projIcc (0 : ℝ) 1 zero_le_one θ))
      (geometricJeffreysPrior c₁) y := by
  have ha : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb : (0 : ℝ) < ((∑ i : Fin n, y i : ℕ) : ℝ) + 1 / 2 := by positivity
  refine ⟨IntegrableOn.congr_fun
    ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨ha, hb⟩).const_mul c₁)
    (fun _ h ↦ (geometricIntegrand_eq_on_Ioo c₁ y h).symm) measurableSet_Ioo, ?_⟩
  change 0 < geometricMarginal c₁ y; rw [geometricMarginal_eq hn c₁ y]
  exact div_pos (mul_pos (mul_pos hc₁ (Real.Gamma_pos_of_pos ha)) (Real.Gamma_pos_of_pos hb))
    (Real.Gamma_pos_of_pos (by linarith))

/-- Bayes factor $B^N_{01}(\mathbf{y}) = m_0(\mathbf{y}) / m_1(\mathbf{y})$ (Poisson vs. Geom). -/
def poissonGeomBF01 {n : ℕ} (c₀ c₁ : ℝ) (y : Fin n → ℕ) : ℝ :=
  bayesFactor (poissonMarginal c₀) (geometricMarginal c₁) y

/-- Reciprocal Bayes factor $B^N_{10}(\mathbf{y}) = m_1(\mathbf{y}) / m_0(\mathbf{y})$. -/
def poissonGeomBF10 {n : ℕ} (c₀ c₁ : ℝ) (y : Fin n → ℕ) : ℝ :=
  bayesFactor (geometricMarginal c₁) (poissonMarginal c₀) y

/-- Exact full-sample Bayes factor $B^N_{01}(\mathbf{y})$ for Poisson vs. Geometric. -/
theorem poissonGeomBF01_eq {n : ℕ} (hn : 1 ≤ n) (c₀ c₁ : ℝ) (y : Fin n → ℕ) :
    poissonGeomBF01 c₀ c₁ y =
      (c₀ / c₁) * Real.Gamma ((n : ℝ) + ((∑ i : Fin n, y i : ℕ) : ℝ) + 1 / 2) /
        ((∏ i : Fin n, ((y i)! : ℝ)) * Real.Gamma (n : ℝ) *
          (n : ℝ) ^ (((∑ i : Fin n, y i : ℕ) : ℝ) + 1 / 2)) := by
  by_cases hc₁ : c₁ = 0
  · simp [poissonGeomBF01, bayesFactor_def, geometricMarginal_eq hn, hc₁]
  · rw [poissonGeomBF01, bayesFactor_def, poissonMarginal_eq hn c₀ y, geometricMarginal_eq hn c₁ y]
    set S := ∑ i : Fin n, y i
    have ha : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpr : (∏ i : Fin n, ((y i)! : ℝ)) ≠ 0 :=
      (Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos (y i))).ne'
    field_simp [hc₁, (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (S : ℝ) + 1 / 2)).ne',
      (Real.Gamma_pos_of_pos ha).ne',
      (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + (S : ℝ) + 1 / 2)).ne',
      hpr, (Real.rpow_pos_of_pos ha _).ne']

/-- Exact single-observation Bayes factor
$B^N_{01}((y)) = \frac{c_0}{c_1}\frac{\Gamma(y + 3/2)}{y!}$ for Poisson vs. Geometric. -/
theorem poissonGeomBF01_single_eq (c₀ c₁ : ℝ) (y : ℕ) :
    poissonGeomBF01 c₀ c₁ ![y] = (c₀ / c₁) * gammaShiftDivFact y := by
  rw [poissonGeomBF01_eq le_rfl c₀ c₁ ![y], gammaShiftDivFact]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Finset.prod_singleton,
    Matrix.cons_val_zero, Nat.cast_one, Real.Gamma_one, Real.one_rpow, mul_one]
  rw [show (1 : ℝ) + (y : ℝ) + 1 / 2 = (y : ℝ) + 3 / 2 by ring]; ring

/-- Exact $n = 1$ reversed Bayes factor $B^N_{10}((y)) = (c_1/c_0) y! / \Gamma(y+3/2)$. -/
theorem poissonGeomBF10_single_eq (c₀ c₁ : ℝ) (y : ℕ) :
    poissonGeomBF10 c₀ c₁ ![y] = (c₁ / c₀) * (gammaShiftDivFact y)⁻¹ := by
  rw [poissonGeomBF10, bayesFactor_def, ← inv_div, ← bayesFactor_def, ← poissonGeomBF01,
    poissonGeomBF01_single_eq, mul_inv, inv_div]

/-- At `c₀ = 1, c₁ = 1, y = 1`, the Poisson-vs.-Geometric single-sample Bayes factor equals
$3\sqrt{\pi}/4$, differing from $\Gamma(y + 3/2)^{-1} = 4 / (3\sqrt{\pi})$. -/
theorem poissonGeom_mts_erratum_counterexample :
    poissonGeomBF01 1 1 ![1] = 3 * √Real.pi / 4 ∧
      (Real.Gamma ((1 : ℝ) + 3 / 2))⁻¹ = 4 / (3 * √Real.pi) ∧
      poissonGeomBF01 1 1 ![1] ≠ (Real.Gamma ((1 : ℝ) + 3 / 2))⁻¹ := by
  have hG : Real.Gamma ((1 : ℝ) + 3 / 2) = 3 * √Real.pi / 4 := by
    rw [show (1 : ℝ) + 3 / 2 = 5 / 2 by norm_num, Gamma_five_halves]
  have hbf : poissonGeomBF01 1 1 ![1] = 3 * √Real.pi / 4 := by
    simp [poissonGeomBF01_single_eq, gammaShiftDivFact, hG]
  refine ⟨hbf, by rw [hG, inv_div], ?_⟩
  rw [hbf, hG, inv_div]; intro heq
  have hsq : (3 * √Real.pi) * (3 * √Real.pi) = 16 := by
    have := (div_eq_div_iff (by norm_num) (by positivity)).mp heq; linarith
  have hpi : 9 * Real.pi = 16 := by nlinarith [Real.mul_self_sqrt Real.pi_pos.le]
  linarith [Real.pi_gt_three]

/-- $y \mapsto B^N_{01}((y))$ is strictly increasing on $\mathbb{N}$. -/
theorem poissonGeomBF01_single_strictMono {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    StrictMono (fun y : ℕ ↦ poissonGeomBF01 c₀ c₁ ![y]) := fun _ _ h ↦ by
  dsimp only; rw [poissonGeomBF01_single_eq, poissonGeomBF01_single_eq]
  exact mul_lt_mul_of_pos_left (gammaShiftDivFact_strictMono h) (div_pos hc₀ hc₁)

/-- $B^N_{01}((y))$ is unbounded above as $y \to \infty$ (no finite bound in original order). -/
theorem not_bddAbove_poissonGeomBF01_single {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    ¬ BddAbove ((fun y : ℕ ↦ poissonGeomBF01 c₀ c₁ ![y]) '' Set.univ) := by
  rintro ⟨B, hB⟩
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp tendsto_gammaShiftDivFact_atTop (B / (c₀ / c₁) + 1)
  have hle : (c₀ / c₁) * gammaShiftDivFact N ≤ B := by
    simpa [poissonGeomBF01_single_eq] using hB ⟨N, Set.mem_univ N, rfl⟩
  have hlt : B / (c₀ / c₁) < gammaShiftDivFact N := by linarith [hN N le_rfl]
  linarith [(div_lt_iff₀' (div_pos hc₀ hc₁)).mp hlt]

/-- In the original orientation, $\inf_{y \in \mathbb{N}} B^N_{10}((y)) = 0$. -/
theorem sInf_poissonGeomBF10_single {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    sInf ((fun y : ℕ ↦ poissonGeomBF10 c₀ c₁ ![y]) '' Set.univ) = 0 := by
  rw [show (fun y : ℕ ↦ poissonGeomBF10 c₀ c₁ ![y]) =
    fun y : ℕ ↦ ((c₀ / c₁) * gammaShiftDivFact y)⁻¹ from
    funext fun y ↦ by rw [poissonGeomBF10_single_eq, mul_inv, inv_div]]
  refine sInf_inv_eq_zero_of_unbounded ⟨0, Set.mem_univ 0⟩
    (fun y _ ↦ mul_pos (div_pos hc₀ hc₁) (gammaShiftDivFact_pos y)) fun M ↦ ?_
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp tendsto_gammaShiftDivFact_atTop (M / (c₀ / c₁) + 1)
  have hlt : M / (c₀ / c₁) < gammaShiftDivFact N := by linarith [hN N le_rfl]
  exact ⟨N, Set.mem_univ N, (div_lt_iff₀' (div_pos hc₀ hc₁)).mp hlt⟩

/-- Swapped orientation: $y \mapsto B^N_{10}((y))$ is strictly decreasing on $\mathbb{N}$. -/
theorem poissonGeomBF10_single_strictAnti {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    StrictAnti (fun y : ℕ ↦ poissonGeomBF10 c₀ c₁ ![y]) := fun a _ h ↦ by
  dsimp only; rw [poissonGeomBF10_single_eq, poissonGeomBF10_single_eq]
  exact mul_lt_mul_of_pos_left
    (inv_strictAnti₀ (gammaShiftDivFact_pos a) (gammaShiftDivFact_strictMono h)) (div_pos hc₁ hc₀)

/-- Exact theoretical supremum in the swapped orientation: $(c_1 / c_0)(2 / \sqrt{\pi})$. -/
theorem sSup_poissonGeomBF10_single {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    sSup ((fun y : ℕ ↦ poissonGeomBF10 c₀ c₁ ![y]) '' Set.univ) = (c₁ / c₀) * (2 / √Real.pi) := by
  rw [sSup_antitone_nat (poissonGeomBF10_single_strictAnti hc₀ hc₁).antitone,
    poissonGeomBF10_single_eq, gammaShiftDivFact_zero, inv_div]

/-- Sample-polymorphic Poisson marginal on `NatSample`. -/
def poissonMarginalS (c₀ : ℝ) (s : NatSample) : ℝ := poissonMarginal c₀ s.2

/-- Sample-polymorphic Geometric marginal on `NatSample`. -/
def geometricMarginalS (c₁ : ℝ) (s : NatSample) : ℝ := geometricMarginal c₁ s.2

/-- **Repaired swapped-orientation theoretical IBF upper bound** (Geometric vs. Poisson). -/
theorem poissonGeomRevIbfUpperBound_eq {n : ℕ} (hn : 1 ≤ n) {c₀ c₁ : ℝ} (hc₀ : 0 < c₀)
    (hc₁ : 0 < c₁) (y : Fin n → ℕ) :
    ibfUpperBound (geometricMarginalS c₁) (poissonMarginalS c₀) natTrainingDomain ⟨n, y⟩ =
      poissonGeomBF01 1 1 y * (2 / √Real.pi) := by
  have himg : bayesFactor (geometricMarginalS c₁) (poissonMarginalS c₀) '' natTrainingDomain =
      (fun k : ℕ ↦ poissonGeomBF10 c₀ c₁ ![k]) '' Set.univ := by
    ext z; simp [natTrainingDomain, singleNatSample, bayesFactor_def, poissonGeomBF10,
      geometricMarginalS, poissonMarginalS]
  rw [ibfUpperBound_def, himg, sSup_poissonGeomBF10_single hc₀ hc₁]
  change poissonGeomBF01 c₀ c₁ y * ((c₁ / c₀) * (2 / √Real.pi)) = _
  rw [poissonGeomBF01_eq hn c₀ c₁ y, poissonGeomBF01_eq hn 1 1 y]; field_simp [hc₀.ne', hc₁.ne']

/-- **Repaired swapped-orientation theoretical IBF lower bound** (Geometric vs. Poisson). -/
theorem poissonGeomRevIbfLowerBound_eq {n : ℕ} (hn : 1 ≤ n) {c₀ c₁ : ℝ} (hc₀ : 0 < c₀)
    (hc₁ : 0 < c₁) (y : Fin n → ℕ) :
    ibfLowerBound (geometricMarginalS c₁) (poissonMarginalS c₀) natTrainingDomain ⟨n, y⟩ =
      poissonGeomBF10 1 1 y * (√Real.pi / 2) := by
  rw [ibfLowerBound_nat_eq_inv (geometricMarginalS c₁) (poissonMarginalS c₀) y
      (fun k ↦ by
        change 0 < poissonGeomBF10 c₀ c₁ ![k]; rw [poissonGeomBF10_single_eq]
        exact mul_pos (div_pos hc₁ hc₀) (inv_pos.mpr (gammaShiftDivFact_pos k)))
      (poissonGeomBF10_single_strictAnti hc₀ hc₁).antitone,
    poissonGeomRevIbfUpperBound_eq hn hc₀ hc₁ y, mul_inv, inv_div,
    poissonGeomBF10, poissonGeomBF01, bayesFactor_def, bayesFactor_def, inv_div]

/-- **Repaired swapped-orientation empirical IBF upper bound** attained at $y_{(1)} = \min y_i$. -/
theorem poissonGeomRevEmpIbfUpperBound_eq {n : ℕ} (hn : 1 ≤ n) {c₀ c₁ : ℝ} (hc₀ : 0 < c₀)
    (hc₁ : 0 < c₁) (y : Fin n → ℕ) :
    let hT : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    empIbfUpperBound (geometricMarginalS c₁) (poissonMarginalS c₀) Finset.univ hT
        (fun i ↦ singleNatSample (y i)) ⟨n, y⟩ =
      poissonGeomBF01 1 1 y * (gammaShiftDivFact (Finset.univ.inf' hT y))⁻¹ := by
  intro hT; rw [empIbfUpperBound_def]
  change poissonGeomBF01 c₀ c₁ y * Finset.univ.sup' hT (fun i ↦ poissonGeomBF10 c₀ c₁ ![y i]) = _
  rw [sup'_comp_antitone (poissonGeomBF10_single_strictAnti hc₀ hc₁).antitone y,
    poissonGeomBF10_single_eq, poissonGeomBF01_eq hn c₀ c₁ y, poissonGeomBF01_eq hn 1 1 y]
  field_simp [hc₀.ne', hc₁.ne']

/-- **Repaired swapped-orientation empirical IBF lower bound** attained at $y_{(1)} = \min y_i$. -/
theorem poissonGeomRevEmpIbfLowerBound_eq {n : ℕ} (hn : 1 ≤ n) {c₀ c₁ : ℝ} (hc₀ : 0 < c₀)
    (hc₁ : 0 < c₁) (y : Fin n → ℕ) :
    let hT : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    empIbfLowerBound (geometricMarginalS c₁) (poissonMarginalS c₀) Finset.univ hT
        (fun i ↦ singleNatSample (y i)) ⟨n, y⟩ =
      poissonGeomBF10 1 1 y * gammaShiftDivFact (Finset.univ.inf' hT y) := by
  intro hT
  rw [empIbfLowerBound_eq_inv_empIbfUpperBound hT (fun i _ ↦ by
      change 0 < poissonGeomBF10 c₀ c₁ ![y i]; rw [poissonGeomBF10_single_eq]
      exact mul_pos (div_pos hc₁ hc₀) (inv_pos.mpr (gammaShiftDivFact_pos (y i)))),
    poissonGeomRevEmpIbfUpperBound_eq hn hc₀ hc₁ y, mul_inv, inv_inv,
    poissonGeomBF10, poissonGeomBF01, bayesFactor_def, bayesFactor_def, inv_div]

/-- Original-orientation empirical IBF upper bound, attained at $y_{(n)} = \max y_i$. -/
theorem poissonGeomEmpIbfUpperBound_eq {n : ℕ} (hn : 1 ≤ n) {c₀ c₁ : ℝ} (hc₀ : 0 < c₀)
    (hc₁ : 0 < c₁) (y : Fin n → ℕ) :
    let hT : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    empIbfUpperBound (poissonMarginalS c₀) (geometricMarginalS c₁) Finset.univ hT
        (fun i ↦ singleNatSample (y i)) ⟨n, y⟩ =
      poissonGeomBF10 1 1 y * gammaShiftDivFact (Finset.univ.sup' hT y) := by
  intro hT; rw [empIbfUpperBound_def]
  change poissonGeomBF10 c₀ c₁ y * Finset.univ.sup' hT (fun i ↦ poissonGeomBF01 c₀ c₁ ![y i]) = _
  have hinv : ∀ a b, poissonGeomBF10 a b y = (poissonGeomBF01 a b y)⁻¹ := fun _ _ ↦ by
    rw [poissonGeomBF10, poissonGeomBF01, bayesFactor_def, bayesFactor_def, inv_div]
  rw [sup'_comp_monotone (poissonGeomBF01_single_strictMono hc₀ hc₁).monotone y,
    poissonGeomBF01_single_eq, hinv, hinv, poissonGeomBF01_eq hn c₀ c₁ y,
    poissonGeomBF01_eq hn 1 1 y]; field_simp [hc₀.ne', hc₁.ne']

end PoissonVsGeometric

/-! ### Chapter 8, Section 8.2: Negative Binomial vs. Poisson Separated Hypothesis Test -/

section NegativeBinomialVsPoisson

/-- Combinatorial identity $\binom{y + r - 1}{r - 1} y! = (y + r - 1)! / (r - 1)!$ for $r \ge 1$. -/
theorem choose_mul_factorial_eq_div {r : ℕ} (hr : 1 ≤ r) (y : ℕ) :
    (Nat.choose (y + r - 1) (r - 1) : ℝ) * (y ! : ℝ) = ((y + r - 1)! : ℝ) / ((r - 1)! : ℝ) := by
  have hch : Nat.choose (y + r - 1) (r - 1) * (r - 1)! * y ! = (y + r - 1)! := by
    have := Nat.choose_mul_factorial_mul_factorial (show r - 1 ≤ y + r - 1 by omega)
    simpa [show y + r - 1 - (r - 1) = y by omega] using this
  have hchR : (Nat.choose (y + r - 1) (r - 1) : ℝ) * ((r - 1)! : ℝ) * (y ! : ℝ) =
      ((y + r - 1)! : ℝ) := by exact_mod_cast hch
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - 1)))]; linarith

/-- Equivalence of `TauCeti.Probability.negativeBinomialWeightReal` at positive integer $r$ with
the binomial-coefficient PMF $\binom{y + r - 1}{r - 1}\theta^r (1 - \theta)^y$. -/
theorem negativeBinomialWeightReal_nat_eq {r : ℕ} (hr : 1 ≤ r) (θ : ℝ) (y : ℕ) :
    negativeBinomialWeightReal (r : ℝ) θ y =
      (Nat.choose (y + r - 1) (r - 1) : ℝ) * θ ^ r * (1 - θ) ^ y := by
  rw [negativeBinomialWeightReal_eq_gamma (Nat.cast_ne_zero.mpr (by omega)) y,
    show Real.rpow θ (r : ℝ) = θ ^ (r : ℝ) from rfl, Real.rpow_natCast,
    show (y : ℝ) + (r : ℝ) = ((y + r - 1 : ℕ) : ℝ) + 1 by exact_mod_cast (by omega : y + r = _),
    show (r : ℝ) = ((r - 1 : ℕ) : ℝ) + 1 by exact_mod_cast (by omega : r = _),
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
  have h := choose_mul_factorial_eq_div hr y
  have hfr : ((r - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - 1))
  congr 2; rw [div_eq_iff (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero y)) hfr)]
  rw [eq_div_iff hfr] at h; linarith

/-- Joint i.i.d. Negative Binomial likelihood on canonical `negativeBinomialWeightReal`. -/
def nbSampleLik (r : ℕ) {n : ℕ} (y : Fin n → ℕ) (θ : ℝ) : ℝ :=
  ∏ i : Fin n, negativeBinomialWeightReal (r : ℝ) θ (y i)

/-- Closed form of the i.i.d. Negative Binomial sample likelihood. -/
theorem nbSampleLik_eq {r n : ℕ} (hr : 1 ≤ r) (y : Fin n → ℕ) (θ : ℝ) :
    nbSampleLik r y θ =
      (∏ i : Fin n, (Nat.choose (y i + r - 1) (r - 1) : ℝ)) *
        θ ^ (r * n) * (1 - θ) ^ (∑ i : Fin n, y i) := by
  unfold nbSampleLik
  simp_rw [negativeBinomialWeightReal_nat_eq hr, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← pow_mul, Finset.prod_pow_eq_pow_sum]

/-- Exact score $\partial_\theta \log P(Y = y \mid r, \theta) = r/\theta - y/(1-\theta)$. -/
theorem nb_logLik_hasDerivAt {r : ℕ} (hr : 1 ≤ r) (y : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    HasDerivAt (fun u ↦ Real.log (negativeBinomialWeightReal (r : ℝ) u y))
      ((r : ℝ) / θ - (y : ℝ) / (1 - θ)) θ := by
  have heq : (fun u ↦ Real.log (negativeBinomialWeightReal (r : ℝ) u y)) =ᶠ[𝓝 θ]
      fun u ↦ Real.log (Nat.choose (y + r - 1) (r - 1) : ℝ) +
        (r : ℝ) * Real.log u + (y : ℝ) * Real.log (1 - u) := by
    filter_upwards [Ioo_mem_nhds hθ0 hθ1] with u hu
    have hch : (0 : ℝ) < (Nat.choose (y + r - 1) (r - 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    rw [negativeBinomialWeightReal_nat_eq hr,
      Real.log_mul (mul_pos hch (pow_pos hu.1 r)).ne' (pow_pos (sub_pos.mpr hu.2) y).ne',
      Real.log_mul hch.ne' (pow_pos hu.1 r).ne', Real.log_pow, Real.log_pow]
  have hd : HasDerivAt (fun u ↦ Real.log (Nat.choose (y + r - 1) (r - 1) : ℝ) +
      (r : ℝ) * Real.log u + (y : ℝ) * Real.log (1 - u))
      (0 + (r : ℝ) * θ⁻¹ + (y : ℝ) * (-1 / (1 - θ))) θ :=
    ((hasDerivAt_const θ _).add ((Real.hasDerivAt_log hθ0.ne').const_mul (r : ℝ))).add
      ((((hasDerivAt_id' θ).const_sub (1 : ℝ)).log (sub_pos.mpr hθ1).ne').const_mul (y : ℝ))
  rw [show (r : ℝ) / θ - (y : ℝ) / (1 - θ) = 0 + (r : ℝ) * θ⁻¹ + (y : ℝ) * (-1 / (1 - θ)) by ring]
  exact hd.congr_of_eventuallyEq heq

/-- Exact second derivative $\partial_\theta^2 \log P(Y = y \mid r, \theta) =
-r/\theta^2 - y/(1-\theta)^2$. -/
theorem nb_logLik_secondDeriv_eq {r : ℕ} (hr : 1 ≤ r) (y : ℕ) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1) :
    deriv (deriv (fun u ↦ Real.log (negativeBinomialWeightReal (r : ℝ) u y))) θ =
      -(r : ℝ) / θ ^ 2 - (y : ℝ) / (1 - θ) ^ 2 := by
  have heq : deriv (fun u ↦ Real.log (negativeBinomialWeightReal (r : ℝ) u y)) =ᶠ[𝓝 θ]
      fun u ↦ (r : ℝ) / u - (y : ℝ) / (1 - u) := by
    filter_upwards [Ioo_mem_nhds hθ0 hθ1] with u hu
    exact (nb_logLik_hasDerivAt hr y hu.1 hu.2).deriv
  rw [heq.deriv_eq]
  have hd1 : HasDerivAt (fun u ↦ (r : ℝ) / u) (-(r : ℝ) / θ ^ 2) θ := by
    simpa [div_eq_mul_inv, neg_div] using (hasDerivAt_inv hθ0.ne').const_mul (r : ℝ)
  have hd2 : HasDerivAt (fun u ↦ (y : ℝ) / (1 - u)) ((y : ℝ) / (1 - θ) ^ 2) θ := by
    simpa [div_eq_mul_inv] using
      (((hasDerivAt_id' θ).const_sub (1 : ℝ)).inv (sub_pos.mpr hθ1).ne').const_mul (y : ℝ)
  exact (hd1.sub hd2).deriv

/-- Exact Fisher information of $\mathrm{NB}(r, \theta)$ against canonical
`negativeBinomialMeasure`: $I(\theta) = r / (\theta^2 (1 - \theta))$. -/
theorem nb_fisherInfo_eq {r : ℕ} (hr : 1 ≤ r) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∫ y : ℕ, (-deriv (deriv (fun u ↦ Real.log (negativeBinomialWeightReal (r : ℝ) u y))) θ)
        ∂(negativeBinomialMeasure (r : ℝ) θ) =
      (r : ℝ) / (θ ^ 2 * (1 - θ)) := by
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  let _ := isProbabilityMeasure_negativeBinomialMeasure hr0 hθ0 hθ1.le
  simp_rw [fun y ↦ show -deriv (deriv (fun u ↦ Real.log (negativeBinomialWeightReal (r : ℝ) u y))) θ
      = (r : ℝ) / θ ^ 2 + ((1 - θ) ^ 2)⁻¹ * (y : ℝ) by
    rw [nb_logLik_secondDeriv_eq hr y hθ0 hθ1]; ring]
  have hint : Integrable (fun y : ℕ ↦ (y : ℝ)) (negativeBinomialMeasure (r : ℝ) θ) :=
    (MeasurableEmbedding.natCast (α := ℝ)).integrable_map_iff.mp
      (memLp_one_iff_integrable.mp (memLp_id_map_cast_negativeBinomialMeasure 1))
  have hmean : ∫ y : ℕ, (y : ℝ) ∂(negativeBinomialMeasure (r : ℝ) θ) = (r : ℝ) * (1 - θ) / θ := by
    have h := integral_id_map_cast_negativeBinomialMeasure hr0 hθ0 hθ1.le
    rwa [(MeasurableEmbedding.natCast (α := ℝ)).integral_map] at h
  rw [integral_add (integrable_const _) (hint.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul, hmean]; field_simp [hθ0.ne', (sub_pos.mpr hθ1).ne']; ring

/-- At `r = 1, θ = 1 / 4`, the Negative Binomial Fisher information equals $64 / 3$, differing
from $r / (\theta (1 - \theta)^2) = 64 / 9$. -/
theorem nb_fisherInfo_erratum_counterexample :
    (∫ y : ℕ, (-deriv (deriv (fun u ↦ Real.log (negativeBinomialWeightReal (1 : ℝ) u y)))
          (1 / 4 : ℝ)) ∂(negativeBinomialMeasure (1 : ℝ) (1 / 4 : ℝ))) = 64 / 3 ∧
      (1 : ℝ) / ((1 / 4 : ℝ) * (1 - (1 / 4 : ℝ)) ^ 2) = 64 / 9 ∧
      (∫ y : ℕ, (-deriv (deriv (fun u ↦ Real.log (negativeBinomialWeightReal (1 : ℝ) u y)))
          (1 / 4 : ℝ)) ∂(negativeBinomialMeasure (1 : ℝ) (1 / 4 : ℝ))) ≠
        (1 : ℝ) / ((1 / 4 : ℝ) * (1 - (1 / 4 : ℝ)) ^ 2) := by
  have h := nb_fisherInfo_eq (r := 1) le_rfl (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  rw [Nat.cast_one, show (1 : ℝ) / ((1 / 4 : ℝ) ^ 2 * (1 - 1 / 4)) = 64 / 3 by norm_num] at h
  exact ⟨h, by norm_num, by rw [h]; norm_num⟩

private lemma nbBetaIntegrand_eq_on_Ioo {r n : ℕ} (hr : 1 ≤ r) (c₁ α β : ℝ) (y : Fin n → ℕ)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    nbSampleLik r y θ * (c₁ * √(r : ℝ) * θ ^ (α - 1) * (1 - θ) ^ (β - 1)) =
      (c₁ * (∏ i : Fin n, (Nat.choose (y i + r - 1) (r - 1) : ℝ)) * √(r : ℝ)) *
        (θ ^ ((r : ℝ) * (n : ℝ) + α - 1) *
          (1 - θ) ^ (((∑ i : Fin n, y i : ℕ) : ℝ) + β - 1)) := by
  rw [nbSampleLik_eq hr y θ, ← Real.rpow_natCast θ (r * n),
    ← Real.rpow_natCast (1 - θ) (∑ i : Fin n, y i),
    show θ ^ ((r : ℝ) * (n : ℝ) + α - 1) = θ ^ ((r * n : ℕ) : ℝ) * θ ^ (α - 1) by
      rw [← Real.rpow_add hθ.1, Nat.cast_mul]; congr 1; ring,
    show (1 - θ) ^ (((∑ i : Fin n, y i : ℕ) : ℝ) + β - 1) =
      (1 - θ) ^ ((∑ i : Fin n, y i : ℕ) : ℝ) * (1 - θ) ^ (β - 1) by
        rw [← Real.rpow_add (sub_pos.mpr hθ.2)]; congr 1; ring]; ring

private lemma nbBetaMarginal_eq {r n : ℕ} (hr : 1 ≤ r) (c₁ α β : ℝ) (y : Fin n → ℕ)
    (ha : 0 < (r : ℝ) * (n : ℝ) + α) (hb : 0 < ((∑ i : Fin n, y i : ℕ) : ℝ) + β) :
    ∫ θ in Ioo (0 : ℝ) 1, nbSampleLik r y θ * (c₁ * √(r : ℝ) * θ ^ (α - 1) * (1 - θ) ^ (β - 1)) =
      c₁ * (∏ i : Fin n, (Nat.choose (y i + r - 1) (r - 1) : ℝ)) * √(r : ℝ) *
        Real.Gamma ((r : ℝ) * (n : ℝ) + α) * Real.Gamma (((∑ i : Fin n, y i : ℕ) : ℝ) + β) /
        Real.Gamma (((r : ℝ) * (n : ℝ) + α) + (((∑ i : Fin n, y i : ℕ) : ℝ) + β)) := by
  rw [setIntegral_congr_fun measurableSet_Ioo (fun _ h ↦ nbBetaIntegrand_eq_on_Ioo hr c₁ α β y h),
    integral_const_mul, betaIntegral_Ioo ha hb]; ring

private lemma prod_choose_mul_fact {r n : ℕ} (hr : 1 ≤ r) (y : Fin n → ℕ) :
    (∏ i : Fin n, (Nat.choose (y i + r - 1) (r - 1) : ℝ)) * (∏ i : Fin n, ((y i)! : ℝ)) =
      ∏ i : Fin n, (((y i + r - 1)! : ℝ) / ((r - 1)! : ℝ)) := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ choose_mul_factorial_eq_div hr (y i)

/-! #### Paper's Stated Prior $\pi_1(\theta) = c_1 r^{1/2}\theta^{-1/2}(1-\theta)^{-1}$ -/

/-- Prior density $\pi_1(\theta) = c_1 r^{1/2} \theta^{-1/2} (1 - \theta)^{-1}$ induced by the
inverted-exponent Fisher information formula for $\mathrm{NB}(r, \theta)$. -/
def nbStatedPrior (r : ℕ) (c₁ θ : ℝ) : ℝ := c₁ * √(r : ℝ) * θ ^ (-(1 : ℝ) / 2) * (1 - θ)⁻¹

/-- Marginal density of $\mathrm{NB}(r, \theta)$ under `nbStatedPrior`. -/
def nbStatedMarginal (r : ℕ) {n : ℕ} (c₁ : ℝ) (y : Fin n → ℕ) : ℝ :=
  marginal (volume.restrict (Ioo (0 : ℝ) 1)) (nbSampleLik r) (nbStatedPrior r c₁) y

/-- Exact Beta marginal of $\mathrm{NB}(r, \theta)$ under `nbStatedPrior` when $\sum y_i \ge 1$. -/
theorem nbStatedMarginal_eq {r n : ℕ} (hr : 1 ≤ r) (c₁ : ℝ) {y : Fin n → ℕ}
    (hS : 1 ≤ ∑ i : Fin n, y i) :
    nbStatedMarginal r c₁ y =
      c₁ * (∏ i : Fin n, (Nat.choose (y i + r - 1) (r - 1) : ℝ)) * √(r : ℝ) *
        Real.Gamma ((r : ℝ) * (n : ℝ) + 1 / 2) * Real.Gamma ((∑ i : Fin n, y i : ℕ) : ℝ) /
        Real.Gamma ((r : ℝ) * (n : ℝ) + ((∑ i : Fin n, y i : ℕ) : ℝ) + 1 / 2) := by
  have hb : (0 : ℝ) < ((∑ i : Fin n, y i : ℕ) : ℝ) + 0 := by
    rw [add_zero]; exact Nat.cast_pos.mpr (by omega)
  have h := nbBetaMarginal_eq hr c₁ (1 / 2) 0 y (by positivity) hb
  simp_rw [show (1 / 2 : ℝ) - 1 = -(1 : ℝ) / 2 by norm_num, zero_sub, Real.rpow_neg_one,
    add_zero] at h
  rw [show (r : ℝ) * (n : ℝ) + 1 / 2 + ((∑ i : Fin n, y i : ℕ) : ℝ) =
    (r : ℝ) * (n : ℝ) + ((∑ i : Fin n, y i : ℕ) : ℝ) + 1 / 2 by ring] at h
  exact h

/-- Divergence of the Beta integral at $y = 0$ under the stated prior. -/
theorem not_integrableOn_nbStated_zero {r : ℕ} :
    ¬ IntegrableOn (fun θ : ℝ ↦ θ ^ ((r : ℝ) - 1 / 2) * (1 - θ) ^ (-1 : ℝ)) (Ioo 0 1) volume := by
  have heq : (fun θ : ℝ ↦ θ ^ ((r : ℝ) - 1 / 2) * (1 - θ) ^ (-1 : ℝ)) =
      fun θ : ℝ ↦ θ ^ (((r : ℝ) + 1 / 2) - 1) * (1 - θ) ^ ((0 : ℝ) - 1) := by
    funext θ; congr 2 <;> ring
  rw [heq, TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff]; norm_num

/-- Under `nbStatedPrior`, the single zero observation `![0]` is not a proper training sample. -/
theorem not_isProperTrainingSample_nbStated_zero {r : ℕ} (hr : 1 ≤ r) {c₁ : ℝ} (hc₁ : c₁ ≠ 0) :
    ¬ IsProperTrainingSample (volume.restrict (Ioo (0 : ℝ) 1)) (nbSampleLik r)
        (nbStatedPrior r c₁) ![0] := by
  intro ⟨hint, _⟩; apply not_integrableOn_nbStated_zero (r := r)
  have hne : c₁ * √(r : ℝ) ≠ 0 :=
    mul_ne_zero hc₁ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
  refine IntegrableOn.congr_fun (hint.const_mul (c₁ * √(r : ℝ))⁻¹) (fun θ hθ ↦ ?_)
    measurableSet_Ioo
  have h := nbBetaIntegrand_eq_on_Ioo hr c₁ (1 / 2) 0 ![0] hθ
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, Finset.sum_singleton,
    Matrix.cons_val_zero, zero_add, Nat.choose_self, Nat.cast_one, mul_one, Nat.cast_zero,
    zero_sub, Real.rpow_neg_one] at h
  rw [show nbStatedPrior r c₁ θ = c₁ * √(r : ℝ) * θ ^ ((1 / 2 : ℝ) - 1) * (1 - θ)⁻¹ by
      rw [nbStatedPrior]; norm_num, h, inv_mul_cancel_left₀ hne, ← Real.rpow_neg_one (1 - θ)]
  congr 2; ring

/-- Bayes factor $B_{10}(\mathbf{y})$ under the stated prior. -/
def nbStatedBF10 (r : ℕ) {n : ℕ} (c₀ c₁ : ℝ) (y : Fin n → ℕ) : ℝ :=
  bayesFactor (nbStatedMarginal r c₁) (poissonMarginal c₀) y

/-- Reciprocal Bayes factor $B_{01}(\mathbf{y})$ under the stated prior. -/
def nbStatedBF01 (r : ℕ) {n : ℕ} (c₀ c₁ : ℝ) (y : Fin n → ℕ) : ℝ :=
  bayesFactor (poissonMarginal c₀) (nbStatedMarginal r c₁) y

/-- Closed-form Bayes factor $B_{10}(\mathbf{y})$ under `nbStatedPrior` when $\sum y_i \ge 1$. -/
theorem nbStatedBF10_eq {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) (c₀ c₁ : ℝ) {y : Fin n → ℕ}
    (hS : 1 ≤ ∑ i : Fin n, y i) :
    nbStatedBF10 r c₀ c₁ y =
      (c₁ / c₀) * (∏ i : Fin n, (((y i + r - 1)! : ℝ) / ((r - 1)! : ℝ))) * √(r : ℝ) *
        Real.Gamma ((r : ℝ) * (n : ℝ) + 1 / 2) * Real.Gamma ((∑ i : Fin n, y i : ℕ) : ℝ) *
        (n : ℝ) ^ (((∑ i : Fin n, y i : ℕ) : ℝ) + 1 / 2) /
        (Real.Gamma ((r : ℝ) * (n : ℝ) + ((∑ i : Fin n, y i : ℕ) : ℝ) + 1 / 2) *
          Real.Gamma (((∑ i : Fin n, y i : ℕ) : ℝ) + 1 / 2)) := by
  by_cases hc₀ : c₀ = 0
  · simp [nbStatedBF10, bayesFactor_def, poissonMarginal_eq hn, hc₀]
  · rw [nbStatedBF10, bayesFactor_def, nbStatedMarginal_eq hr c₁ hS, poissonMarginal_eq hn c₀ y,
      ← prod_choose_mul_fact hr y]
    set S := ∑ i : Fin n, y i
    have hpy : (∏ i : Fin n, ((y i)! : ℝ)) ≠ 0 :=
      (Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos (y i))).ne'
    field_simp [hc₀, (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (S : ℝ) + 1 / 2)).ne',
      (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (r : ℝ) * (n : ℝ) + (S : ℝ) + 1 / 2)).ne',
      hpy, (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega : 0 < n)) _).ne']

/-- Minimal-training-sample Gamma ratio
$R_r(y) = \Gamma(r + y + 1/2)\Gamma(y + 1/2) / (\Gamma(y + r)\Gamma(y))$. -/
def nbMtsRatio (r y : ℕ) : ℝ :=
  Real.Gamma ((r : ℝ) + (y : ℝ) + 1 / 2) * Real.Gamma ((y : ℝ) + 1 / 2) /
    (Real.Gamma ((y : ℝ) + (r : ℝ)) * Real.Gamma (y : ℝ))

/-- Positivity of `nbMtsRatio r y` for `1 ≤ r` and `1 ≤ y`. -/
theorem nbMtsRatio_pos {r y : ℕ} (hr : 1 ≤ r) (hy : 1 ≤ y) : 0 < nbMtsRatio r y := by
  have hy0 : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (by omega)
  exact div_pos
    (mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos (by positivity)))
    (mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos hy0))

/-- Factorization of single-observation $B_{01}((y))$ under `nbStatedPrior` via `nbMtsRatio r y`. -/
theorem nbStatedBF01_single_eq {r y : ℕ} (hr : 1 ≤ r) (hy : 1 ≤ y) (c₀ c₁ : ℝ) :
    nbStatedBF01 r c₀ c₁ ![y] =
      (c₀ / c₁) * (((r - 1)! : ℝ) / (√(r : ℝ) * Real.Gamma ((r : ℝ) + 1 / 2))) *
        nbMtsRatio r y := by
  have hS : 1 ≤ ∑ i : Fin 1, ![y] i := by simpa using hy
  have hGyr : ((y + r - 1)! : ℝ) = Real.Gamma ((y : ℝ) + (r : ℝ)) := by
    rw [← Real.Gamma_nat_eq_factorial]; congr 1; exact_mod_cast (by omega : y + r - 1 + 1 = y + r)
  rw [nbStatedBF01, bayesFactor_def, ← inv_div, ← bayesFactor_def, ← nbStatedBF10,
    nbStatedBF10_eq hr le_rfl c₀ c₁ hS, nbMtsRatio]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, Finset.sum_singleton,
    Matrix.cons_val_zero, Nat.cast_one, mul_one, Real.one_rpow]; rw [hGyr]
  by_cases hc₁ : c₁ = 0
  · simp [hc₁]
  · have hr0 : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hy0 : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (by omega)
    field_simp [hc₁, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - 1)),
      (Real.sqrt_pos.mpr hr0).ne',
      (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (r : ℝ) + 1 / 2)).ne',
      (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (y : ℝ) + (r : ℝ))).ne',
      (Real.Gamma_pos_of_pos hy0).ne',
      (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (r : ℝ) + (y : ℝ) + 1 / 2)).ne',
      (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (y : ℝ) + 1 / 2)).ne']

/-- One-step recurrence for `nbMtsRatio r` on `y ≥ 1`. -/
theorem nbMtsRatio_succ {r y : ℕ} (hr : 1 ≤ r) (hy : 1 ≤ y) :
    nbMtsRatio r (y + 1) =
      (((r : ℝ) + (y : ℝ) + 1 / 2) / ((y : ℝ) + (r : ℝ))) *
        (((y : ℝ) + 1 / 2) / (y : ℝ)) * nbMtsRatio r y := by
  have hy0 : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr0 : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [nbMtsRatio, nbMtsRatio, Nat.cast_add, Nat.cast_one,
    show (r : ℝ) + ((y : ℝ) + 1) + 1 / 2 = ((r : ℝ) + (y : ℝ) + 1 / 2) + 1 by ring,
    show (y : ℝ) + 1 + 1 / 2 = ((y : ℝ) + 1 / 2) + 1 by ring,
    show (y : ℝ) + 1 + (r : ℝ) = ((y : ℝ) + (r : ℝ)) + 1 by ring,
    Real.Gamma_add_one (by positivity), Real.Gamma_add_one (by positivity),
    Real.Gamma_add_one (by positivity), Real.Gamma_add_one hy0.ne']
  field_simp [(by positivity : (y : ℝ) + (r : ℝ) ≠ 0), hy0.ne',
    (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (y : ℝ) + (r : ℝ))).ne',
    (Real.Gamma_pos_of_pos hy0).ne']

/-- `nbMtsRatio r` is strictly increasing on $\{y \in \mathbb{N} \mid y \ge 1\}$. -/
theorem nbMtsRatio_strictMonoOn {r : ℕ} (hr : 1 ≤ r) : StrictMonoOn (nbMtsRatio r) (Ici 1) := by
  have hstep : ∀ k : ℕ, 1 ≤ k → nbMtsRatio r k < nbMtsRatio r (k + 1) := fun k hk ↦ by
    rw [nbMtsRatio_succ hr hk]
    exact lt_mul_of_one_lt_left (nbMtsRatio_pos hr hk)
      (one_lt_mul_of_lt_of_le ((one_lt_div (by positivity)).mpr (by linarith))
        ((one_lt_div (Nat.cast_pos.mpr (by omega))).mpr (by linarith)).le)
  intro a ha b hb hab; rw [mem_Ici] at ha hb
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
  induction d with
  | zero => exact hstep a ha
  | succ d ih => exact lt_trans (ih (by omega) (by omega)) (hstep (a + d + 1) (by omega))

/-- For `1 ≤ r` and `1 ≤ y`, the minimal-training-sample Gamma ratio satisfies $1 < R_r(y)$. -/
theorem one_lt_nbMtsRatio {r y : ℕ} (hr : 1 ≤ r) (hy : 1 ≤ y) : 1 < nbMtsRatio r y := by
  have hbase : 1 < nbMtsRatio r 1 := by
    rw [nbMtsRatio, Nat.cast_one, Real.Gamma_one, mul_one,
      show (1 : ℝ) + (r : ℝ) = (r : ℝ) + 1 by ring, Real.Gamma_nat_eq_factorial,
      show (r : ℝ) + 1 + 1 / 2 = (r : ℝ) + 3 / 2 by ring,
      show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, Gamma_three_halves,
      show Real.Gamma ((r : ℝ) + 3 / 2) * (√Real.pi / 2) / (r ! : ℝ) =
        gammaShiftDivFact r * (√Real.pi / 2) by rw [gammaShiftDivFact]; ring]
    have hg1 : gammaShiftDivFact 1 = 3 * √Real.pi / 4 := by
      rw [gammaShiftDivFact_succ, gammaShiftDivFact_zero, Nat.cast_zero]; ring
    have hmul := mul_le_mul_of_nonneg_right (hg1 ▸ gammaShiftDivFact_strictMono.monotone hr)
      (show (0 : ℝ) ≤ √Real.pi / 2 by positivity)
    nlinarith [Real.mul_self_sqrt Real.pi_pos.le, Real.pi_gt_three]
  rcases hy.eq_or_lt with rfl | hlt
  · exact hbase
  · exact lt_trans hbase (nbMtsRatio_strictMonoOn hr (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy) hlt)

/-- Quadratic growth bound $y \le R_r(y)^2$ for all `1 ≤ r` and `1 ≤ y`. -/
theorem le_nbMtsRatio_sq {r y : ℕ} (hr : 1 ≤ r) (hy : 1 ≤ y) :
    (y : ℝ) ≤ (nbMtsRatio r y) ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hy
  induction k with
  | zero => rw [add_zero, Nat.cast_one]; nlinarith [one_lt_nbMtsRatio hr le_rfl]
  | succ k ih =>
    have hk1 : 1 ≤ 1 + k := by omega
    have hm : (0 : ℝ) < ((1 + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep : (((1 + k : ℕ) : ℝ) + 1 / 2) / ((1 + k : ℕ) : ℝ) * nbMtsRatio r (1 + k) ≤
        nbMtsRatio r (1 + k + 1) := by
      rw [nbMtsRatio_succ hr hk1]
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (by positivity) ((one_le_div (by positivity)).mpr (by linarith)))
        (nbMtsRatio_pos hr hk1).le
    have hsq := pow_le_pow_left₀ (mul_nonneg (by positivity) (nbMtsRatio_pos hr hk1).le) hstep 2
    rw [mul_pow] at hsq
    have halg : ((1 + k + 1 : ℕ) : ℝ) ≤
        ((((1 + k : ℕ) : ℝ) + 1 / 2) / ((1 + k : ℕ) : ℝ)) ^ 2 * ((1 + k : ℕ) : ℝ) := by
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hm)]; push_cast; nlinarith
    rw [← add_assoc]
    exact le_trans halg (le_trans (mul_le_mul_of_nonneg_left (ih (by omega)) (sq_nonneg _)) hsq)

private lemma exists_lt_nbMtsRatio {r : ℕ} (hr : 1 ≤ r) (M : ℝ) :
    ∃ y ∈ Ici (1 : ℕ), M < nbMtsRatio r y := by
  set y : ℕ := max 1 (Nat.ceil ((max M 0 + 1) ^ 2))
  have hy1 : 1 ≤ y := le_max_left _ _
  have hsq : (max M 0 + 1) ^ 2 ≤ (nbMtsRatio r y) ^ 2 :=
    le_trans (le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right _ _)))
      (le_nbMtsRatio_sq hr hy1)
  exact ⟨y, mem_Ici.mpr hy1,
    by nlinarith [le_max_left M 0, le_max_right M 0, nbMtsRatio_pos hr hy1]⟩

/-- `nbMtsRatio r` is unbounded above on $\{y : y \ge 1\}$. -/
theorem not_bddAbove_nbMtsRatio {r : ℕ} (hr : 1 ≤ r) : ¬ BddAbove (nbMtsRatio r '' Ici 1) := by
  rintro ⟨B, hB⟩; obtain ⟨y, hy, hlt⟩ := exists_lt_nbMtsRatio hr B; linarith [hB ⟨y, hy, rfl⟩]

/-- The infimum of $R_r(y)^{-1}$ over proper training samples $y \ge 1$ is $0$. -/
theorem sInf_inv_nbMtsRatio {r : ℕ} (hr : 1 ≤ r) :
    sInf ((fun y : ℕ ↦ (nbMtsRatio r y)⁻¹) '' Ici 1) = 0 :=
  sInf_inv_eq_zero_of_unbounded ⟨1, mem_Ici.mpr le_rfl⟩
    (fun _ hy ↦ nbMtsRatio_pos hr (mem_Ici.mp hy)) (exists_lt_nbMtsRatio hr)

/-- On `y = ![1, 2]` with `r = 1`, evaluating at $y_{(1)} = 1$ yields $R_1(1)^{-1} = 8/(3\pi)$,
strictly larger than both $R_1(2)^{-1} = 64/(45\pi)$ at $y_{(n)} = 2$ and the AIBF harmonic
factor. -/
theorem nbStated_empLower_erratum_counterexample :
    let y : Fin 2 → ℕ := ![1, 2]
    nbMtsRatio 1 (y 0) = 3 * Real.pi / 8 ∧
      nbMtsRatio 1 (y 1) = 45 * Real.pi / 64 ∧
      (nbMtsRatio 1 (y 1))⁻¹ < (nbMtsRatio 1 (y 0))⁻¹ ∧
      ((1 / 2 : ℝ) * (nbMtsRatio 1 (y 0) + nbMtsRatio 1 (y 1)))⁻¹ < (nbMtsRatio 1 (y 0))⁻¹ := by
  dsimp only; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hR1 : nbMtsRatio 1 1 = 3 * Real.pi / 8 := by
    rw [nbMtsRatio, Nat.cast_one, show (1 : ℝ) + 1 + 1 / 2 = 5 / 2 by norm_num,
      show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num,
      Real.Gamma_two, Real.Gamma_one, mul_one, div_one, Gamma_five_halves, Gamma_three_halves]
    nlinarith [Real.mul_self_sqrt Real.pi_pos.le]
  have hR2 : nbMtsRatio 1 2 = 45 * Real.pi / 64 := by
    rw [nbMtsRatio, Nat.cast_one, Nat.cast_ofNat,
      show (1 : ℝ) + 2 + 1 / 2 = 7 / 2 by norm_num,
      show (2 : ℝ) + 1 / 2 = 5 / 2 by norm_num,
      show (2 : ℝ) + 1 = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial,
      Real.Gamma_two, Gamma_seven_halves, Gamma_five_halves]
    norm_num; nlinarith [Real.mul_self_sqrt Real.pi_pos.le]
  have hlt : nbMtsRatio 1 1 < nbMtsRatio 1 2 := by rw [hR1, hR2]; linarith [Real.pi_pos]
  exact ⟨hR1, hR2, inv_strictAnti₀ (by rw [hR1]; positivity) hlt,
    inv_strictAnti₀ (by rw [hR1]; positivity) (by linarith)⟩

/-- Over proper positive samples $y \ge 1$, the infimum of $R_r(y)^{-1}$ is $0$, differing from
the positive constant $\Gamma(r) / \Gamma(1/2)$. -/
theorem nbStated_theoLower_erratum_counterexample {r : ℕ} (hr : 1 ≤ r) :
    sInf ((fun y : ℕ ↦ (nbMtsRatio r y)⁻¹) '' Ici 1) = 0 ∧
      0 < Real.Gamma (r : ℝ) / Real.Gamma (1 / 2 : ℝ) ∧
      sInf ((fun y : ℕ ↦ (nbMtsRatio r y)⁻¹) '' Ici 1) ≠
        Real.Gamma (r : ℝ) / Real.Gamma (1 / 2 : ℝ) := by
  have hpos : 0 < Real.Gamma (r : ℝ) / Real.Gamma (1 / 2 : ℝ) :=
    div_pos (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by omega)))
      (Real.Gamma_pos_of_pos (by norm_num))
  rw [sInf_inv_nbMtsRatio hr]; exact ⟨rfl, hpos, hpos.ne⟩

/-- Sample-polymorphic Negative Binomial marginal under `nbStatedPrior` on `NatSample`. -/
def nbStatedMarginalS (r : ℕ) (c₁ : ℝ) (s : NatSample) : ℝ := nbStatedMarginal r c₁ s.2

/-- Empirical IBF upper bound for Negative Binomial vs. Poisson under `nbStatedPrior` on positive
samples (`∀ i, 1 ≤ y i`), attained at the sample maximum $y_{(n)} = \max_i y_i$. -/
theorem nbStatedEmpIbfUpperBound_eq {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) {c₀ c₁ : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) {y : Fin n → ℕ} (hy : ∀ i, 1 ≤ y i) :
    let hT : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    empIbfUpperBound (poissonMarginalS c₀) (nbStatedMarginalS r c₁) Finset.univ hT
        (fun i ↦ singleNatSample (y i)) ⟨n, y⟩ =
      nbStatedBF10 r 1 1 y *
        (((r - 1)! : ℝ) / (√(r : ℝ) * Real.Gamma ((r : ℝ) + 1 / 2))) *
        nbMtsRatio r (Finset.univ.sup' hT y) := by
  intro hT
  have hS : 1 ≤ ∑ i : Fin n, y i :=
    le_trans (hy ⟨0, by omega⟩) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _))
  rw [empIbfUpperBound_def]
  change nbStatedBF10 r c₀ c₁ y * Finset.univ.sup' hT (fun i ↦ nbStatedBF01 r c₀ c₁ ![y i]) = _
  have hsup : Finset.univ.sup' hT (fun i ↦ nbStatedBF01 r c₀ c₁ ![y i]) =
      nbStatedBF01 r c₀ c₁ ![Finset.univ.sup' hT y] := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · rw [nbStatedBF01_single_eq hr (hy i), nbStatedBF01_single_eq hr
        (le_trans (hy i) (Finset.le_sup' y (Finset.mem_univ i)))]
      have hC : 0 ≤ (c₀ / c₁) * (((r - 1)! : ℝ) / (√(r : ℝ) * Real.Gamma ((r : ℝ) + 1 / 2))) := by
        have : (0 : ℝ) < ((r - 1)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (r - 1))
        have := Real.Gamma_pos_of_pos (show (0 : ℝ) < (r : ℝ) + 1 / 2 by positivity); positivity
      exact mul_le_mul_of_nonneg_left
        ((nbMtsRatio_strictMonoOn hr).monotoneOn (mem_Ici.mpr (hy i))
          (mem_Ici.mpr (le_trans (hy i) (Finset.le_sup' y (Finset.mem_univ i))))
          (Finset.le_sup' y (Finset.mem_univ i))) hC
    · obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup' hT y
      exact hmax ▸ Finset.le_sup' (f := fun i ↦ nbStatedBF01 r c₀ c₁ ![y i]) hi₀
  rw [hsup, nbStatedBF01_single_eq hr (le_trans (hy ⟨0, by omega⟩)
      (Finset.le_sup' y (Finset.mem_univ _))), nbStatedBF10_eq hr hn c₀ c₁ hS,
    nbStatedBF10_eq hr hn 1 1 hS]
  field_simp [hc₀.ne', hc₁.ne']

/-- Repaired empirical IBF lower bound for Negative Binomial vs. Poisson under `nbStatedPrior` on
positive samples (`∀ i, 1 ≤ y i`), attained at the sample maximum $y_{(n)} = \max_i y_i$. -/
theorem nbStatedEmpIbfLowerBound_eq {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) {c₀ c₁ : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) {y : Fin n → ℕ} (hy : ∀ i, 1 ≤ y i) :
    let hT : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    empIbfLowerBound (poissonMarginalS c₀) (nbStatedMarginalS r c₁) Finset.univ hT
        (fun i ↦ singleNatSample (y i)) ⟨n, y⟩ =
      nbStatedBF01 r 1 1 y *
        ((√(r : ℝ) * Real.Gamma ((r : ℝ) + 1 / 2)) / ((r - 1)! : ℝ)) *
        (nbMtsRatio r (Finset.univ.sup' hT y))⁻¹ := by
  intro hT
  have hpos : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      0 < bayesFactor (poissonMarginalS c₀) (nbStatedMarginalS r c₁) (singleNatSample (y i)) :=
    fun i _ ↦ by
      change 0 < nbStatedBF01 r c₀ c₁ ![y i]; rw [nbStatedBF01_single_eq hr (hy i)]
      have : (0 : ℝ) < ((r - 1)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (r - 1))
      have := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < r))
      have := Real.Gamma_pos_of_pos (show (0 : ℝ) < (r : ℝ) + 1 / 2 by positivity)
      have := nbMtsRatio_pos hr (hy i); positivity
  rw [empIbfLowerBound_eq_inv_empIbfUpperBound hT hpos,
    nbStatedEmpIbfUpperBound_eq hr hn hc₀ hc₁ hy, mul_inv, mul_inv, inv_div,
    nbStatedBF01, nbStatedBF10, bayesFactor_def, bayesFactor_def, inv_div]

/-! #### Repaired True Jeffreys Prior -/

/-- True Jeffreys prior $\pi_1^{J,\mathrm{true}}(\theta) = c_1 r^{1/2}\theta^{-1}(1-\theta)^{-1/2}$
from `nb_fisherInfo_eq`. -/
def nbTrueJeffreysPrior (r : ℕ) (c₁ θ : ℝ) : ℝ :=
  c₁ * √(r : ℝ) * θ⁻¹ * (1 - θ) ^ (-(1 : ℝ) / 2)

/-- Marginal under the true Jeffreys prior for $\mathrm{NB}(r, \theta)$. -/
def nbTrueMarginal (r : ℕ) {n : ℕ} (c₁ : ℝ) (y : Fin n → ℕ) : ℝ :=
  marginal (volume.restrict (Ioo (0 : ℝ) 1)) (nbSampleLik r) (nbTrueJeffreysPrior r c₁) y

/-- Exact Beta marginal under the true Jeffreys prior for ALL samples (including $\sum y_i = 0$). -/
theorem nbTrueMarginal_eq {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) (c₁ : ℝ) (y : Fin n → ℕ) :
    nbTrueMarginal r c₁ y =
      c₁ * (∏ i : Fin n, (Nat.choose (y i + r - 1) (r - 1) : ℝ)) * √(r : ℝ) *
        Real.Gamma ((r : ℝ) * (n : ℝ)) * Real.Gamma (((∑ i : Fin n, y i : ℕ) : ℝ) + 1 / 2) /
        Real.Gamma ((r : ℝ) * (n : ℝ) + ((∑ i : Fin n, y i : ℕ) : ℝ) + 1 / 2) := by
  have ha : (0 : ℝ) < (r : ℝ) * (n : ℝ) + 0 := by
    rw [add_zero]; exact mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  have h := nbBetaMarginal_eq hr c₁ 0 (1 / 2) y ha (by positivity)
  simp_rw [zero_sub, Real.rpow_neg_one, show (1 / 2 : ℝ) - 1 = -(1 : ℝ) / 2 by norm_num,
    add_zero] at h
  rw [← add_assoc] at h
  exact h

/-- At `r = 1`, the repaired Negative Binomial marginal reduces identically to the Geometric
marginal under its Jeffreys prior. -/
theorem nbTrueMarginal_one_eq_geometricMarginal {n : ℕ} (hn : 1 ≤ n) (c₁ : ℝ) (y : Fin n → ℕ) :
    nbTrueMarginal 1 c₁ y = geometricMarginal c₁ y := by
  rw [nbTrueMarginal_eq le_rfl hn c₁ y, geometricMarginal_eq hn c₁ y]; simp

/-- Under the true Jeffreys prior, EVERY sample of size `n ≥ 1` (including `![0]`) is proper. -/
theorem isProperTrainingSample_nbTrue {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) {c₁ : ℝ}
    (hc₁ : 0 < c₁) (y : Fin n → ℕ) :
    IsProperTrainingSample (volume.restrict (Ioo (0 : ℝ) 1))
      (nbSampleLik r) (nbTrueJeffreysPrior r c₁) y := by
  have ha : (0 : ℝ) < (r : ℝ) * (n : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  have hb : (0 : ℝ) < ((∑ i : Fin n, y i : ℕ) : ℝ) + 1 / 2 := by positivity
  refine ⟨IntegrableOn.congr_fun
    ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨ha, hb⟩).const_mul
      (c₁ * (∏ i : Fin n, (Nat.choose (y i + r - 1) (r - 1) : ℝ)) * √(r : ℝ)))
    (fun θ hθ ↦ by
      have h := nbBetaIntegrand_eq_on_Ioo hr c₁ 0 (1 / 2) y hθ
      rw [zero_sub, Real.rpow_neg_one, show (1 / 2 : ℝ) - 1 = -(1 : ℝ) / 2 by norm_num,
        add_zero] at h; exact h.symm) measurableSet_Ioo, ?_⟩
  change 0 < nbTrueMarginal r c₁ y; rw [nbTrueMarginal_eq hr hn c₁ y]
  exact div_pos (mul_pos (mul_pos (mul_pos (mul_pos hc₁
      (Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.choose_pos (by omega))))
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))))
    (Real.Gamma_pos_of_pos ha)) (Real.Gamma_pos_of_pos hb)) (Real.Gamma_pos_of_pos (by linarith))

/-- Repaired Bayes factor $B_{10}^{\mathrm{true}}(\mathbf{y})$ under the true Jeffreys prior. -/
def nbTrueBF10 (r : ℕ) {n : ℕ} (c₀ c₁ : ℝ) (y : Fin n → ℕ) : ℝ :=
  bayesFactor (nbTrueMarginal r c₁) (poissonMarginal c₀) y

/-- Repaired reciprocal Bayes factor $B_{01}^{\mathrm{true}}(\mathbf{y})$. -/
def nbTrueBF01 (r : ℕ) {n : ℕ} (c₀ c₁ : ℝ) (y : Fin n → ℕ) : ℝ :=
  bayesFactor (poissonMarginal c₀) (nbTrueMarginal r c₁) y

/-- Exact full Bayes factor under the true Jeffreys prior ($\Gamma(S + 1/2)$ cancels). -/
theorem nbTrueBF10_eq {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) (c₀ c₁ : ℝ) (y : Fin n → ℕ) :
    nbTrueBF10 r c₀ c₁ y =
      (c₁ / c₀) * (∏ i : Fin n, (((y i + r - 1)! : ℝ) / ((r - 1)! : ℝ))) * √(r : ℝ) *
        Real.Gamma ((r : ℝ) * (n : ℝ)) * (n : ℝ) ^ (((∑ i : Fin n, y i : ℕ) : ℝ) + 1 / 2) /
        Real.Gamma ((r : ℝ) * (n : ℝ) + ((∑ i : Fin n, y i : ℕ) : ℝ) + 1 / 2) := by
  by_cases hc₀ : c₀ = 0
  · simp [nbTrueBF10, bayesFactor_def, poissonMarginal_eq hn, hc₀]
  · rw [nbTrueBF10, bayesFactor_def, nbTrueMarginal_eq hr hn c₁ y, poissonMarginal_eq hn c₀ y,
      ← prod_choose_mul_fact hr y]
    set S := ∑ i : Fin n, y i
    have hpy : (∏ i : Fin n, ((y i)! : ℝ)) ≠ 0 :=
      (Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos (y i))).ne'
    field_simp [hc₀, (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (S : ℝ) + 1 / 2)).ne',
      (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (r : ℝ) * (n : ℝ) + (S : ℝ) + 1 / 2)).ne',
      hpy, (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega : 0 < n)) _).ne']

/-- Exact $n = 1$ Bayes factor under the true Jeffreys prior for ALL $y \in \mathbb{N}$. -/
theorem nbTrueBF10_single_eq {r : ℕ} (hr : 1 ≤ r) (c₀ c₁ : ℝ) (y : ℕ) :
    nbTrueBF10 r c₀ c₁ ![y] =
      (c₁ / c₀) * √(r : ℝ) * ((y + r - 1)! : ℝ) / Real.Gamma ((r : ℝ) + (y : ℝ) + 1 / 2) := by
  rw [nbTrueBF10_eq hr le_rfl c₀ c₁ ![y]]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, Finset.sum_singleton,
    Matrix.cons_val_zero, Nat.cast_one, mul_one, Real.one_rpow]
  have hGr : Real.Gamma (r : ℝ) = ((r - 1)! : ℝ) := by
    rw [← Real.Gamma_nat_eq_factorial]; congr 1; exact_mod_cast (show r = (r - 1) + 1 by omega)
  rw [hGr]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - 1))]

private lemma nbTrueBF10_single_inv_gamma {r : ℕ} (hr : 1 ≤ r) (c₀ c₁ : ℝ) (y : ℕ) :
    nbTrueBF10 r c₀ c₁ ![y] = (c₁ / c₀) * √(r : ℝ) * (gammaShiftDivFact (y + r - 1))⁻¹ := by
  rw [nbTrueBF10_single_eq hr c₀ c₁ y, gammaShiftDivFact, inv_div]
  have hnat : ((y + r - 1 : ℕ) : ℝ) + 1 = (y : ℝ) + (r : ℝ) := by
    exact_mod_cast (show y + r - 1 + 1 = y + r by omega)
  rw [show ((y + r - 1 : ℕ) : ℝ) + 3 / 2 = (r : ℝ) + (y : ℝ) + 1 / 2 by linarith]; ring

/-- $y \mapsto B_{10}^{\mathrm{true}}((y))$ is strictly decreasing on $\mathbb{N}$. -/
theorem nbTrueBF10_single_strictAnti {r : ℕ} (hr : 1 ≤ r) {c₀ c₁ : ℝ} (hc₀ : 0 < c₀)
    (hc₁ : 0 < c₁) : StrictAnti (fun y : ℕ ↦ nbTrueBF10 r c₀ c₁ ![y]) := fun a b hab ↦ by
  dsimp only; rw [nbTrueBF10_single_inv_gamma hr c₀ c₁ a, nbTrueBF10_single_inv_gamma hr c₀ c₁ b]
  have hsr : 0 < √(r : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  exact mul_lt_mul_of_pos_left
    (inv_strictAnti₀ (gammaShiftDivFact_pos _) (gammaShiftDivFact_strictMono (by omega)))
    (mul_pos (div_pos hc₁ hc₀) hsr)

/-- Exact theoretical supremum of $B_{10}^{\mathrm{true}}((y))$ over $\mathbb{N}$, attained at
$y = 0$. -/
theorem sSup_nbTrueBF10_single {r : ℕ} (hr : 1 ≤ r) {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    sSup ((fun y : ℕ ↦ nbTrueBF10 r c₀ c₁ ![y]) '' Set.univ) =
      (c₁ / c₀) * √(r : ℝ) * ((r - 1)! : ℝ) / Real.Gamma ((r : ℝ) + 1 / 2) := by
  rw [sSup_antitone_nat (nbTrueBF10_single_strictAnti hr hc₀ hc₁).antitone,
    nbTrueBF10_single_eq hr c₀ c₁ 0, zero_add, Nat.cast_zero, add_zero]

/-- Sample-polymorphic Negative Binomial marginal (true Jeffreys prior) on `NatSample`. -/
def nbTrueMarginalS (r : ℕ) (c₁ : ℝ) (s : NatSample) : ℝ := nbTrueMarginal r c₁ s.2

/-- **Repaired theoretical IBF upper bound** under the true Jeffreys prior in the reversed
orientation ($\mathrm{NB}(r,\theta)$ as null vs. $\mathrm{Poisson}(\lambda)$ as alternative). -/
theorem nbTrueRevIbfUpperBound_eq {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) {c₀ c₁ : ℝ} (hc₀ : 0 < c₀)
    (hc₁ : 0 < c₁) (y : Fin n → ℕ) :
    ibfUpperBound (nbTrueMarginalS r c₁) (poissonMarginalS c₀) natTrainingDomain ⟨n, y⟩ =
      ((r - 1)! : ℝ) ^ (n + 1) *
        Real.Gamma ((r : ℝ) * (n : ℝ) + ((∑ i : Fin n, y i : ℕ) : ℝ) + 1 / 2) /
        ((∏ i : Fin n, ((y i + r - 1)! : ℝ)) * Real.Gamma ((r : ℝ) * (n : ℝ)) *
          (n : ℝ) ^ (((∑ i : Fin n, y i : ℕ) : ℝ) + 1 / 2) * Real.Gamma ((r : ℝ) + 1 / 2)) := by
  have himg : bayesFactor (nbTrueMarginalS r c₁) (poissonMarginalS c₀) '' natTrainingDomain =
      (fun k : ℕ ↦ nbTrueBF10 r c₀ c₁ ![k]) '' Set.univ := by
    ext z; simp [natTrainingDomain, singleNatSample, bayesFactor_def, nbTrueBF10,
      nbTrueMarginalS, poissonMarginalS]
  rw [ibfUpperBound_def, himg, sSup_nbTrueBF10_single hr hc₀ hc₁]
  change nbTrueBF01 r c₀ c₁ y * _ = _
  rw [nbTrueBF01, bayesFactor_def, ← inv_div, ← bayesFactor_def, ← nbTrueBF10,
    nbTrueBF10_eq hr hn c₀ c₁ y, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, pow_succ]
  set S := ∑ i : Fin n, y i
  have hr0 : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpr : (∏ i : Fin n, ((y i + r - 1)! : ℝ)) ≠ 0 :=
    (Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
  field_simp [hc₀.ne', hc₁.ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - 1)),
    (Real.sqrt_pos.mpr hr0).ne', (Real.Gamma_pos_of_pos (mul_pos hr0 hn0)).ne',
    (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (r : ℝ) + 1 / 2)).ne',
    (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (r : ℝ) * (n : ℝ) + (S : ℝ) + 1 / 2)).ne',
    hpr, (Real.rpow_pos_of_pos hn0 _).ne']

/-- **Repaired theoretical IBF lower bound** under the true Jeffreys prior in the reversed
orientation ($\mathrm{NB}(r,\theta)$ as null vs. $\mathrm{Poisson}(\lambda)$ as alternative). -/
theorem nbTrueRevIbfLowerBound_eq {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) {c₀ c₁ : ℝ} (hc₀ : 0 < c₀)
    (hc₁ : 0 < c₁) (y : Fin n → ℕ) :
    ibfLowerBound (nbTrueMarginalS r c₁) (poissonMarginalS c₀) natTrainingDomain ⟨n, y⟩ =
      ((∏ i : Fin n, ((y i + r - 1)! : ℝ)) * Real.Gamma ((r : ℝ) * (n : ℝ)) *
          (n : ℝ) ^ (((∑ i : Fin n, y i : ℕ) : ℝ) + 1 / 2) * Real.Gamma ((r : ℝ) + 1 / 2)) /
        (((r - 1)! : ℝ) ^ (n + 1) *
          Real.Gamma ((r : ℝ) * (n : ℝ) + ((∑ i : Fin n, y i : ℕ) : ℝ) + 1 / 2)) := by
  rw [ibfLowerBound_nat_eq_inv (nbTrueMarginalS r c₁) (poissonMarginalS c₀) y
      (fun k ↦ by
        change 0 < nbTrueBF10 r c₀ c₁ ![k]; rw [nbTrueBF10_single_inv_gamma hr c₀ c₁ k]
        exact mul_pos (mul_pos (div_pos hc₁ hc₀) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))))
          (inv_pos.mpr (gammaShiftDivFact_pos _)))
      (nbTrueBF10_single_strictAnti hr hc₀ hc₁).antitone,
    nbTrueRevIbfUpperBound_eq hr hn hc₀ hc₁ y, inv_div]

end NegativeBinomialVsPoisson

end Papers.arxiv_2402_06112
