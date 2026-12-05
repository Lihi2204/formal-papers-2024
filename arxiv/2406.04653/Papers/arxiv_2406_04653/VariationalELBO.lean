module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher E. Miles, Robert J. Webber,
   "Variational Markov chain mixtures with automatic component selection", arXiv:2406.04653
   (v1), https://arxiv.org/abs/2406.04653, DOI: https://doi.org/10.1007/s11222-026-10842-8.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04653.VariationalEM
public import PaperLib.Probability.Distributions.DirichletDivergence
public import TauCeti.Probability.Distributions.Dirichlet.MixedMoments

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Bayesian Marginal Likelihood, Variational ELBO, and Algorithm 3 Sign Erratum

This module formalizes the exact Bayesian marginal likelihood under `\eqref{eq:new_model}` and
the variational evidence lower bound (ELBO) in Algorithm 3 Step 6 (`\label{alg:variational}`,
`main.tex`, lines 362–373 and 436–445) of `arXiv:2406.04653v1`:
1. **Exact Bayesian marginal likelihood**: sufficient-statistic counts (`labelCount`,
   `labelInitCount`, `labelTransCount`), complete-data prior expectation
   (`bayesianCompleteDataProb`), closed-form multivariate Beta ratio
   (`bayesianCompleteDataProb_eq_mvBeta_ratio`), and marginal likelihood
   (`bayesianMarginalLikelihood`) with strict positivity.
2. **Printed vs. repaired ELBO and Dirichlet KL identities**: verbatim printed formula
   (`vemELBOPrinted`), repaired formula (`vemELBO`), and exact identities in terms of
   `ProbabilityTheory.dirichletKLDiv` and `InformationTheory.klDiv` on
   `TauCeti.Probability.dirichletMeasure`.
3. **Case-1 source erratum counterexample**: on $k = 1$, $S = \mathrm{Fin}\,2$, $N = 1$,
   $T = 0$, $Y^0_0 = 0$, $\gamma^0(0) = 1$, we prove `bayesianMarginalLikelihood Y = 1 / 2`,
   `vemELBO = -Real.log 2 = Real.log (bayesianMarginalLikelihood Y)`,
   `vemELBOPrinted = Real.log 2 - 1`, and
   `Real.log (bayesianMarginalLikelihood Y) < vemELBOPrinted`.
4. **General variational lower bound**: Dirichlet monomial variational bound
   (`dirichlet_log_mvBeta_add_div_ge`), discrete E-step optimality
   (`sum_mul_log_div_le_log_sum`, `sum_mul_log_div_eq_log_sum_of_eq_div`), and the general ELBO
   inequality `vemELBO ≤ Real.log (bayesianMarginalLikelihood Y)`
   (`vemELBO_le_log_bayesianMarginalLikelihood`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

In `main.tex` (`arXiv:2406.04653v1`, lines 438–444,
`\label{alg:variational}` Step 6), the printed ELBO adds the three logarithmic Dirichlet brackets
instead of subtracting them. Since each bracket equals $+\mathrm{D}_{\mathrm{KL}}(\mathrm{Dir}
(\hat{\bm{N}}) \Vert \mathrm{Dir}(\bm{\alpha}_0)) \ge 0$, the printed expression equals
$\sum_n \log C_n + \mathrm{D}_{\mathrm{KL}}(q(\theta) \Vert p(\theta))$ and strictly exceeds
$\log p(Y)$ on `vemELBOPrinted_gt_log_bayesianMarginalLikelihood_counterexample`. Replacing the
three `+` signs with `-` signs (`vemELBO`) restores a valid lower bound on $\log p(Y)$
(`vemELBO_le_log_bayesianMarginalLikelihood`).
-/

public section

open scoped BigOperators Matrix
open Finset MeasureTheory ProbabilityTheory TauCeti.Probability

namespace Papers.arxiv_2406_04653

/-! ### 1. Exact Bayesian Marginal Likelihood under the Dirichlet–Markov Mixture Model -/

section BayesianMarginalLikelihood
variable {ι S : Type*} {N k T : ℕ}

/-- Number of trajectories assigned to component $i$ under
$Z : \mathrm{Fin}\,N \to \mathrm{Fin}\,k$. -/
def labelCount (Z : Fin N → Fin k) (i : Fin k) : ℕ :=
  ∑ n : Fin N, if Z n = i then 1 else 0

lemma labelCount_def (Z : Fin N → Fin k) :
    labelCount Z = fun i ↦ ∑ n : Fin N, if Z n = i then 1 else 0 := by unfold labelCount; rfl

@[simp, grind =]
lemma labelCount_apply (Z : Fin N → Fin k) (i : Fin k) :
    labelCount Z i = ∑ n : Fin N, if Z n = i then 1 else 0 := by unfold labelCount; rfl

/-- Total initial-state count $\sum_{n : Z^n = i} U^n(\alpha)$ for component $i$ and $\alpha$. -/
def labelInitCount [DecidableEq S] (Y : Fin N → Fin (T + 1) → S)
    (Z : Fin N → Fin k) (i : Fin k) (α : S) : ℕ :=
  ∑ n : Fin N, if Z n = i then initCount (Y n) α else 0

lemma labelInitCount_def [DecidableEq S] (Y : Fin N → Fin (T + 1) → S) (Z : Fin N → Fin k) :
    labelInitCount Y Z = fun i α ↦ ∑ n : Fin N, if Z n = i then initCount (Y n) α else 0 := by
  unfold labelInitCount; rfl

@[simp, grind =]
lemma labelInitCount_apply [DecidableEq S] (Y : Fin N → Fin (T + 1) → S)
    (Z : Fin N → Fin k) (i : Fin k) (α : S) :
    labelInitCount Y Z i α = ∑ n : Fin N, if Z n = i then initCount (Y n) α else 0 := by
  unfold labelInitCount; rfl

/-- Total transition count $\sum_{n : Z^n = i} V^n(\alpha, \beta)$ for component $i$ and
$(\alpha, \beta) \in S \times S$. -/
def labelTransCount [DecidableEq S] (Y : Fin N → Fin (T + 1) → S)
    (Z : Fin N → Fin k) (i : Fin k) (α β : S) : ℕ :=
  ∑ n : Fin N, if Z n = i then transCount (Y n) α β else 0

lemma labelTransCount_def [DecidableEq S] (Y : Fin N → Fin (T + 1) → S) (Z : Fin N → Fin k) :
    labelTransCount Y Z =
      fun i α β ↦ ∑ n : Fin N, if Z n = i then transCount (Y n) α β else 0 := by
  unfold labelTransCount; rfl

@[simp, grind =]
lemma labelTransCount_apply [DecidableEq S] (Y : Fin N → Fin (T + 1) → S)
    (Z : Fin N → Fin k) (i : Fin k) (α β : S) :
    labelTransCount Y Z i α β = ∑ n : Fin N, if Z n = i then transCount (Y n) α β else 0 := by
  unfold labelTransCount; rfl

private lemma integral_prod_rpow_dirichletMeasure_eq_mvBeta_div [Fintype ι] [Nonempty ι]
    {a q : ι → ℝ} (ha : ∀ i, 0 < a i) (hq : ∀ i, 0 < a i + q i) :
    ∫ x, (∏ i : ι, x i ^ q i) ∂dirichletMeasure a = mvBeta (fun i ↦ a i + q i) / mvBeta a := by
  rw [integral_prod_rpow_dirichletMeasure ha hq, mvBeta_def, mvBeta_def, Finset.prod_div_distrib,
    ← Finset.sum_add_distrib]
  have h1 : Real.Gamma (∑ i : ι, a i) ≠ 0 :=
    (Real.Gamma_pos_of_pos (sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty)).ne'
  have h2 : Real.Gamma (∑ i : ι, (a i + q i)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (sum_pos (fun i _ ↦ hq i) Finset.univ_nonempty)).ne'
  have h3 : (∏ i : ι, Real.Gamma (a i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Real.Gamma_pos_of_pos (ha i)).ne'
  field_simp

/-- Closed-form ratio of multivariate Beta functions for a natural-number mixed moment of
`TauCeti.Probability.dirichletMeasure`. -/
theorem integral_prod_pow_dirichletMeasure_eq_mvBeta_div [Fintype ι] [Nonempty ι]
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) (m : ι → ℕ) :
    ∫ x, (∏ i : ι, x i ^ m i) ∂dirichletMeasure a =
      mvBeta (fun i ↦ a i + (m i : ℝ)) / mvBeta a := by
  have heq : (fun x : EuclideanSpace ℝ ι ↦ ∏ i : ι, x i ^ m i) =
      fun x ↦ ∏ i : ι, x i ^ (m i : ℝ) := by
    ext x; exact prod_congr rfl fun i _ ↦ (Real.rpow_natCast (x i) (m i)).symm
  rw [heq]
  exact integral_prod_rpow_dirichletMeasure_eq_mvBeta_div ha fun i ↦ by
    linarith [ha i, Nat.cast_nonneg (α := ℝ) (m i)]

/-- Exact complete-data probability $p(Y, Z)$ under `\eqref{eq:new_model}` (lines 362–373), defined
as the product of independent `TauCeti.Probability.dirichletMeasure` prior expectations of the
sufficient-statistic monomials. -/
noncomputable def bayesianCompleteDataProb [Fintype S] [DecidableEq S]
    (Y : Fin N → Fin (T + 1) → S) (Z : Fin N → Fin k) : ℝ :=
  (∫ μ, (∏ i : Fin k, μ i ^ labelCount Z i) ∂dirichletMeasure (vemPriorComponentAlpha k)) *
  (∏ i : Fin k, ∫ ν, (∏ α : S, ν α ^ labelInitCount Y Z i α)
    ∂dirichletMeasure (vemPriorStateAlpha S)) *
  (∏ i : Fin k, ∏ α : S, ∫ p, (∏ β : S, p β ^ labelTransCount Y Z i α β)
    ∂dirichletMeasure (vemPriorStateAlpha S))

lemma bayesianCompleteDataProb_def [Fintype S] [DecidableEq S] (Y : Fin N → Fin (T + 1) → S) :
    bayesianCompleteDataProb Y = fun Z : Fin N → Fin k ↦
      (∫ μ, (∏ i : Fin k, μ i ^ labelCount Z i) ∂dirichletMeasure (vemPriorComponentAlpha k)) *
      (∏ i : Fin k, ∫ ν, (∏ α : S, ν α ^ labelInitCount Y Z i α)
        ∂dirichletMeasure (vemPriorStateAlpha S)) *
      (∏ i : Fin k, ∏ α : S, ∫ p, (∏ β : S, p β ^ labelTransCount Y Z i α β)
        ∂dirichletMeasure (vemPriorStateAlpha S)) := by unfold bayesianCompleteDataProb; rfl

@[simp, grind =]
lemma bayesianCompleteDataProb_apply [Fintype S] [DecidableEq S]
    (Y : Fin N → Fin (T + 1) → S) (Z : Fin N → Fin k) :
    bayesianCompleteDataProb Y Z =
      (∫ μ, (∏ i : Fin k, μ i ^ labelCount Z i) ∂dirichletMeasure (vemPriorComponentAlpha k)) *
      (∏ i : Fin k, ∫ ν, (∏ α : S, ν α ^ labelInitCount Y Z i α)
        ∂dirichletMeasure (vemPriorStateAlpha S)) *
      (∏ i : Fin k, ∏ α : S, ∫ p, (∏ β : S, p β ^ labelTransCount Y Z i α β)
        ∂dirichletMeasure (vemPriorStateAlpha S)) := by unfold bayesianCompleteDataProb; rfl

/-- Closed-form evaluation of `bayesianCompleteDataProb Y Z` as a product of multivariate Beta
ratios `ProbabilityTheory.mvBeta` (`\eqref{eq:new_model}`, lines 362–373). -/
theorem bayesianCompleteDataProb_eq_mvBeta_ratio [NeZero k] [Fintype S] [DecidableEq S]
    [Nonempty S] (Y : Fin N → Fin (T + 1) → S) (Z : Fin N → Fin k) :
    bayesianCompleteDataProb Y Z =
      (mvBeta (fun i ↦ vemPriorComponentAlpha k i + (labelCount Z i : ℝ)) /
        mvBeta (vemPriorComponentAlpha k)) *
      (∏ i : Fin k, mvBeta (fun α ↦ vemPriorStateAlpha S α + (labelInitCount Y Z i α : ℝ)) /
        mvBeta (vemPriorStateAlpha S)) *
      (∏ i : Fin k, ∏ α : S,
        mvBeta (fun β ↦ vemPriorStateAlpha S β + (labelTransCount Y Z i α β : ℝ)) /
          mvBeta (vemPriorStateAlpha S)) := by
  rw [bayesianCompleteDataProb_apply,
    integral_prod_pow_dirichletMeasure_eq_mvBeta_div (vemPriorComponentAlpha_pos (k := k))]
  congr 1
  · congr 1
    exact prod_congr rfl fun i _ ↦
      integral_prod_pow_dirichletMeasure_eq_mvBeta_div (vemPriorStateAlpha_pos S) _
  · exact prod_congr rfl fun i _ ↦ prod_congr rfl fun α _ ↦
      integral_prod_pow_dirichletMeasure_eq_mvBeta_div (vemPriorStateAlpha_pos S) _

private lemma mvBeta_add_nat_div_pos [Fintype ι] [Nonempty ι]
    {b : ι → ℝ} (hb : ∀ i, 0 < b i) (m : ι → ℕ) :
    0 < mvBeta (fun i ↦ b i + (m i : ℝ)) / mvBeta b :=
  div_pos (mvBeta_pos fun i ↦ by linarith [hb i, Nat.cast_nonneg (α := ℝ) (m i)]) (mvBeta_pos hb)

/-- Every complete-data probability $p(Y, Z)$ under `\eqref{eq:new_model}` is positive. -/
theorem bayesianCompleteDataProb_pos [NeZero k] [Fintype S] [DecidableEq S] [Nonempty S]
    (Y : Fin N → Fin (T + 1) → S) (Z : Fin N → Fin k) :
    0 < bayesianCompleteDataProb Y Z := by
  rw [bayesianCompleteDataProb_eq_mvBeta_ratio]
  exact mul_pos (mul_pos (mvBeta_add_nat_div_pos (vemPriorComponentAlpha_pos (k := k)) _)
    (prod_pos fun i _ ↦ mvBeta_add_nat_div_pos (vemPriorStateAlpha_pos S) _))
    (prod_pos fun i _ ↦ prod_pos fun α _ ↦ mvBeta_add_nat_div_pos (vemPriorStateAlpha_pos S) _)

/-- Exact Bayesian marginal likelihood $p(Y) = \sum_{Z \in \{1,\dots,k\}^N} p(Y, Z)$ under
`\eqref{eq:new_model}` (lines 362–373). -/
noncomputable def bayesianMarginalLikelihood [Fintype S] [DecidableEq S]
    (Y : Fin N → Fin (T + 1) → S) : ℝ :=
  ∑ Z : Fin N → Fin k, bayesianCompleteDataProb Y Z

lemma bayesianMarginalLikelihood_def [Fintype S] [DecidableEq S] :
    bayesianMarginalLikelihood (N := N) (k := k) (T := T) (S := S) =
      fun Y ↦ ∑ Z : Fin N → Fin k, bayesianCompleteDataProb Y Z := by
  unfold bayesianMarginalLikelihood; rfl

@[simp, grind =]
lemma bayesianMarginalLikelihood_apply [Fintype S] [DecidableEq S]
    (Y : Fin N → Fin (T + 1) → S) :
    bayesianMarginalLikelihood (k := k) Y = ∑ Z : Fin N → Fin k, bayesianCompleteDataProb Y Z := by
  unfold bayesianMarginalLikelihood; rfl

/-- The exact Bayesian marginal likelihood $p(Y)$ is positive for $k \ge 1$ and nonempty $S$. -/
theorem bayesianMarginalLikelihood_pos [NeZero k] [Fintype S] [DecidableEq S] [Nonempty S]
    (Y : Fin N → Fin (T + 1) → S) : 0 < bayesianMarginalLikelihood (k := k) Y := by
  rw [bayesianMarginalLikelihood_apply]
  exact sum_pos (fun Z _ ↦ bayesianCompleteDataProb_pos Y Z) Finset.univ_nonempty

end BayesianMarginalLikelihood

/-! ### 2. Printed vs. Repaired Variational Lower Bound and Dirichlet KL Identities -/

section ELBODefinitions
variable {ι S : Type*} {N k T : ℕ}

/-- Verbatim printed variational bound formula from Algorithm 3 Step 6 (`\label{alg:variational}`,
`main.tex`, lines 438–444), with `+` signs in front of the three
logarithmic Dirichlet brackets. Each bracket equals $+\mathrm{D}_{\mathrm{KL}}(\mathrm{Dir}
(\hat{\bm{N}}) \Vert \mathrm{Dir}(\bm{\alpha}_0))$, so this formula equals
$\sum_n \log C_n + \mathrm{D}_{\mathrm{KL}}(q(\theta) \Vert p(\theta))$ and can strictly exceed
$\log p(Y)$ (`vemELBOPrinted_gt_log_bayesianMarginalLikelihood_counterexample`). -/
noncomputable def vemELBOPrinted [Fintype S] [DecidableEq S]
    (Y : Fin N → Fin (T + 1) → S)
    (N_vec : Fin k → ℝ) (N_init : Fin k → S → ℝ) (N_trans : Fin k → S → S → ℝ)
    (μHat : Fin k → ℝ) (νHat : Fin k → S → ℝ) (PHat : Fin k → Matrix S S ℝ) : ℝ :=
  emLogLikelihood μHat νHat PHat Y +
    Real.log ((mvBeta (vemPriorComponentAlpha k) / mvBeta N_vec) *
      ∏ i : Fin k, μHat i ^ (N_vec i - 1 / (k : ℝ))) +
    (∑ i : Fin k, Real.log ((mvBeta (vemPriorStateAlpha S) / mvBeta (N_init i)) *
      ∏ α : S, νHat i α ^ (N_init i α - 1))) +
    (∑ i : Fin k, ∑ α : S, Real.log ((mvBeta (vemPriorStateAlpha S) / mvBeta (N_trans i α)) *
      ∏ β : S, PHat i α β ^ (N_trans i α β - 1)))

lemma vemELBOPrinted_def [Fintype S] [DecidableEq S]
    (Y : Fin N → Fin (T + 1) → S)
    (N_vec : Fin k → ℝ) (N_init : Fin k → S → ℝ) (N_trans : Fin k → S → S → ℝ)
    (μHat : Fin k → ℝ) (νHat : Fin k → S → ℝ) (PHat : Fin k → Matrix S S ℝ) :
    vemELBOPrinted Y N_vec N_init N_trans μHat νHat PHat =
      emLogLikelihood μHat νHat PHat Y +
        Real.log ((mvBeta (vemPriorComponentAlpha k) / mvBeta N_vec) *
          ∏ i : Fin k, μHat i ^ (N_vec i - 1 / (k : ℝ))) +
        (∑ i : Fin k, Real.log ((mvBeta (vemPriorStateAlpha S) / mvBeta (N_init i)) *
          ∏ α : S, νHat i α ^ (N_init i α - 1))) +
        (∑ i : Fin k, ∑ α : S, Real.log ((mvBeta (vemPriorStateAlpha S) / mvBeta (N_trans i α)) *
          ∏ β : S, PHat i α β ^ (N_trans i α β - 1))) := by unfold vemELBOPrinted; rfl

/-- Repaired variational evidence lower bound (ELBO) $\mathcal{L}$ for Algorithm 3 Step 6
(`\label{alg:variational}`, lines 438–444), replacing the three `+` signs in front of the
Dirichlet KL brackets with `-` signs so that
$\mathcal{L} = \sum_n \log C_n - \mathrm{D}_{\mathrm{KL}}(q(\theta) \Vert p(\theta)) \le \log p(Y)$
(`vemELBO_le_log_bayesianMarginalLikelihood`). -/
noncomputable def vemELBO [Fintype S] [DecidableEq S]
    (Y : Fin N → Fin (T + 1) → S)
    (N_vec : Fin k → ℝ) (N_init : Fin k → S → ℝ) (N_trans : Fin k → S → S → ℝ)
    (μHat : Fin k → ℝ) (νHat : Fin k → S → ℝ) (PHat : Fin k → Matrix S S ℝ) : ℝ :=
  emLogLikelihood μHat νHat PHat Y -
    Real.log ((mvBeta (vemPriorComponentAlpha k) / mvBeta N_vec) *
      ∏ i : Fin k, μHat i ^ (N_vec i - 1 / (k : ℝ))) -
    (∑ i : Fin k, Real.log ((mvBeta (vemPriorStateAlpha S) / mvBeta (N_init i)) *
      ∏ α : S, νHat i α ^ (N_init i α - 1))) -
    (∑ i : Fin k, ∑ α : S, Real.log ((mvBeta (vemPriorStateAlpha S) / mvBeta (N_trans i α)) *
      ∏ β : S, PHat i α β ^ (N_trans i α β - 1)))

lemma vemELBO_def [Fintype S] [DecidableEq S]
    (Y : Fin N → Fin (T + 1) → S)
    (N_vec : Fin k → ℝ) (N_init : Fin k → S → ℝ) (N_trans : Fin k → S → S → ℝ)
    (μHat : Fin k → ℝ) (νHat : Fin k → S → ℝ) (PHat : Fin k → Matrix S S ℝ) :
    vemELBO Y N_vec N_init N_trans μHat νHat PHat =
      emLogLikelihood μHat νHat PHat Y -
        Real.log ((mvBeta (vemPriorComponentAlpha k) / mvBeta N_vec) *
          ∏ i : Fin k, μHat i ^ (N_vec i - 1 / (k : ℝ))) -
        (∑ i : Fin k, Real.log ((mvBeta (vemPriorStateAlpha S) / mvBeta (N_init i)) *
          ∏ α : S, νHat i α ^ (N_init i α - 1))) -
        (∑ i : Fin k, ∑ α : S, Real.log ((mvBeta (vemPriorStateAlpha S) / mvBeta (N_trans i α)) *
          ∏ β : S, PHat i α β ^ (N_trans i α β - 1))) := by unfold vemELBO; rfl

private lemma log_bracket_eq_dirichletKLDiv [Fintype ι] [Nonempty ι]
    {a b : ι → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    Real.log ((mvBeta b / mvBeta a) *
      ∏ i : ι, Real.exp (Real.digamma (a i) - Real.digamma (∑ j : ι, a j)) ^ (a i - b i)) =
      dirichletKLDiv a b := by
  have hB : (mvBeta b / mvBeta a) ≠ 0 := (div_pos (mvBeta_pos hb) (mvBeta_pos ha)).ne'
  have hprod :
      (∏ i : ι, Real.exp (Real.digamma (a i) - Real.digamma (∑ j : ι, a j)) ^ (a i - b i)) ≠ 0 :=
    (prod_pos fun i _ ↦ Real.rpow_pos_of_pos (Real.exp_pos _) _).ne'
  rw [Real.log_mul hB hprod,
    Real.log_prod fun i _ ↦ (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne', dirichletKLDiv_def]
  congr 1
  exact sum_congr rfl fun i _ ↦ by rw [Real.log_rpow (Real.exp_pos _), Real.log_exp]

private lemma vem_brackets_eq_dirichletKLDiv [NeZero k] [Fintype S] [Nonempty S]
    {N_vec : Fin k → ℝ} {N_init : Fin k → S → ℝ} {N_trans : Fin k → S → S → ℝ}
    (hN_vec : ∀ i, 0 < N_vec i) (hN_init : ∀ i α, 0 < N_init i α)
    (hN_trans : ∀ i α β, 0 < N_trans i α β) :
    Real.log ((mvBeta (vemPriorComponentAlpha k) / mvBeta N_vec) *
        ∏ i : Fin k, vemSubnormWeight N_vec i ^ (N_vec i - 1 / (k : ℝ))) =
      dirichletKLDiv N_vec (vemPriorComponentAlpha k) ∧
    (∀ i : Fin k, Real.log ((mvBeta (vemPriorStateAlpha S) / mvBeta (N_init i)) *
        ∏ α : S, vemSubnormInit N_init i α ^ (N_init i α - 1)) =
      dirichletKLDiv (N_init i) (vemPriorStateAlpha S)) ∧
    (∀ (i : Fin k) (α : S), Real.log ((mvBeta (vemPriorStateAlpha S) / mvBeta (N_trans i α)) *
        ∏ β : S, vemSubnormTrans N_trans i α β ^ (N_trans i α β - 1)) =
      dirichletKLDiv (N_trans i α) (vemPriorStateAlpha S)) :=
  ⟨by simpa only [vemSubnormWeight_apply, vemPriorComponentAlpha_apply] using
      log_bracket_eq_dirichletKLDiv hN_vec (vemPriorComponentAlpha_pos (k := k)),
   fun i ↦ by simpa only [vemSubnormInit_apply, vemPriorStateAlpha_apply] using
      log_bracket_eq_dirichletKLDiv (hN_init i) (vemPriorStateAlpha_pos S),
   fun i α ↦ by simpa only [vemSubnormTrans_apply, vemPriorStateAlpha_apply] using
      log_bracket_eq_dirichletKLDiv (hN_trans i α) (vemPriorStateAlpha_pos S)⟩

/-- Exact Dirichlet KL identity for the verbatim printed formula (`\label{alg:variational}`,
lines 438–444): `vemELBOPrinted` at the digamma updates equals
$\sum_n \log C_n + \mathrm{D}_{\mathrm{KL}}(q(\theta) \Vert p(\theta))$. -/
theorem vemELBOPrinted_eq_emLogLikelihood_add_dirichletKLDiv [NeZero k] [Fintype S]
    [DecidableEq S] [Nonempty S] (Y : Fin N → Fin (T + 1) → S)
    {N_vec : Fin k → ℝ} {N_init : Fin k → S → ℝ} {N_trans : Fin k → S → S → ℝ}
    (hN_vec : ∀ i, 0 < N_vec i) (hN_init : ∀ i α, 0 < N_init i α)
    (hN_trans : ∀ i α β, 0 < N_trans i α β) :
    vemELBOPrinted Y N_vec N_init N_trans (vemSubnormWeight N_vec) (vemSubnormInit N_init)
        (vemSubnormTrans N_trans) =
      emLogLikelihood (vemSubnormWeight N_vec) (vemSubnormInit N_init)
          (vemSubnormTrans N_trans) Y +
        dirichletKLDiv N_vec (vemPriorComponentAlpha k) +
        (∑ i : Fin k, dirichletKLDiv (N_init i) (vemPriorStateAlpha S)) +
        (∑ i : Fin k, ∑ α : S, dirichletKLDiv (N_trans i α) (vemPriorStateAlpha S)) := by
  obtain ⟨h1, h2, h3⟩ := vem_brackets_eq_dirichletKLDiv hN_vec hN_init hN_trans
  rw [vemELBOPrinted_def]; simp_rw [h1, h2, h3]

/-- Exact Dirichlet KL identity for the repaired ELBO (`\label{alg:variational}`, lines 438–444):
`vemELBO` at the digamma updates equals
$\sum_n \log C_n - \mathrm{D}_{\mathrm{KL}}(q(\theta) \Vert p(\theta))$. -/
theorem vemELBO_eq_emLogLikelihood_sub_dirichletKLDiv [NeZero k] [Fintype S]
    [DecidableEq S] [Nonempty S] (Y : Fin N → Fin (T + 1) → S)
    {N_vec : Fin k → ℝ} {N_init : Fin k → S → ℝ} {N_trans : Fin k → S → S → ℝ}
    (hN_vec : ∀ i, 0 < N_vec i) (hN_init : ∀ i α, 0 < N_init i α)
    (hN_trans : ∀ i α β, 0 < N_trans i α β) :
    vemELBO Y N_vec N_init N_trans (vemSubnormWeight N_vec) (vemSubnormInit N_init)
        (vemSubnormTrans N_trans) =
      emLogLikelihood (vemSubnormWeight N_vec) (vemSubnormInit N_init)
          (vemSubnormTrans N_trans) Y -
        dirichletKLDiv N_vec (vemPriorComponentAlpha k) -
        (∑ i : Fin k, dirichletKLDiv (N_init i) (vemPriorStateAlpha S)) -
        (∑ i : Fin k, ∑ α : S, dirichletKLDiv (N_trans i α) (vemPriorStateAlpha S)) := by
  obtain ⟨h1, h2, h3⟩ := vem_brackets_eq_dirichletKLDiv hN_vec hN_init hN_trans
  rw [vemELBO_def]; simp_rw [h1, h2, h3]

/-- Measure-theoretic KL bridge for `vemELBO`: expresses the repaired ELBO via
`InformationTheory.klDiv` on `TauCeti.Probability.dirichletMeasure` using
`ProbabilityTheory.toReal_klDiv_dirichletMeasure`. -/
theorem vemELBO_eq_emLogLikelihood_sub_klDiv [NeZero k] [Fintype S] [DecidableEq S] [Nonempty S]
    (Y : Fin N → Fin (T + 1) → S)
    {N_vec : Fin k → ℝ} {N_init : Fin k → S → ℝ} {N_trans : Fin k → S → S → ℝ}
    (hN_vec : ∀ i, 0 < N_vec i) (hN_init : ∀ i α, 0 < N_init i α)
    (hN_trans : ∀ i α β, 0 < N_trans i α β) :
    vemELBO Y N_vec N_init N_trans (vemSubnormWeight N_vec) (vemSubnormInit N_init)
        (vemSubnormTrans N_trans) =
      emLogLikelihood (vemSubnormWeight N_vec) (vemSubnormInit N_init)
          (vemSubnormTrans N_trans) Y -
        (InformationTheory.klDiv (dirichletMeasure N_vec)
          (dirichletMeasure (vemPriorComponentAlpha k))).toReal -
        (∑ i : Fin k, (InformationTheory.klDiv (dirichletMeasure (N_init i))
          (dirichletMeasure (vemPriorStateAlpha S))).toReal) -
        (∑ i : Fin k, ∑ α : S, (InformationTheory.klDiv (dirichletMeasure (N_trans i α))
          (dirichletMeasure (vemPriorStateAlpha S))).toReal) := by
  rw [vemELBO_eq_emLogLikelihood_sub_dirichletKLDiv Y hN_vec hN_init hN_trans,
    toReal_klDiv_dirichletMeasure hN_vec (vemPriorComponentAlpha_pos (k := k))]
  congr 1
  · congr 1
    exact sum_congr rfl fun i _ ↦
      (toReal_klDiv_dirichletMeasure (hN_init i) (vemPriorStateAlpha_pos S)).symm
  · exact sum_congr rfl fun i _ ↦ sum_congr rfl fun α _ ↦
      (toReal_klDiv_dirichletMeasure (hN_trans i α) (vemPriorStateAlpha_pos S)).symm

end ELBODefinitions

/-! ### 3. Case-1 Source Erratum Counterexample for Algorithm 3 Step 6 -/

section ErratumCounterexample

private lemma mvBeta_fin2_one_one : mvBeta (vemPriorStateAlpha (Fin 2)) = 1 := by
  rw [mvBeta_def, Fin.prod_univ_two, Fin.sum_univ_two]
  simp only [vemPriorStateAlpha_apply]
  norm_num [Real.Gamma_one, Real.Gamma_add_one one_ne_zero]

private lemma mvBeta_fin2_two_one : mvBeta (![(2 : ℝ), 1] : Fin 2 → ℝ) = 1 / 2 := by
  rw [mvBeta_def, Fin.prod_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hG2 : Real.Gamma (2 : ℝ) = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, one_mul]
  have hG3 : Real.Gamma (3 : ℝ) = 2 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG2, mul_one]
  norm_num [Real.Gamma_one, hG2, hG3]

/-- **Case-1 source erratum counterexample** (`\label{alg:variational}`, lines 438–444): on
$k = 1$, $S = \mathrm{Fin}\,2$, $N = 1$, $T = 0$, $Y^0_0 = 0$, and $\gamma^0(0) = 1$, we have
$p(Y) = 1 / 2$, $\log p(Y) = -\log 2 = \mathcal{L}_{\mathrm{repaired}}$, while the verbatim
printed formula gives $\mathcal{L}_{\mathrm{printed}} = \log 2 - 1 > -\log 2 = \log p(Y)$. -/
theorem vemELBOPrinted_gt_log_bayesianMarginalLikelihood_counterexample :
    let Y : Fin 1 → Fin 1 → Fin 2 := fun _ _ ↦ 0
    let γ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let N_vec := vemComponentDirichlet γ
    let N_init := vemInitDirichlet Y γ
    let N_trans := vemTransDirichlet Y γ
    let μHat := vemSubnormWeight N_vec
    let νHat := vemSubnormInit N_init
    let PHat := vemSubnormTrans N_trans
    bayesianMarginalLikelihood (k := 1) Y = 1 / 2 ∧
      Real.log (bayesianMarginalLikelihood (k := 1) Y) = -Real.log 2 ∧
      vemELBO Y N_vec N_init N_trans μHat νHat PHat = -Real.log 2 ∧
      vemELBOPrinted Y N_vec N_init N_trans μHat νHat PHat = Real.log 2 - 1 ∧
      Real.log (bayesianMarginalLikelihood (k := 1) Y) <
        vemELBOPrinted Y N_vec N_init N_trans μHat νHat PHat := by
  intro Y γ N_vec N_init N_trans μHat νHat PHat
  have hγ : ∀ (n : Fin 1) (i : Fin 1), 0 ≤ γ n i := fun _ _ ↦ zero_le_one
  have hNv : ∀ i : Fin 1, 0 < N_vec i := fun i ↦ vemComponentDirichlet_pos (fun n ↦ hγ n i)
  have hNi : ∀ (i : Fin 1) (α : Fin 2), 0 < N_init i α :=
    fun i α ↦ vemInitDirichlet_pos Y (fun n ↦ hγ n i) α
  have hNt : ∀ (i : Fin 1) (α β : Fin 2), 0 < N_trans i α β :=
    fun i α β ↦ vemTransDirichlet_pos Y (fun n ↦ hγ n i) α β
  have hNi_eq : N_init 0 = (![(2 : ℝ), 1] : Fin 2 → ℝ) := by
    ext α; fin_cases α <;>
      simp [N_init, Y, γ, vemInitDirichlet_apply, initCount_apply]; norm_num
  have hNt_eq : ∀ α : Fin 2, N_trans 0 α = vemPriorStateAlpha (Fin 2) := fun α ↦ by
    ext β
    simp [N_trans, Y, γ, vemTransDirichlet_apply, transCount_apply, vemPriorStateAlpha_apply]
  have hdig : Real.digamma 2 - Real.digamma 3 = -(1 / 2 : ℝ) := by
    have h := Real.digamma_apply_add_one (x := (2 : ℝ)) fun m ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) m]
    norm_num at h; linarith
  have hKLc : dirichletKLDiv N_vec (vemPriorComponentAlpha 1) = 0 :=
    dirichletKLDiv_of_subsingleton hNv (vemPriorComponentAlpha_pos (k := 1))
  have hKLi : dirichletKLDiv (N_init 0) (vemPriorStateAlpha (Fin 2)) = Real.log 2 - 1 / 2 := by
    rw [hNi_eq, dirichletKLDiv_def, mvBeta_fin2_one_one, mvBeta_fin2_two_one,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vemPriorStateAlpha_apply]
    rw [show (2 : ℝ) + 1 = 3 by norm_num]; norm_num [hdig]; ring
  have hKLt : ∀ α : Fin 2, dirichletKLDiv (N_trans 0 α) (vemPriorStateAlpha (Fin 2)) = 0 :=
    fun α ↦ by rw [hNt_eq α, dirichletKLDiv_self]
  have hem : emLogLikelihood μHat νHat PHat Y = -(1 / 2 : ℝ) := by
    rw [emLogLikelihood_def, Fin.sum_univ_one, emResponsibilityNorm_apply, Fin.sum_univ_one,
      emUnnormResponsibility_apply, Fin.prod_univ_two]
    have hμ0 : μHat 0 = 1 := by simp [μHat, vemSubnormWeight_apply]
    have hν0 : νHat 0 0 = Real.exp (-(1 / 2 : ℝ)) := by
      rw [show νHat 0 0 = vemSubnormInit N_init 0 0 from rfl, vemSubnormInit_apply,
        Fin.sum_univ_two, hNi_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show (2 : ℝ) + 1 = 3 by norm_num, hdig]
    simp [hμ0, hν0, Y, initCount_apply, Real.log_exp]
  have hmarg : bayesianMarginalLikelihood (k := 1) Y = 1 / 2 := by
    rw [bayesianMarginalLikelihood_apply]
    have huniq : (Finset.univ : Finset (Fin 1 → Fin 1)) = {fun _ ↦ 0} := by
      ext Z; simp only [mem_univ, mem_singleton, true_iff]; ext n
      exact congrArg Fin.val (Fin.eq_zero (Z n))
    rw [huniq, sum_singleton, bayesianCompleteDataProb_eq_mvBeta_ratio,
      Fin.prod_univ_one, Fin.prod_univ_one]
    have hcomp : mvBeta (fun i : Fin 1 ↦ vemPriorComponentAlpha 1 i +
        (labelCount (fun _ : Fin 1 ↦ (0 : Fin 1)) i : ℝ)) /
        mvBeta (vemPriorComponentAlpha 1) = 1 := by
      rw [mvBeta_def, mvBeta_def, Fin.prod_univ_one, Fin.sum_univ_one,
        Fin.prod_univ_one, Fin.sum_univ_one]
      have h1 : Real.Gamma (vemPriorComponentAlpha 1 0 +
          (labelCount (fun _ : Fin 1 ↦ (0 : Fin 1)) 0 : ℝ)) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by
          linarith [vemPriorComponentAlpha_pos (k := 1) 0,
            Nat.cast_nonneg (α := ℝ) (labelCount (fun _ : Fin 1 ↦ (0 : Fin 1)) 0)])).ne'
      have h2 : Real.Gamma (vemPriorComponentAlpha 1 0) ≠ 0 :=
        (Real.Gamma_pos_of_pos (vemPriorComponentAlpha_pos (k := 1) 0)).ne'
      rw [div_self h1, div_self h2, div_one]
    have hinit : (fun α : Fin 2 ↦ vemPriorStateAlpha (Fin 2) α +
        (labelInitCount Y (fun _ : Fin 1 ↦ (0 : Fin 1)) 0 α : ℝ)) =
        (![(2 : ℝ), 1] : Fin 2 → ℝ) := by
      ext α; fin_cases α <;>
        simp [Y, labelInitCount_apply, initCount_apply, vemPriorStateAlpha_apply]; norm_num
    have htr : (∏ α : Fin 2, mvBeta (fun β : Fin 2 ↦ vemPriorStateAlpha (Fin 2) β +
        (labelTransCount Y (fun _ : Fin 1 ↦ (0 : Fin 1)) 0 α β : ℝ)) /
        mvBeta (vemPriorStateAlpha (Fin 2))) = 1 :=
      prod_eq_one fun α _ ↦ by
        have hf : (fun β : Fin 2 ↦ vemPriorStateAlpha (Fin 2) β +
            (labelTransCount Y (fun _ : Fin 1 ↦ (0 : Fin 1)) 0 α β : ℝ)) =
            vemPriorStateAlpha (Fin 2) := by
          ext β; simp [labelTransCount_apply, transCount_apply]
        rw [hf, mvBeta_fin2_one_one, div_one]
    rw [hcomp, one_mul, hinit, htr, mul_one, mvBeta_fin2_two_one, mvBeta_fin2_one_one, div_one]
  have hlog : Real.log (bayesianMarginalLikelihood (k := 1) Y) = -Real.log 2 := by
    rw [hmarg, one_div, Real.log_inv]
  have helbo : vemELBO Y N_vec N_init N_trans μHat νHat PHat = -Real.log 2 := by
    rw [vemELBO_eq_emLogLikelihood_sub_dirichletKLDiv Y hNv hNi hNt,
      hem, hKLc, Fin.sum_univ_one, Fin.sum_univ_one, hKLi]
    simp_rw [hKLt]; simp only [sum_const_zero]; ring
  have hpr : vemELBOPrinted Y N_vec N_init N_trans μHat νHat PHat = Real.log 2 - 1 := by
    rw [vemELBOPrinted_eq_emLogLikelihood_add_dirichletKLDiv Y hNv hNi hNt,
      hem, hKLc, Fin.sum_univ_one, Fin.sum_univ_one, hKLi]
    simp_rw [hKLt]; simp only [sum_const_zero]; ring
  have hlt : -Real.log 2 < Real.log 2 - 1 := by
    have h1 : (1 : ℝ) < Real.log 4 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (lt_trans Real.exp_one_lt_d9 (by norm_num))
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith
  exact ⟨hmarg, hlog, helbo, hpr, by rw [hlog, hpr]; exact hlt⟩

end ErratumCounterexample

/-! ### 4. Dirichlet Monomial Variational Bound and General ELBO Theorem -/

section VariationalLowerBound
variable {ι S : Type*} {N k T : ℕ}

private lemma integrable_weighted_log_sum [Fintype ι] [Nonempty ι]
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) (w : ι → ℝ) (s : Finset ι) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ ∑ i ∈ s, w i * Real.log (x i))
      (dirichletMeasure a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact ((integrable_log_eval_dirichletMeasure ha i).const_mul (w i)).add ih

private lemma integral_weighted_log_sum [Fintype ι] [Nonempty ι]
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) (w : ι → ℝ) (s : Finset ι) :
    (∫ x : EuclideanSpace ℝ ι, ∑ i ∈ s, w i * Real.log (x i) ∂dirichletMeasure a) =
      ∑ i ∈ s, w i * (Real.digamma (a i) - Real.digamma (∑ j : ι, a j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add ((integrable_log_eval_dirichletMeasure ha i).const_mul (w i))
      (integrable_weighted_log_sum ha w s), integral_const_mul,
      integral_log_eval_dirichletMeasure ha i, ih]

/-- **Dirichlet monomial variational lower bound**: for any nonempty finite index type $\iota$,
positive Dirichlet parameters $a, b : \iota \to \mathbb{R}$, and counts $m : \iota \to \mathbb{N}$,
$$\sum_{i \in \iota} m_i \bigl(\psi(a_i) - \psi(\textstyle\sum_j a_j)\bigr) -
  \mathrm{D}_{\mathrm{KL}}(\mathrm{Dir}(a) \Vert \mathrm{Dir}(b)) \le
  \log \frac{B(b + m)}{B(b)}.$$ -/
theorem dirichlet_log_mvBeta_add_div_ge [Fintype ι] [Nonempty ι]
    {a b : ι → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (m : ι → ℕ) :
    (∑ i : ι, (m i : ℝ) * (Real.digamma (a i) - Real.digamma (∑ j : ι, a j))) -
        dirichletKLDiv a b ≤
      Real.log (mvBeta (fun i ↦ b i + (m i : ℝ)) / mvBeta b) := by
  let μ := dirichletMeasure a
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_dirichletMeasure ha
  let q : ι → ℝ := fun i ↦ (m i : ℝ) + b i - a i
  have haq : ∀ i, a i + q i = b i + (m i : ℝ) := fun i ↦ by dsimp [q]; ring
  have hq : ∀ i, 0 < a i + q i := fun i ↦ by
    rw [haq i]; linarith [hb i, Nat.cast_nonneg (α := ℝ) (m i)]
  let I : ℝ := ∫ x, (∏ i : ι, x i ^ q i) ∂μ
  have hI_eq : I = mvBeta (fun i ↦ b i + (m i : ℝ)) / mvBeta a := by
    simpa only [I, μ, haq] using integral_prod_rpow_dirichletMeasure_eq_mvBeta_div ha hq
  have hBm : 0 < mvBeta (fun i ↦ b i + (m i : ℝ)) :=
    mvBeta_pos fun i ↦ by linarith [hb i, Nat.cast_nonneg (α := ℝ) (m i)]
  have hBa : 0 < mvBeta a := mvBeta_pos ha
  have hBb : 0 < mvBeta b := mvBeta_pos hb
  have hI : 0 < I := by rw [hI_eq]; exact div_pos hBm hBa
  have hae : ∀ᵐ x ∂μ,
      (∑ i : ι, q i * Real.log (x i)) - Real.log I ≤ (∏ i : ι, x i ^ q i) / I - 1 := by
    filter_upwards [ae_pos_dirichletMeasure (a := a)] with x hx
    have hf : 0 < ∏ i : ι, x i ^ q i := prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hx i) _
    have hlogf : Real.log (∏ i : ι, x i ^ q i) = ∑ i : ι, q i * Real.log (x i) := by
      rw [Real.log_prod fun i _ ↦ (Real.rpow_pos_of_pos (hx i) _).ne']
      exact sum_congr rfl fun i _ ↦ Real.log_rpow (hx i) (q i)
    rw [← hlogf, ← Real.log_div hf.ne' hI.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hf hI)
  have hlog_int : Integrable (fun x : EuclideanSpace ℝ ι ↦ ∑ i : ι, q i * Real.log (x i)) μ :=
    integrable_weighted_log_sum ha q Finset.univ
  have hLHS_int : Integrable (fun x : EuclideanSpace ℝ ι ↦
      (∑ i : ι, q i * Real.log (x i)) - Real.log I) μ := hlog_int.sub (integrable_const _)
  have hRHS_int : Integrable (fun x : EuclideanSpace ℝ ι ↦
      (∏ i : ι, x i ^ q i) / I - 1) μ :=
    ((integrable_prod_rpow_dirichletMeasure hq).div_const I).sub (integrable_const _)
  have hineq := integral_mono_ae hLHS_int hRHS_int hae
  have hL : ∫ x, ((∑ i : ι, q i * Real.log (x i)) - Real.log I) ∂μ =
      (∑ i : ι, q i * (Real.digamma (a i) - Real.digamma (∑ j : ι, a j))) - Real.log I := by
    rw [integral_sub hlog_int (integrable_const _), integral_weighted_log_sum ha q Finset.univ,
      integral_const, probReal_univ, one_smul]
  have hR : ∫ x, ((∏ i : ι, x i ^ q i) / I - 1) ∂μ = 0 := by
    rw [integral_sub ((integrable_prod_rpow_dirichletMeasure hq).div_const I) (integrable_const _),
      integral_div, integral_const, probReal_univ, one_smul, div_self hI.ne', sub_self]
  rw [hL, hR] at hineq
  have hsplit : (∑ i : ι, q i * (Real.digamma (a i) - Real.digamma (∑ j : ι, a j))) =
      (∑ i : ι, (m i : ℝ) * (Real.digamma (a i) - Real.digamma (∑ j : ι, a j))) -
        ∑ i : ι, (a i - b i) * (Real.digamma (a i) - Real.digamma (∑ j : ι, a j)) := by
    rw [← Finset.sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ by dsimp [q]; ring
  have hld : Real.log (mvBeta (fun i ↦ b i + (m i : ℝ)) / mvBeta a) -
      Real.log (mvBeta b / mvBeta a) = Real.log (mvBeta (fun i ↦ b i + (m i : ℝ)) / mvBeta b) := by
    rw [Real.log_div hBm.ne' hBa.ne', Real.log_div hBb.ne' hBa.ne', Real.log_div hBm.ne' hBb.ne']
    ring
  rw [dirichletKLDiv_def]; rw [hsplit, hI_eq] at hineq; linarith

/-- **Discrete E-step variational optimality (log-Jensen inequality)**: for any finite probability
distribution $\gamma$ (`ProbabilityTheory.IsProbDist γ`) and positive weights $w_i > 0$,
$\sum_{i \in \iota} \gamma_i \log (w_i / \gamma_i) \le \log \sum_{i \in \iota} w_i$. -/
theorem sum_mul_log_div_le_log_sum [Fintype ι] {γ w : ι → ℝ}
    (hγ : IsProbDist γ) (hw : ∀ i, 0 < w i) :
    (∑ i : ι, γ i * Real.log (w i / γ i)) ≤ Real.log (∑ i : ι, w i) := by
  have hne : (Finset.univ : Finset ι).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hsum := hγ.sum_eq_one; rw [h, Finset.sum_empty] at hsum; exact zero_ne_one hsum
  set W : ℝ := ∑ i : ι, w i
  have hW : 0 < W := sum_pos (fun i _ ↦ hw i) hne
  have hterm : ∀ i : ι, γ i * Real.log (w i / γ i) - γ i * Real.log W ≤ w i / W - γ i := by
    intro i
    rcases eq_or_lt_of_le (hγ.nonneg i) with h0 | hpos
    · rw [← h0]; linarith [div_nonneg (hw i).le hW.le]
    · have hlog : Real.log (w i / γ i) - Real.log W = Real.log (w i / (γ i * W)) := by
        rw [← Real.log_div (div_pos (hw i) hpos).ne' hW.ne', div_div]
      have h1 := Real.log_le_sub_one_of_pos (div_pos (hw i) (mul_pos hpos hW))
      calc γ i * Real.log (w i / γ i) - γ i * Real.log W
          = γ i * Real.log (w i / (γ i * W)) := by rw [← hlog]; ring
        _ ≤ γ i * (w i / (γ i * W) - 1) := mul_le_mul_of_nonneg_left h1 hpos.le
        _ = w i / W - γ i := by field_simp [hpos.ne', hW.ne']
  have hle := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hterm i
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hγ.sum_eq_one, one_mul,
    Finset.sum_sub_distrib, ← Finset.sum_div, hγ.sum_eq_one, div_self hW.ne', sub_self] at hle
  linarith

/-- Equality case of discrete E-step optimality: when $\gamma_i = w_i / \sum_j w_j$, the
variational objective attains $\log \sum_j w_j$ exactly. -/
theorem sum_mul_log_div_eq_log_sum_of_eq_div [Fintype ι] [Nonempty ι] {γ w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hγ : ∀ i, γ i = w i / ∑ j : ι, w j) :
    (∑ i : ι, γ i * Real.log (w i / γ i)) = Real.log (∑ i : ι, w i) := by
  set W : ℝ := ∑ j : ι, w j
  have hW : 0 < W := sum_pos (fun j _ ↦ hw j) Finset.univ_nonempty
  have hsumγ : (∑ i : ι, γ i) = 1 := by simp_rw [hγ]; rw [← Finset.sum_div, div_self hW.ne']
  have hterm : ∀ i : ι, γ i * Real.log (w i / γ i) = γ i * Real.log W := fun i ↦ by
    rw [hγ i, show w i / (w i / W) = W by field_simp [(hw i).ne', hW.ne']]
  simp_rw [hterm]; rw [← Finset.sum_mul, hsumγ, one_mul]

private lemma sum_comp_eq_sum_labelCount (f : Fin k → ℝ) (Z : Fin N → Fin k) :
    (∑ n : Fin N, f (Z n)) = ∑ i : Fin k, (labelCount Z i : ℝ) * f i := by
  calc (∑ n : Fin N, f (Z n))
      = ∑ n : Fin N, ∑ i : Fin k, if Z n = i then f i else 0 :=
        sum_congr rfl fun n _ ↦ by simp
    _ = ∑ i : Fin k, ∑ n : Fin N, if Z n = i then f i else 0 := sum_comm
    _ = ∑ i : Fin k, (labelCount Z i : ℝ) * f i := sum_congr rfl fun i _ ↦ by
        rw [labelCount_apply, Nat.cast_sum, sum_mul]
        exact sum_congr rfl fun n _ ↦ by split_ifs <;> simp

private lemma sum_initCount_eq_sum_labelInitCount [Fintype S] [DecidableEq S]
    (Y : Fin N → Fin (T + 1) → S) (Z : Fin N → Fin k) (f : Fin k → S → ℝ) :
    (∑ n : Fin N, ∑ α : S, (initCount (Y n) α : ℝ) * f (Z n) α) =
      ∑ i : Fin k, ∑ α : S, (labelInitCount Y Z i α : ℝ) * f i α := by
  rw [sum_comm]
  refine (sum_congr rfl fun α _ ↦ ?_).trans sum_comm
  calc (∑ n : Fin N, (initCount (Y n) α : ℝ) * f (Z n) α)
      = ∑ n : Fin N, ∑ i : Fin k,
          if Z n = i then (initCount (Y n) α : ℝ) * f i α else 0 :=
        sum_congr rfl fun n _ ↦ by simp
    _ = ∑ i : Fin k, ∑ n : Fin N,
          if Z n = i then (initCount (Y n) α : ℝ) * f i α else 0 := sum_comm
    _ = ∑ i : Fin k, (labelInitCount Y Z i α : ℝ) * f i α := sum_congr rfl fun i _ ↦ by
        rw [labelInitCount_apply, Nat.cast_sum, sum_mul]
        exact sum_congr rfl fun n _ ↦ by split_ifs <;> simp

private lemma sum_transCount_eq_sum_labelTransCount [Fintype S] [DecidableEq S]
    (Y : Fin N → Fin (T + 1) → S) (Z : Fin N → Fin k) (f : Fin k → S → S → ℝ) :
    (∑ n : Fin N, ∑ α : S, ∑ β : S, (transCount (Y n) α β : ℝ) * f (Z n) α β) =
      ∑ i : Fin k, ∑ α : S, ∑ β : S, (labelTransCount Y Z i α β : ℝ) * f i α β := by
  rw [sum_comm]
  refine (sum_congr rfl fun α _ ↦ ?_).trans sum_comm
  rw [sum_comm]
  refine (sum_congr rfl fun β _ ↦ ?_).trans sum_comm
  calc (∑ n : Fin N, (transCount (Y n) α β : ℝ) * f (Z n) α β)
      = ∑ n : Fin N, ∑ i : Fin k,
          if Z n = i then (transCount (Y n) α β : ℝ) * f i α β else 0 :=
        sum_congr rfl fun n _ ↦ by simp
    _ = ∑ i : Fin k, ∑ n : Fin N,
          if Z n = i then (transCount (Y n) α β : ℝ) * f i α β else 0 := sum_comm
    _ = ∑ i : Fin k, (labelTransCount Y Z i α β : ℝ) * f i α β := sum_congr rfl fun i _ ↦ by
        rw [labelTransCount_apply, Nat.cast_sum, sum_mul]
        exact sum_congr rfl fun n _ ↦ by split_ifs <;> simp

/-- **General Repaired Variational Lower Bound (ELBO) Theorem**: for any $k \ge 1$, nonempty
finite state space $S$, arbitrary observed
trajectories $Y : \mathrm{Fin}\,N \to \mathrm{Fin}(T + 1) \to S$, and strictly positive Dirichlet
concentration parameters $\hat{\bm{N}}, \hat{\bm{N}}_i, \hat{\bm{N}}_{i,\alpha}$, the repaired
ELBO `vemELBO` evaluated at the digamma updates is a genuine lower bound on the exact Bayesian
marginal log-likelihood $\log p(Y)$:
$$\mathcal{L}_{\mathrm{repaired}}(Y; \hat{\bm{N}}, \hat{\bm{N}}_i, \hat{\bm{N}}_{i,\alpha}) \le
  \log p(Y).$$ -/
theorem vemELBO_le_log_bayesianMarginalLikelihood [NeZero k] [Fintype S] [DecidableEq S]
    [Nonempty S] (Y : Fin N → Fin (T + 1) → S)
    {N_vec : Fin k → ℝ} {N_init : Fin k → S → ℝ} {N_trans : Fin k → S → S → ℝ}
    (hN_vec : ∀ i, 0 < N_vec i) (hN_init : ∀ i α, 0 < N_init i α)
    (hN_trans : ∀ i α β, 0 < N_trans i α β) :
    vemELBO Y N_vec N_init N_trans (vemSubnormWeight N_vec) (vemSubnormInit N_init)
        (vemSubnormTrans N_trans) ≤
      Real.log (bayesianMarginalLikelihood (k := k) Y) := by
  let μHat := vemSubnormWeight N_vec
  let νHat := vemSubnormInit N_init
  let PHat := vemSubnormTrans N_trans
  let w : Fin N → Fin k → ℝ := fun n i ↦ emUnnormResponsibility μHat νHat PHat (Y n) i
  let C : Fin N → ℝ := fun n ↦ emResponsibilityNorm μHat νHat PHat (Y n)
  let qn : Fin N → Fin k → ℝ := fun n i ↦ emResponsibilityUpdate μHat νHat PHat (Y n) i
  have hw_pos : ∀ (n : Fin N) (i : Fin k), 0 < w n i := fun n i ↦ by
    dsimp only [w]; rw [emUnnormResponsibility_apply]
    exact mul_pos (mul_pos (vemSubnormWeight_pos N_vec i)
      (prod_pos fun α _ ↦ pow_pos (vemSubnormInit_pos N_init i α) _))
      (prod_pos fun α _ ↦ prod_pos fun β _ ↦ pow_pos (vemSubnormTrans_pos N_trans i α β) _)
  have hC_pos : ∀ n : Fin N, 0 < C n := fun n ↦ by
    dsimp only [C]; rw [emResponsibilityNorm_apply]
    exact sum_pos (fun i _ ↦ hw_pos n i) Finset.univ_nonempty
  have hqn_pos : ∀ (n : Fin N) (i : Fin k), 0 < qn n i :=
    fun n i ↦ div_pos (hw_pos n i) (hC_pos n)
  let Q : (Fin N → Fin k) → ℝ := fun Z ↦ ∏ n : Fin N, qn n (Z n)
  have hQ_pos : ∀ Z : Fin N → Fin k, 0 < Q Z := fun Z ↦ prod_pos fun n _ ↦ hqn_pos n (Z n)
  have hQ_prob : IsProbDist Q := ⟨fun Z ↦ (hQ_pos Z).le, by
    dsimp only [Q]; rw [← Fintype.prod_sum]
    exact prod_eq_one fun n _ ↦
      (isProbDist_emResponsibilityUpdate (fun i ↦ (hw_pos n i).le) (hC_pos n)).sum_eq_one⟩
  let DKL : ℝ := dirichletKLDiv N_vec (vemPriorComponentAlpha k) +
    (∑ i : Fin k, dirichletKLDiv (N_init i) (vemPriorStateAlpha S)) +
    (∑ i : Fin k, ∑ α : S, dirichletKLDiv (N_trans i α) (vemPriorStateAlpha S))
  have helbo_eq : vemELBO Y N_vec N_init N_trans μHat νHat PHat =
      emLogLikelihood μHat νHat PHat Y - DKL := by
    rw [vemELBO_eq_emLogLikelihood_sub_dirichletKLDiv Y hN_vec hN_init hN_trans]
    dsimp only [DKL]; ring
  have hW_bound : ∀ Z : Fin N → Fin k,
      (∑ n : Fin N, Real.log (w n (Z n))) - DKL ≤ Real.log (bayesianCompleteDataProb Y Z) := by
    intro Z
    have hlog_w : ∀ n : Fin N, Real.log (w n (Z n)) =
        (Real.digamma (N_vec (Z n)) - Real.digamma (∑ j : Fin k, N_vec j)) +
        (∑ α : S, (initCount (Y n) α : ℝ) *
          (Real.digamma (N_init (Z n) α) - Real.digamma (∑ β : S, N_init (Z n) β))) +
        (∑ α : S, ∑ β : S, (transCount (Y n) α β : ℝ) *
          (Real.digamma (N_trans (Z n) α β) - Real.digamma (∑ γ : S, N_trans (Z n) α γ))) := by
      intro n
      have hνp : 0 < ∏ α : S, νHat (Z n) α ^ initCount (Y n) α :=
        prod_pos fun α _ ↦ pow_pos (vemSubnormInit_pos N_init (Z n) α) _
      have hPp : ∀ α : S, 0 < ∏ β : S, PHat (Z n) α β ^ transCount (Y n) α β :=
        fun α ↦ prod_pos fun β _ ↦ pow_pos (vemSubnormTrans_pos N_trans (Z n) α β) _
      dsimp only [w]
      rw [emUnnormResponsibility_apply,
        Real.log_mul (mul_pos (vemSubnormWeight_pos N_vec (Z n)) hνp).ne'
          (prod_pos fun α _ ↦ hPp α).ne',
        Real.log_mul (vemSubnormWeight_pos N_vec (Z n)).ne' hνp.ne', log_vemSubnormWeight,
        Real.log_prod fun α _ ↦ (pow_pos (vemSubnormInit_pos N_init (Z n) α) _).ne',
        Real.log_prod fun α _ ↦ (hPp α).ne']
      congr 1
      · congr 1
        exact sum_congr rfl fun α _ ↦ by rw [Real.log_pow, log_vemSubnormInit]
      · refine sum_congr rfl fun α _ ↦ ?_
        rw [Real.log_prod fun β _ ↦ (pow_pos (vemSubnormTrans_pos N_trans (Z n) α β) _).ne']
        exact sum_congr rfl fun β _ ↦ by rw [Real.log_pow, log_vemSubnormTrans]
    have hsum_w : (∑ n : Fin N, Real.log (w n (Z n))) =
        (∑ i : Fin k, (labelCount Z i : ℝ) *
          (Real.digamma (N_vec i) - Real.digamma (∑ j : Fin k, N_vec j))) +
        (∑ i : Fin k, ∑ α : S, (labelInitCount Y Z i α : ℝ) *
          (Real.digamma (N_init i α) - Real.digamma (∑ β : S, N_init i β))) +
        (∑ i : Fin k, ∑ α : S, ∑ β : S, (labelTransCount Y Z i α β : ℝ) *
          (Real.digamma (N_trans i α β) - Real.digamma (∑ γ : S, N_trans i α γ))) := by
      simp_rw [hlog_w, sum_add_distrib]
      rw [sum_comp_eq_sum_labelCount
          (fun i ↦ Real.digamma (N_vec i) - Real.digamma (∑ j : Fin k, N_vec j)) Z,
        sum_initCount_eq_sum_labelInitCount Y Z
          (fun i α ↦ Real.digamma (N_init i α) - Real.digamma (∑ β : S, N_init i β)),
        sum_transCount_eq_sum_labelTransCount Y Z
          (fun i α β ↦ Real.digamma (N_trans i α β) - Real.digamma (∑ γ : S, N_trans i α γ))]
    have h1 := dirichlet_log_mvBeta_add_div_ge hN_vec (vemPriorComponentAlpha_pos (k := k))
      (labelCount Z)
    have h2 : (∑ i : Fin k, ∑ α : S, (labelInitCount Y Z i α : ℝ) *
          (Real.digamma (N_init i α) - Real.digamma (∑ β : S, N_init i β))) -
        (∑ i : Fin k, dirichletKLDiv (N_init i) (vemPriorStateAlpha S)) ≤
        ∑ i : Fin k, Real.log (mvBeta (fun α ↦
          vemPriorStateAlpha S α + (labelInitCount Y Z i α : ℝ)) /
          mvBeta (vemPriorStateAlpha S)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun i _ ↦
        dirichlet_log_mvBeta_add_div_ge (hN_init i) (vemPriorStateAlpha_pos S) _
    have h3 : (∑ i : Fin k, ∑ α : S, ∑ β : S, (labelTransCount Y Z i α β : ℝ) *
          (Real.digamma (N_trans i α β) - Real.digamma (∑ γ : S, N_trans i α γ))) -
        (∑ i : Fin k, ∑ α : S, dirichletKLDiv (N_trans i α) (vemPriorStateAlpha S)) ≤
        ∑ i : Fin k, ∑ α : S, Real.log (mvBeta (fun β ↦
          vemPriorStateAlpha S β + (labelTransCount Y Z i α β : ℝ)) /
          mvBeta (vemPriorStateAlpha S)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun α _ ↦
        dirichlet_log_mvBeta_add_div_ge (hN_trans i α) (vemPriorStateAlpha_pos S) _
    have hlog_p : Real.log (bayesianCompleteDataProb Y Z) =
        Real.log (mvBeta (fun i ↦ vemPriorComponentAlpha k i + (labelCount Z i : ℝ)) /
          mvBeta (vemPriorComponentAlpha k)) +
        (∑ i : Fin k, Real.log (mvBeta (fun α ↦
          vemPriorStateAlpha S α + (labelInitCount Y Z i α : ℝ)) /
          mvBeta (vemPriorStateAlpha S))) +
        (∑ i : Fin k, ∑ α : S, Real.log (mvBeta (fun β ↦
          vemPriorStateAlpha S β + (labelTransCount Y Z i α β : ℝ)) /
          mvBeta (vemPriorStateAlpha S))) := by
      have ha := mvBeta_add_nat_div_pos (vemPriorComponentAlpha_pos (k := k)) (labelCount Z)
      have hb : ∀ i : Fin k, 0 < mvBeta (fun α ↦
          vemPriorStateAlpha S α + (labelInitCount Y Z i α : ℝ)) /
          mvBeta (vemPriorStateAlpha S) :=
        fun i ↦ mvBeta_add_nat_div_pos (vemPriorStateAlpha_pos S) _
      have hc : ∀ (i : Fin k) (α : S), 0 < mvBeta (fun β ↦
          vemPriorStateAlpha S β + (labelTransCount Y Z i α β : ℝ)) /
          mvBeta (vemPriorStateAlpha S) :=
        fun i α ↦ mvBeta_add_nat_div_pos (vemPriorStateAlpha_pos S) _
      rw [bayesianCompleteDataProb_eq_mvBeta_ratio,
        Real.log_mul (mul_pos ha (prod_pos fun i _ ↦ hb i)).ne'
          (prod_pos fun i _ ↦ prod_pos fun α _ ↦ hc i α).ne',
        Real.log_mul ha.ne' (prod_pos fun i _ ↦ hb i).ne',
        Real.log_prod fun i _ ↦ (hb i).ne',
        Real.log_prod fun i _ ↦ (prod_pos fun α _ ↦ hc i α).ne']
      congr 1
      exact sum_congr rfl fun i _ ↦ Real.log_prod fun α _ ↦ (hc i α).ne'
    rw [hsum_w, hlog_p]; dsimp only [DKL]; linarith
  have hlogC : ∀ Z : Fin N → Fin k,
      emLogLikelihood μHat νHat PHat Y = (∑ n : Fin N, Real.log (w n (Z n))) - Real.log (Q Z) := by
    intro Z
    have hlogQ : Real.log (Q Z) = ∑ n : Fin N, (Real.log (w n (Z n)) - Real.log (C n)) := by
      dsimp only [Q]
      rw [Real.log_prod fun n _ ↦ (hqn_pos n (Z n)).ne']
      exact sum_congr rfl fun n _ ↦ by
        dsimp only [qn]; rw [emResponsibilityUpdate_apply]
        exact Real.log_div (hw_pos n (Z n)).ne' (hC_pos n).ne'
    rw [hlogQ, emLogLikelihood_def, Finset.sum_sub_distrib]; ring
  calc vemELBO Y N_vec N_init N_trans μHat νHat PHat
      = emLogLikelihood μHat νHat PHat Y - DKL := helbo_eq
    _ = (∑ Z : Fin N → Fin k, Q Z) * (emLogLikelihood μHat νHat PHat Y - DKL) := by
        rw [hQ_prob.sum_eq_one, one_mul]
    _ = ∑ Z : Fin N → Fin k,
          Q Z * ((∑ n : Fin N, Real.log (w n (Z n))) - DKL - Real.log (Q Z)) := by
        rw [Finset.sum_mul]
        exact sum_congr rfl fun Z _ ↦ by rw [hlogC Z]; ring
    _ ≤ ∑ Z : Fin N → Fin k,
          Q Z * (Real.log (bayesianCompleteDataProb Y Z) - Real.log (Q Z)) :=
        Finset.sum_le_sum fun Z _ ↦
          mul_le_mul_of_nonneg_left (by linarith [hW_bound Z]) (hQ_pos Z).le
    _ = ∑ Z : Fin N → Fin k, Q Z * Real.log (bayesianCompleteDataProb Y Z / Q Z) :=
        sum_congr rfl fun Z _ ↦
          by rw [Real.log_div (bayesianCompleteDataProb_pos Y Z).ne' (hQ_pos Z).ne']
    _ ≤ Real.log (bayesianMarginalLikelihood (k := k) Y) := by
        rw [bayesianMarginalLikelihood_apply]
        exact sum_mul_log_div_le_log_sum hQ_prob (bayesianCompleteDataProb_pos Y)

end VariationalLowerBound

end Papers.arxiv_2406_04653
