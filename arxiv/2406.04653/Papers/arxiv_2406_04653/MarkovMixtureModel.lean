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

public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Statistics.Bayesian.NaiveBayes

/-!
# Markov Chain Mixture Models, Trajectory Sufficient Statistics, and Expectation-Maximization

This module formalizes Sections 2.2–2.4 and 3.1 of `arXiv:2406.04653v1`:
1. **Markov chain mixture model**: finite-horizon trajectory probabilities
   (`trajectoryProb`), normalization $\sum_{\bm{Y}} \mathbb{P}_i(\bm{Y}) = 1$
   (`sum_trajectoryProb_eq_one`, `isProbDist_trajectoryProb`), time-$T$ marginal state law
   $(\nu P^T)(\alpha)$ (`sum_trajectoryProb_last_eq_vecMul_pow`), joint component-trajectory law
   (`mixtureJointProb`), marginal trajectory law (`mixtureMarginalProb`), posterior component
   distribution (`posteriorLabelProb`), and the free-parameter count identity
   $(k - 1) + k(s - 1) + k s (s - 1) = k s^2 - 1$ (`markovMixtureFreeParamCount`).
2. **Sufficient statistics and EM algorithm updates**:
   initial-state indicator counts $U^n(\alpha)$ (`initCount`), transition counts
   $V^n(\alpha, \beta)$ (`transCount`), exact factorization of $\mathbb{P}_i(\bm{Y})$ through
   $(U^n, V^n)$ (`trajectoryProb_eq_prod_initCount_transCount`), and EM M-step/E-step updates
   (`emWeightUpdate`, `emInitUpdate`, `emTransUpdate`, `emResponsibilityNorm`,
   `emResponsibilityUpdate`, `emLogLikelihood`).

## Main declarations

- `Papers.arxiv_2406_04653.trajectoryProb`, `Papers.arxiv_2406_04653.sum_trajectoryProb_eq_one`,
  `Papers.arxiv_2406_04653.isProbDist_trajectoryProb`,
  `Papers.arxiv_2406_04653.sum_trajectoryProb_last_eq_vecMul_pow`,
  `Papers.arxiv_2406_04653.mixtureJointProb`, `Papers.arxiv_2406_04653.mixtureMarginalProb`,
  `Papers.arxiv_2406_04653.posteriorLabelProb`,
  `Papers.arxiv_2406_04653.markovMixtureFreeParamCount`: Markov chain mixture model laws and
  posterior distribution on `ProbabilityTheory.IsProbDist` and
  `ProbabilityTheory.IsStochasticMatrix`.
- `Papers.arxiv_2406_04653.initCount`, `Papers.arxiv_2406_04653.transCount`,
  `Papers.arxiv_2406_04653.trajectoryProb_eq_prod_initCount_transCount`,
  `Papers.arxiv_2406_04653.emWeightUpdate`, `Papers.arxiv_2406_04653.emInitUpdate`,
  `Papers.arxiv_2406_04653.emTransUpdate`, `Papers.arxiv_2406_04653.emResponsibilityUpdate`,
  `Papers.arxiv_2406_04653.emLogLikelihood`: trajectory sufficient statistics and EM updates.

## Source correspondence

- `main.tex` (`arXiv:2406.04653v1`):
  - `\label{sec:markovian}`,
    `\label{eq:the_model}` (lines 222–273, 500–503, 508–510):
    `trajectoryProb`, `trajectoryProb_zero`, `trajectoryProb_succ`, `trajectoryProb_nonneg`,
    `trajectoryProb_pos`, `sum_trajectoryProb_eq_one`, `isProbDist_trajectoryProb`,
    `sum_trajectoryProb_last_eq_vecMul_pow`, `mixtureJointProb`, `isProbDist_mixtureJointProb`,
    `sum_mixtureJointProb_traj`, `sum_trajectoryProb_init`, `sum_trajectoryProb_prefix`,
    `condProb_trajectoryProb_succ`, `mixtureMarginalProb`, `isProbDist_mixtureMarginalProb`,
    `posteriorLabelProb`, `isProbDist_posteriorLabelProb`, `markovMixtureFreeParamCount`.
  - `\label{sec:em}`, `\label{alg:em}` (lines 281–321):
    `initCount`, `sum_initCount_eq_one`, `transCount`, `sum_transCount_eq`,
    `trajectoryProb_eq_prod_initCount_transCount`, `emWeightUpdate`, `isProbDist_emWeightUpdate`,
    `emInitUpdate`, `isProbDist_emInitUpdate`, `emTransUpdate`, `isStochasticMatrix_emTransUpdate`,
    `emUnnormResponsibility`, `emResponsibilityNorm`, `emResponsibilityUpdate`,
    `isProbDist_emResponsibilityUpdate`, `emLogLikelihood`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix
open Finset ProbabilityTheory

namespace Papers.arxiv_2406_04653

/-! ### 1. Markov Chain Mixture Model and Trajectory Distributions -/

section MarkovMixtureModel

variable {κ S : Type*} {T : ℕ}

/-- Conditional probability
$\mathbb{P}_i(\alpha_0, \dots, \alpha_T) =
\nu_i(\alpha_0) \prod_{t=0}^{T-1} P_i(\alpha_t, \alpha_{t+1})$
of observing a trajectory $Y = (\alpha_0, \dots, \alpha_T)$ of length $T$ under a single Markov
chain component with initial distribution $\nu$ and transition matrix $P$ (`\label{eq:the_model}`,
lines 264–266 and lines 500–502). -/
def trajectoryProb (ν : S → ℝ) (P : Matrix S S ℝ) (Y : Fin (T + 1) → S) : ℝ :=
  ν (Y 0) * ∏ t : Fin T, P (Y t.castSucc) (Y t.succ)

lemma trajectoryProb_def (ν : S → ℝ) (P : Matrix S S ℝ) :
    trajectoryProb (T := T) ν P =
      fun Y ↦ ν (Y 0) * ∏ t : Fin T, P (Y t.castSucc) (Y t.succ) := rfl

@[simp, grind =]
lemma trajectoryProb_apply (ν : S → ℝ) (P : Matrix S S ℝ) (Y : Fin (T + 1) → S) :
    trajectoryProb ν P Y = ν (Y 0) * ∏ t : Fin T, P (Y t.castSucc) (Y t.succ) := rfl

/-- At horizon $T = 0$, the trajectory probability reduces to the initial distribution
$\nu(Y_0)$. -/
theorem trajectoryProb_zero (ν : S → ℝ) (P : Matrix S S ℝ) (Y : Fin 1 → S) :
    trajectoryProb (T := 0) ν P Y = ν (Y 0) := by
  simp [trajectoryProb_apply]

/-- Recursive decomposition of `trajectoryProb` at horizon $T + 1$ into the prefix trajectory
probability on `Fin (T + 1)` times the final transition probability
$P(Y_T, Y_{T+1})$. -/
theorem trajectoryProb_succ (ν : S → ℝ) (P : Matrix S S ℝ) (Y : Fin (T + 2) → S) :
    trajectoryProb (T := T + 1) ν P Y =
      trajectoryProb (T := T) ν P (fun t ↦ Y t.castSucc) *
        P (Y (Fin.last T).castSucc) (Y (Fin.last (T + 1))) := by
  simp only [trajectoryProb_apply, Fin.prod_univ_castSucc, Fin.castSucc_zero]
  rw [mul_assoc]
  rfl

/-- Under a nonnegative initial distribution and row-stochastic transition matrix, every trajectory
probability is nonnegative. -/
theorem trajectoryProb_nonneg [Fintype S] {ν : S → ℝ} {P : Matrix S S ℝ}
    (hν : IsProbDist ν) (hP : IsStochasticMatrix P) (Y : Fin (T + 1) → S) :
    0 ≤ trajectoryProb ν P Y :=
  mul_nonneg (hν.nonneg (Y 0)) (prod_nonneg fun t _ ↦ hP.nonneg (Y t.castSucc) (Y t.succ))

/-- Under a strictly positive initial distribution and strictly positive transition matrix, every
trajectory probability is strictly positive. -/
theorem trajectoryProb_pos {ν : S → ℝ} {P : Matrix S S ℝ}
    (hν : ∀ α, 0 < ν α) (hP : ∀ α β, 0 < P α β) (Y : Fin (T + 1) → S) :
    0 < trajectoryProb ν P Y :=
  mul_pos (hν (Y 0)) (prod_pos fun t _ ↦ hP (Y t.castSucc) (Y t.succ))

/-- Summing `trajectoryProb` over the final state $Y_{T+1} \in S$ marginalizes out the last step to
recover the length-$T$ trajectory probability. -/
theorem sum_trajectoryProb_snoc [Fintype S] (ν : S → ℝ) {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (Y : Fin (T + 1) → S) :
    (∑ α : S, trajectoryProb (T := T + 1) ν P (Fin.snoc Y α)) = trajectoryProb (T := T) ν P Y := by
  have hstep : ∀ α : S,
      trajectoryProb (T := T + 1) ν P (Fin.snoc Y α) =
        trajectoryProb (T := T) ν P Y * P (Y (Fin.last T)) α := by
    intro α
    rw [trajectoryProb_succ]
    simp [Fin.snoc_castSucc, Fin.snoc_last]
  simp_rw [hstep, ← mul_sum, hP.row_sum (Y (Fin.last T)), mul_one]

/-- The trajectory probabilities $\mathbb{P}_i(\bm{Y})$ over all length-$T$ trajectories
$\bm{Y} \in S^{T+1}$ sum to $1$ (`\label{thm:1}`, line 574). -/
theorem sum_trajectoryProb_eq_one [Fintype S] {ν : S → ℝ} {P : Matrix S S ℝ}
    (hν : IsProbDist ν) (hP : IsStochasticMatrix P) :
    (∑ Y : Fin (T + 1) → S, trajectoryProb ν P Y) = 1 := by
  induction T with
  | zero =>
    rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) S).symm]
    simpa [trajectoryProb_zero] using hν.sum_eq_one
  | succ T ih =>
    rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (T + 2) ↦ S)), Fintype.sum_prod_type_right]
    have hsnoc : ∀ Y : Fin (T + 1) → S,
        (∑ α : S, trajectoryProb (T := T + 1) ν P
          (Fin.snocEquiv (fun _ : Fin (T + 2) ↦ S) (α, Y))) =
          trajectoryProb (T := T) ν P Y :=
      fun Y ↦ sum_trajectoryProb_snoc ν hP Y
    simp_rw [hsnoc]
    exact ih

/-- For any initial distribution `IsProbDist ν` and transition matrix `IsStochasticMatrix P`,
`trajectoryProb ν P` is a valid probability distribution (`ProbabilityTheory.IsProbDist`) on the
trajectory space `Fin (T + 1) → S`. -/
theorem isProbDist_trajectoryProb [Fintype S] {ν : S → ℝ} {P : Matrix S S ℝ}
    (hν : IsProbDist ν) (hP : IsStochasticMatrix P) :
    IsProbDist (trajectoryProb (T := T) ν P) :=
  ⟨trajectoryProb_nonneg hν hP, sum_trajectoryProb_eq_one hν hP⟩

/-- Marginal probability of the final state $Y_T = \alpha$ under a Markov chain with initial
distribution $\nu$ and transition matrix $P$ equals $(\nu P^T)(\alpha)$. -/
theorem sum_trajectoryProb_last_eq_vecMul_pow [Fintype S] [DecidableEq S]
    (ν : S → ℝ) (P : Matrix S S ℝ) (α : S) :
    (∑ Y : Fin (T + 1) → S, if Y (Fin.last T) = α then trajectoryProb ν P Y else 0) =
      (ν ᵥ* (P ^ T)) α := by
  induction T generalizing α with
  | zero =>
    rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) S).symm]
    simp [pow_zero]
  | succ T ih =>
    rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (T + 2) ↦ S)), Fintype.sum_prod_type]
    have hstep : ∀ β : S,
        (∑ Y : Fin (T + 1) → S,
            if Fin.snocEquiv (fun _ : Fin (T + 2) ↦ S) (β, Y) (Fin.last (T + 1)) = α then
              trajectoryProb (T := T + 1) ν P (Fin.snocEquiv (fun _ : Fin (T + 2) ↦ S) (β, Y))
            else 0) =
          if β = α then ∑ Y : Fin (T + 1) → S,
            trajectoryProb (T := T) ν P Y * P (Y (Fin.last T)) β else 0 := by
      intro β
      have hlast : ∀ Y : Fin (T + 1) → S,
          Fin.snocEquiv (fun _ : Fin (T + 2) ↦ S) (β, Y) (Fin.last (T + 1)) = β :=
        fun Y ↦ by simp [Fin.snocEquiv]
      have hprob : ∀ Y : Fin (T + 1) → S,
          trajectoryProb (T := T + 1) ν P (Fin.snocEquiv (fun _ : Fin (T + 2) ↦ S) (β, Y)) =
            trajectoryProb (T := T) ν P Y * P (Y (Fin.last T)) β := by
        intro Y
        change trajectoryProb (T := T + 1) ν P (Fin.snoc Y β) = _
        rw [trajectoryProb_succ]
        simp [Fin.snoc_castSucc, Fin.snoc_last]
      have h1 :
          (∑ Y : Fin (T + 1) → S,
              if Fin.snocEquiv (fun _ : Fin (T + 2) ↦ S) (β, Y) (Fin.last (T + 1)) = α then
                trajectoryProb (T := T + 1) ν P (Fin.snocEquiv (fun _ : Fin (T + 2) ↦ S) (β, Y))
              else 0) =
            ∑ Y : Fin (T + 1) → S,
              if β = α then trajectoryProb (T := T) ν P Y * P (Y (Fin.last T)) β else 0 := by
        refine sum_congr rfl fun Y _ ↦ ?_
        rw [hlast Y, hprob Y]
      rw [h1]
      split_ifs with hβ
      · rfl
      · exact sum_const_zero
    simp_rw [hstep]
    rw [sum_ite_eq']
    split_ifs with hmem
    · rw [pow_succ, ← Matrix.vecMul_vecMul, Matrix.vecMul, dotProduct]
      simp_rw [← ih, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun Y _ ↦ ?_
      have hY :
          (∑ γ : S, (if Y (Fin.last T) = γ then trajectoryProb ν P Y else 0) * P γ α) =
            ∑ γ : S, if Y (Fin.last T) = γ then trajectoryProb ν P Y * P γ α else 0 := by
        refine sum_congr rfl fun γ _ ↦ ?_
        split_ifs <;> ring
      rw [hY, sum_ite_eq]
      split_ifs with hYmem
      · rfl
      · exact False.elim (hYmem (mem_univ _))
    · exact False.elim (hmem (mem_univ α))

/-- Joint probability $\mathbb{P}\{Z = i, \bm{Y}\} = \mu(i) \mathbb{P}_i(\bm{Y})$ of component
label $Z = i$ and trajectory $\bm{Y}$ in the Markov chain mixture model (`\label{eq:the_model}`,
lines 260–268 and line 535). -/
def mixtureJointProb (μ : κ → ℝ) (ν : κ → S → ℝ) (P : κ → Matrix S S ℝ)
    (p : κ × (Fin (T + 1) → S)) : ℝ :=
  μ p.1 * trajectoryProb (ν p.1) (P p.1) p.2

lemma mixtureJointProb_def (μ : κ → ℝ) (ν : κ → S → ℝ) (P : κ → Matrix S S ℝ) :
    mixtureJointProb (T := T) μ ν P =
      fun p ↦ μ p.1 * trajectoryProb (ν p.1) (P p.1) p.2 := rfl

@[simp, grind =]
lemma mixtureJointProb_apply (μ : κ → ℝ) (ν : κ → S → ℝ) (P : κ → Matrix S S ℝ)
    (i : κ) (Y : Fin (T + 1) → S) :
    mixtureJointProb μ ν P (i, Y) = μ i * trajectoryProb (ν i) (P i) Y := rfl

/-- Bridge identifying `mixtureJointProb` with `ProbabilityTheory.bayesDiscriminant`. -/
theorem mixtureJointProb_eq_bayesDiscriminant (μ : κ → ℝ) (ν : κ → S → ℝ)
    (P : κ → Matrix S S ℝ) (i : κ) (Y : Fin (T + 1) → S) :
    mixtureJointProb μ ν P (i, Y) =
      bayesDiscriminant μ (fun j ↦ trajectoryProb (ν j) (P j)) i Y := rfl

/-- In a valid Markov chain mixture model, the joint law
$(i, \bm{Y}) \mapsto \mathbb{P}\{Z = i, \bm{Y}\}$ is a finite probability distribution on
$\kappa \times S^{T+1}$. -/
theorem isProbDist_mixtureJointProb [Fintype κ] [Fintype S]
    {μ : κ → ℝ} {ν : κ → S → ℝ} {P : κ → Matrix S S ℝ}
    (hμ : IsProbDist μ) (hν : ∀ i, IsProbDist (ν i)) (hP : ∀ i, IsStochasticMatrix (P i)) :
    IsProbDist (mixtureJointProb (T := T) μ ν P) := by
  refine ⟨fun p ↦ mul_nonneg (hμ.nonneg p.1) (trajectoryProb_nonneg (hν p.1) (hP p.1) p.2), ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [mixtureJointProb_apply, ← mul_sum,
    sum_trajectoryProb_eq_one (hν _) (hP _), mul_one]
  exact hμ.sum_eq_one

/-- Component-label marginal law $\mathbb{P}\{Z = i\} = \sum_{\bm{Y}} \mathbb{P}\{Z = i, \bm{Y}\} =
\mu(i)$ verifying the first equation of `\eqref{eq:the_model}` (line 263). -/
theorem sum_mixtureJointProb_traj [Fintype S]
    {μ : κ → ℝ} {ν : κ → S → ℝ} {P : κ → Matrix S S ℝ}
    (hν : ∀ i, IsProbDist (ν i)) (hP : ∀ i, IsStochasticMatrix (P i)) (i : κ) :
    (∑ Y : Fin (T + 1) → S, mixtureJointProb (T := T) μ ν P (i, Y)) = μ i := by
  simp_rw [mixtureJointProb_apply, ← mul_sum, sum_trajectoryProb_eq_one (hν i) (hP i), mul_one]

/-- Initial-state marginal law $\mathbb{P}\{Y_0 = \alpha \mid Z = i\} = \nu_i(\alpha)$ verifying
the second equation of `\eqref{eq:the_model}` (line 264). -/
theorem sum_trajectoryProb_init [Fintype S] [DecidableEq S]
    (ν : S → ℝ) {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (α : S) :
    (∑ Y : Fin (T + 1) → S, if Y 0 = α then trajectoryProb ν P Y else 0) = ν α := by
  induction T with
  | zero =>
    rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) S).symm]
    simp
  | succ T ih =>
    rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (T + 2) ↦ S)), Fintype.sum_prod_type_right]
    have hstep : ∀ Y : Fin (T + 1) → S,
        (∑ β : S, if (Fin.snoc (α := fun _ ↦ S) Y β) 0 = α then
            trajectoryProb (T := T + 1) ν P (Fin.snoc Y β) else 0) =
          if Y 0 = α then trajectoryProb (T := T) ν P Y else 0 := by
      intro Y
      have h0 : ∀ β : S, (Fin.snoc (α := fun _ ↦ S) Y β) 0 = Y 0 := fun β ↦ by
        change (Fin.snoc (α := fun _ ↦ S) Y β) (0 : Fin (T + 1)).castSucc = Y 0
        simp
      simp_rw [h0]
      split_ifs
      · exact sum_trajectoryProb_snoc ν hP Y
      · exact sum_const_zero
    change (∑ Y : Fin (T + 1) → S, ∑ β : S,
      if (Fin.snoc (α := fun _ ↦ S) Y β) 0 = α then
        trajectoryProb (T := T + 1) ν P (Fin.snoc Y β) else 0) = ν α
    simp_rw [hstep]
    exact ih

/-- Prefix-marginalization identity: summing `trajectoryProb` at horizon $T + d$ over all
continuations after time $T$ recovers the prefix probability `trajectoryProb (T := T)` of
$\bm{\alpha} = (\alpha_0, \dots, \alpha_T)$. -/
theorem sum_trajectoryProb_prefix [Fintype S] [DecidableEq S]
    (ν : S → ℝ) {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (T d : ℕ) (α : Fin (T + 1) → S) :
    (∑ Y : Fin (T + d + 1) → S,
      if (fun t : Fin (T + 1) ↦ Y (Fin.castLE (by omega) t)) = α then
        trajectoryProb (T := T + d) ν P Y
      else 0) = trajectoryProb (T := T) ν P α := by
  induction d with
  | zero =>
    simp_rw [Nat.add_zero]
    simp
  | succ d ih =>
    have hcast : ∀ (Y : Fin (T + d + 1) → S) (β : S),
        (fun t : Fin (T + 1) ↦ (Fin.snoc (α := fun _ ↦ S) Y β) (Fin.castLE (by omega) t)) =
          (fun t : Fin (T + 1) ↦ Y (Fin.castLE (by omega) t)) := by
      intro Y β
      ext t
      have hle : (Fin.castLE (by omega) t : Fin (T + (d + 1) + 1)) =
          (Fin.castLE (by omega) t : Fin (T + d + 1)).castSucc := rfl
      rw [hle, Fin.snoc_castSucc]
    rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (T + (d + 1) + 1) ↦ S)),
      Fintype.sum_prod_type_right]
    change (∑ Y : Fin (T + d + 1) → S, ∑ β : S,
      if (fun t : Fin (T + 1) ↦ (Fin.snoc (α := fun _ ↦ S) Y β) (Fin.castLE (by omega) t)) = α then
        trajectoryProb (T := T + (d + 1)) ν P (Fin.snoc Y β)
      else 0) = trajectoryProb (T := T) ν P α
    have hstep : ∀ Y : Fin (T + d + 1) → S,
        (∑ β : S, if (fun t : Fin (T + 1) ↦
            (Fin.snoc (α := fun _ ↦ S) Y β) (Fin.castLE (by omega) t)) = α then
            trajectoryProb (T := T + (d + 1)) ν P (Fin.snoc Y β) else 0) =
          if (fun t : Fin (T + 1) ↦ Y (Fin.castLE (by omega) t)) = α then
            trajectoryProb (T := T + d) ν P Y else 0 := by
      intro Y
      simp_rw [hcast Y]
      split_ifs
      · exact sum_trajectoryProb_snoc ν hP Y
      · exact sum_const_zero
    simp_rw [hstep]
    exact ih

/-- **Markov property** (`\label{sec:markovian}`, line 228 and `\label{eq:the_model}`,
lines 265–266): for any prefix $\bm{\alpha} = (\alpha_0, \dots, \alpha_t)$ with strictly positive
probability $\mathbb{P}_i(\bm{\alpha}) > 0$ and any next state $\beta \in S$, the conditional
probability $\mathbb{P}_i(Y_{t+1} = \beta \mid Y_0 = \alpha_0, \dots, Y_t = \alpha_t)$ equals
$P_i(\alpha_t, \beta)$, depending only on the immediate past state $\alpha_t$. -/
theorem condProb_trajectoryProb_succ [Fintype S] [DecidableEq S]
    (ν : S → ℝ) {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (t d : ℕ) (α : Fin (t + 1) → S) (β : S)
    (hα : trajectoryProb (T := t) ν P α ≠ 0) :
    (∑ Y : Fin (t + 1 + d + 1) → S,
      if (fun u : Fin (t + 2) ↦ Y (Fin.castLE (by omega) u)) = Fin.snoc α β then
        trajectoryProb (T := t + 1 + d) ν P Y else 0) /
    (∑ Y : Fin (t + 1 + d + 1) → S,
      if (fun u : Fin (t + 1) ↦ Y (Fin.castLE (by omega) u)) = α then
        trajectoryProb (T := t + 1 + d) ν P Y else 0) =
      P (α (Fin.last t)) β := by
  have hnum := sum_trajectoryProb_prefix ν hP (t + 1) d (Fin.snoc α β)
  have hden : (∑ Y : Fin (t + 1 + d + 1) → S,
      if (fun u : Fin (t + 1) ↦ Y (Fin.castLE (by omega) u)) = α then
        trajectoryProb (T := t + 1 + d) ν P Y else 0) =
      trajectoryProb (T := t) ν P α := by
    let e : (Fin (t + (d + 1) + 1) → S) ≃ (Fin (t + 1 + d + 1) → S) :=
      Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl S)
    rw [← Equiv.sum_comp e, ← sum_trajectoryProb_prefix ν hP t (d + 1) α]
    refine sum_congr rfl fun Y _ ↦ ?_
    have hpref : (fun u : Fin (t + 1) ↦ e Y (Fin.castLE (by omega) u)) =
        (fun u : Fin (t + 1) ↦ Y (Fin.castLE (by omega) u)) := by
      ext u
      dsimp only [e, Equiv.arrowCongr_apply, Equiv.refl_apply]
      congr 1
    have htp : trajectoryProb (T := t + 1 + d) ν P (e Y) =
        trajectoryProb (T := t + (d + 1)) ν P Y := by
      simp only [trajectoryProb_apply]
      refine congrArg₂ (· * ·) ?_ ?_
      · dsimp only [e, Equiv.arrowCongr_apply, Equiv.refl_apply]
        congr 1
      · refine Finset.prod_equiv (finCongr (by omega)) (by simp) fun i _ ↦ ?_
        dsimp only [e, Equiv.arrowCongr_apply, Equiv.refl_apply]
        congr 2
    rw [hpref, htp]
  rw [hnum, hden, trajectoryProb_succ]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  exact mul_div_cancel_left₀ _ hα

/-- Marginal probability $\mathbb{P}(\bm{Y}) = \sum_{j=1}^k \mu(j) \mathbb{P}_j(\bm{Y})$ of
observing trajectory $\bm{Y}$ under the Markov chain mixture model (`\label{eq:use_me}`,
line 509). -/
def mixtureMarginalProb [Fintype κ] (μ : κ → ℝ) (ν : κ → S → ℝ) (P : κ → Matrix S S ℝ)
    (Y : Fin (T + 1) → S) : ℝ :=
  ∑ j : κ, μ j * trajectoryProb (ν j) (P j) Y

lemma mixtureMarginalProb_def [Fintype κ] (μ : κ → ℝ) (ν : κ → S → ℝ) (P : κ → Matrix S S ℝ) :
    mixtureMarginalProb (T := T) μ ν P =
      fun Y ↦ ∑ j : κ, μ j * trajectoryProb (ν j) (P j) Y := rfl

@[simp, grind =]
lemma mixtureMarginalProb_apply [Fintype κ] (μ : κ → ℝ) (ν : κ → S → ℝ) (P : κ → Matrix S S ℝ)
    (Y : Fin (T + 1) → S) :
    mixtureMarginalProb μ ν P Y = ∑ j : κ, μ j * trajectoryProb (ν j) (P j) Y := rfl

/-- Bridge identifying `mixtureMarginalProb` with `ProbabilityTheory.bayesMarginalDensity`. -/
theorem mixtureMarginalProb_eq_bayesMarginalDensity [Fintype κ] (μ : κ → ℝ) (ν : κ → S → ℝ)
    (P : κ → Matrix S S ℝ) (Y : Fin (T + 1) → S) :
    mixtureMarginalProb μ ν P Y =
      bayesMarginalDensity μ (fun j ↦ trajectoryProb (ν j) (P j)) Y := rfl

/-- Under a valid Markov chain mixture model, the marginal trajectory distribution
$\bm{Y} \mapsto \mathbb{P}(\bm{Y})$ is a probability distribution on $S^{T+1}$. -/
theorem isProbDist_mixtureMarginalProb [Fintype κ] [Fintype S]
    {μ : κ → ℝ} {ν : κ → S → ℝ} {P : κ → Matrix S S ℝ}
    (hμ : IsProbDist μ) (hν : ∀ i, IsProbDist (ν i)) (hP : ∀ i, IsStochasticMatrix (P i)) :
    IsProbDist (mixtureMarginalProb (T := T) μ ν P) := by
  refine ⟨fun Y ↦ sum_nonneg fun j _ ↦
    mul_nonneg (hμ.nonneg j) (trajectoryProb_nonneg (hν j) (hP j) Y), ?_⟩
  simp only [mixtureMarginalProb_apply]
  rw [sum_comm]
  simp_rw [← mul_sum, sum_trajectoryProb_eq_one (hν _) (hP _), mul_one]
  exact hμ.sum_eq_one

/-- Conditional distribution of the component label $Z$ given the observed trajectory $\bm{Y}$:
$\mathbb{P}\{Z = i \mid \bm{Y}\} =
\frac{\mu(i) \mathbb{P}_i(\bm{Y})}{\sum_{j=1}^k \mu(j) \mathbb{P}_j(\bm{Y})}$
(`\label{eq:use_me}`, lines 508–510). -/
noncomputable def posteriorLabelProb [Fintype κ] (μ : κ → ℝ) (ν : κ → S → ℝ)
    (P : κ → Matrix S S ℝ) (i : κ) (Y : Fin (T + 1) → S) : ℝ :=
  (μ i * trajectoryProb (ν i) (P i) Y) / mixtureMarginalProb μ ν P Y

lemma posteriorLabelProb_def [Fintype κ] (μ : κ → ℝ) (ν : κ → S → ℝ) (P : κ → Matrix S S ℝ) :
    posteriorLabelProb (T := T) μ ν P =
      fun i Y ↦ (μ i * trajectoryProb (ν i) (P i) Y) / mixtureMarginalProb μ ν P Y := rfl

@[simp, grind =]
lemma posteriorLabelProb_apply [Fintype κ] (μ : κ → ℝ) (ν : κ → S → ℝ) (P : κ → Matrix S S ℝ)
    (i : κ) (Y : Fin (T + 1) → S) :
    posteriorLabelProb μ ν P i Y =
      (μ i * trajectoryProb (ν i) (P i) Y) / mixtureMarginalProb μ ν P Y := rfl

/-- Bridge identifying `posteriorLabelProb` with `ProbabilityTheory.bayesPosterior`. -/
theorem posteriorLabelProb_eq_bayesPosterior [Fintype κ] (μ : κ → ℝ) (ν : κ → S → ℝ)
    (P : κ → Matrix S S ℝ) (i : κ) (Y : Fin (T + 1) → S) :
    posteriorLabelProb μ ν P i Y =
      bayesPosterior μ (fun j ↦ trajectoryProb (ν j) (P j)) i Y := rfl

/-- Whenever the marginal probability $\mathbb{P}(\bm{Y})$ is strictly positive, the posterior
component distribution $i \mapsto \mathbb{P}\{Z = i \mid \bm{Y}\}$ is a valid probability
distribution on $\kappa$. -/
theorem isProbDist_posteriorLabelProb [Fintype κ] [Fintype S]
    {μ : κ → ℝ} {ν : κ → S → ℝ} {P : κ → Matrix S S ℝ}
    (hμ : IsProbDist μ) (hν : ∀ i, IsProbDist (ν i)) (hP : ∀ i, IsStochasticMatrix (P i))
    {Y : Fin (T + 1) → S} (hmarg : 0 < mixtureMarginalProb μ ν P Y) :
    IsProbDist (fun i ↦ posteriorLabelProb μ ν P i Y) := by
  refine ⟨fun i ↦ div_nonneg
    (mul_nonneg (hμ.nonneg i) (trajectoryProb_nonneg (hν i) (hP i) Y)) hmarg.le, ?_⟩
  simp_rw [posteriorLabelProb_eq_bayesPosterior]
  exact sum_bayesPosterior_eq_one hmarg.ne'

/-- Exact free-parameter count of the $k$-component, $s$-state Markov chain mixture model:
$(k - 1)$ mixture weights $\mu$, $k(s - 1)$ initialization probabilities $\nu_i$, and
$k s (s - 1)$ transition probabilities $P_i(\alpha, \beta)$ total $k s^2 - 1$ free parameters
(`\label{sec:extension}`, line 272). -/
theorem markovMixtureFreeParamCount (k s : ℤ) :
    (k - 1) + k * (s - 1) + k * s * (s - 1) = k * s ^ 2 - 1 := by
  ring

end MarkovMixtureModel

/-! ### 2. Trajectory Sufficient Statistics and the EM Algorithm -/

section EMAlgorithm

variable {S : Type*} {N k T : ℕ}

/-- Initial-state indicator count $U^n(\alpha) = \mathds{1}\{Y_0^n = \alpha\}$ of a trajectory
$Y : \mathrm{Fin}(T + 1) \to S$ (`\label{alg:em}`, line 294 and `\label{alg:variational}`,
line 406). -/
def initCount [DecidableEq S] (Y : Fin (T + 1) → S) (α : S) : ℕ :=
  if Y 0 = α then 1 else 0

lemma initCount_def [DecidableEq S] (Y : Fin (T + 1) → S) :
    initCount Y = fun α ↦ if Y 0 = α then 1 else 0 := rfl

@[simp, grind =]
lemma initCount_apply [DecidableEq S] (Y : Fin (T + 1) → S) (α : S) :
    initCount Y α = if Y 0 = α then 1 else 0 := rfl

/-- For every trajectory $Y$, the initial-state indicator counts $U(Y, \alpha)$ sum to $1$ over
$\alpha \in S$. -/
theorem sum_initCount_eq_one [Fintype S] [DecidableEq S] (Y : Fin (T + 1) → S) :
    (∑ α : S, initCount Y α) = 1 := by
  simp [initCount_apply]

/-- Transition count
$V^n(\alpha, \beta) = \sum_{t=0}^{T-1} \mathds{1}\{Y_t^n = \alpha,\, Y_{t+1}^n = \beta\}$ of a
trajectory $Y : \mathrm{Fin}(T + 1) \to S$ (`\label{alg:em}`, line 295 and
`\label{alg:variational}`, line 407). -/
def transCount [DecidableEq S] (Y : Fin (T + 1) → S) (α β : S) : ℕ :=
  ∑ t : Fin T, if Y t.castSucc = α ∧ Y t.succ = β then 1 else 0

lemma transCount_def [DecidableEq S] (Y : Fin (T + 1) → S) :
    transCount Y = fun α β ↦ ∑ t : Fin T, if Y t.castSucc = α ∧ Y t.succ = β then 1 else 0 := rfl

@[simp, grind =]
lemma transCount_apply [DecidableEq S] (Y : Fin (T + 1) → S) (α β : S) :
    transCount Y α β = ∑ t : Fin T, if Y t.castSucc = α ∧ Y t.succ = β then 1 else 0 := rfl

/-- For any fixed source state $\alpha$ and trajectory $Y$, the outgoing transition counts
$\sum_{\beta \in S} V(Y, \alpha, \beta)$ equal the number of time steps $0 \le t \le T - 1$ at
which $Y_t = \alpha$. -/
theorem sum_transCount_right [Fintype S] [DecidableEq S] (Y : Fin (T + 1) → S) (α : S) :
    (∑ β : S, transCount Y α β) = ∑ t : Fin T, if Y t.castSucc = α then 1 else 0 := by
  simp only [transCount_apply]
  rw [sum_comm]
  refine sum_congr rfl fun t _ ↦ ?_
  by_cases hα : Y t.castSucc = α
  · simp [hα]
  · simp [hα]

/-- For every trajectory $Y$ of length $T$, the total transition count
$\sum_{\alpha, \beta \in S} V(Y, \alpha, \beta)$ equals $T$. -/
theorem sum_transCount_eq [Fintype S] [DecidableEq S] (Y : Fin (T + 1) → S) :
    (∑ α : S, ∑ β : S, transCount Y α β) = T := by
  simp_rw [sum_transCount_right]
  rw [sum_comm]
  simp

/-- Exact sufficient-statistic factorization of the single-chain trajectory likelihood
(`\label{eq:the_model}`, line 501 vs. `\label{alg:em}`, lines 312–313 and
`\label{alg:variational}`, line 433):
$$\mathbb{P}_i(\bm{Y}) = \Bigl(\prod_{\alpha \in S} \nu_i(\alpha)^{U(\bm{Y}, \alpha)}\Bigr)
  \Bigl(\prod_{\alpha, \beta \in S} P_i(\alpha, \beta)^{V(\bm{Y}, \alpha, \beta)}\Bigr).$$ -/
theorem trajectoryProb_eq_prod_initCount_transCount [Fintype S] [DecidableEq S]
    (ν : S → ℝ) (P : Matrix S S ℝ) (Y : Fin (T + 1) → S) :
    trajectoryProb ν P Y =
      (∏ α : S, ν α ^ initCount Y α) * ∏ α : S, ∏ β : S, P α β ^ transCount Y α β := by
  rw [trajectoryProb_apply]
  congr 1
  · have hinit : (∏ α : S, ν α ^ initCount Y α) = ∏ α : S, if Y 0 = α then ν α else 1 := by
      refine prod_congr rfl fun α _ ↦ ?_
      by_cases h : Y 0 = α <;> simp [initCount_apply, h]
    rw [hinit, prod_ite_eq]
    simp
  · have htrans :
        (∏ α : S, ∏ β : S, P α β ^ transCount Y α β) =
          ∏ t : Fin T, ∏ α : S, ∏ β : S,
            P α β ^ (if Y t.castSucc = α ∧ Y t.succ = β then 1 else 0) := by
      simp_rw [transCount_apply, ← prod_pow_eq_pow_sum]
      refine (prod_congr rfl fun α _ ↦ prod_comm).trans ?_
      exact prod_comm
    rw [htrans]
    refine prod_congr rfl fun t _ ↦ ?_
    have hstep :
        (∏ α : S, ∏ β : S, P α β ^ (if Y t.castSucc = α ∧ Y t.succ = β then 1 else 0)) =
          ∏ α : S, if Y t.castSucc = α then P α (Y t.succ) else 1 := by
      refine prod_congr rfl fun α _ ↦ ?_
      by_cases hα : Y t.castSucc = α
      · simp only [hα, true_and, ite_true]
        have hβ :
            (∏ β : S, P α β ^ (if Y t.succ = β then 1 else 0)) =
              ∏ β : S, if Y t.succ = β then P α β else 1 := by
          refine prod_congr rfl fun β _ ↦ ?_
          by_cases h : Y t.succ = β <;> simp [h]
        rw [hβ, prod_ite_eq]
        simp
      · simp [hα]
    rw [hstep, prod_ite_eq]
    simp

/-- Normalized EM M-step mixture weight update
$\hat{\mu}(i) = \frac{1}{N} \sum_{n=1}^N \hat{\mathbb{P}}\{Z^n = i\}$ (`\label{alg:em}`,
lines 301–302 and 308). -/
noncomputable def emWeightUpdate (γ : Fin N → Fin k → ℝ) (i : Fin k) : ℝ :=
  (∑ n : Fin N, γ n i) / (N : ℝ)

lemma emWeightUpdate_def (γ : Fin N → Fin k → ℝ) :
    emWeightUpdate γ = fun i ↦ (∑ n : Fin N, γ n i) / (N : ℝ) := rfl

@[simp, grind =]
lemma emWeightUpdate_apply (γ : Fin N → Fin k → ℝ) (i : Fin k) :
    emWeightUpdate γ i = (∑ n : Fin N, γ n i) / (N : ℝ) := rfl

/-- When $N \ge 1$ and each responsibility vector $\gamma^n$ is a probability distribution on
`Fin k`, the EM weight update `emWeightUpdate γ` is a valid probability distribution on
`Fin k`. -/
theorem isProbDist_emWeightUpdate [NeZero N] {γ : Fin N → Fin k → ℝ}
    (hγ : ∀ n, IsProbDist (γ n)) : IsProbDist (emWeightUpdate γ) := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  refine ⟨fun i ↦ div_nonneg (sum_nonneg fun n _ ↦ (hγ n).nonneg i) hN.le, ?_⟩
  simp only [emWeightUpdate_apply, ← sum_div]
  rw [sum_comm]
  simp_rw [(hγ _).sum_eq_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact div_self hN.ne'

/-- Normalized EM M-step initial-state distribution update
$\hat{\nu}_i(\alpha) = \frac{\sum_{n=1}^N \gamma^n(i) U^n(\alpha)}{\sum_{n=1}^N \gamma^n(i)}$
(`\label{alg:em}`, lines 303–304 and 308). -/
noncomputable def emInitUpdate [DecidableEq S] (Y : Fin N → Fin (T + 1) → S)
    (γ : Fin N → Fin k → ℝ) (i : Fin k) (α : S) : ℝ :=
  (∑ n : Fin N, γ n i * (initCount (Y n) α : ℝ)) / (∑ n : Fin N, γ n i)

lemma emInitUpdate_def [DecidableEq S] (Y : Fin N → Fin (T + 1) → S) (γ : Fin N → Fin k → ℝ) :
    emInitUpdate Y γ =
      fun i α ↦ (∑ n : Fin N, γ n i * (initCount (Y n) α : ℝ)) / (∑ n : Fin N, γ n i) := rfl

@[simp, grind =]
lemma emInitUpdate_apply [DecidableEq S] (Y : Fin N → Fin (T + 1) → S)
    (γ : Fin N → Fin k → ℝ) (i : Fin k) (α : S) :
    emInitUpdate Y γ i α =
      (∑ n : Fin N, γ n i * (initCount (Y n) α : ℝ)) / (∑ n : Fin N, γ n i) := rfl

/-- When component $i$ has strictly positive total responsibility $\sum_{n=1}^N \gamma^n(i) > 0$
and nonnegative responsibilities $\gamma^n(i) \ge 0$, the EM initial distribution update
`emInitUpdate Y γ i` is a valid probability distribution on $S$. -/
theorem isProbDist_emInitUpdate [Fintype S] [DecidableEq S]
    (Y : Fin N → Fin (T + 1) → S) {γ : Fin N → Fin k → ℝ} {i : Fin k}
    (hγ_nonneg : ∀ n, 0 ≤ γ n i) (hγ_pos : 0 < ∑ n : Fin N, γ n i) :
    IsProbDist (emInitUpdate Y γ i) := by
  refine ⟨fun α ↦ div_nonneg
    (sum_nonneg fun n _ ↦ mul_nonneg (hγ_nonneg n) (Nat.cast_nonneg _)) hγ_pos.le, ?_⟩
  simp only [emInitUpdate_apply, ← sum_div]
  rw [sum_comm]
  have hsum : (∑ n : Fin N, ∑ α : S, γ n i * (initCount (Y n) α : ℝ)) = ∑ n : Fin N, γ n i := by
    refine sum_congr rfl fun n _ ↦ ?_
    rw [← mul_sum, ← Nat.cast_sum, sum_initCount_eq_one, Nat.cast_one, mul_one]
  rw [hsum, div_self hγ_pos.ne']

/-- Normalized EM M-step transition matrix update
$\hat{P}_i(\alpha, \beta) =
\frac{\sum_{n=1}^N \gamma^n(i) V^n(\alpha, \beta)}
{\sum_{\beta'=1}^s \sum_{n=1}^N \gamma^n(i) V^n(\alpha, \beta')}$
(`\label{alg:em}`, lines 305–308). -/
noncomputable def emTransUpdate [Fintype S] [DecidableEq S] (Y : Fin N → Fin (T + 1) → S)
    (γ : Fin N → Fin k → ℝ) (i : Fin k) : Matrix S S ℝ :=
  Matrix.of fun α β ↦
    (∑ n : Fin N, γ n i * (transCount (Y n) α β : ℝ)) /
      (∑ β' : S, ∑ n : Fin N, γ n i * (transCount (Y n) α β' : ℝ))

lemma emTransUpdate_def [Fintype S] [DecidableEq S] (Y : Fin N → Fin (T + 1) → S)
    (γ : Fin N → Fin k → ℝ) (i : Fin k) :
    emTransUpdate Y γ i =
      Matrix.of fun α β ↦
        (∑ n : Fin N, γ n i * (transCount (Y n) α β : ℝ)) /
          (∑ β' : S, ∑ n : Fin N, γ n i * (transCount (Y n) α β' : ℝ)) := rfl

@[simp, grind =]
lemma emTransUpdate_apply [Fintype S] [DecidableEq S] (Y : Fin N → Fin (T + 1) → S)
    (γ : Fin N → Fin k → ℝ) (i : Fin k) (α β : S) :
    emTransUpdate Y γ i α β =
      (∑ n : Fin N, γ n i * (transCount (Y n) α β : ℝ)) /
        (∑ β' : S, ∑ n : Fin N, γ n i * (transCount (Y n) α β' : ℝ)) := rfl

/-- When responsibilities $\gamma^n(i) \ge 0$ and every state $\alpha \in S$ has positive weighted
outgoing transition count, the EM transition update `emTransUpdate Y γ i` is row-stochastic. -/
theorem isStochasticMatrix_emTransUpdate [Fintype S] [DecidableEq S]
    (Y : Fin N → Fin (T + 1) → S) {γ : Fin N → Fin k → ℝ} {i : Fin k}
    (hγ_nonneg : ∀ n, 0 ≤ γ n i)
    (hrow_pos : ∀ α : S, 0 < ∑ β' : S, ∑ n : Fin N, γ n i * (transCount (Y n) α β' : ℝ)) :
    IsStochasticMatrix (emTransUpdate Y γ i) := by
  refine ⟨fun α β ↦ div_nonneg
    (sum_nonneg fun n _ ↦ mul_nonneg (hγ_nonneg n) (Nat.cast_nonneg _)) (hrow_pos α).le,
    fun α ↦ ?_⟩
  simp only [emTransUpdate_apply, ← sum_div]
  exact div_self (hrow_pos α).ne'

/-- Unnormalized E-step responsibility weight
$\hat{\mu}(i) \prod_{\alpha=1}^s \hat{\nu}_i(\alpha)^{U^n(\alpha)}
\prod_{\alpha, \beta=1}^s \hat{P}_i(\alpha, \beta)^{V^n(\alpha, \beta)}$
for trajectory $Y^n$ and component $i$ (`\label{alg:em}`, lines 310–314 and
`\label{alg:variational}`, lines 430–434). -/
def emUnnormResponsibility [Fintype S] [DecidableEq S]
    (μHat : Fin k → ℝ) (νHat : Fin k → S → ℝ) (PHat : Fin k → Matrix S S ℝ)
    (Yn : Fin (T + 1) → S) (i : Fin k) : ℝ :=
  μHat i * (∏ α : S, νHat i α ^ initCount Yn α) *
    (∏ α : S, ∏ β : S, PHat i α β ^ transCount Yn α β)

lemma emUnnormResponsibility_def [Fintype S] [DecidableEq S]
    (μHat : Fin k → ℝ) (νHat : Fin k → S → ℝ) (PHat : Fin k → Matrix S S ℝ)
    (Yn : Fin (T + 1) → S) :
    emUnnormResponsibility μHat νHat PHat Yn =
      fun i ↦ μHat i * (∏ α : S, νHat i α ^ initCount Yn α) *
        (∏ α : S, ∏ β : S, PHat i α β ^ transCount Yn α β) := rfl

@[simp, grind =]
lemma emUnnormResponsibility_apply [Fintype S] [DecidableEq S]
    (μHat : Fin k → ℝ) (νHat : Fin k → S → ℝ) (PHat : Fin k → Matrix S S ℝ)
    (Yn : Fin (T + 1) → S) (i : Fin k) :
    emUnnormResponsibility μHat νHat PHat Yn i =
      μHat i * (∏ α : S, νHat i α ^ initCount Yn α) *
        (∏ α : S, ∏ β : S, PHat i α β ^ transCount Yn α β) := rfl

/-- Exact equality between the sufficient-statistic E-step weight `emUnnormResponsibility` and the
unnormalized Bayes discriminant $\hat{\mu}(i) \mathbb{P}_i(\bm{Y}^n)$. -/
theorem emUnnormResponsibility_eq_mul_trajectoryProb [Fintype S] [DecidableEq S]
    (μHat : Fin k → ℝ) (νHat : Fin k → S → ℝ) (PHat : Fin k → Matrix S S ℝ)
    (Yn : Fin (T + 1) → S) (i : Fin k) :
    emUnnormResponsibility μHat νHat PHat Yn i =
      μHat i * trajectoryProb (νHat i) (PHat i) Yn := by
  rw [emUnnormResponsibility_apply, trajectoryProb_eq_prod_initCount_transCount, mul_assoc]

/-- E-step normalizing constant
$C_n = \sum_{i=1}^k \hat{\mu}(i) \prod_\alpha \hat{\nu}_i(\alpha)^{U^n(\alpha)}
\prod_{\alpha, \beta} \hat{P}_i(\alpha, \beta)^{V^n(\alpha, \beta)}$ chosen so that
$\sum_{i=1}^k \hat{\mathbb{P}}\{Z^n = i\} = 1$ (`\label{alg:em}`, line 315 and
`\label{alg:variational}`, line 435). -/
def emResponsibilityNorm [Fintype S] [DecidableEq S]
    (μHat : Fin k → ℝ) (νHat : Fin k → S → ℝ) (PHat : Fin k → Matrix S S ℝ)
    (Yn : Fin (T + 1) → S) : ℝ :=
  ∑ i : Fin k, emUnnormResponsibility μHat νHat PHat Yn i

lemma emResponsibilityNorm_def [Fintype S] [DecidableEq S]
    (μHat : Fin k → ℝ) (νHat : Fin k → S → ℝ) (PHat : Fin k → Matrix S S ℝ) :
    emResponsibilityNorm (T := T) μHat νHat PHat =
      fun Yn ↦ ∑ i : Fin k, emUnnormResponsibility μHat νHat PHat Yn i := rfl

@[simp, grind =]
lemma emResponsibilityNorm_apply [Fintype S] [DecidableEq S]
    (μHat : Fin k → ℝ) (νHat : Fin k → S → ℝ) (PHat : Fin k → Matrix S S ℝ)
    (Yn : Fin (T + 1) → S) :
    emResponsibilityNorm μHat νHat PHat Yn =
      ∑ i : Fin k, emUnnormResponsibility μHat νHat PHat Yn i := rfl

/-- The E-step normalizing constant $C_n$ coincides with the marginal trajectory probability
`mixtureMarginalProb μHat νHat PHat Yn`. -/
theorem emResponsibilityNorm_eq_mixtureMarginalProb [Fintype S] [DecidableEq S]
    (μHat : Fin k → ℝ) (νHat : Fin k → S → ℝ) (PHat : Fin k → Matrix S S ℝ)
    (Yn : Fin (T + 1) → S) :
    emResponsibilityNorm μHat νHat PHat Yn = mixtureMarginalProb μHat νHat PHat Yn := by
  simp_rw [emResponsibilityNorm_apply, mixtureMarginalProb_apply,
    emUnnormResponsibility_eq_mul_trajectoryProb]

/-- Normalized E-step responsibility update $\hat{\mathbb{P}}\{Z^n = i\}$ (`\label{alg:em}`,
lines 309–315 and `\label{alg:variational}`, lines 429–435). -/
noncomputable def emResponsibilityUpdate [Fintype S] [DecidableEq S]
    (μHat : Fin k → ℝ) (νHat : Fin k → S → ℝ) (PHat : Fin k → Matrix S S ℝ)
    (Yn : Fin (T + 1) → S) (i : Fin k) : ℝ :=
  emUnnormResponsibility μHat νHat PHat Yn i / emResponsibilityNorm μHat νHat PHat Yn

lemma emResponsibilityUpdate_def [Fintype S] [DecidableEq S]
    (μHat : Fin k → ℝ) (νHat : Fin k → S → ℝ) (PHat : Fin k → Matrix S S ℝ)
    (Yn : Fin (T + 1) → S) :
    emResponsibilityUpdate μHat νHat PHat Yn =
      fun i ↦ emUnnormResponsibility μHat νHat PHat Yn i /
        emResponsibilityNorm μHat νHat PHat Yn := rfl

@[simp, grind =]
lemma emResponsibilityUpdate_apply [Fintype S] [DecidableEq S]
    (μHat : Fin k → ℝ) (νHat : Fin k → S → ℝ) (PHat : Fin k → Matrix S S ℝ)
    (Yn : Fin (T + 1) → S) (i : Fin k) :
    emResponsibilityUpdate μHat νHat PHat Yn i =
      emUnnormResponsibility μHat νHat PHat Yn i / emResponsibilityNorm μHat νHat PHat Yn := rfl

/-- The E-step responsibility update `emResponsibilityUpdate` coincides with the posterior label
probability `posteriorLabelProb`. -/
theorem emResponsibilityUpdate_eq_posteriorLabelProb [Fintype S] [DecidableEq S]
    (μHat : Fin k → ℝ) (νHat : Fin k → S → ℝ) (PHat : Fin k → Matrix S S ℝ)
    (Yn : Fin (T + 1) → S) (i : Fin k) :
    emResponsibilityUpdate μHat νHat PHat Yn i =
      posteriorLabelProb μHat νHat PHat i Yn := by
  rw [emResponsibilityUpdate_apply, posteriorLabelProb_apply,
    emUnnormResponsibility_eq_mul_trajectoryProb, emResponsibilityNorm_eq_mixtureMarginalProb]

/-- Whenever the normalizing constant $C_n > 0$ and the unnormalized weights are nonnegative,
the E-step responsibility update forms a probability distribution on `Fin k`
($\sum_{i=1}^k \hat{\mathbb{P}}\{Z^n = i\} = 1$, line 315). -/
theorem isProbDist_emResponsibilityUpdate [Fintype S] [DecidableEq S]
    {μHat : Fin k → ℝ} {νHat : Fin k → S → ℝ} {PHat : Fin k → Matrix S S ℝ}
    {Yn : Fin (T + 1) → S}
    (hnonneg : ∀ i, 0 ≤ emUnnormResponsibility μHat νHat PHat Yn i)
    (hC : 0 < emResponsibilityNorm μHat νHat PHat Yn) :
    IsProbDist (emResponsibilityUpdate μHat νHat PHat Yn) := by
  refine ⟨fun i ↦ div_nonneg (hnonneg i) hC.le, ?_⟩
  simp only [emResponsibilityUpdate_apply, ← sum_div, ← emResponsibilityNorm_apply]
  exact div_self hC.ne'

/-- EM log-likelihood $\mathcal{L} = \sum_{n=1}^N \log C_n$ across the $N$ observed trajectories
(`\label{alg:em}`, line 316). -/
noncomputable def emLogLikelihood [Fintype S] [DecidableEq S]
    (μHat : Fin k → ℝ) (νHat : Fin k → S → ℝ) (PHat : Fin k → Matrix S S ℝ)
    (Y : Fin N → Fin (T + 1) → S) : ℝ :=
  ∑ n : Fin N, Real.log (emResponsibilityNorm μHat νHat PHat (Y n))

lemma emLogLikelihood_def [Fintype S] [DecidableEq S]
    (μHat : Fin k → ℝ) (νHat : Fin k → S → ℝ) (PHat : Fin k → Matrix S S ℝ)
    (Y : Fin N → Fin (T + 1) → S) :
    emLogLikelihood μHat νHat PHat Y =
      ∑ n : Fin N, Real.log (emResponsibilityNorm μHat νHat PHat (Y n)) := rfl

end EMAlgorithm

end Papers.arxiv_2406_04653
