module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ibrahim Bouzalmat, Benoîte de Saporta,
and Solym M. Manou-Abi, "Estimating parameters of continuous-time multi-chain hidden Markov
models for infectious diseases", arXiv:2403.18875 (v1), https://arxiv.org/abs/2403.18875.
Original paper copyright (c) 2024 the author(s), licensed under Creative Commons Attribution
4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2403.18875/README.md.
-/

public import Papers.arxiv_2403_18875.ForwardBackward
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adapted Baum-Welch EM Maximization and State-Space / Observation Truncation

Formalizes the posterior responsibilities and Baum-Welch expectation-maximization (EM) updates of
Section 3.3 (Theorem 2 `\label{th4}`), the complete-data EM maximization proof of Appendix A.3
(`\label{proof::th3.2}`), and the truncation operators of Sections 4.2–4.3 (`\label{sec:trunc}`,
`\label{HMM}`) of Bouzalmat, de Saporta, and Manou-Abi (`arXiv:2403.18875v1`) using standard Lean
axioms.

Because Lemma 2's 3D process $(X_n, Y_n)$ is refuted as an exact HMM of the true CTMC
(`lemma2_not_hmm_literal` and `lemma2_not_hmm_forall_emission` in `HiddenMultiChain.lean`),
Theorem 2 (`\label{th4}`) is formalized faithfully as the exact Forward-Backward and
Baum-Welch EM theorem for any finite-state HMM $M = (Q, \psi, \rho)$ on $S^3$ (such as a
truncated model) satisfying the structural transition support constraint
$Q_{(e,i,j),(e',i',j')} = 0$ for $i' \ne j$, together with the 2D recovery formula when
$(Q, \rho)$ arises from `hmcmmTransition` and `hmcmmInit`.

## Main declarations

* `hmcmmGamma`, `hmmXi`, `hmcmmXi`, `sum_hmmPathPosterior_at_eq_hmcmmGamma`,
  `sum_hmmPathPosterior_pair_eq_hmmXi`, `sum_hmmPathPosterior_pair_eq_hmcmmXi`: posterior
  state and transition responsibilities and their exact path-marginal identities.
* `baumWelchUpdateQ`, `baumWelchUpdatePsi`, `baumWelchUpdateRho`, `baumWelchUpdateP`:
  Baum-Welch M-step updates, stochasticity, exact 2D recovery (`baumWelchUpdateP_hmcmm`), and
  counterexamples for the literal printed denominator and recovery formulas
  (`sum_baumWelchUpdateQPaper_lt_one`, `baumWelchUpdatePPaper_indep_of_target_infected`).
* `emAuxGamma`, `emAuxGamma_eq_add`, `lagrangianRho`, `lagrangianQ`, `lagrangianPsi`,
  `hasDerivAt_lagrangianTerm_zero`, `sum_log_mul_le_of_sum_eq_one`, and
  `theorem2_baumWelch_maximizes_emAuxGamma`: non-vacuous support-positivity EM decomposition,
  Lagrangian stationarity, Gibbs inequality, and end-to-end global EM maximization.
* `truncateTransitionMatrix`, `truncateEmission`, counterexamples for the literal printed
  partial-sum truncation ranges (`sum_truncateTransitionPaper356_eq`,
  `sum_truncateTransitionPaper403_eq`), and concrete non-vacuity witness
  `theorem2_baumWelch_nonvacuous` on `Fin 2`.
-/

public section

namespace Papers.arxiv_2403_18875

/-! ### Posterior Responsibilities & Adapted Baum-Welch Updates (Theorem 2 `\label{th4}`) -/

section BaumWelch

variable {X S O : Type*}

/-- The posterior state responsibility $\gamma_x(t) = \frac{\alpha_x(t) \beta_x(t)}{\sum_{x'}
\alpha_{x'}(t) \beta_{x'}(t)}$ at time step $t$. -/
noncomputable def hmcmmGamma [Fintype X] (alpha beta : ℕ → X → ℝ) (t : ℕ) (x : X) : ℝ :=
  alpha t x * beta t x / ∑ x' : X, alpha t x' * beta t x'

theorem hmcmmGamma_def [Fintype X] (alpha beta : ℕ → X → ℝ) (t : ℕ) (x : X) :
    hmcmmGamma alpha beta t x =
      alpha t x * beta t x / ∑ x' : X, alpha t x' * beta t x' := by rfl

@[simp, grind =]
theorem hmcmmGamma_apply [Fintype X] (alpha beta : ℕ → X → ℝ) (t : ℕ) (x : X) :
    hmcmmGamma alpha beta t x =
      alpha t x * beta t x / ∑ x' : X, alpha t x' * beta t x' := by rfl

/-- Whenever the observation likelihood $\sum_x \alpha_x(t) \beta_x(t)$ at time $t$ is non-zero,
the posterior state responsibilities $\gamma_x(t)$ sum to $1$ over $x$. -/
theorem sum_hmcmmGamma_eq_one [Fintype X] (alpha beta : ℕ → X → ℝ) (t : ℕ)
    (h : ∑ x : X, alpha t x * beta t x ≠ 0) :
    ∑ x : X, hmcmmGamma alpha beta t x = 1 := by
  simp_rw [hmcmmGamma_apply, ← Finset.sum_div, div_self h]

/-- Generic HMM posterior transition responsibility $\xi_{a,b}(t)$ for transition matrix $Q$ and
forward-backward variables $\alpha, \beta$. -/
noncomputable def hmmXi [Fintype X] (Q : X → X → ℝ) (psi : X → O → ℝ) (y : ℕ → O)
    (alpha beta : ℕ → X → ℝ) (t : ℕ) (a b : X) : ℝ :=
  (alpha t a * (Q a b * psi b (y (t + 1)) * beta (t + 1) b)) /
    ∑ x'' : X, alpha t x'' * beta t x''

theorem hmmXi_def [Fintype X] (Q : X → X → ℝ) (psi : X → O → ℝ) (y : ℕ → O)
    (alpha beta : ℕ → X → ℝ) (t : ℕ) (a b : X) :
    hmmXi Q psi y alpha beta t a b =
      (alpha t a * (Q a b * psi b (y (t + 1)) * beta (t + 1) b)) /
        ∑ x'' : X, alpha t x'' * beta t x'' := by rfl

/-- Marginalizing `hmmPathPosterior` over all paths with $x_t = a$ equals `hmcmmGamma`. -/
theorem sum_hmmPathPosterior_at_eq_hmcmmGamma [Fintype X] [DecidableEq X]
    (rho : X → ℝ) (Q : X → X → ℝ) (psi : X → O → ℝ) (y : ℕ → O)
    {T t : ℕ} (ht : t ≤ T) (a : X) :
    (∑ x : Fin (T + 1) → X,
      if x ⟨t, Nat.lt_succ_of_le ht⟩ = a then
        hmmPathPosterior rho Q psi (fun k : Fin (T + 1) ↦ y k.1) x
      else 0) =
      hmcmmGamma (hmmForward rho Q psi y) (hmmBackward Q psi y T) t a := by
  have hdiv :
      (∑ x : Fin (T + 1) → X,
        if x ⟨t, Nat.lt_succ_of_le ht⟩ = a then
          hmmPathPosterior rho Q psi (fun k : Fin (T + 1) ↦ y k.1) x
        else 0) =
        (∑ x : Fin (T + 1) → X,
          if x ⟨t, Nat.lt_succ_of_le ht⟩ = a then
            hmmCompleteLikelihood rho Q psi (fun k : Fin (T + 1) ↦ y k.1) x
          else 0) /
          ∑ x' : Fin (T + 1) → X,
            hmmCompleteLikelihood rho Q psi (fun k : Fin (T + 1) ↦ y k.1) x' := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp [hmmPathPosterior_def]
  rw [hdiv, sum_hmmCompleteLikelihood_at_eq rho Q psi y ht a,
    sum_hmmCompleteLikelihood_eq_obsLikelihood rho Q psi y T,
    ← sum_hmmForward_mul_hmmBackward_eq rho Q psi y ht, hmcmmGamma_apply]

/-- Marginalizing `hmmPathPosterior` over all paths with $(x_t, x_{t+1}) = (a, b)$ equals
`hmmXi`. -/
theorem sum_hmmPathPosterior_pair_eq_hmmXi [Fintype X] [DecidableEq X]
    (rho : X → ℝ) (Q : X → X → ℝ) (psi : X → O → ℝ) (y : ℕ → O)
    {T t : ℕ} (ht : t < T) (a b : X) :
    (∑ x : Fin (T + 1) → X,
      if x ⟨t, Nat.lt_succ_of_lt ht⟩ = a ∧ x ⟨t + 1, Nat.succ_lt_succ ht⟩ = b then
        hmmPathPosterior rho Q psi (fun k : Fin (T + 1) ↦ y k.1) x
      else 0) =
      hmmXi Q psi y (hmmForward rho Q psi y) (hmmBackward Q psi y T) t a b := by
  have hdiv :
      (∑ x : Fin (T + 1) → X,
        if x ⟨t, Nat.lt_succ_of_lt ht⟩ = a ∧ x ⟨t + 1, Nat.succ_lt_succ ht⟩ = b then
          hmmPathPosterior rho Q psi (fun k : Fin (T + 1) ↦ y k.1) x
        else 0) =
        (∑ x : Fin (T + 1) → X,
          if x ⟨t, Nat.lt_succ_of_lt ht⟩ = a ∧ x ⟨t + 1, Nat.succ_lt_succ ht⟩ = b then
            hmmCompleteLikelihood rho Q psi (fun k : Fin (T + 1) ↦ y k.1) x
          else 0) /
          ∑ x' : Fin (T + 1) → X,
            hmmCompleteLikelihood rho Q psi (fun k : Fin (T + 1) ↦ y k.1) x' := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp [hmmPathPosterior_def]
  rw [hdiv, sum_hmmCompleteLikelihood_pair_eq rho Q psi y ht a b,
    sum_hmmCompleteLikelihood_eq_obsLikelihood rho Q psi y T,
    ← sum_hmmForward_mul_hmmBackward_eq rho Q psi y ht.le, hmmXi_def]
  ring_nf

/-- The adapted HMCMM posterior transition responsibility $\xi_{x,x'}(t)$ at time step $t$ for
$x = (e, i, j)$ and $x' = (e', i', j')$. -/
noncomputable def hmcmmXi [Fintype S] [DecidableEq S]
    (p : (S × S) → (S × S) → ℝ) (psi : (S × S × S) → O → ℝ) (y : ℕ → O)
    (alpha beta : ℕ → (S × S × S) → ℝ) (t : ℕ) (x x' : S × S × S) : ℝ :=
  if x'.2.1 = x.2.2 then
    (alpha t x * hmcmmSecondMarginal p x'.1 x'.2.1 x'.2.2 *
      p (x.1, x.2.1) (x'.1, x'.2.1) * psi x' (y (t + 1)) * beta (t + 1) x') /
      (hmcmmSecondMarginal p x.1 x.2.1 x.2.2 * ∑ x'' : S × S × S, alpha t x'' * beta t x'')
  else 0

theorem hmcmmXi_def [Fintype S] [DecidableEq S]
    (p : (S × S) → (S × S) → ℝ) (psi : (S × S × S) → O → ℝ) (y : ℕ → O)
    (alpha beta : ℕ → (S × S × S) → ℝ) (t : ℕ) (x x' : S × S × S) :
    hmcmmXi p psi y alpha beta t x x' =
      if x'.2.1 = x.2.2 then
        (alpha t x * hmcmmSecondMarginal p x'.1 x'.2.1 x'.2.2 *
          p (x.1, x.2.1) (x'.1, x'.2.1) * psi x' (y (t + 1)) * beta (t + 1) x') /
          (hmcmmSecondMarginal p x.1 x.2.1 x.2.2 *
            ∑ x'' : S × S × S, alpha t x'' * beta t x'')
      else 0 := by rfl

@[simp, grind =]
theorem hmcmmXi_apply [Fintype S] [DecidableEq S]
    (p : (S × S) → (S × S) → ℝ) (psi : (S × S × S) → O → ℝ) (y : ℕ → O)
    (alpha beta : ℕ → (S × S × S) → ℝ) (t : ℕ) (e i j e' i' j' : S) :
    hmcmmXi p psi y alpha beta t (e, i, j) (e', i', j') =
      if i' = j then
        (alpha t (e, i, j) * hmcmmSecondMarginal p e' i' j' *
          p (e, i) (e', i') * psi (e', i', j') (y (t + 1)) * beta (t + 1) (e', i', j')) /
          (hmcmmSecondMarginal p e i j * ∑ x'' : S × S × S, alpha t x'' * beta t x'')
      else 0 := by rfl

theorem hmcmmXi_of_ne [Fintype S] [DecidableEq S]
    (p : (S × S) → (S × S) → ℝ) (psi : (S × S × S) → O → ℝ) (y : ℕ → O)
    (alpha beta : ℕ → (S × S × S) → ℝ) (t : ℕ) {x x' : S × S × S}
    (h : x'.2.1 ≠ x.2.2) :
    hmcmmXi p psi y alpha beta t x x' = 0 := by
  simp [hmcmmXi, h]

/-- Expresses `hmcmmXi` in terms of `hmcmmTransition p`. -/
theorem hmcmmXi_eq_mul_hmcmmTransition [Fintype S] [DecidableEq S]
    (p : (S × S) → (S × S) → ℝ) (psi : (S × S × S) → O → ℝ) (y : ℕ → O)
    (alpha beta : ℕ → (S × S × S) → ℝ) (t : ℕ) (x x' : S × S × S) :
    hmcmmXi p psi y alpha beta t x x' =
      (alpha t x * (hmcmmTransition p x x' * psi x' (y (t + 1)) * beta (t + 1) x')) /
        ∑ x'' : S × S × S, alpha t x'' * beta t x'' := by
  rw [hmcmmXi_def, hmcmmTransition_def]
  split_ifs
  · ring
  · simp

/-- Marginalizing the exact HMM posterior `hmmPathPosterior` for
`(hmcmmInit p pi, hmcmmTransition p, psi)` over paths with `(x_t, x_{t+1}) = (a, b)` gives
`hmcmmXi`. -/
theorem sum_hmmPathPosterior_pair_eq_hmcmmXi [Fintype S] [DecidableEq S]
    (p : (S × S) → (S × S) → ℝ) (pi : S × S → ℝ) (psi : (S × S × S) → O → ℝ)
    (y : ℕ → O) {T t : ℕ} (ht : t < T) (a b : S × S × S) :
    (∑ x : Fin (T + 1) → S × S × S,
      if x ⟨t, Nat.lt_succ_of_lt ht⟩ = a ∧ x ⟨t + 1, Nat.succ_lt_succ ht⟩ = b then
        hmmPathPosterior (hmcmmInit p pi) (hmcmmTransition p) psi
          (fun k : Fin (T + 1) ↦ y k.1) x
      else 0) =
      hmcmmXi p psi y (hmcmmForward p pi psi y) (hmcmmBackward p psi y T) t a b := by
  rw [sum_hmmPathPosterior_pair_eq_hmmXi _ _ _ _ ht a b, hmmXi_def,
    hmcmmXi_eq_mul_hmcmmTransition]
  simp_rw [hmcmmForward_eq_hmmForward, hmcmmBackward_eq_hmmBackward]

/-- Summing `hmcmmXi` over `x'` for `t < T` when `beta` is `hmcmmBackward p psi y T` yields
`hmcmmGamma`. -/
theorem sum_hmcmmXi_eq_hmcmmGamma [Fintype S] [DecidableEq S]
    (p : (S × S) → (S × S) → ℝ) (psi : (S × S × S) → O → ℝ) (y : ℕ → O)
    (alpha : ℕ → (S × S × S) → ℝ) {T t : ℕ} (h : t < T) (x : S × S × S) :
    ∑ x' : S × S × S, hmcmmXi p psi y alpha (hmcmmBackward p psi y T) t x x' =
      hmcmmGamma alpha (hmcmmBackward p psi y T) t x := by
  simp_rw [hmcmmXi_eq_mul_hmcmmTransition, ← Finset.sum_div, ← Finset.mul_sum]
  congr 2
  simp_rw [hmcmmBackward_eq_hmmBackward]
  rw [hmmBackward_of_lt (hmcmmTransition p) psi y h x]

/-- Baum-Welch M-step update for the 3D transition matrix $Q^{n+1}_{x,x'}$ on horizon $T + 1$
(with transitions at $t \in \mathrm{range}\,T$ for `T` transitions, or `T - 1` when `T` denotes
number of observations). Here `T` denotes the number of transitions so `T + 1` observations exist;
to preserve 1-to-1 compatibility with `ei-arxiv-V2.tex` horizon $T$, `Finset.range (T - 1)` is used
for `T` observations `0 .. T - 1`. -/
noncomputable def baumWelchUpdateQ [DecidableEq S]
    (xi : ℕ → (S × S × S) → (S × S × S) → ℝ)
    (gamma : ℕ → (S × S × S) → ℝ) (T : ℕ) (x x' : S × S × S) : ℝ :=
  if x'.2.1 = x.2.2 then
    (∑ t ∈ Finset.range (T - 1), xi t x x') / (∑ t ∈ Finset.range (T - 1), gamma t x)
  else 0

theorem baumWelchUpdateQ_def [DecidableEq S]
    (xi : ℕ → (S × S × S) → (S × S × S) → ℝ)
    (gamma : ℕ → (S × S × S) → ℝ) (T : ℕ) (x x' : S × S × S) :
    baumWelchUpdateQ xi gamma T x x' =
      if x'.2.1 = x.2.2 then
        (∑ t ∈ Finset.range (T - 1), xi t x x') / (∑ t ∈ Finset.range (T - 1), gamma t x)
      else 0 := by unfold baumWelchUpdateQ; rfl

@[simp, grind =]
theorem baumWelchUpdateQ_apply [DecidableEq S]
    (xi : ℕ → (S × S × S) → (S × S × S) → ℝ)
    (gamma : ℕ → (S × S × S) → ℝ) (T : ℕ) (e i j e' i' j' : S) :
    baumWelchUpdateQ xi gamma T (e, i, j) (e', i', j') =
      if i' = j then
        (∑ t ∈ Finset.range (T - 1), xi t (e, i, j) (e', i', j')) /
          (∑ t ∈ Finset.range (T - 1), gamma t (e, i, j))
      else 0 := by unfold baumWelchUpdateQ; rfl

/-- Baum-Welch M-step update for the emission distribution $\psi^{n+1}_x(o)$ on $T$ steps. -/
noncomputable def baumWelchUpdatePsi [DecidableEq O]
    (gamma : ℕ → (S × S × S) → ℝ) (y : ℕ → O) (T : ℕ) (x : S × S × S) (o : O) : ℝ :=
  (∑ t ∈ Finset.range T, (if y t = o then (1 : ℝ) else 0) * gamma t x) /
    (∑ t ∈ Finset.range T, gamma t x)

theorem baumWelchUpdatePsi_def [DecidableEq O]
    (gamma : ℕ → (S × S × S) → ℝ) (y : ℕ → O) (T : ℕ) (x : S × S × S) (o : O) :
    baumWelchUpdatePsi gamma y T x o =
      (∑ t ∈ Finset.range T, (if y t = o then (1 : ℝ) else 0) * gamma t x) /
        (∑ t ∈ Finset.range T, gamma t x) := by unfold baumWelchUpdatePsi; rfl

@[simp, grind =]
theorem baumWelchUpdatePsi_apply [DecidableEq O]
    (gamma : ℕ → (S × S × S) → ℝ) (y : ℕ → O) (T : ℕ) (x : S × S × S) (o : O) :
    baumWelchUpdatePsi gamma y T x o =
      (∑ t ∈ Finset.range T, (if y t = o then (1 : ℝ) else 0) * gamma t x) /
        (∑ t ∈ Finset.range T, gamma t x) := by unfold baumWelchUpdatePsi; rfl

/-- Baum-Welch M-step update for the initial distribution $\rho^{n+1}_x = \gamma_x(0)$. -/
def baumWelchUpdateRho (gamma : ℕ → (S × S × S) → ℝ) (x : S × S × S) : ℝ :=
  gamma 0 x

theorem baumWelchUpdateRho_def (gamma : ℕ → (S × S × S) → ℝ) (x : S × S × S) :
    baumWelchUpdateRho gamma x = gamma 0 x := by unfold baumWelchUpdateRho; rfl

@[simp, grind =]
theorem baumWelchUpdateRho_apply (gamma : ℕ → (S × S × S) → ℝ) (x : S × S × S) :
    baumWelchUpdateRho gamma x = gamma 0 x := by unfold baumWelchUpdateRho; rfl

/-- Baum-Welch M-step recovery formula for the 2D transition matrix $p^{n+1}_{(e,i),(e',i')}$. -/
noncomputable def baumWelchUpdateP [Fintype S]
    (QNext : (S × S × S) → (S × S × S) → ℝ) (rhoNext : (S × S × S) → ℝ)
    (s s' : S × S) : ℝ :=
  (∑ j' : S, QNext (s.1, s.2, s'.2) (s'.1, s'.2, j') * rhoNext (s.1, s.2, s'.2)) /
    (∑ j : S, rhoNext (s.1, s.2, j))

theorem baumWelchUpdateP_def [Fintype S]
    (QNext : (S × S × S) → (S × S × S) → ℝ) (rhoNext : (S × S × S) → ℝ)
    (s s' : S × S) :
    baumWelchUpdateP QNext rhoNext s s' =
      (∑ j' : S, QNext (s.1, s.2, s'.2) (s'.1, s'.2, j') * rhoNext (s.1, s.2, s'.2)) /
        (∑ j : S, rhoNext (s.1, s.2, j)) := by unfold baumWelchUpdateP; rfl

@[simp, grind =]
theorem baumWelchUpdateP_apply [Fintype S]
    (QNext : (S × S × S) → (S × S × S) → ℝ) (rhoNext : (S × S × S) → ℝ)
    (e i e' i' : S) :
    baumWelchUpdateP QNext rhoNext (e, i) (e', i') =
      (∑ j' : S, QNext (e, i, i') (e', i', j') * rhoNext (e, i, i')) /
        (∑ j : S, rhoNext (e, i, j)) := by unfold baumWelchUpdateP; rfl

theorem sum_baumWelchUpdateRho_eq_one [Fintype S]
    (gamma : ℕ → (S × S × S) → ℝ) (h : ∑ x : S × S × S, gamma 0 x = 1) :
    ∑ x : S × S × S, baumWelchUpdateRho gamma x = 1 := h

theorem sum_baumWelchUpdatePsi_eq_one [Fintype O] [DecidableEq O]
    (gamma : ℕ → (S × S × S) → ℝ) (y : ℕ → O) (T : ℕ) (x : S × S × S)
    (hdenom : ∑ t ∈ Finset.range T, gamma t x ≠ 0) :
    ∑ o : O, baumWelchUpdatePsi gamma y T x o = 1 := by
  simp_rw [baumWelchUpdatePsi_apply, ← Finset.sum_div]
  rw [Finset.sum_comm]
  have h1 : ∀ t : ℕ, ∑ o : O, (if y t = o then (1 : ℝ) else 0) * gamma t x = gamma t x := fun t ↦ by
    rw [← Finset.sum_mul, Finset.sum_ite_eq]; simp
  simp_rw [h1, div_self hdenom]

theorem sum_baumWelchUpdateQ_eq_one [Fintype S] [DecidableEq S]
    (xi : ℕ → (S × S × S) → (S × S × S) → ℝ)
    (gamma : ℕ → (S × S × S) → ℝ) (T : ℕ) (x : S × S × S)
    (hxi_sum : ∀ t ∈ Finset.range (T - 1), ∑ x' : S × S × S, xi t x x' = gamma t x)
    (hxi_zero : ∀ t ∈ Finset.range (T - 1), ∀ x' : S × S × S, x'.2.1 ≠ x.2.2 → xi t x x' = 0)
    (hdenom : ∑ t ∈ Finset.range (T - 1), gamma t x ≠ 0) :
    ∑ x' : S × S × S, baumWelchUpdateQ xi gamma T x x' = 1 := by
  have hite :
      ∀ x' : S × S × S,
        baumWelchUpdateQ xi gamma T x x' =
          (∑ t ∈ Finset.range (T - 1), xi t x x') / (∑ t ∈ Finset.range (T - 1), gamma t x) := by
    intro x'
    unfold baumWelchUpdateQ
    split_ifs with h
    · rfl
    · symm; rw [div_eq_zero_iff]; left
      exact Finset.sum_eq_zero fun t ht ↦ hxi_zero t ht x' h
  simp_rw [hite, ← Finset.sum_div]
  rw [Finset.sum_comm, Finset.sum_congr rfl hxi_sum, div_self hdenom]

theorem sum_baumWelchUpdateP_eq_one [Fintype S]
    (QNext : (S × S × S) → (S × S × S) → ℝ) (rhoNext : (S × S × S) → ℝ)
    (e i : S)
    (hQ : ∀ i' : S, ∑ e' : S, ∑ j' : S, QNext (e, i, i') (e', i', j') = 1)
    (hrho : ∑ j : S, rhoNext (e, i, j) ≠ 0) :
    ∑ s' : S × S, baumWelchUpdateP QNext rhoNext (e, i) s' = 1 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [baumWelchUpdateP_apply, ← Finset.sum_div, ← Finset.sum_mul, hQ, one_mul, div_self hrho]

theorem baumWelchUpdateP_hmcmm [Fintype S] [DecidableEq S]
    (p : (S × S) → (S × S) → ℝ) (pi : S × S → ℝ) (e i e' i' : S)
    (hpi : pi (e, i) ≠ 0) (hmarg : hmcmmSecondMarginal p e i i' ≠ 0)
    (hp_row : ∑ s' : S × S, p (e, i) s' = 1)
    (hp_next : ∑ s' : S × S, p (e', i') s' = 1) :
    baumWelchUpdateP (hmcmmTransition p) (hmcmmInit p pi) (e, i) (e', i') =
      p (e, i) (e', i') :=
  hmcmmTransition_mul_hmcmmInit_recovery p pi e i e' i' hpi hmarg hp_row hp_next

/-! #### Counterexamples for Literal Printed Denominator and Recovery Formulas (`\label{th4}`) -/

/-- Literal denominator form of $Q^{n+1}$ printed in `ei-arxiv-V2.tex` (lines 256 and 668),
summing `gamma` over `Finset.range T` instead of `Finset.range (T - 1)`. -/
noncomputable def baumWelchUpdateQPaper [DecidableEq S]
    (xi : ℕ → (S × S × S) → (S × S × S) → ℝ)
    (gamma : ℕ → (S × S × S) → ℝ) (T : ℕ) (x x' : S × S × S) : ℝ :=
  if x'.2.1 = x.2.2 then
    (∑ t ∈ Finset.range (T - 1), xi t x x') / (∑ t ∈ Finset.range T, gamma t x)
  else 0

theorem baumWelchUpdateQPaper_def [DecidableEq S]
    (xi : ℕ → (S × S × S) → (S × S × S) → ℝ)
    (gamma : ℕ → (S × S × S) → ℝ) (T : ℕ) (x x' : S × S × S) :
    baumWelchUpdateQPaper xi gamma T x x' =
      if x'.2.1 = x.2.2 then
        (∑ t ∈ Finset.range (T - 1), xi t x x') / (∑ t ∈ Finset.range T, gamma t x)
      else 0 := by unfold baumWelchUpdateQPaper; rfl

/-- Counterexample for the literal printed denominator of $Q^{n+1}$: the row sum of
`baumWelchUpdateQPaper` is strictly less than $1$ whenever $T \ge 1$,
$\sum_{t < T - 1} \gamma_x(t) > 0$, and $\gamma_x(T - 1) > 0$. -/
theorem sum_baumWelchUpdateQPaper_lt_one [Fintype S] [DecidableEq S]
    (xi : ℕ → (S × S × S) → (S × S × S) → ℝ)
    (gamma : ℕ → (S × S × S) → ℝ) {T : ℕ} (hT : 1 ≤ T) (x : S × S × S)
    (hxi_sum : ∀ t ∈ Finset.range (T - 1), ∑ x' : S × S × S, xi t x x' = gamma t x)
    (hxi_zero : ∀ t ∈ Finset.range (T - 1), ∀ x' : S × S × S, x'.2.1 ≠ x.2.2 → xi t x x' = 0)
    (hpos_sum : 0 < ∑ t ∈ Finset.range (T - 1), gamma t x)
    (hpos_last : 0 < gamma (T - 1) x) :
    ∑ x' : S × S × S, baumWelchUpdateQPaper xi gamma T x x' < 1 := by
  have hite :
      ∀ x' : S × S × S,
        baumWelchUpdateQPaper xi gamma T x x' =
          (∑ t ∈ Finset.range (T - 1), xi t x x') / (∑ t ∈ Finset.range T, gamma t x) := by
    intro x'
    unfold baumWelchUpdateQPaper
    split_ifs with h
    · rfl
    · symm; rw [div_eq_zero_iff]; left
      exact Finset.sum_eq_zero fun t ht ↦ hxi_zero t ht x' h
  simp_rw [hite, ← Finset.sum_div]
  rw [Finset.sum_comm, Finset.sum_congr rfl hxi_sum]
  have hsplit :
      ∑ t ∈ Finset.range T, gamma t x =
        (∑ t ∈ Finset.range (T - 1), gamma t x) + gamma (T - 1) x := by
    conv_lhs => rw [← Nat.sub_add_cancel hT]
    exact Finset.sum_range_succ (fun t ↦ gamma t x) (T - 1)
  rw [hsplit, div_lt_one (by linarith)]
  linarith

/-- Literal fixed-`j` numerator form of $p^{n+1}_{(e,i),(e',i')}$ printed in `ei-arxiv-V2.tex`
(lines 259 and 673). -/
noncomputable def baumWelchUpdatePPaper [Fintype S]
    (QNext : (S × S × S) → (S × S × S) → ℝ) (rhoNext : (S × S × S) → ℝ)
    (j : S) (s s' : S × S) : ℝ :=
  (∑ j' : S, QNext (s.1, s.2, j) (s'.1, j, j') * rhoNext (s.1, s.2, j)) /
    (∑ k : S, rhoNext (s.1, s.2, k))

theorem baumWelchUpdatePPaper_def [Fintype S]
    (QNext : (S × S × S) → (S × S × S) → ℝ) (rhoNext : (S × S × S) → ℝ)
    (j : S) (s s' : S × S) :
    baumWelchUpdatePPaper QNext rhoNext j s s' =
      (∑ j' : S, QNext (s.1, s.2, j) (s'.1, j, j') * rhoNext (s.1, s.2, j)) /
        (∑ k : S, rhoNext (s.1, s.2, k)) := by unfold baumWelchUpdatePPaper; rfl

/-- Counterexample for the literal printed recovery formula for $p^{n+1}$:
`baumWelchUpdatePPaper` is independent of the target infected coordinate `i'` of `s' = (e', i')`. -/
theorem baumWelchUpdatePPaper_indep_of_target_infected [Fintype S]
    (QNext : (S × S × S) → (S × S × S) → ℝ) (rhoNext : (S × S × S) → ℝ)
    (j e i e' i₁ i₂ : S) :
    baumWelchUpdatePPaper QNext rhoNext j (e, i) (e', i₁) =
      baumWelchUpdatePPaper QNext rhoNext j (e, i) (e', i₂) := by
  unfold baumWelchUpdatePPaper; rfl

/-! ### Appendix A.3: EM Auxiliary Function, Non-Vacuous Support Positivity, and Global Max -/

/-- The initial-distribution component $\Gamma^\rho$ of the EM auxiliary function. -/
noncomputable def emAuxGammaRho [Fintype X] (rho : X → ℝ)
    {T : ℕ} (post : (Fin (T + 1) → X) → ℝ) : ℝ :=
  ∑ x : Fin (T + 1) → X, Real.log (rho (x 0)) * post x

/-- The transition-matrix component $\Gamma^Q$ of the EM auxiliary function. -/
noncomputable def emAuxGammaQ [Fintype X] (Q : X → X → ℝ)
    {T : ℕ} (post : (Fin (T + 1) → X) → ℝ) : ℝ :=
  ∑ x : Fin (T + 1) → X,
    (∑ t : Fin T, Real.log (Q (x t.castSucc) (x t.succ))) * post x

/-- The emission-distribution component $\Gamma^\psi$ of the EM auxiliary function. -/
noncomputable def emAuxGammaPsi [Fintype X] (psi : X → O → ℝ)
    {T : ℕ} (y : Fin (T + 1) → O) (post : (Fin (T + 1) → X) → ℝ) : ℝ :=
  ∑ x : Fin (T + 1) → X,
    (∑ t : Fin (T + 1), Real.log (psi (x t) (y t))) * post x

/-- The total EM auxiliary function
$\Gamma(M^n, M^{n+1}) = \sum_x \log \mathbb{P}(Y = y, X = x \mid M^{n+1}) \mathrm{post}(x)$. -/
noncomputable def emAuxGamma [Fintype X] (rho : X → ℝ) (Q : X → X → ℝ) (psi : X → O → ℝ)
    {T : ℕ} (y : Fin (T + 1) → O) (post : (Fin (T + 1) → X) → ℝ) : ℝ :=
  ∑ x : Fin (T + 1) → X, Real.log (hmmCompleteLikelihood rho Q psi y x) * post x

theorem log_hmmCompleteLikelihood_eq_add (rho : X → ℝ) (Q : X → X → ℝ) (psi : X → O → ℝ)
    {T : ℕ} (y : Fin (T + 1) → O) (x : Fin (T + 1) → X)
    (hrho : rho (x 0) ≠ 0)
    (hQ : ∀ t : Fin T, Q (x t.castSucc) (x t.succ) ≠ 0)
    (hpsi : ∀ t : Fin (T + 1), psi (x t) (y t) ≠ 0) :
    Real.log (hmmCompleteLikelihood rho Q psi y x) =
      Real.log (rho (x 0)) +
        (∑ t : Fin T, Real.log (Q (x t.castSucc) (x t.succ))) +
        (∑ t : Fin (T + 1), Real.log (psi (x t) (y t))) := by
  rw [hmmCompleteLikelihood_def]
  have hprodQ : (∏ t : Fin T, Q (x t.castSucc) (x t.succ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun t _ ↦ hQ t
  have hprodPsi : (∏ t : Fin (T + 1), psi (x t) (y t)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun t _ ↦ hpsi t
  rw [Real.log_mul (mul_ne_zero hrho hprodQ) hprodPsi, Real.log_mul hrho hprodQ,
    Real.log_prod fun t _ ↦ hQ t, Real.log_prod fun t _ ↦ hpsi t]

/-- Non-vacuous EM auxiliary function decomposition: positivity is required ONLY along paths
`x` where `post x ≠ 0` (compatible with structurally constrained kernels like `hmcmmTransition`
where `Q x x' = 0` for `x'.2.1 ≠ x.2.2`). -/
theorem emAuxGamma_eq_add [Fintype X] (rho : X → ℝ) (Q : X → X → ℝ) (psi : X → O → ℝ)
    {T : ℕ} (y : Fin (T + 1) → O) (post : (Fin (T + 1) → X) → ℝ)
    (hsupp : ∀ x : Fin (T + 1) → X, post x ≠ 0 →
      rho (x 0) ≠ 0 ∧
      (∀ t : Fin T, Q (x t.castSucc) (x t.succ) ≠ 0) ∧
      (∀ t : Fin (T + 1), psi (x t) (y t) ≠ 0)) :
    emAuxGamma rho Q psi y post =
      emAuxGammaRho rho post + emAuxGammaQ Q post + emAuxGammaPsi psi y post := by
  unfold emAuxGamma emAuxGammaRho emAuxGammaQ emAuxGammaPsi
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hpx : post x = 0
  · simp [hpx]
  · obtain ⟨hrho, hQ, hpsi⟩ := hsupp x hpx
    rw [log_hmmCompleteLikelihood_eq_add rho Q psi y x hrho hQ hpsi]
    ring

/-- Marginal expression for `emAuxGammaRho`: equals $\sum_a \log \rho_a \, \gamma_a(0)$. -/
theorem emAuxGammaRho_eq_sum_gamma [Fintype X] [DecidableEq X] (rho : X → ℝ)
    {T : ℕ} (post : (Fin (T + 1) → X) → ℝ) :
    emAuxGammaRho rho post =
      ∑ a : X, Real.log (rho a) *
        (∑ x : Fin (T + 1) → X, if x 0 = a then post x else 0) := by
  unfold emAuxGammaRho
  have h1 :
      (∑ x : Fin (T + 1) → X, Real.log (rho (x 0)) * post x) =
        ∑ x : Fin (T + 1) → X, ∑ a : X,
          if x 0 = a then Real.log (rho a) * post x else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs <;> simp

/-- Marginal expression for `emAuxGammaQ`: equals
$\sum_{a, b} \log Q_{a, b} \sum_{t < T} \xi_{a, b}(t)$. -/
theorem emAuxGammaQ_eq_sum_xi [Fintype X] [DecidableEq X] (Q : X → X → ℝ)
    {T : ℕ} (post : (Fin (T + 1) → X) → ℝ) :
    emAuxGammaQ Q post =
      ∑ a : X, ∑ b : X, Real.log (Q a b) *
        (∑ t : Fin T, ∑ x : Fin (T + 1) → X,
          if x t.castSucc = a ∧ x t.succ = b then post x else 0) := by
  unfold emAuxGammaQ
  have h1 :
      (∑ x : Fin (T + 1) → X, (∑ t : Fin T, Real.log (Q (x t.castSucc) (x t.succ))) * post x) =
        ∑ t : Fin T, ∑ x : Fin (T + 1) → X, Real.log (Q (x t.castSucc) (x t.succ)) * post x := by
    simp_rw [Finset.sum_mul]; exact Finset.sum_comm
  rw [h1]
  have h2 :
      ∀ t : Fin T,
        (∑ x : Fin (T + 1) → X, Real.log (Q (x t.castSucc) (x t.succ)) * post x) =
          ∑ a : X, ∑ b : X, Real.log (Q a b) *
            (∑ x : Fin (T + 1) → X, if x t.castSucc = a ∧ x t.succ = b then post x else 0) :=
    fun t ↦ by
      have hx :
          (∑ x : Fin (T + 1) → X, Real.log (Q (x t.castSucc) (x t.succ)) * post x) =
            ∑ x : Fin (T + 1) → X, ∑ a : X, ∑ b : X,
              if x t.castSucc = a ∧ x t.succ = b then Real.log (Q a b) * post x else 0 := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Finset.sum_product']
        rw [Finset.sum_eq_single (x t.castSucc, x t.succ)]
        · simp
        · intro p _ hp
          split_ifs with h
          · exact False.elim (hp (Prod.ext h.1.symm h.2.symm))
          · rfl
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hx, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> simp
  simp_rw [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.mul_sum]

/-- Marginal expression for `emAuxGammaPsi`: equals
$\sum_{a, o} \log \psi_a(o) \sum_{t \le T} \mathbf{1}_{y_t = o} \gamma_a(t)$. -/
theorem emAuxGammaPsi_eq_sum_gamma [Fintype X] [Fintype O] [DecidableEq X] [DecidableEq O]
    (psi : X → O → ℝ) {T : ℕ} (y : Fin (T + 1) → O) (post : (Fin (T + 1) → X) → ℝ) :
    emAuxGammaPsi psi y post =
      ∑ a : X, ∑ o : O, Real.log (psi a o) *
        (∑ t : Fin (T + 1), (if y t = o then (1 : ℝ) else 0) *
          (∑ x : Fin (T + 1) → X, if x t = a then post x else 0)) := by
  unfold emAuxGammaPsi
  have h1 :
      (∑ x : Fin (T + 1) → X, (∑ t : Fin (T + 1), Real.log (psi (x t) (y t))) * post x) =
        ∑ t : Fin (T + 1), ∑ x : Fin (T + 1) → X, Real.log (psi (x t) (y t)) * post x := by
    simp_rw [Finset.sum_mul]; exact Finset.sum_comm
  rw [h1]
  have h2 :
      ∀ t : Fin (T + 1),
        (∑ x : Fin (T + 1) → X, Real.log (psi (x t) (y t)) * post x) =
          ∑ a : X, ∑ o : O, Real.log (psi a o) *
            ((if y t = o then (1 : ℝ) else 0) *
              (∑ x : Fin (T + 1) → X, if x t = a then post x else 0)) := fun t ↦ by
    have hx :
        (∑ x : Fin (T + 1) → X, Real.log (psi (x t) (y t)) * post x) =
          ∑ x : Fin (T + 1) → X, ∑ a : X, ∑ o : O,
            if x t = a then Real.log (psi a o) * ((if y t = o then (1 : ℝ) else 0) * post x)
            else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single (y t)]
      · simp
      · intro o _ ho
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        split_ifs with h1 h2
        · exact False.elim (ho h2.symm)
        · simp
        · rfl
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hx, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp
  simp_rw [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [Finset.mul_sum]

/-- The Lagrangian $\mathcal{L}(\rho, \theta)$ associated with maximizing $\Gamma^\rho$. -/
noncomputable def lagrangianRho [Fintype X] (gamma0 : X → ℝ) (rho : X → ℝ) (theta : ℝ) : ℝ :=
  (∑ x : X, Real.log (rho x) * gamma0 x) + theta * ((∑ x : X, rho x) - 1)

/-- The Lagrangian $\mathcal{L}(Q, \theta)$ associated with maximizing $\Gamma^Q$. -/
noncomputable def lagrangianQ [Fintype X]
    (xi : ℕ → X → X → ℝ) (T : ℕ) (Q : X → X → ℝ) (theta : X → ℝ) : ℝ :=
  (∑ x : X, ∑ x' : X, Real.log (Q x x') * (∑ t ∈ Finset.range (T - 1), xi t x x')) +
    ∑ x : X, theta x * ((∑ x' : X, Q x x') - 1)

/-- The Lagrangian $\mathcal{L}(\psi, \theta)$ associated with maximizing $\Gamma^\psi$. -/
noncomputable def lagrangianPsi [Fintype X] [Fintype O] [DecidableEq O]
    (gamma : ℕ → X → ℝ) (y : ℕ → O) (T : ℕ) (psi : X → O → ℝ) (theta : X → ℝ) : ℝ :=
  (∑ x : X, ∑ o : O,
    Real.log (psi x o) *
      (∑ t ∈ Finset.range T, (if y t = o then (1 : ℝ) else 0) * gamma t x)) +
    ∑ x : X, theta x * ((∑ o : O, psi x o) - 1)

/-- First-order Lagrangian stationarity: at $q = w / W$ with $\theta = -W$, the derivative of
$u \mapsto \log u \cdot w + \theta u$ vanishes. -/
theorem hasDerivAt_lagrangianTerm_zero {w W : ℝ} (hw : w ≠ 0) (hW : W ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ Real.log u * w + (-W) * u) 0 (w / W) := by
  have hq : w / W ≠ 0 := div_ne_zero hw hW
  have h1 : HasDerivAt (fun u : ℝ ↦ Real.log u * w) ((w / W)⁻¹ * w) (w / W) :=
    (Real.hasDerivAt_log hq).mul_const w
  have h2 : HasDerivAt (fun u : ℝ ↦ (-W) * u) (-W) (w / W) := by
    simpa using (hasDerivAt_id (w / W)).const_mul (-W)
  convert h1.add h2 using 1
  rw [inv_div, div_mul_cancel₀ _ hw, add_neg_cancel]

/-- Coordinate-wise stationarity of `lagrangianRho`: fixing all coordinates except `a` and setting
the Lagrange multiplier $\theta = -\sum_x \gamma_0(x)$, the derivative with respect to
$u = \rho_a$ vanishes at $u = \gamma_0(a) / \sum_x \gamma_0(x)$. -/
theorem hasDerivAt_lagrangianRho_update [Fintype X] [DecidableEq X]
    (gamma0 rho : X → ℝ) (a : X)
    (ha : gamma0 a ≠ 0) (hW : ∑ x : X, gamma0 x ≠ 0) :
    HasDerivAt
      (fun u ↦ lagrangianRho gamma0 (Function.update rho a u) (-(∑ x : X, gamma0 x)))
      0 (gamma0 a / ∑ x : X, gamma0 x) := by
  let W : ℝ := ∑ x : X, gamma0 x
  let C : ℝ :=
    (∑ x ∈ Finset.univ.erase a, Real.log (rho x) * gamma0 x) +
      (-W) * ((∑ x ∈ Finset.univ.erase a, rho x) - 1)
  have heq :
      (fun u ↦ lagrangianRho gamma0 (Function.update rho a u) (-W)) =
        fun u ↦ (Real.log u * gamma0 a + (-W) * u) + C := by
    funext u
    unfold lagrangianRho
    have hlog :
        (∑ x : X, Real.log (Function.update rho a u x) * gamma0 x) =
          Real.log u * gamma0 a + ∑ x ∈ Finset.univ.erase a, Real.log (rho x) * gamma0 x := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun x hx ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    have hsum :
        (∑ x : X, Function.update rho a u x) = u + ∑ x ∈ Finset.univ.erase a, rho x := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun x hx ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    rw [hlog, hsum]
    dsimp only [C]
    ring
  change HasDerivAt
    (fun u ↦ lagrangianRho gamma0 (Function.update rho a u) (-W)) 0 (gamma0 a / W)
  rw [heq]
  exact (hasDerivAt_lagrangianTerm_zero ha hW).add_const C

/-- Specialization of `hasDerivAt_lagrangianRho_update` to posterior weights `gamma 0` summing
to $1$: with Lagrange multiplier $\theta = -1$, the coordinate derivative vanishes at
`baumWelchUpdateRho gamma a`. -/
theorem hasDerivAt_lagrangianRho_baumWelchUpdate [Fintype S] [DecidableEq S]
    (gamma : ℕ → (S × S × S) → ℝ) (rho : (S × S × S) → ℝ) (a : S × S × S)
    (hsum : ∑ x : S × S × S, gamma 0 x = 1) (ha : gamma 0 a ≠ 0) :
    HasDerivAt (fun u ↦ lagrangianRho (gamma 0) (Function.update rho a u) (-1)) 0
      (baumWelchUpdateRho gamma a) := by
  have h := hasDerivAt_lagrangianRho_update (gamma 0) rho a ha (by rw [hsum]; norm_num)
  simpa only [hsum, div_one, baumWelchUpdateRho_apply] using h

private lemma hasDerivAt_lagrangian2D_update {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (w M : A → B → ℝ) (theta : A → ℝ) (a : A) (b : B) {W : ℝ}
    (htheta : theta a = -W) (hw : w a b ≠ 0) (hW : W ≠ 0) :
    HasDerivAt
      (fun u ↦
        (∑ i : A, ∑ j : B,
          Real.log (Function.update M a (Function.update (M a) b u) i j) * w i j) +
          ∑ i : A, theta i * ((∑ j : B,
            Function.update M a (Function.update (M a) b u) i j) - 1))
      0 (w a b / W) := by
  let C : ℝ :=
    (∑ j ∈ Finset.univ.erase b, Real.log (M a j) * w a j) +
      (∑ i ∈ Finset.univ.erase a, ∑ j : B, Real.log (M i j) * w i j) +
      (-W) * ((∑ j ∈ Finset.univ.erase b, M a j) - 1) +
      ∑ i ∈ Finset.univ.erase a, theta i * ((∑ j : B, M i j) - 1)
  have heq :
      (fun u ↦
        (∑ i : A, ∑ j : B,
          Real.log (Function.update M a (Function.update (M a) b u) i j) * w i j) +
          ∑ i : A, theta i * ((∑ j : B,
            Function.update M a (Function.update (M a) b u) i j) - 1)) =
        fun u ↦ (Real.log u * w a b + (-W) * u) + C := by
    funext u
    have hlog_row :
        (∑ j : B, Real.log (Function.update (M a) b u j) * w a j) =
          Real.log u * w a b + ∑ j ∈ Finset.univ.erase b, Real.log (M a j) * w a j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hsum_row :
        (∑ j : B, Function.update (M a) b u j) = u + ∑ j ∈ Finset.univ.erase b, M a j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hlog_all :
        (∑ i : A, ∑ j : B,
          Real.log (Function.update M a (Function.update (M a) b u) i j) * w i j) =
          Real.log u * w a b +
            (∑ j ∈ Finset.univ.erase b, Real.log (M a j) * w a j) +
            ∑ i ∈ Finset.univ.erase a, ∑ j : B, Real.log (M i j) * w i j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Function.update_self, hlog_row]
      congr 1
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    have hmul_all :
        (∑ i : A, theta i * ((∑ j : B,
          Function.update M a (Function.update (M a) b u) i j) - 1)) =
          (-W) * u + (-W) * ((∑ j ∈ Finset.univ.erase b, M a j) - 1) +
            ∑ i ∈ Finset.univ.erase a, theta i * ((∑ j : B, M i j) - 1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Function.update_self, hsum_row, htheta]
      have hrest :
          (∑ i ∈ Finset.univ.erase a, theta i * ((∑ j : B,
            Function.update M a (Function.update (M a) b u) i j) - 1)) =
            ∑ i ∈ Finset.univ.erase a, theta i * ((∑ j : B, M i j) - 1) :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [hrest]; ring
    rw [hlog_all, hmul_all]; dsimp only [C]; ring
  rw [heq]; exact (hasDerivAt_lagrangianTerm_zero hw hW).add_const C

/-- Coordinate-wise stationarity of `lagrangianQ`: fixing all rows other than `x` and all entries
in row `x` other than `x'`, and setting the Lagrange multipliers to
$\theta_y = -\sum_{t < T - 1} \gamma_y(t)$, the derivative with respect to $u = Q_{x,x'}$ vanishes
at `baumWelchUpdateQ xi gamma T x x'` when $x'.2.1 = x.2.2$. -/
theorem hasDerivAt_lagrangianQ_update [Fintype S] [DecidableEq S]
    (xi : ℕ → (S × S × S) → (S × S × S) → ℝ) (gamma : ℕ → (S × S × S) → ℝ) (T : ℕ)
    (Q : (S × S × S) → (S × S × S) → ℝ) (x x' : S × S × S)
    (hstruct : x'.2.1 = x.2.2)
    (hw : ∑ t ∈ Finset.range (T - 1), xi t x x' ≠ 0)
    (hW : ∑ t ∈ Finset.range (T - 1), gamma t x ≠ 0) :
    HasDerivAt
      (fun u ↦ lagrangianQ xi T (Function.update Q x (Function.update (Q x) x' u))
        (fun y ↦ -(∑ t ∈ Finset.range (T - 1), gamma t y)))
      0 (baumWelchUpdateQ xi gamma T x x') := by
  have hpoint :
      baumWelchUpdateQ xi gamma T x x' =
        (∑ t ∈ Finset.range (T - 1), xi t x x') / (∑ t ∈ Finset.range (T - 1), gamma t x) := by
    simp [baumWelchUpdateQ_def, hstruct]
  rw [hpoint]; unfold lagrangianQ
  exact hasDerivAt_lagrangian2D_update
    (fun i j ↦ ∑ t ∈ Finset.range (T - 1), xi t i j)
    Q (fun y ↦ -(∑ t ∈ Finset.range (T - 1), gamma t y)) x x' rfl hw hW

/-- Coordinate-wise stationarity of `lagrangianPsi`: fixing all states other than `x` and all
observations other than `o`, and setting the Lagrange multipliers to
$\theta_y = -\sum_{t < T} \gamma_y(t)$, the derivative with respect to $u = \psi_x(o)$ vanishes at
`baumWelchUpdatePsi gamma y T x o`. -/
theorem hasDerivAt_lagrangianPsi_update [Fintype S] [Fintype O] [DecidableEq S] [DecidableEq O]
    (gamma : ℕ → (S × S × S) → ℝ) (y : ℕ → O) (T : ℕ)
    (psi : (S × S × S) → O → ℝ) (x : S × S × S) (o : O)
    (hw : ∑ t ∈ Finset.range T, (if y t = o then (1 : ℝ) else 0) * gamma t x ≠ 0)
    (hW : ∑ t ∈ Finset.range T, gamma t x ≠ 0) :
    HasDerivAt
      (fun u ↦ lagrangianPsi gamma y T (Function.update psi x (Function.update (psi x) o u))
        (fun z ↦ -(∑ t ∈ Finset.range T, gamma t z)))
      0 (baumWelchUpdatePsi gamma y T x o) := by
  have hpoint :
      baumWelchUpdatePsi gamma y T x o =
        (∑ t ∈ Finset.range T, (if y t = o then (1 : ℝ) else 0) * gamma t x) /
          (∑ t ∈ Finset.range T, gamma t x) := by
    unfold baumWelchUpdatePsi; rfl
  rw [hpoint]; unfold lagrangianPsi
  exact hasDerivAt_lagrangian2D_update
    (fun i j ↦ ∑ t ∈ Finset.range T, (if y t = j then (1 : ℝ) else 0) * gamma t i)
    psi (fun z ↦ -(∑ t ∈ Finset.range T, gamma t z)) x o rfl hw hW

/-- Support-restricted Gibbs' inequality: for non-negative weights $w : I \to \mathbb{R}$ with
positive total mass $W = \sum_i w_i > 0$, any non-negative distribution $q$ summing to $1$
that is strictly positive on the support $\{i \mid w_i > 0\}$ satisfies
$\sum_i \log(q_i) w_i \le \sum_i \log(w_i / W) w_i$. -/
theorem sum_log_mul_le_of_sum_eq_one {I : Type*} [Fintype I]
    (w q : I → ℝ) (hw : ∀ i : I, 0 ≤ w i) (hW : 0 < ∑ i : I, w i)
    (hq_nn : ∀ i : I, 0 ≤ q i) (hq_supp : ∀ i : I, 0 < w i → 0 < q i)
    (hq_sum : ∑ i : I, q i = 1) :
    ∑ i : I, Real.log (q i) * w i ≤
      ∑ i : I, Real.log (w i / ∑ j : I, w j) * w i := by
  set W := ∑ j : I, w j
  have hbound :
      ∀ i : I,
        Real.log (q i) * w i - Real.log (w i / W) * w i ≤ q i * W - w i := by
    intro i
    rcases eq_or_lt_of_le (hw i) with hwi | hwi
    · rw [← hwi]; simp only [mul_zero, sub_zero]
      exact mul_nonneg (hq_nn i) (le_of_lt hW)
    · have hqi : 0 < q i := hq_supp i hwi
      have hpi : 0 < w i / W := div_pos hwi hW
      have hlog : Real.log (q i) - Real.log (w i / W) = Real.log (q i / (w i / W)) :=
        (Real.log_div (ne_of_gt hqi) (ne_of_gt hpi)).symm
      have hle : Real.log (q i / (w i / W)) ≤ q i / (w i / W) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hqi hpi)
      have hmul :
          (Real.log (q i) - Real.log (w i / W)) * w i ≤
            (q i / (w i / W) - 1) * w i := by
        rw [hlog]; exact mul_le_mul_of_nonneg_right hle (le_of_lt hwi)
      have hrhs : (q i / (w i / W) - 1) * w i = q i * W - w i := by
        rw [sub_mul, one_mul, div_div_eq_mul_div, div_mul_cancel₀ _ (ne_of_gt hwi)]
      linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hbound i
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hq_sum, one_mul] at hsum
  linarith

/-- **Theorem 2 (`\label{th4}` / Appendix A.3 `\label{proof::th3.2}`) — End-to-End Global EM
Maximization**: Given any finite-state HMM `(rho, Q, psi)` on `S × S × S` with observation
sequence `y : Fin (T + 1) → O` (positive observation likelihood), let
`gamma t a := hmcmmGamma (hmmForward rho Q psi yExt) (hmmBackward Q psi yExt T) t a`,
`xi t a b := hmmXi Q psi yExt (hmmForward rho Q psi yExt) (hmmBackward Q psi yExt T) t a b`,
and let `(rhoNew, QNew, psiNew)` be the Baum-Welch updates
`baumWelchUpdateRho gamma`, `baumWelchUpdateQ xi gamma (T + 1)`, and
`baumWelchUpdatePsi gamma yExt (T + 1)`.
Assume `Q` respects the coupled 3D HMCMM constraint `Q a b = 0` for `b.2.1 ≠ a.2.2`.
Then for every candidate HMM `(rho', Q', psi')` with nonnegative entries, stochastic initial/row
sums, and positive likelihood on the support of the posterior `hmmPathPosterior rho Q psi y`,
the Baum-Welch M-step `(rhoNew, QNew, psiNew)` achieves at least as large EM auxiliary
function `emAuxGamma` as `(rho', Q', psi')`. -/
theorem theorem2_baumWelch_maximizes_emAuxGamma [Fintype S] [Fintype O] [DecidableEq S]
    [DecidableEq O]
    (rho : (S × S × S) → ℝ) (Q : (S × S × S) → (S × S × S) → ℝ)
    (psi : (S × S × S) → O → ℝ) {T : ℕ} (y : ℕ → O)
    (hrho_nn : ∀ a, 0 ≤ rho a) (hQ_nn : ∀ a b, 0 ≤ Q a b) (hpsi_nn : ∀ a o, 0 ≤ psi a o)
    (hQ_struct : ∀ a b : S × S × S, b.2.1 ≠ a.2.2 → Q a b = 0)
    (hobs : 0 < ∑ x : Fin (T + 1) → S × S × S,
      hmmCompleteLikelihood rho Q psi (fun k : Fin (T + 1) ↦ y k.1) x)
    (rho' : (S × S × S) → ℝ) (Q' : (S × S × S) → (S × S × S) → ℝ)
    (psi' : (S × S × S) → O → ℝ)
    (hrho'_nn : ∀ a, 0 ≤ rho' a) (hrho'_sum : ∑ a : S × S × S, rho' a = 1)
    (hQ'_nn : ∀ a b, 0 ≤ Q' a b) (hQ'_sum : ∀ a, ∑ b : S × S × S, Q' a b = 1)
    (hpsi'_nn : ∀ a o, 0 ≤ psi' a o) (hpsi'_sum : ∀ a, ∑ o : O, psi' a o = 1)
    (hsupp' : ∀ x : Fin (T + 1) → S × S × S,
      hmmPathPosterior rho Q psi (fun k : Fin (T + 1) ↦ y k.1) x ≠ 0 →
        rho' (x 0) ≠ 0 ∧
        (∀ t : Fin T, Q' (x t.castSucc) (x t.succ) ≠ 0) ∧
        (∀ t : Fin (T + 1), psi' (x t) (y t.1) ≠ 0)) :
    let yFin : Fin (T + 1) → O := fun k ↦ y k.1
    let post := hmmPathPosterior rho Q psi yFin
    let gamma := hmcmmGamma (hmmForward rho Q psi y) (hmmBackward Q psi y T)
    let xi := hmmXi Q psi y (hmmForward rho Q psi y) (hmmBackward Q psi y T)
    let rhoNew := baumWelchUpdateRho gamma
    let QNew := baumWelchUpdateQ xi gamma (T + 1)
    let psiNew := baumWelchUpdatePsi gamma y (T + 1)
    emAuxGamma rho' Q' psi' yFin post ≤ emAuxGamma rhoNew QNew psiNew yFin post := by
  intro yFin post gamma xi rhoNew QNew psiNew
  have hpost_nn : ∀ x, 0 ≤ post x :=
    hmmPathPosterior_nonneg rho Q psi yFin hrho_nn hQ_nn hpsi_nn
  have hpost_sum : ∑ x, post x = 1 := sum_hmmPathPosterior_eq_one rho Q psi yFin hobs.ne'
  have hgamma_nn : ∀ t : ℕ, ∀ a : S × S × S, t ≤ T → 0 ≤ gamma t a := fun t a ht ↦ by
    dsimp only [gamma]
    rw [← sum_hmmPathPosterior_at_eq_hmcmmGamma rho Q psi y ht a]
    exact Finset.sum_nonneg fun x _ ↦ by split_ifs <;> [exact hpost_nn x; exact le_rfl]
  have hxi_nn : ∀ t : ℕ, ∀ a b : S × S × S, t < T → 0 ≤ xi t a b := fun t a b ht ↦ by
    dsimp only [xi]
    rw [← sum_hmmPathPosterior_pair_eq_hmmXi rho Q psi y ht a b]
    exact Finset.sum_nonneg fun x _ ↦ by split_ifs <;> [exact hpost_nn x; exact le_rfl]
  have hxi_zero : ∀ t : ℕ, ∀ a b : S × S × S, b.2.1 ≠ a.2.2 → xi t a b = 0 := fun t a b hab ↦ by
    simp [xi, hmmXi_def, hQ_struct a b hab]
  have hgamma_id : ∀ t : Fin (T + 1), ∀ a : S × S × S,
      (∑ x : Fin (T + 1) → S × S × S, if x t = a then post x else 0) = gamma t.1 a := fun t a ↦ by
    have ht : t.1 ≤ T := Nat.lt_succ_iff.mp t.2
    simpa only [show (⟨t.1, Nat.lt_succ_of_le ht⟩ : Fin (T + 1)) = t from Fin.ext rfl] using
      sum_hmmPathPosterior_at_eq_hmcmmGamma rho Q psi y ht a
  have hgamma_zero : ∀ a : S × S × S,
      (∑ x : Fin (T + 1) → S × S × S, if x 0 = a then post x else 0) = gamma 0 a := fun a ↦ by
    simpa only [Fin.val_zero] using hgamma_id 0 a
  have hxi_id : ∀ t : Fin T, ∀ a b : S × S × S,
      (∑ x : Fin (T + 1) → S × S × S,
        if x t.castSucc = a ∧ x t.succ = b then post x else 0) = xi t.1 a b := fun t a b ↦ by
    have ht : t.1 < T := t.2
    simpa only [show (⟨t.1, Nat.lt_succ_of_lt ht⟩ : Fin (T + 1)) = t.castSucc from Fin.ext rfl,
      show (⟨t.1 + 1, Nat.succ_lt_succ ht⟩ : Fin (T + 1)) = t.succ from Fin.ext rfl] using
      sum_hmmPathPosterior_pair_eq_hmmXi rho Q psi y ht a b
  have hsuppNew : ∀ x : Fin (T + 1) → S × S × S, post x ≠ 0 →
      rhoNew (x 0) ≠ 0 ∧
      (∀ t : Fin T, QNew (x t.castSucc) (x t.succ) ≠ 0) ∧
      (∀ t : Fin (T + 1), psiNew (x t) (y t.1) ≠ 0) := by
    intro x hpx
    have hpx_pos : 0 < post x := lt_of_le_of_ne (hpost_nn x) (Ne.symm hpx)
    refine ⟨?_, ?_, ?_⟩
    · have hle : post x ≤ gamma 0 (x 0) := by
        rw [← hgamma_zero (x 0)]
        exact Finset.single_le_sum (fun x' _ ↦ by
          split_ifs <;> [exact hpost_nn x'; exact le_rfl])
            (Finset.mem_univ x) |>.trans_eq' (by simp)
      exact (hpx_pos.trans_le hle).ne'
    · intro t
      have hxip : 0 < xi t.1 (x t.castSucc) (x t.succ) := by
        have hle : post x ≤ xi t.1 (x t.castSucc) (x t.succ) := by
          rw [← hxi_id t (x t.castSucc) (x t.succ)]
          exact Finset.single_le_sum (fun x' _ ↦ by
            split_ifs <;> [exact hpost_nn x'; exact le_rfl]) (Finset.mem_univ x)
            |>.trans_eq' (by simp)
        exact hpx_pos.trans_le hle
      have hstruct : (x t.succ).2.1 = (x t.castSucc).2.2 := by
        by_contra hne
        rw [hxi_zero t.1 (x t.castSucc) (x t.succ) hne] at hxip
        exact lt_irrefl _ hxip
      have hnum_pos : 0 < ∑ s ∈ Finset.range T, xi s (x t.castSucc) (x t.succ) :=
        hxip.trans_le (Finset.single_le_sum (fun s hs ↦
          hxi_nn s _ _ (Finset.mem_range.mp hs)) (Finset.mem_range.mpr t.2))
      have hg_pos : 0 < gamma t.1 (x t.castSucc) := by
        have hle : post x ≤ gamma t.1 (x t.castSucc) := by
          rw [← Fin.val_castSucc t, ← hgamma_id t.castSucc (x t.castSucc)]
          exact Finset.single_le_sum (fun x' _ ↦ by
            split_ifs <;> [exact hpost_nn x'; exact le_rfl]) (Finset.mem_univ x)
            |>.trans_eq' (by simp)
        exact hpx_pos.trans_le hle
      have hden_pos : 0 < ∑ s ∈ Finset.range T, gamma s (x t.castSucc) :=
        hg_pos.trans_le (Finset.single_le_sum (fun s hs ↦
          hgamma_nn s _ (Finset.mem_range.mp hs).le) (Finset.mem_range.mpr t.2))
      simp only [QNew, baumWelchUpdateQ_def, Nat.add_sub_cancel, hstruct, ↓reduceIte]
      exact (div_pos hnum_pos hden_pos).ne'
    · intro t
      have hg_pos : 0 < gamma t.1 (x t) := by
        have hle : post x ≤ gamma t.1 (x t) := by
          rw [← hgamma_id t (x t)]
          exact Finset.single_le_sum (fun x' _ ↦ by
            split_ifs <;> [exact hpost_nn x'; exact le_rfl]) (Finset.mem_univ x)
            |>.trans_eq' (by simp)
        exact hpx_pos.trans_le hle
      have hnum_pos :
          0 < ∑ s ∈ Finset.range (T + 1), (if y s = y t.1 then (1 : ℝ) else 0) * gamma s (x t) := by
        have hle : gamma t.1 (x t) ≤
            ∑ s ∈ Finset.range (T + 1), (if y s = y t.1 then (1 : ℝ) else 0) * gamma s (x t) := by
          have hle0 := Finset.single_le_sum
            (f := fun s ↦ (if y s = y t.1 then (1 : ℝ) else 0) * gamma s (x t))
            (fun s hs ↦ mul_nonneg (by split_ifs <;> norm_num)
              (hgamma_nn s _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))))
            (Finset.mem_range.mpr t.2)
          simpa only [↓reduceIte, one_mul] using hle0
        exact hg_pos.trans_le hle
      have hden_pos : 0 < ∑ s ∈ Finset.range (T + 1), gamma s (x t) :=
        hg_pos.trans_le (Finset.single_le_sum (fun s hs ↦
          hgamma_nn s _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))) (Finset.mem_range.mpr t.2))
      simp only [psiNew, baumWelchUpdatePsi_apply]
      exact (div_pos hnum_pos hden_pos).ne'
  rw [emAuxGamma_eq_add rho' Q' psi' yFin post hsupp',
    emAuxGamma_eq_add rhoNew QNew psiNew yFin post hsuppNew]
  have hRho : emAuxGammaRho rho' post ≤ emAuxGammaRho rhoNew post := by
    rw [emAuxGammaRho_eq_sum_gamma rho' post, emAuxGammaRho_eq_sum_gamma rhoNew post]
    simp_rw [hgamma_zero]
    have hW : 0 < ∑ a : S × S × S, gamma 0 a := by
      have hsum : ∑ a : S × S × S, gamma 0 a = 1 := by
        simp_rw [← hgamma_zero]
        rw [Finset.sum_comm]
        simpa using hpost_sum
      linarith
    have hrho_supp : ∀ a : S × S × S, 0 < gamma 0 a → 0 < rho' a := fun a ha ↦ by
      rw [← hgamma_zero a] at ha
      obtain ⟨x, _, hx⟩ : ∃ x ∈ (Finset.univ : Finset (Fin (T + 1) → S × S × S)),
          (if x 0 = a then post x else 0) ≠ 0 := by
        by_contra hnone; push Not at hnone
        rw [Finset.sum_eq_zero fun x hx ↦ hnone x hx] at ha
        exact lt_irrefl 0 ha
      split_ifs at hx with hx0
      · rw [← hx0]
        exact lt_of_le_of_ne (hrho'_nn _) (hsupp' x hx).1.symm
      · exact absurd rfl hx
    have hgibbs := sum_log_mul_le_of_sum_eq_one (gamma 0) rho'
      (fun a ↦ hgamma_nn 0 a (Nat.zero_le T)) hW hrho'_nn hrho_supp hrho'_sum
    have hsum1 : ∑ a : S × S × S, gamma 0 a = 1 := by
      simp_rw [← hgamma_zero]; rw [Finset.sum_comm]; simpa using hpost_sum
    refine hgibbs.trans_eq ?_
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [rhoNew, hsum1]
  have hQ : emAuxGammaQ Q' post ≤ emAuxGammaQ QNew post := by
    rw [emAuxGammaQ_eq_sum_xi Q' post, emAuxGammaQ_eq_sum_xi QNew post]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have hre : ∀ b : S × S × S,
        (∑ t : Fin T, ∑ x : Fin (T + 1) → S × S × S,
          if x t.castSucc = a ∧ x t.succ = b then post x else 0) =
          ∑ t ∈ Finset.range T, xi t a b := fun b ↦ by
      simp_rw [hxi_id]
      rw [Fin.sum_univ_eq_sum_range (fun t ↦ xi t a b)]
    simp_rw [hre]
    set w : (S × S × S) → ℝ := fun b ↦ ∑ t ∈ Finset.range T, xi t a b
    by_cases hW : 0 < ∑ b : S × S × S, w b
    · have hw_nn : ∀ b, 0 ≤ w b := fun b ↦
        Finset.sum_nonneg fun t ht ↦ hxi_nn t a b (Finset.mem_range.mp ht)
      have hQ'_supp : ∀ b, 0 < w b → 0 < Q' a b := fun b hb ↦ by
        obtain ⟨t, ht, hxt⟩ : ∃ t ∈ Finset.range T, xi t a b ≠ 0 := by
          by_contra hnone; push Not at hnone
          dsimp only [w] at hb
          rw [Finset.sum_eq_zero fun t ht ↦ hnone t ht] at hb
          exact lt_irrefl 0 hb
        rw [← hxi_id ⟨t, Finset.mem_range.mp ht⟩ a b] at hxt
        obtain ⟨x, _, hx⟩ : ∃ x ∈ (Finset.univ : Finset (Fin (T + 1) → S × S × S)),
            (if x (⟨t, Finset.mem_range.mp ht⟩ : Fin T).castSucc = a ∧
                x (⟨t, Finset.mem_range.mp ht⟩ : Fin T).succ = b then post x else 0) ≠ 0 := by
          by_contra hnone; push Not at hnone
          rw [Finset.sum_eq_zero fun x hx ↦ hnone x hx] at hxt
          exact hxt rfl
        split_ifs at hx with hab
        · rw [← hab.1, ← hab.2]
          exact lt_of_le_of_ne (hQ'_nn _ _) ((hsupp' x hx).2.1 _).symm
        · exact absurd rfl hx
      have hgibbs := sum_log_mul_le_of_sum_eq_one w (Q' a) hw_nn hW (hQ'_nn a) hQ'_supp (hQ'_sum a)
      refine hgibbs.trans_eq ?_
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rcases eq_or_lt_of_le (hw_nn b) with hwb | hwb
      · have hwb' : (∑ t ∈ Finset.range T, xi t a b) = 0 := hwb.symm
        simp [← hwb, hwb']
      · have hstruct : b.2.1 = a.2.2 := by
          by_contra hne
          have hz : w b = 0 := Finset.sum_eq_zero fun t _ ↦ hxi_zero t a b hne
          linarith
        have hW_eq : ∑ b' : S × S × S, w b' = ∑ t ∈ Finset.range T, gamma t a := by
          simp_rw [w]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          simp_rw [← hxi_id ⟨t, Finset.mem_range.mp ht⟩ a]
          rw [Finset.sum_comm]
          have hrow : ∀ x : Fin (T + 1) → S × S × S,
              (∑ b' : S × S × S,
                if x (⟨t, Finset.mem_range.mp ht⟩ : Fin T).castSucc = a ∧
                    x (⟨t, Finset.mem_range.mp ht⟩ : Fin T).succ = b' then post x else 0) =
                if x (⟨t, Finset.mem_range.mp ht⟩ : Fin T).castSucc = a then post x else 0 := by
            intro x
            by_cases hxa : x (⟨t, Finset.mem_range.mp ht⟩ : Fin T).castSucc = a
            · simp only [hxa, true_and, ↓reduceIte, Finset.sum_ite_eq, Finset.mem_univ]
            · simp only [hxa, false_and, ↓reduceIte, Finset.sum_const_zero]
          simp_rw [hrow]
          exact hgamma_id ⟨t, Nat.lt_succ_of_lt (Finset.mem_range.mp ht)⟩ a
        simp only [QNew, baumWelchUpdateQ_def, Nat.add_sub_cancel, hstruct, ↓reduceIte]
        rw [hW_eq]
    · have hw_zero : ∀ b : S × S × S, w b = 0 := fun b ↦
        le_antisymm (le_trans (Finset.single_le_sum (fun b' _ ↦
          Finset.sum_nonneg fun t ht ↦ hxi_nn t a b' (Finset.mem_range.mp ht))
          (Finset.mem_univ b)) (not_lt.mp hW))
          (Finset.sum_nonneg fun t ht ↦ hxi_nn t a b (Finset.mem_range.mp ht))
      dsimp only [w] at hw_zero
      simp [hw_zero]
  have hPsi : emAuxGammaPsi psi' yFin post ≤ emAuxGammaPsi psiNew yFin post := by
    rw [emAuxGammaPsi_eq_sum_gamma psi' yFin post, emAuxGammaPsi_eq_sum_gamma psiNew yFin post]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have hre : ∀ o : O,
        (∑ t : Fin (T + 1), (if yFin t = o then (1 : ℝ) else 0) *
          (∑ x : Fin (T + 1) → S × S × S, if x t = a then post x else 0)) =
          ∑ t ∈ Finset.range (T + 1), (if y t = o then (1 : ℝ) else 0) * gamma t a := fun o ↦ by
      simp_rw [hgamma_id]
      dsimp only [yFin]
      rw [Fin.sum_univ_eq_sum_range (fun t ↦ (if y t = o then (1 : ℝ) else 0) * gamma t a)]
    simp_rw [hre]
    set w : O → ℝ := fun o ↦
      ∑ t ∈ Finset.range (T + 1), (if y t = o then (1 : ℝ) else 0) * gamma t a
    by_cases hW : 0 < ∑ o : O, w o
    · have hw_nn : ∀ o, 0 ≤ w o := fun o ↦
        Finset.sum_nonneg fun t ht ↦ mul_nonneg (by split_ifs <;> norm_num)
          (hgamma_nn t a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)))
      have hpsi'_supp : ∀ o, 0 < w o → 0 < psi' a o := fun o ho ↦ by
        obtain ⟨t, ht, hxt⟩ : ∃ t ∈ Finset.range (T + 1),
            (if y t = o then (1 : ℝ) else 0) * gamma t a ≠ 0 := by
          by_contra hnone; push Not at hnone
          dsimp only [w] at ho
          rw [Finset.sum_eq_zero fun t ht ↦ hnone t ht] at ho
          exact lt_irrefl 0 ho
        have hyt : y t = o := by
          by_contra hne
          simp [hne] at hxt
        have hg : gamma t a ≠ 0 := fun hz ↦ hxt (by simp [hz])
        rw [← hgamma_id ⟨t, Finset.mem_range.mp ht⟩ a] at hg
        obtain ⟨x, _, hx⟩ : ∃ x ∈ (Finset.univ : Finset (Fin (T + 1) → S × S × S)),
            (if x ⟨t, Finset.mem_range.mp ht⟩ = a then post x else 0) ≠ 0 := by
          by_contra hnone; push Not at hnone
          rw [Finset.sum_eq_zero fun x hx ↦ hnone x hx] at hg
          exact hg rfl
        split_ifs at hx with hxa
        · rw [← hxa, ← hyt]
          exact lt_of_le_of_ne (hpsi'_nn _ _) ((hsupp' x hx).2.2 _).symm
        · exact absurd rfl hx
      have hgibbs := sum_log_mul_le_of_sum_eq_one w (psi' a) hw_nn hW (hpsi'_nn a) hpsi'_supp
        (hpsi'_sum a)
      refine hgibbs.trans_eq ?_
      have hW_eq : ∑ o : O, w o = ∑ t ∈ Finset.range (T + 1), gamma t a := by
        simp_rw [w]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [← Finset.sum_mul, Finset.sum_ite_eq]; simp
      refine Finset.sum_congr rfl fun o _ ↦ ?_
      simp only [psiNew, baumWelchUpdatePsi_apply]
      rw [hW_eq]
    · have hw_zero : ∀ o : O, w o = 0 := fun o ↦
        le_antisymm (le_trans (Finset.single_le_sum (f := w) (fun o' _ ↦
          Finset.sum_nonneg fun t ht ↦ mul_nonneg (by split_ifs <;> norm_num)
            (hgamma_nn t a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))))
          (Finset.mem_univ o)) (not_lt.mp hW))
          (Finset.sum_nonneg fun t ht ↦ mul_nonneg (by split_ifs <;> norm_num)
            (hgamma_nn t a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))))
      simp [w] at hw_zero
      simp [hw_zero]
  linarith

end BaumWelch

/-! ### Sections 4.2 & 4.3: State-Space and Observation Truncation Operators -/

section Truncation

/-- The truncated 2D transition matrix $p^{(N)}$ on `Fin (N + 1) × Fin (N + 1)`, matching $p$
away from `(Fin.last N, Fin.last N)` and placing the remaining probability mass at the corner. -/
def truncateTransitionMatrix (N : ℕ) (p : (ℕ × ℕ) → (ℕ × ℕ) → ℝ)
    (s s' : Fin (N + 1) × Fin (N + 1)) : ℝ :=
  if s' = (Fin.last N, Fin.last N) then
    1 - ∑ u ∈ Finset.univ.erase (Fin.last N, Fin.last N), p (s.1.val, s.2.val) (u.1.val, u.2.val)
  else
    p (s.1.val, s.2.val) (s'.1.val, s'.2.val)

theorem truncateTransitionMatrix_def (N : ℕ) (p : (ℕ × ℕ) → (ℕ × ℕ) → ℝ)
    (s s' : Fin (N + 1) × Fin (N + 1)) :
    truncateTransitionMatrix N p s s' =
      if s' = (Fin.last N, Fin.last N) then
        1 - ∑ u ∈ Finset.univ.erase (Fin.last N, Fin.last N),
          p (s.1.val, s.2.val) (u.1.val, u.2.val)
      else
        p (s.1.val, s.2.val) (s'.1.val, s'.2.val) := by
  unfold truncateTransitionMatrix; rfl

@[simp, grind =]
theorem truncateTransitionMatrix_corner (N : ℕ) (p : (ℕ × ℕ) → (ℕ × ℕ) → ℝ)
    (s : Fin (N + 1) × Fin (N + 1)) :
    truncateTransitionMatrix N p s (Fin.last N, Fin.last N) =
      1 - ∑ u ∈ Finset.univ.erase (Fin.last N, Fin.last N),
        p (s.1.val, s.2.val) (u.1.val, u.2.val) := by
  simp [truncateTransitionMatrix]

theorem truncateTransitionMatrix_of_ne (N : ℕ) (p : (ℕ × ℕ) → (ℕ × ℕ) → ℝ)
    (s : Fin (N + 1) × Fin (N + 1)) {s' : Fin (N + 1) × Fin (N + 1)}
    (h : s' ≠ (Fin.last N, Fin.last N)) :
    truncateTransitionMatrix N p s s' = p (s.1.val, s.2.val) (s'.1.val, s'.2.val) := by
  simp [truncateTransitionMatrix, h]

theorem sum_truncateTransitionMatrix_eq_one (N : ℕ) (p : (ℕ × ℕ) → (ℕ × ℕ) → ℝ)
    (s : Fin (N + 1) × Fin (N + 1)) :
    ∑ s' : Fin (N + 1) × Fin (N + 1), truncateTransitionMatrix N p s s' = 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last N, Fin.last N)),
    truncateTransitionMatrix_corner]
  have herase :
      ∑ s' ∈ Finset.univ.erase (Fin.last N, Fin.last N), truncateTransitionMatrix N p s s' =
        ∑ s' ∈ Finset.univ.erase (Fin.last N, Fin.last N),
          p (s.1.val, s.2.val) (s'.1.val, s'.2.val) :=
    Finset.sum_congr rfl fun s' hs' ↦
      truncateTransitionMatrix_of_ne N p s (Finset.ne_of_mem_erase hs')
  rw [herase, sub_add_cancel]

theorem truncateTransitionMatrix_nonneg (N : ℕ) (p : (ℕ × ℕ) → (ℕ × ℕ) → ℝ)
    (s s' : Fin (N + 1) × Fin (N + 1))
    (hp : ∀ u : Fin (N + 1) × Fin (N + 1), 0 ≤ p (s.1.val, s.2.val) (u.1.val, u.2.val))
    (hsum : ∑ u ∈ Finset.univ.erase (Fin.last N, Fin.last N),
      p (s.1.val, s.2.val) (u.1.val, u.2.val) ≤ 1) :
    0 ≤ truncateTransitionMatrix N p s s' := by
  unfold truncateTransitionMatrix
  split_ifs
  · linarith
  · exact hp s'

/-- The truncated emission distribution $\psi^{(0)}_x$ on `Fin (M + 1)`. -/
def truncateEmission (M : ℕ) (psi : (ℕ × ℕ × ℕ) → ℕ → ℝ)
    (x : ℕ × ℕ × ℕ) (y : Fin (M + 1)) : ℝ :=
  if y = Fin.last M then
    1 - ∑ k ∈ Finset.univ.erase (Fin.last M), psi x k.val
  else
    psi x y.val

theorem truncateEmission_def (M : ℕ) (psi : (ℕ × ℕ × ℕ) → ℕ → ℝ)
    (x : ℕ × ℕ × ℕ) (y : Fin (M + 1)) :
    truncateEmission M psi x y =
      if y = Fin.last M then
        1 - ∑ k ∈ Finset.univ.erase (Fin.last M), psi x k.val
      else
        psi x y.val := by unfold truncateEmission; rfl

@[simp, grind =]
theorem truncateEmission_last (M : ℕ) (psi : (ℕ × ℕ × ℕ) → ℕ → ℝ) (x : ℕ × ℕ × ℕ) :
    truncateEmission M psi x (Fin.last M) =
      1 - ∑ k ∈ Finset.univ.erase (Fin.last M), psi x k.val := by
  simp [truncateEmission]

theorem truncateEmission_of_ne (M : ℕ) (psi : (ℕ × ℕ × ℕ) → ℕ → ℝ)
    (x : ℕ × ℕ × ℕ) {y : Fin (M + 1)} (h : y ≠ Fin.last M) :
    truncateEmission M psi x y = psi x y.val := by
  simp [truncateEmission, h]

theorem sum_truncateEmission_eq_one (M : ℕ) (psi : (ℕ × ℕ × ℕ) → ℕ → ℝ)
    (x : ℕ × ℕ × ℕ) :
    ∑ y : Fin (M + 1), truncateEmission M psi x y = 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last M)), truncateEmission_last]
  have herase :
      ∑ y ∈ Finset.univ.erase (Fin.last M), truncateEmission M psi x y =
        ∑ y ∈ Finset.univ.erase (Fin.last M), psi x y.val :=
    Finset.sum_congr rfl fun y hy ↦
      truncateEmission_of_ne M psi x (Finset.ne_of_mem_erase hy)
  rw [herase, sub_add_cancel]

theorem truncateEmission_nonneg (M : ℕ) (psi : (ℕ × ℕ × ℕ) → ℕ → ℝ)
    (x : ℕ × ℕ × ℕ) (y : Fin (M + 1))
    (hpsi : ∀ k : Fin (M + 1), 0 ≤ psi x k.val)
    (hsum : ∑ k ∈ Finset.univ.erase (Fin.last M), psi x k.val ≤ 1) :
    0 ≤ truncateEmission M psi x y := by
  unfold truncateEmission
  split_ifs
  · linarith
  · exact hpsi y

/-! #### Counterexamples for Literal Printed Partial-Sum Truncation Ranges -/

/-- Literal Section 4.2 truncation formula (`ei-arxiv-V2.tex` line 356), omitting the
strip $(e', N)$ for $e' < N$ from the subtracted sum. -/
def truncateTransitionPaper356 (N : ℕ) (p : (ℕ × ℕ) → (ℕ × ℕ) → ℝ)
    (s s' : Fin (N + 1) × Fin (N + 1)) : ℝ :=
  if s' = (Fin.last N, Fin.last N) then
    1 - ∑ e' : Fin (N + 1), ∑ i' ∈ Finset.univ.erase (Fin.last N),
      p (s.1.val, s.2.val) (e'.val, i'.val)
  else
    p (s.1.val, s.2.val) (s'.1.val, s'.2.val)

theorem sum_truncateTransitionPaper356_eq (N : ℕ) (p : (ℕ × ℕ) → (ℕ × ℕ) → ℝ)
    (s : Fin (N + 1) × Fin (N + 1)) :
    ∑ s' : Fin (N + 1) × Fin (N + 1), truncateTransitionPaper356 N p s s' =
      1 + ∑ e' ∈ Finset.univ.erase (Fin.last N), p (s.1.val, s.2.val) (e'.val, N) := by
  have hdiff :
      ∑ s' : Fin (N + 1) × Fin (N + 1), truncateTransitionPaper356 N p s s' -
        ∑ s' : Fin (N + 1) × Fin (N + 1), truncateTransitionMatrix N p s s' =
        truncateTransitionPaper356 N p s (Fin.last N, Fin.last N) -
          truncateTransitionMatrix N p s (Fin.last N, Fin.last N) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_single (Fin.last N, Fin.last N) (fun s' _ hs' ↦ ?_) (fun h ↦
      False.elim (h (Finset.mem_univ _)))
    simp [truncateTransitionPaper356, truncateTransitionMatrix, hs']
  rw [sum_truncateTransitionMatrix_eq_one] at hdiff
  have hcorner :
      truncateTransitionPaper356 N p s (Fin.last N, Fin.last N) -
        truncateTransitionMatrix N p s (Fin.last N, Fin.last N) =
        ∑ e' ∈ Finset.univ.erase (Fin.last N), p (s.1.val, s.2.val) (e'.val, N) := by
    simp only [truncateTransitionPaper356, truncateTransitionMatrix, ↓reduceIte]
    have huniv :
        ∑ u : Fin (N + 1) × Fin (N + 1), p (s.1.val, s.2.val) (u.1.val, u.2.val) =
          (∑ u ∈ Finset.univ.erase (Fin.last N, Fin.last N),
            p (s.1.val, s.2.val) (u.1.val, u.2.val)) +
            p (s.1.val, s.2.val) (N, N) :=
      (Finset.sum_erase_add _ _ (Finset.mem_univ (Fin.last N, Fin.last N))).symm
    have hprod :
        ∑ u : Fin (N + 1) × Fin (N + 1), p (s.1.val, s.2.val) (u.1.val, u.2.val) =
          (∑ e' : Fin (N + 1), ∑ i' ∈ Finset.univ.erase (Fin.last N),
            p (s.1.val, s.2.val) (e'.val, i'.val)) +
          (∑ e' ∈ Finset.univ.erase (Fin.last N), p (s.1.val, s.2.val) (e'.val, N)) +
          p (s.1.val, s.2.val) (N, N) := by
      rw [Fintype.sum_prod_type]
      have hinner :
          ∀ e' : Fin (N + 1),
            ∑ i' : Fin (N + 1), p (s.1.val, s.2.val) (e'.val, i'.val) =
              (∑ i' ∈ Finset.univ.erase (Fin.last N), p (s.1.val, s.2.val) (e'.val, i'.val)) +
                p (s.1.val, s.2.val) (e'.val, N) :=
        fun e' ↦ (Finset.sum_erase_add _ _ (Finset.mem_univ (Fin.last N))).symm
      simp_rw [hinner, Finset.sum_add_distrib]
      have hlast :
          ∑ e' : Fin (N + 1), p (s.1.val, s.2.val) (e'.val, N) =
            (∑ e' ∈ Finset.univ.erase (Fin.last N), p (s.1.val, s.2.val) (e'.val, N)) +
              p (s.1.val, s.2.val) (N, N) :=
        (Finset.sum_erase_add _ _ (Finset.mem_univ (Fin.last N))).symm
      rw [hlast, add_assoc]
    linarith
  linarith

/-- Literal Section 4.3 truncation formula (`ei-arxiv-V2.tex` line 403), omitting both
boundary strips $(e', N)$ and $(N, i')$. -/
def truncateTransitionPaper403 (N : ℕ) (p : (ℕ × ℕ) → (ℕ × ℕ) → ℝ)
    (s s' : Fin (N + 1) × Fin (N + 1)) : ℝ :=
  if s' = (Fin.last N, Fin.last N) then
    1 - ∑ e' ∈ Finset.univ.erase (Fin.last N), ∑ i' ∈ Finset.univ.erase (Fin.last N),
      p (s.1.val, s.2.val) (e'.val, i'.val)
  else
    p (s.1.val, s.2.val) (s'.1.val, s'.2.val)

theorem sum_truncateTransitionPaper403_eq (N : ℕ) (p : (ℕ × ℕ) → (ℕ × ℕ) → ℝ)
    (s : Fin (N + 1) × Fin (N + 1)) :
    ∑ s' : Fin (N + 1) × Fin (N + 1), truncateTransitionPaper403 N p s s' =
      1 + (∑ e' ∈ Finset.univ.erase (Fin.last N), p (s.1.val, s.2.val) (e'.val, N)) +
        (∑ i' ∈ Finset.univ.erase (Fin.last N), p (s.1.val, s.2.val) (N, i'.val)) := by
  have hdiff :
      ∑ s' : Fin (N + 1) × Fin (N + 1), truncateTransitionPaper403 N p s s' -
        ∑ s' : Fin (N + 1) × Fin (N + 1), truncateTransitionPaper356 N p s s' =
        truncateTransitionPaper403 N p s (Fin.last N, Fin.last N) -
          truncateTransitionPaper356 N p s (Fin.last N, Fin.last N) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_single (Fin.last N, Fin.last N) (fun s' _ hs' ↦ ?_) (fun h ↦
      False.elim (h (Finset.mem_univ _)))
    simp [truncateTransitionPaper403, truncateTransitionPaper356, hs']
  rw [sum_truncateTransitionPaper356_eq] at hdiff
  have hcorner :
      truncateTransitionPaper403 N p s (Fin.last N, Fin.last N) -
        truncateTransitionPaper356 N p s (Fin.last N, Fin.last N) =
        ∑ i' ∈ Finset.univ.erase (Fin.last N), p (s.1.val, s.2.val) (N, i'.val) := by
    simp only [truncateTransitionPaper403, truncateTransitionPaper356, ↓reduceIte]
    have hsplit :
        ∑ e' : Fin (N + 1), ∑ i' ∈ Finset.univ.erase (Fin.last N),
          p (s.1.val, s.2.val) (e'.val, i'.val) =
          (∑ e' ∈ Finset.univ.erase (Fin.last N), ∑ i' ∈ Finset.univ.erase (Fin.last N),
            p (s.1.val, s.2.val) (e'.val, i'.val)) +
            (∑ i' ∈ Finset.univ.erase (Fin.last N), p (s.1.val, s.2.val) (N, i'.val)) :=
      (Finset.sum_erase_add _ _ (Finset.mem_univ (Fin.last N))).symm
    linarith
  linarith

end Truncation

/-! ### Non-Vacuity Witness on `Fin 2` -/

section NonVacuity

/-- Concrete non-vacuity witness for Theorem 2 (`theorem2_baumWelch_maximizes_emAuxGamma`):
on `S = Fin 2` and `O = Fin 2` with horizon $T = 1$ (two observations `y = 0, 1`), strictly
positive 2D transition kernel `p s s' = 1 / 4`, uniform initial distribution `pi s = 1 / 4`,
and emission `psi x y = if y = x.2.2 then 3 / 4 else 1 / 4`, the hypotheses of
`theorem2_baumWelch_maximizes_emAuxGamma` are jointly satisfied and the canonical bridge
`hmmCompleteLikelihood_eq_hmmPathJointProb` + EM maximization hold non-trivially. -/
theorem theorem2_baumWelch_nonvacuous :
    ∃ (rho : (Fin 2 × Fin 2 × Fin 2) → ℝ)
      (Q : (Fin 2 × Fin 2 × Fin 2) → (Fin 2 × Fin 2 × Fin 2) → ℝ)
      (psi : (Fin 2 × Fin 2 × Fin 2) → Fin 2 → ℝ) (y : ℕ → Fin 2),
      (∀ a, 0 ≤ rho a) ∧ (∑ a, rho a = 1) ∧
      (∀ a b, 0 ≤ Q a b) ∧ (∀ a, ∑ b, Q a b = 1) ∧
      (∀ a o, 0 ≤ psi a o) ∧ (∀ a, ∑ o, psi a o = 1) ∧
      (∀ a b : Fin 2 × Fin 2 × Fin 2, b.2.1 ≠ a.2.2 → Q a b = 0) ∧
      0 < ∑ x : Fin 2 → Fin 2 × Fin 2 × Fin 2,
        hmmCompleteLikelihood rho Q psi (fun k : Fin 2 ↦ y k.1) x := by
  let p : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → ℝ := fun _ _ ↦ 1 / 4
  let pi : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1 / 4
  let rho := hmcmmInit p pi
  let Q := hmcmmTransition p
  let psi : (Fin 2 × Fin 2 × Fin 2) → Fin 2 → ℝ :=
    fun x o ↦ if o = x.2.2 then 3 / 4 else 1 / 4
  let y : ℕ → Fin 2 := fun n ↦ if n = 0 then 0 else 1
  have hp_nn : ∀ s s', 0 ≤ p s s' := fun _ _ ↦ by norm_num
  have hpi_nn : ∀ s, 0 ≤ pi s := fun _ ↦ by norm_num
  have hp_row : ∀ s, ∑ s' : Fin 2 × Fin 2, p s s' = 1 := fun _ ↦ by
    simp only [p, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    norm_num
  have hpi_sum : ∑ s : Fin 2 × Fin 2, pi s = 1 := by
    simp only [pi, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    norm_num
  have hmarg : ∀ e i j : Fin 2, hmcmmSecondMarginal p e i j = 1 / 2 := fun e i j ↦ by
    rw [hmcmmSecondMarginal_eq_sum]
    simp [p]; norm_num
  refine ⟨rho, Q, psi, y,
    fun a ↦ hmcmmInit_nonneg p pi hp_nn hpi_nn a,
    sum_hmcmmInit_eq_one p pi hpi_sum hp_row,
    fun a b ↦ hmcmmTransition_nonneg p hp_nn a b,
    fun ⟨e, i, j⟩ ↦ sum_hmcmmTransition_eq_one p e i j (by rw [hmarg]; norm_num) hp_row,
    fun a o ↦ by dsimp [psi]; split_ifs <;> norm_num,
    fun ⟨e, i, j⟩ ↦ by
      fin_cases j <;> simp [psi, Fin.sum_univ_two] <;> norm_num,
    fun a b hab ↦ hmcmmTransition_of_ne p hab, ?_⟩
  let x₀ : Fin 2 → Fin 2 × Fin 2 × Fin 2 := ![(0, 0, 0), (0, 0, 1)]
  have hx₀_pos : 0 < hmmCompleteLikelihood rho Q psi (fun k : Fin 2 ↦ y k.1) x₀ := by
    rw [hmmCompleteLikelihood_def]
    have hrho0 : 0 < rho (x₀ 0) := by
      simp only [rho, hmcmmInit_apply, x₀, Matrix.cons_val_zero, hmarg, pi]
      norm_num
    have hQ0 : 0 < Q (x₀ 0) (x₀ 1) := by
      simp only [Q, x₀, Matrix.cons_val_zero, Matrix.cons_val_one,
        hmcmmTransition_same, hmarg, p]
      norm_num
    have hpsi0 : 0 < psi (x₀ 0) (y 0) := by simp [psi, y, x₀]
    have hpsi1 : 0 < psi (x₀ 1) (y 1) := by simp [psi, y, x₀]
    rw [Fin.prod_univ_one, Fin.prod_univ_two]
    exact mul_pos (mul_pos hrho0 (by simpa using hQ0)) (mul_pos hpsi0 hpsi1)
  exact hx₀_pos.trans_le (Finset.single_le_sum (fun x _ ↦ by
    rw [hmmCompleteLikelihood_def]
    exact mul_nonneg (mul_nonneg (hmcmmInit_nonneg p pi hp_nn hpi_nn _)
      (Finset.prod_nonneg fun _ _ ↦ hmcmmTransition_nonneg p hp_nn _ _))
      (Finset.prod_nonneg fun _ _ ↦ by dsimp [psi]; split_ifs <;> norm_num))
    (Finset.mem_univ x₀))

end NonVacuity

end Papers.arxiv_2403_18875

end
