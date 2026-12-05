module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Collet, Servet Martínez, "Maxentropy
   completion and properties of some partially defined Stationary Markov chains",
   arXiv:2402.14019, https://arxiv.org/abs/2402.14019. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Papers.arxiv_2402_14019.Basic
public import TauCeti.Data.Matrix.Scaling.Basic

import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# Maximum-Entropy Labyrinth Completions and Diagonal Scaling

Maximum-entropy completions of partially defined stationary Markov chains under unconstrained
communication, uniform upper bounds, diagonal matrix scaling subject to a `0`–`1` communication
matrix `L`, boundary counterexamples, non-feasibility examples, and the Parry maximum-entropy
Markov chain on a topological Markov shift, from Section 3 of Pierre Collet and Servet Martínez,
*"Maxentropy completion and properties of some partially defined Stationary Markov chains"*
(`arXiv:2402.14019`).

## Main declarations

* `Papers.arxiv_2402_14019.labyrinthEntropy_le_bernoulli`,
  `Papers.arxiv_2402_14019.labyrinthEntropy_bernoulli_eq`,
  `Papers.arxiv_2402_14019.bernoulliCompletion_satisfies`,
  `Papers.arxiv_2402_14019.labyrinthEntropy_le_labyrinthEntropy_bernoulli`,
  `Papers.arxiv_2402_14019.labyrinthEntropy_bernoulli_max`: Theorem 3.1 showing that without
  communication constraints on $\mathcal{E}$, the Bernoulli completion
  $P_{\mathcal{E}\times\mathcal{E}} = \mathbf{1}_{\mathcal{E}} \pi_{\mathcal{E}}^t$ satisfies the
  labyrinth constraints and maximizes $H'$.
* `Papers.arxiv_2402_14019.markovEntropyRate_uniform_eq`,
  `Papers.arxiv_2402_14019.remark_empty_I_bernoulli`: Remark 3.2 showing (via
  `InformationTheory.markovEntropyRate_le_log_card`) $h(P, \pi) \le \log |\mathcal{E}|$ with
  equality at the uniform transition matrix and uniform distribution, and specialized to
  $I = \emptyset$.
* `Papers.arxiv_2402_14019.supportKernel`, `Papers.arxiv_2402_14019.jointPlan`,
  `Papers.arxiv_2402_14019.shiftEntropy_eq_neg_relEntropy`: bridge expressing the rescaled
  labyrinth entropy rate $h(\widehat{P}, \widehat{\pi}_{\mathcal{E}})$ in terms of matrix
  relative entropy against the support kernel of $L$.
* `Papers.arxiv_2402_14019.IsScalingFixedPoint`, `Papers.arxiv_2402_14019.diagonalCompletion`,
  `Papers.arxiv_2402_14019.exists_maxEntropy_diagonalCompletion`,
  `Papers.arxiv_2402_14019.scalingFixedPoint_normalize_at`: repaired Theorem 3.3 proving
  existence, positivity, fixed-point equations, normalization at $e_0$, global optimality,
  uniqueness, and irreducibility of the diagonal scaling completion
  $\widehat{P}(d,e) = \alpha(d)\beta(e)\mathbf{1}_{L(d,e)=1}$ under interior feasibility.
* `Papers.arxiv_2402_14019.counterexample_maintheorem_boundary`,
  `Papers.arxiv_2402_14019.counterexample_maintheorem_boundary_full_chain`: `2 × 2`
  boundary-feasible counterexample (and its full stationary irreducible `Fin 1 ⊕ Fin 2` Markov
  chain realization) showing that interior support feasibility is necessary for strictly positive
  diagonal scaling factors in Theorem 3.3.
* `Papers.arxiv_2402_14019.not_labyrinthFeasible_three_state_example`: `3 × 3` irreducible
  communication matrix with no feasible transition matrix when
  $\widehat{\pi}(0) > \widehat{\pi}(1) + \widehat{\pi}(2)$.
* `Papers.arxiv_2402_14019.parryMatrix`, `Papers.arxiv_2402_14019.parryDist`,
  `Papers.arxiv_2402_14019.parry_markov_max_entropy`,
  `Papers.arxiv_2402_14019.parry_markov_max_entropy_of_isIrreducible`,
  `Papers.arxiv_2402_14019.remark_empty_I_parry`: Remark 3.4 constructing the Parry Markov chain
  from Perron–Frobenius eigenvectors, proving it achieves topological entropy $\log \lambda$, and
  deducing the $I = \emptyset$ maximal-entropy completion on $I \sqcup \mathcal{E}$.

## Source correspondence

* Section 3.1 (Theorem 3.1 and Remark 3.2 `\label{rem3.0}`).
* Section 3.2 (`\label{Secmc}`, Theorem 3.3 `\label{maintheorem}`, Equations (13)–(14)
  `\label{Eq8}`/`\label{Eq6}`, normalization at $\beta(e_0) = 1$, the `3`-state infeasibility
  example, and Remark 3.4 `\label{rem3}`).

## Formalization Notes

* In Section 3.2 (`obsres6.7.tex`, lines 786–818, Theorem 3.3 `\label{maintheorem}`), mere
  feasibility of the linear system `(11)`–`(12)` with `(H3)` for an irreducible `0`–`1` matrix `L`
  does not ensure strictly positive diagonal scaling multipliers $\alpha, \beta$
  (`counterexample_maintheorem_boundary` and `counterexample_maintheorem_boundary_full_chain`).
  The repaired theorem `exists_maxEntropy_diagonalCompletion` assumes interior support
  feasibility; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2402_14019

open InformationTheory ProbabilityTheory

section Helpers

private lemma neg_mul_log_le_sub_sub_mul_log {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    -(p * Real.log p) ≤ q - p - p * Real.log q := by
  rcases hp.eq_or_lt with rfl | hp_pos
  · simp [hq.le]
  · have hlog : Real.log (q / p) ≤ q / p - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hq hp_pos)
    have hmul : p * Real.log (q / p) ≤ p * (q / p - 1) :=
      mul_le_mul_of_nonneg_left hlog hp_pos.le
    rw [Real.log_div hq.ne' hp_pos.ne'] at hmul
    have hpq : p * (q / p - 1) = q - p := by
      field_simp [hp_pos.ne']
    linarith

private lemma zero_one_indicator_eq {α : Type*} {L : Matrix α α ℝ} (hL : Matrix.IsZeroOneMatrix L)
    (d e : α) :
    (if L d e = 1 then (1 : ℝ) else 0) = L d e := by
  rcases hL d e with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma isIrreducible_of_pos_iff {α : Type*} {A B : Matrix α α ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : B.IsIrreducible)
    (hiff : ∀ i j, 0 < A i j ↔ 0 < B i j) :
    A.IsIrreducible := by
  refine ⟨hA, fun i j ↦ ?_⟩
  obtain ⟨p, hp⟩ := hB.connected i j
  have hq : Matrix.toQuiver A = Matrix.toQuiver B := by
    simp only [Matrix.toQuiver]
    congr 1
    ext x y
    exact congrArg PLift (propext (hiff x y))
  rw [hq]
  exact ⟨p, hp⟩

private lemma empty_I_piMassE_eq_one {I E : Type*} [IsEmpty I] [Fintype I] [Fintype E]
    {pi : I ⊕ E → ℝ} (hpi : IsProbDist pi) :
    piMassE pi = 1 := by
  have hI : piMassI pi = 0 := by
    rw [piMassI_def, Fintype.sum_empty]
  linarith [piMassI_add_piMassE_eq_one hpi]

private lemma empty_I_piE_isProbDist {I E : Type*} [IsEmpty I] [Fintype I] [Fintype E]
    {pi : I ⊕ E → ℝ} (hpi : IsProbDist pi) :
    IsProbDist (piE pi) :=
  ⟨fun e ↦ hpi.1 (.inr e), by
    simpa only [piE_apply, ← piMassE_def] using empty_I_piMassE_eq_one hpi⟩

private lemma empty_I_blockEE_isRowStochastic {I E : Type*} [IsEmpty I] [Fintype I] [Fintype E]
    {Q : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hQ : IsStochasticMatrix Q) :
    IsStochasticMatrix (blockEE Q) := by
  refine ⟨fun d e ↦ hQ.1 (.inr d) (.inr e), fun d ↦ ?_⟩
  have hrow := hQ.2 (.inr d)
  rw [Fintype.sum_sum_type, Fintype.sum_empty, zero_add] at hrow
  simpa only [blockEE_apply] using hrow

private lemma empty_I_blockEE_isStationary {I E : Type*} [IsEmpty I] [Fintype I] [Fintype E]
    {Q : Matrix (I ⊕ E) (I ⊕ E) ℝ} {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure Q pi) :
    IsStationaryMeasure (blockEE Q) (piE pi) := by
  funext e
  have hst := congr_fun hstat (.inr e)
  change ∑ a : I ⊕ E, pi a * Q a (.inr e) = pi (.inr e) at hst
  rw [Fintype.sum_sum_type, Fintype.sum_empty, zero_add] at hst
  simpa only [Matrix.vecMul, dotProduct, piE_apply, blockEE_apply] using hst

end Helpers

section UnconstrainedBernoulli

variable {I E : Type*}

/-- Without communication constraints on $\mathcal{E}$, any nonnegative matrix $P_{\mathcal{E}\times
\mathcal{E}}$ with row sums $\pi(\mathcal{E})$ and left eigenvector $\pi_{\mathcal{E}}$ of
eigenvalue $\pi(\mathcal{E})$ satisfies
$H'(P_{\mathcal{E}\times\mathcal{E}}) \le -\pi(\mathcal{E}) \sum_{e \in \mathcal{E}}
\pi(e) \log \pi(e)$. -/
theorem labyrinthEntropy_le_bernoulli [Fintype E] {P_EE : Matrix E E ℝ} {pi : I ⊕ E → ℝ}
    (hnonneg : ∀ d e, 0 ≤ P_EE d e) (hrow : ∀ d, ∑ e, P_EE d e = piMassE pi)
    (hH2 : ∀ e, ∑ d, pi (.inr d) * P_EE d e = piMassE pi * pi (.inr e))
    (hpiE : ∀ d, 0 < pi (.inr d)) :
    labyrinthEntropy P_EE pi ≤
      -piMassE pi * ∑ e : E, pi (.inr e) * Real.log (pi (.inr e)) := by
  rw [labyrinthEntropy_def]
  have hcell : ∀ d e : E,
      pi (.inr d) * (-(P_EE d e * Real.log (P_EE d e))) ≤
        pi (.inr d) * (pi (.inr e) - P_EE d e - P_EE d e * Real.log (pi (.inr e))) := by
    intro d e
    exact mul_le_mul_of_nonneg_left
      (neg_mul_log_le_sub_sub_mul_log (hnonneg d e) (hpiE e)) (hpiE d).le
  have hsum_rows :
      -∑ d : E, pi (.inr d) * ∑ e : E, P_EE d e * Real.log (P_EE d e) =
        ∑ d : E, ∑ e : E, pi (.inr d) * (-(P_EE d e * Real.log (P_EE d e))) := by
    simp only [← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun e _ ↦ by ring
  have hrhs :
      ∑ d : E, ∑ e : E,
          pi (.inr d) * (pi (.inr e) - P_EE d e - P_EE d e * Real.log (pi (.inr e))) =
        -piMassE pi * ∑ e : E, pi (.inr e) * Real.log (pi (.inr e)) := by
    have hsplit : ∀ d e : E,
        pi (.inr d) * (pi (.inr e) - P_EE d e - P_EE d e * Real.log (pi (.inr e))) =
          pi (.inr d) * pi (.inr e) - pi (.inr d) * P_EE d e -
            (pi (.inr d) * P_EE d e) * Real.log (pi (.inr e)) := by
      intro d e
      ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have h1 : ∑ d : E, ∑ e : E, pi (.inr d) * pi (.inr e) = piMassE pi * piMassE pi := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, piMassE_def]
    have h2 : ∑ d : E, ∑ e : E, pi (.inr d) * P_EE d e = piMassE pi * piMassE pi := by
      simp_rw [← Finset.mul_sum, hrow, ← Finset.sum_mul, piMassE_def]
    have h3 : ∑ d : E, ∑ e : E, (pi (.inr d) * P_EE d e) * Real.log (pi (.inr e)) =
        piMassE pi * ∑ e : E, pi (.inr e) * Real.log (pi (.inr e)) := by
      rw [Finset.sum_comm]
      have hinner : ∀ e : E,
          ∑ d : E, (pi (.inr d) * P_EE d e) * Real.log (pi (.inr e)) =
            piMassE pi * (pi (.inr e) * Real.log (pi (.inr e))) := by
        intro e
        rw [← Finset.sum_mul, hH2 e]
        ring
      simp_rw [hinner, ← Finset.mul_sum]
    rw [h1, h2, h3]
    ring
  rw [hsum_rows, ← hrhs]
  exact Finset.sum_le_sum fun d _ ↦ Finset.sum_le_sum fun e _ ↦ hcell d e

/-- The Bernoulli labyrinth matrix $P_{\mathcal{E}\times\mathcal{E}}(d, e) = \pi(e)$ achieves
equality in the unconstrained maximum-entropy bound. -/
theorem labyrinthEntropy_bernoulli_eq [Fintype E] (pi : I ⊕ E → ℝ) :
    labyrinthEntropy (Matrix.of fun (_ : E) (e : E) ↦ pi (.inr e)) pi =
      -piMassE pi * ∑ e : E, pi (.inr e) * Real.log (pi (.inr e)) := by
  rw [labyrinthEntropy_def]
  simp only [Matrix.of_apply, ← Finset.sum_mul, piMassE_def]
  ring

/-- The Bernoulli completion $B(d, e) = \pi(e)$ is entrywise nonnegative, has row sums equal
to $\pi(\mathcal{E})$, satisfies `(H2)`, and when $\pi(\mathcal{E}) > 0$ rescales to a
row-stochastic matrix with stationary distribution $\widehat{\pi}_{\mathcal{E}}$. -/
theorem bernoulliCompletion_satisfies [Fintype I] [Fintype E] {pi : I ⊕ E → ℝ}
    (hpi : IsProbDist pi) :
    let B : Matrix E E ℝ := Matrix.of fun (_ : E) (e : E) ↦ pi (.inr e)
    (∀ d e, 0 ≤ B d e) ∧
      (∀ d, ∑ e, B d e = piMassE pi) ∧
      (∀ e, ∑ d, pi (.inr d) * B d e = piMassE pi * pi (.inr e)) ∧
      (0 < piMassE pi →
        IsStochasticMatrix ((piMassE pi)⁻¹ • B) ∧
          IsStationaryMeasure ((piMassE pi)⁻¹ • B) (piHatE pi)) := by
  intro B
  have hnonneg : ∀ d e, 0 ≤ B d e := fun _ e ↦ hpi.1 (.inr e)
  have hrow : ∀ d, ∑ e, B d e = piMassE pi := fun _ ↦ by
    simp [B, piMassE_def]
  have hH2 : ∀ e, ∑ d, pi (.inr d) * B d e = piMassE pi * pi (.inr e) := fun e ↦ by
    simp only [B, Matrix.of_apply, ← Finset.sum_mul, piMassE_def]
  refine ⟨hnonneg, hrow, hH2, fun hE ↦ ⟨⟨fun d e ↦ ?_, fun d ↦ ?_⟩, funext fun e ↦ ?_⟩⟩
  · exact mul_nonneg (inv_nonneg.mpr hE.le) (hnonneg d e)
  · simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hrow d, inv_mul_cancel₀ hE.ne']
  · change ∑ d : E, piHatE pi d * ((piMassE pi)⁻¹ • B) d e = piHatE pi e
    simp only [piHatE_apply, Matrix.smul_apply, smul_eq_mul, B, Matrix.of_apply]
    calc
      ∑ d : E, (piMassE pi)⁻¹ * pi (.inr d) * ((piMassE pi)⁻¹ * pi (.inr e))
        = (piMassE pi)⁻¹ * (∑ d : E, pi (.inr d)) * ((piMassE pi)⁻¹ * pi (.inr e)) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = (piMassE pi)⁻¹ * piMassE pi * ((piMassE pi)⁻¹ * pi (.inr e)) := by
            rw [← piMassE_def]
      _ = (piMassE pi)⁻¹ * pi (.inr e) := by rw [inv_mul_cancel₀ hE.ne', one_mul]

/-- Any nonnegative labyrinth matrix with row sums $\pi(\mathcal{E})$ and left eigenvector
$\pi_{\mathcal{E}}$ of eigenvalue $\pi(\mathcal{E})$ has reduced entropy at most that of the
Bernoulli completion $B(d, e) = \pi(e)$. -/
theorem labyrinthEntropy_le_labyrinthEntropy_bernoulli [Fintype E] {P_EE : Matrix E E ℝ}
    {pi : I ⊕ E → ℝ} (hnonneg : ∀ d e, 0 ≤ P_EE d e)
    (hrow : ∀ d, ∑ e, P_EE d e = piMassE pi)
    (hH2 : ∀ e, ∑ d, pi (.inr d) * P_EE d e = piMassE pi * pi (.inr e))
    (hpiE : ∀ d, 0 < pi (.inr d)) :
    labyrinthEntropy P_EE pi ≤
      labyrinthEntropy (Matrix.of fun (_ : E) (e : E) ↦ pi (.inr e)) pi :=
  (labyrinthEntropy_le_bernoulli hnonneg hrow hH2 hpiE).trans
    (labyrinthEntropy_bernoulli_eq pi).ge

/-- Without communication constraints on $\mathcal{E}$, the Bernoulli completion
$B(d, e) = \pi(e)$ satisfies the row-sum and `(H2)` constraints, rescales to a stationary
row-stochastic matrix when $\pi(\mathcal{E}) > 0$, and maximizes $H'$ with maximum value
$-\pi(\mathcal{E}) \sum_{e \in \mathcal{E}} \pi(e) \log \pi(e)$. -/
theorem labyrinthEntropy_bernoulli_max [Fintype I] [Fintype E] {pi : I ⊕ E → ℝ}
    (hpi : IsProbDist pi) (hpiE : ∀ d, 0 < pi (.inr d)) :
    let B : Matrix E E ℝ := Matrix.of fun (_ : E) (e : E) ↦ pi (.inr e)
    (∀ d e, 0 ≤ B d e) ∧
      (∀ d, ∑ e, B d e = piMassE pi) ∧
      (∀ e, ∑ d, pi (.inr d) * B d e = piMassE pi * pi (.inr e)) ∧
      (0 < piMassE pi →
        IsStochasticMatrix ((piMassE pi)⁻¹ • B) ∧
          IsStationaryMeasure ((piMassE pi)⁻¹ • B) (piHatE pi)) ∧
      labyrinthEntropy B pi = -piMassE pi * ∑ e : E, pi (.inr e) * Real.log (pi (.inr e)) ∧
      ∀ P_EE : Matrix E E ℝ,
        (∀ d e, 0 ≤ P_EE d e) →
        (∀ d, ∑ e, P_EE d e = piMassE pi) →
        (∀ e, ∑ d, pi (.inr d) * P_EE d e = piMassE pi * pi (.inr e)) →
          labyrinthEntropy P_EE pi ≤ labyrinthEntropy B pi := by
  intro B
  obtain ⟨hB0, hBrow, hBH2, hBres⟩ := bernoulliCompletion_satisfies hpi
  exact ⟨hB0, hBrow, hBH2, hBres, labyrinthEntropy_bernoulli_eq pi,
    fun P_EE h0 hr h2 ↦ labyrinthEntropy_le_labyrinthEntropy_bernoulli h0 hr h2 hpiE⟩

end UnconstrainedBernoulli

section UniformEntropyBound

variable {E : Type*}

/-- The uniform transition matrix $P(d, e) = |E|^{-1}$ with uniform stationary distribution
$\pi(d) = |E|^{-1}$ is row-stochastic, stationary, and achieves entropy rate $\log |E|$. -/
theorem markovEntropyRate_uniform_eq [Fintype E] [Nonempty E] :
    let P : Matrix E E ℝ := fun _ _ ↦ (Fintype.card E : ℝ)⁻¹
    let pi : E → ℝ := fun _ ↦ (Fintype.card E : ℝ)⁻¹
    IsStochasticMatrix P ∧ IsProbDist pi ∧ IsStationaryMeasure P pi ∧
      markovEntropyRate pi P = Real.log (Fintype.card E) := by
  intro P pi
  have hcard_pos : (0 : ℝ) < Fintype.card E := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨⟨fun _ _ ↦ inv_nonneg.mpr hcard_pos.le, fun _ ↦ ?_⟩,
    ⟨fun _ ↦ inv_nonneg.mpr hcard_pos.le, ?_⟩, funext fun x ↦ ?_, ?_⟩
  · simp [P]
  · simp [pi]
  · change ∑ a : E, pi a * P a x = pi x
    simp [P, pi]
  · rw [markovEntropyRate_def]
    simp only [P, pi, Real.log_inv, mul_neg, Finset.sum_neg_distrib, neg_neg,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard_pos.ne']

/-- When the visible state set $I$ is empty, any row-stochastic stationary chain $(P, \pi)$ on
$I \sqcup \mathcal{E}$ has $\pi(\mathcal{E}) = 1$, $P_{\mathcal{E}\times\mathcal{E}}$ is
row-stochastic, `(H2)` coincides with stationarity of $\pi_{\mathcal{E}}$ for
$P_{\mathcal{E}\times\mathcal{E}}$, $H'(P_{\mathcal{E}\times\mathcal{E}}) =
h(P_{\mathcal{E}\times\mathcal{E}}, \pi_{\mathcal{E}}) \le \log |\mathcal{E}|$, and the
uniform transition matrix with uniform distribution achieves the upper bound. -/
theorem remark_empty_I_bernoulli {I E : Type*} [IsEmpty I] [Fintype I] [Fintype E] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} {pi : I ⊕ E → ℝ}
    (hP : IsStochasticMatrix P) (hpi : IsProbDist pi) (hstat : IsStationaryMeasure P pi) :
    let U : Matrix (I ⊕ E) (I ⊕ E) ℝ := fun _ _ ↦ (Fintype.card E : ℝ)⁻¹
    let mu : I ⊕ E → ℝ := fun _ ↦ (Fintype.card E : ℝ)⁻¹
    piMassE pi = 1 ∧
      IsStochasticMatrix (blockEE P) ∧
      (SatisfiesH2 P pi ↔ IsStationaryMeasure (blockEE P) (piE pi)) ∧
      labyrinthEntropy (blockEE P) pi = markovEntropyRate (piE pi) (blockEE P) ∧
      (IsStationaryMeasure (blockEE P) (piE pi) →
        labyrinthEntropy (blockEE P) pi ≤ Real.log (Fintype.card E)) ∧
      IsStationaryMeasure (blockEE P) (piE pi) ∧
      IsStochasticMatrix U ∧
      IsProbDist mu ∧
      IsStationaryMeasure U mu ∧
      SatisfiesH2 U mu ∧
      labyrinthEntropy (blockEE U) mu = Real.log (Fintype.card E) ∧
      labyrinthEntropy (blockEE P) pi ≤ labyrinthEntropy (blockEE U) mu := by
  intro U mu
  have hmass : piMassE pi = 1 := empty_I_piMassE_eq_one hpi
  have hPEE_row : IsStochasticMatrix (blockEE P) := empty_I_blockEE_isRowStochastic hP
  have hH2_iff : SatisfiesH2 P pi ↔ IsStationaryMeasure (blockEE P) (piE pi) := by
    rw [satisfiesH2_iff, isStationaryMeasure_iff, funext_iff]
    simp only [hmass, one_mul, blockEE_apply, piE_apply, Matrix.vecMul, dotProduct]
  have hent : labyrinthEntropy (blockEE P) pi = markovEntropyRate (piE pi) (blockEE P) := by
    rw [labyrinthEntropy_def, markovEntropyRate_def]
    congr 1
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ ↦ by simp [piE_apply, blockEE_apply, mul_assoc]
  have hbound : IsStationaryMeasure (blockEE P) (piE pi) →
      labyrinthEntropy (blockEE P) pi ≤ Real.log (Fintype.card E) := by
    intro hstatE
    rw [hent]
    exact markovEntropyRate_le_log_card (empty_I_piE_isProbDist hpi) hPEE_row hstatE
  have hstatE : IsStationaryMeasure (blockEE P) (piE pi) := empty_I_blockEE_isStationary hstat
  obtain ⟨hUE_row, hmuE_dist, hmuE_stat, hUE_ent⟩ := markovEntropyRate_uniform_eq (E := E)
  have hU_row : IsStochasticMatrix U := by
    refine ⟨fun _ _ ↦ hUE_row.1 (Classical.arbitrary E) (Classical.arbitrary E), fun a ↦ ?_⟩
    rw [Fintype.sum_sum_type, Fintype.sum_empty, zero_add]
    exact hUE_row.2 (Classical.arbitrary E)
  have hmu_dist : IsProbDist mu := by
    refine ⟨fun _ ↦ hmuE_dist.1 (Classical.arbitrary E), ?_⟩
    rw [Fintype.sum_sum_type, Fintype.sum_empty, zero_add]
    exact hmuE_dist.2
  have hU_stat : IsStationaryMeasure U mu := by
    funext b
    cases b with
    | inl i => exact isEmptyElim i
    | inr e =>
      change ∑ a : I ⊕ E, mu a * U a (.inr e) = mu (.inr e)
      rw [Fintype.sum_sum_type, Fintype.sum_empty, zero_add]
      exact congr_fun hmuE_stat e
  have hU_H2 : SatisfiesH2 U mu := by
    intro e
    have hUmass : piMassE mu = 1 := empty_I_piMassE_eq_one hmu_dist
    have hst := congr_fun hmuE_stat e
    change ∑ d : E, (Fintype.card E : ℝ)⁻¹ * (Fintype.card E : ℝ)⁻¹ = (Fintype.card E : ℝ)⁻¹ at hst
    simpa only [hUmass, one_mul] using hst
  have hU_ent : labyrinthEntropy (blockEE U) mu = Real.log (Fintype.card E) := by
    let UE : Matrix E E ℝ := fun _ _ ↦ (Fintype.card E : ℝ)⁻¹
    let muE : E → ℝ := fun _ ↦ (Fintype.card E : ℝ)⁻¹
    have heq : labyrinthEntropy (blockEE U) mu = markovEntropyRate muE UE := by
      rw [labyrinthEntropy_def, markovEntropyRate_def]
      congr 1
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [blockEE_apply]
      dsimp [U, UE, mu, muE]
      ring
    rw [heq]
    exact hUE_ent
  exact ⟨hmass, hPEE_row, hH2_iff, hent, hbound, hstatE, hU_row, hmu_dist, hU_stat, hU_H2,
    hU_ent, hU_ent ▸ hbound hstatE⟩

end UniformEntropyBound

section DiagonalScalingMaxEntropy

variable {E : Type*}

/-- `0`–`1` support kernel $\mathbf{1}_{L(d, e) = 1}$ induced by a communication matrix $L$. -/
@[expose] noncomputable def supportKernel (L : Matrix E E ℝ) : Matrix E E ℝ :=
  fun d e ↦ if L d e = 1 then 1 else 0

theorem supportKernel_def (L : Matrix E E ℝ) :
    supportKernel L = fun d e ↦ if L d e = 1 then 1 else 0 := rfl

@[simp]
theorem supportKernel_apply (L : Matrix E E ℝ) (d e : E) :
    supportKernel L d e = if L d e = 1 then 1 else 0 := rfl

/-- Joint stationary transition coupling $M(d, e) = \widehat{\pi}_{\mathcal{E}}(d)\widehat{P}(d, e)$
on $\mathcal{E} \times \mathcal{E}$. -/
@[expose] def jointPlan (piHatE : E → ℝ) (PHat : Matrix E E ℝ) : Matrix E E ℝ :=
  fun d e ↦ piHatE d * PHat d e

theorem jointPlan_def (piHatE : E → ℝ) (PHat : Matrix E E ℝ) :
    jointPlan piHatE PHat = fun d e ↦ piHatE d * PHat d e := rfl

@[simp]
theorem jointPlan_apply (piHatE : E → ℝ) (PHat : Matrix E E ℝ) (d e : E) :
    jointPlan piHatE PHat d e = piHatE d * PHat d e := rfl

/-- Bridge between the Markov shift entropy rate $h(\widehat{P}, \widehat{\pi}_{\mathcal{E}})$
and the matrix relative entropy of $\widehat{\pi}_{\mathcal{E}}(d)\widehat{P}(d, e)$
against the `0`–`1` support kernel of $L$. -/
theorem shiftEntropy_eq_neg_relEntropy [Fintype E] {L PHat : Matrix E E ℝ} {piHatE : E → ℝ}
    (hL : Matrix.IsZeroOneMatrix L) (hH3 : SatisfiesH3 L PHat)
    (hrow : ∀ d, ∑ e, PHat d e = 1) (hpi : ∀ d, 0 < piHatE d) :
    markovEntropyRate piHatE PHat =
      -Matrix.relEntropy (jointPlan piHatE PHat) (supportKernel L) +
        ∑ d, piHatE d * Real.log (piHatE d) := by
  rw [markovEntropyRate_def, Matrix.relEntropy_def]
  have hcell : ∀ d e : E,
      jointPlan piHatE PHat d e * Real.log (jointPlan piHatE PHat d e) -
        jointPlan piHatE PHat d e * Real.log (supportKernel L d e) =
        piHatE d * PHat d e * Real.log (piHatE d) +
          piHatE d * PHat d e * Real.log (PHat d e) := by
    intro d e
    have hKterm : jointPlan piHatE PHat d e * Real.log (supportKernel L d e) = 0 := by
      rcases hL d e with h0 | h1
      · simp [hH3 d e h0]
      · simp [h1]
    rw [hKterm, sub_zero, jointPlan_apply]
    by_cases hP0 : PHat d e = 0
    · simp [hP0]
    · rw [Real.log_mul (hpi d).ne' hP0]
      ring
  have hterm1 :
      ∑ d : E, ∑ e : E, piHatE d * PHat d e * Real.log (piHatE d) =
        ∑ d : E, piHatE d * Real.log (piHatE d) := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hinner : ∑ e : E, piHatE d * PHat d e * Real.log (piHatE d) =
        piHatE d * (∑ e : E, PHat d e) * Real.log (piHatE d) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hinner, hrow d, mul_one]
  have hdouble :
      ∑ d : E, ∑ e : E,
          (jointPlan piHatE PHat d e * Real.log (jointPlan piHatE PHat d e) -
            jointPlan piHatE PHat d e * Real.log (supportKernel L d e)) =
        ∑ d : E, piHatE d * Real.log (piHatE d) +
          ∑ d : E, ∑ e : E, piHatE d * PHat d e * Real.log (PHat d e) := by
    simp_rw [hcell, Finset.sum_add_distrib]
    rw [hterm1]
  rw [hdouble]
  ring

/-- Fixed-point scaling system relating the positive row and column multipliers $\alpha, \beta$
of a diagonal scaling $\widehat{P}(d, e) = \alpha(d)\beta(e)\mathbf{1}_{L(d,e)=1}$. -/
@[expose] noncomputable def IsScalingFixedPoint [Fintype E] (L : Matrix E E ℝ) (piHatE : E → ℝ)
    (alpha beta : E → ℝ) : Prop :=
  (∀ d, alpha d = (∑ e, (if L d e = 1 then 1 else 0) * beta e)⁻¹) ∧
    ∀ e, beta e =
      piHatE e /
        ∑ d, piHatE d *
          ((∑ c, (if L d c = 1 then 1 else 0) * beta c)⁻¹ * (if L d e = 1 then 1 else 0))

theorem isScalingFixedPoint_iff [Fintype E] (L : Matrix E E ℝ) (piHatE : E → ℝ)
    (alpha beta : E → ℝ) :
    IsScalingFixedPoint L piHatE alpha beta ↔
      (∀ d, alpha d = (∑ e, (if L d e = 1 then 1 else 0) * beta e)⁻¹) ∧
        ∀ e, beta e =
          piHatE e /
            ∑ d, piHatE d *
              ((∑ c, (if L d c = 1 then 1 else 0) * beta c)⁻¹ *
                (if L d e = 1 then 1 else 0)) := Iff.rfl

/-- Diagonally scaled completion matrix $\widehat{P}(d, e) = \alpha(d)\beta(e)\mathbf{1}_{L(d,e)=1}$
supported on the allowed communications of $L$. -/
@[expose] noncomputable def diagonalCompletion (L : Matrix E E ℝ) (alpha beta : E → ℝ) :
    Matrix E E ℝ :=
  fun d e ↦ alpha d * beta e * if L d e = 1 then 1 else 0

theorem diagonalCompletion_def (L : Matrix E E ℝ) (alpha beta : E → ℝ) :
    diagonalCompletion L alpha beta =
      fun d e ↦ alpha d * beta e * if L d e = 1 then 1 else 0 := rfl

@[simp]
theorem diagonalCompletion_apply (L : Matrix E E ℝ) (alpha beta : E → ℝ) (d e : E) :
    diagonalCompletion L alpha beta d e =
      alpha d * beta e * if L d e = 1 then 1 else 0 := rfl

private lemma relEntropy_eq_relEntropy_add_of_scaling [Fintype E] {L : Matrix E E ℝ}
    (hL : Matrix.IsZeroOneMatrix L) {u v : E → ℝ} (hu : ∀ d, 0 < u d) (hv : ∀ e, 0 < v e)
    {M N : Matrix E E ℝ} (hM : ∀ d e, M d e = u d * supportKernel L d e * v e)
    (hNsupp : ∀ d e, supportKernel L d e = 0 → N d e = 0) :
    Matrix.relEntropy N (supportKernel L) =
      Matrix.relEntropy N M + ∑ d : E, ∑ e : E, N d e * (Real.log (u d) + Real.log (v e)) := by
  simp only [Matrix.relEntropy_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
  rcases hL d e with h0 | h1
  · have hK0 : supportKernel L d e = 0 := by simp [h0]
    have hN0 : N d e = 0 := hNsupp d e hK0
    rw [hM d e, hK0, hN0]
    simp
  · have hK1 : supportKernel L d e = 1 := by simp [h1]
    have hMval : M d e = u d * v e := by
      rw [hM d e, hK1]
      ring
    have hlogM : Real.log (M d e) = Real.log (u d) + Real.log (v e) := by
      rw [hMval, Real.log_mul (hu d).ne' (hv e).ne']
    rw [hK1, hlogM]
    simp

private lemma relEntropy_eq_zero_imp_eq_of_support [Fintype E] {L : Matrix E E ℝ}
    (hL : Matrix.IsZeroOneMatrix L) {u v : E → ℝ} (hu : ∀ d, 0 < u d) (hv : ∀ e, 0 < v e)
    {M N : Matrix E E ℝ} (hM : ∀ d e, M d e = u d * supportKernel L d e * v e)
    (hN0 : ∀ d e, 0 ≤ N d e) (hNsupp : ∀ d e, supportKernel L d e = 0 → N d e = 0)
    (hmass : ∑ d, ∑ e, N d e = ∑ d, ∑ e, M d e)
    (hrel : Matrix.relEntropy N M = 0) :
    N = M := by
  have hM0 : ∀ d e, 0 ≤ M d e := fun d e ↦ by
    rw [hM d e]
    exact mul_nonneg (mul_nonneg (hu d).le (by simp [supportKernel]; split_ifs <;> norm_num))
      (hv e).le
  have hgap : Matrix.relEntropy N M =
      ∑ d : E, ∑ e : E, (N d e * Real.log (N d e) - M d e * Real.log (M d e) -
        (N d e - M d e) * (Real.log (M d e) + 1)) := by
    have hlin : ∑ d : E, ∑ e : E, (N d e - M d e) = 0 := by
      simp [Finset.sum_sub_distrib, hmass]
    rw [Matrix.relEntropy_def, ← sub_zero (∑ d, ∑ e, _), ← hlin, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    ring
  have hcell : ∀ d e : E,
      (√(N d e) - √(M d e)) ^ 2 ≤
        N d e * Real.log (N d e) - M d e * Real.log (M d e) -
          (N d e - M d e) * (Real.log (M d e) + 1) := by
    intro d e
    rcases hL d e with h0 | h1
    · have hK0 : supportKernel L d e = 0 := by simp [h0]
      rw [hNsupp d e hK0, hM d e, hK0]
      simp
    · have hMpos : 0 < M d e := by
        rw [hM d e]
        simp [h1, mul_pos (hu d) (hv e)]
      exact TauCeti.sq_sqrt_sub_sqrt_le_mul_log_sub_mul_log_sub hMpos (hN0 d e)
  have hsum_le : ∑ d : E, ∑ e : E, (√(N d e) - √(M d e)) ^ 2 ≤ 0 := by
    calc
      ∑ d : E, ∑ e : E, (√(N d e) - √(M d e)) ^ 2
        ≤ ∑ d : E, ∑ e : E, (N d e * Real.log (N d e) - M d e * Real.log (M d e) -
            (N d e - M d e) * (Real.log (M d e) + 1)) :=
          Finset.sum_le_sum fun d _ ↦ Finset.sum_le_sum fun e _ ↦ hcell d e
      _ = Matrix.relEntropy N M := hgap.symm
      _ = 0 := hrel
  have hrow_nonneg : ∀ d : E, 0 ≤ ∑ e : E, (√(N d e) - √(M d e)) ^ 2 :=
    fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun d _ ↦ hrow_nonneg d).mp
    (le_antisymm hsum_le (Finset.sum_nonneg fun d _ ↦ hrow_nonneg d))
  ext d e
  have hde := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
    (hzero d (Finset.mem_univ d)) e (Finset.mem_univ e)
  rw [sq_eq_zero_iff, sub_eq_zero] at hde
  rw [← Real.sq_sqrt (hN0 d e), ← Real.sq_sqrt (hM0 d e), hde]

/-- Under interior feasibility on the support of a `0`–`1` communication matrix $L$ and a strictly
positive stationary vector $\widehat{\pi}_{\mathcal{E}}$, there exist strictly positive scaling
factors $\alpha, \beta$ solving the fixed-point scaling system such that
$\widehat{P}(d,e) = \alpha(d)\beta(e)\mathbf{1}_{L(d,e)=1}$ is feasible, uniquely maximizes the
entropy rate $h(\widehat{P}, \widehat{\pi}_{\mathcal{E}})$, and inherits irreducibility from $L$.
-/
theorem exists_maxEntropy_diagonalCompletion [Fintype E] {L : Matrix E E ℝ} {piHatE : E → ℝ}
    (hL : Matrix.IsZeroOneMatrix L) (hpi : IsPositiveDist piHatE)
    (hint : ∃ Q, LabyrinthFeasible L piHatE Q ∧ ∀ d e, L d e = 1 → 0 < Q d e) :
    ∃ alpha beta : E → ℝ,
      (∀ d, 0 < alpha d) ∧
      (∀ e, 0 < beta e) ∧
      LabyrinthFeasible L piHatE (diagonalCompletion L alpha beta) ∧
      IsScalingFixedPoint L piHatE alpha beta ∧
      (∀ PHat : Matrix E E ℝ, LabyrinthFeasible L piHatE PHat →
        markovEntropyRate piHatE PHat ≤
            markovEntropyRate piHatE (diagonalCompletion L alpha beta) ∧
          (markovEntropyRate piHatE PHat =
              markovEntropyRate piHatE (diagonalCompletion L alpha beta) ↔
            PHat = diagonalCompletion L alpha beta)) ∧
      (L.IsIrreducible → (diagonalCompletion L alpha beta).IsIrreducible) := by
  obtain ⟨Q₀, hQ₀feas, hQ₀pos⟩ := hint
  let S : Set (Matrix E E ℝ) :=
    {M : Matrix E E ℝ | (∀ d e, 0 ≤ M d e) ∧ Matrix.HasMarginals M piHatE piHatE} ∩
      {M : Matrix E E ℝ | ∀ d e, supportKernel L d e = 0 → M d e = 0}
  have hS_compact : IsCompact S := by
    refine (Matrix.isCompact_setOf_nonneg_hasMarginals piHatE piHatE).inter_right ?_
    have heq : {M : Matrix E E ℝ | ∀ d e, supportKernel L d e = 0 → M d e = 0} =
        ⋂ (d : E) (e : E) (_ : supportKernel L d e = 0), {M : Matrix E E ℝ | M d e = 0} := by
      ext M
      simp
    rw [heq]
    refine isClosed_iInter fun d ↦ isClosed_iInter fun e ↦ isClosed_iInter fun _ ↦ ?_
    exact isClosed_eq ((continuous_apply e).comp (continuous_apply d)) continuous_const
  let M₀ : Matrix E E ℝ := jointPlan piHatE Q₀
  have hM₀0 : ∀ d e, 0 ≤ M₀ d e :=
    fun d e ↦ mul_nonneg (hpi.1 d).le (hQ₀feas.1 d e)
  have hM₀m : Matrix.HasMarginals M₀ piHatE piHatE := by
    refine (Matrix.hasMarginals_def M₀ piHatE piHatE).2 ⟨fun d ↦ ?_, fun e ↦ ?_⟩
    · simp [M₀, ← Finset.mul_sum, hQ₀feas.2.1 d]
    · simp [M₀, hQ₀feas.2.2.1 e]
  have hM₀supp_iff : ∀ d e, M₀ d e = 0 ↔ supportKernel L d e = 0 := by
    intro d e
    rcases hL d e with h0 | h1
    · simp [M₀, hQ₀feas.2.2.2 d e h0, h0]
    · have hpos : 0 < M₀ d e := mul_pos (hpi.1 d) (hQ₀pos d e h1)
      simp [hpos.ne', h1]
  have hM₀S : M₀ ∈ S := ⟨⟨hM₀0, hM₀m⟩, fun d e h ↦ (hM₀supp_iff d e).2 h⟩
  obtain ⟨M_star, hM_starS, hM_starMin⟩ :=
    hS_compact.exists_isMinOn ⟨M₀, hM₀S⟩
      (Matrix.continuous_relEntropy (supportKernel L)).continuousOn
  obtain ⟨⟨hM0, hMm⟩, hMsupp⟩ := hM_starS
  obtain ⟨hMm_row, hMm_col⟩ := (Matrix.hasMarginals_def M_star piHatE piHatE).mp hMm
  have hK0 : ∀ d e, 0 ≤ supportKernel L d e := fun d e ↦ by
    simp only [supportKernel_apply]
    split_ifs <;> norm_num
  obtain ⟨u, v, hu, hv, hMuv⟩ :=
    Matrix.exists_isDiagonalScaling_of_relEntropy_minOn_support hK0 hM0 hMm hMsupp
      (fun N hN0 hNm hNsupp ↦ (isMinOn_iff.mp hM_starMin) N ⟨⟨hN0, hNm⟩, hNsupp⟩)
      hM₀0 hM₀m hM₀supp_iff
  have hMuv_apply : ∀ d e, M_star d e = u d * supportKernel L d e * v e :=
    (Matrix.isDiagonalScaling_def M_star (supportKernel L) u v).mp hMuv
  let alpha : E → ℝ := fun d ↦ u d / piHatE d
  let beta : E → ℝ := v
  let P_star : Matrix E E ℝ := diagonalCompletion L alpha beta
  have halpha_pos : ∀ d, 0 < alpha d := fun d ↦ div_pos (hu d) (hpi.1 d)
  have hbeta_pos : ∀ e, 0 < beta e := hv
  have hjoint : ∀ d e, jointPlan piHatE P_star d e = M_star d e := by
    intro d e
    have hpide : piHatE d ≠ 0 := (hpi.1 d).ne'
    have hP_eq : P_star d e = diagonalCompletion L alpha beta d e := rfl
    rw [jointPlan_apply, hP_eq, diagonalCompletion_apply, ← supportKernel_apply, hMuv_apply d e]
    dsimp [alpha, beta]
    field_simp [hpide]
  have hP_nonneg : ∀ d e, 0 ≤ P_star d e := fun d e ↦ by
    have hP_eq : P_star d e = diagonalCompletion L alpha beta d e := rfl
    rw [hP_eq, diagonalCompletion_apply, ← supportKernel_apply]
    exact mul_nonneg (mul_nonneg (halpha_pos d).le (hbeta_pos e).le) (hK0 d e)
  have hP_row : ∀ d, ∑ e, P_star d e = 1 := by
    intro d
    have hpide : piHatE d ≠ 0 := (hpi.1 d).ne'
    have hsum : piHatE d * ∑ e, P_star d e = piHatE d * 1 := by
      rw [Finset.mul_sum]
      simp_rw [← jointPlan_apply, hjoint, hMm_row d, mul_one]
    exact mul_left_cancel₀ hpide hsum
  have hP_stat : ∀ e, ∑ d, piHatE d * P_star d e = piHatE e := by
    intro e
    simp_rw [← jointPlan_apply, hjoint, hMm_col e]
  have hP_H3 : SatisfiesH3 L P_star := by
    intro d e h0
    simp [P_star, diagonalCompletion_apply, h0]
  have hP_feas : LabyrinthFeasible L piHatE P_star :=
    ⟨hP_nonneg, hP_row, hP_stat, hP_H3⟩
  have hfix1 : ∀ d, alpha d = (∑ e, (if L d e = 1 then 1 else 0) * beta e)⁻¹ := by
    intro d
    have hr := hP_row d
    simp only [P_star, diagonalCompletion_apply] at hr
    have hmul : alpha d * ∑ e, (if L d e = 1 then 1 else 0) * beta e = 1 := by
      calc
        alpha d * ∑ e, (if L d e = 1 then 1 else 0) * beta e
          = ∑ e, alpha d * beta e * (if L d e = 1 then 1 else 0) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun e _ ↦ by ring
        _ = 1 := hr
    exact eq_inv_of_mul_eq_one_left hmul
  have hfix2 : ∀ e, beta e =
      piHatE e /
        ∑ d, piHatE d *
          ((∑ c, (if L d c = 1 then 1 else 0) * beta c)⁻¹ * (if L d e = 1 then 1 else 0)) := by
    intro e
    have hs := hP_stat e
    simp only [P_star, diagonalCompletion_apply] at hs
    have hmul :
        beta e *
          ∑ d, piHatE d *
            ((∑ c, (if L d c = 1 then 1 else 0) * beta c)⁻¹ * (if L d e = 1 then 1 else 0)) =
          piHatE e := by
      calc
        beta e *
            ∑ d, piHatE d *
              ((∑ c, (if L d c = 1 then 1 else 0) * beta c)⁻¹ * (if L d e = 1 then 1 else 0))
          = ∑ d, piHatE d * (alpha d * beta e * (if L d e = 1 then 1 else 0)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun d _ ↦ ?_
              rw [← hfix1 d]
              ring
        _ = piHatE e := hs
    have hden_ne :
        ∑ d, piHatE d *
          ((∑ c, (if L d c = 1 then 1 else 0) * beta c)⁻¹ * (if L d e = 1 then 1 else 0)) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hmul
      exact (hpi.1 e).ne' hmul.symm
    exact eq_div_of_mul_eq hden_ne hmul
  have hopt : ∀ PHat : Matrix E E ℝ, LabyrinthFeasible L piHatE PHat →
      markovEntropyRate piHatE PHat ≤ markovEntropyRate piHatE P_star ∧
        (markovEntropyRate piHatE PHat = markovEntropyRate piHatE P_star ↔ PHat = P_star) := by
    intro PHat hPHat
    let N : Matrix E E ℝ := jointPlan piHatE PHat
    have hN0 : ∀ d e, 0 ≤ N d e := fun d e ↦ mul_nonneg (hpi.1 d).le (hPHat.1 d e)
    have hNm : Matrix.HasMarginals N piHatE piHatE := by
      refine (Matrix.hasMarginals_def N piHatE piHatE).2 ⟨fun d ↦ ?_, fun e ↦ ?_⟩
      · simp [N, ← Finset.mul_sum, hPHat.2.1 d]
      · simp [N, hPHat.2.2.1 e]
    obtain ⟨hNm_row, _⟩ := (Matrix.hasMarginals_def N piHatE piHatE).mp hNm
    have hNsupp : ∀ d e, supportKernel L d e = 0 → N d e = 0 := by
      intro d e hK
      rcases hL d e with h0 | h1
      · simp [N, hPHat.2.2.2 d e h0]
      · simp [h1] at hK
    have hNS : N ∈ S := ⟨⟨hN0, hNm⟩, hNsupp⟩
    have hrel_le : Matrix.relEntropy M_star (supportKernel L) ≤
        Matrix.relEntropy N (supportKernel L) :=
      (isMinOn_iff.mp hM_starMin) N hNS
    have hM_eq : jointPlan piHatE P_star = M_star := by
      ext d e
      exact hjoint d e
    have hchain_PHat := shiftEntropy_eq_neg_relEntropy hL hPHat.2.2.2 hPHat.2.1 hpi.1
    have hchain_Pstar := shiftEntropy_eq_neg_relEntropy hL hP_H3 hP_row hpi.1
    rw [hM_eq] at hchain_Pstar
    refine ⟨by linarith, ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩⟩
    have hrel_eq : Matrix.relEntropy N (supportKernel L) =
        Matrix.relEntropy M_star (supportKernel L) := by
      linarith
    have hpyth_N := relEntropy_eq_relEntropy_add_of_scaling hL hu hv hMuv_apply hNsupp
    have hpyth_M := relEntropy_eq_relEntropy_add_of_scaling hL hu hv hMuv_apply hMsupp
    rw [Matrix.relEntropy_self, zero_add] at hpyth_M
    have hpot_eq :
        ∑ d : E, ∑ e : E, N d e * (Real.log (u d) + Real.log (v e)) =
          ∑ d : E, ∑ e : E, M_star d e * (Real.log (u d) + Real.log (v e)) := by
      rw [hNm.sum_sum_mul_add, hMm.sum_sum_mul_add]
    have hrel_NM : Matrix.relEntropy N M_star = 0 := by
      linarith
    have hmass_NM : ∑ d : E, ∑ e : E, N d e = ∑ d : E, ∑ e : E, M_star d e := by
      simp [hNm_row, hMm_row]
    have hNM_eq : N = M_star :=
      relEntropy_eq_zero_imp_eq_of_support hL hu hv hMuv_apply hN0 hNsupp hmass_NM hrel_NM
    ext d e
    have hN_eq : N = jointPlan piHatE PHat := rfl
    have hde : piHatE d * PHat d e = piHatE d * P_star d e := by
      rw [← jointPlan_apply, ← jointPlan_apply, ← hN_eq, hNM_eq, hM_eq]
    exact mul_left_cancel₀ (hpi.1 d).ne' hde
  have hirr : L.IsIrreducible → P_star.IsIrreducible := by
    intro hL_irr
    refine isIrreducible_of_pos_iff hP_nonneg hL_irr fun d e ↦ ?_
    rcases hL d e with h0 | h1
    · simp [P_star, diagonalCompletion_apply, h0]
    · simp [P_star, diagonalCompletion_apply, h1, mul_pos (halpha_pos d) (hbeta_pos e)]
  exact ⟨alpha, beta, halpha_pos, hbeta_pos, hP_feas, ⟨hfix1, hfix2⟩, hopt, hirr⟩

/-- Any strictly positive solution $(\alpha, \beta)$ of the diagonal scaling fixed-point system
can be normalized at a chosen state $e_0 \in \mathcal{E}$ by $\alpha'(d) = \beta(e_0)\alpha(d)$
and $\beta'(e) = \beta(e) / \beta(e_0)$ without changing `diagonalCompletion L alpha beta`. -/
theorem scalingFixedPoint_normalize_at [Fintype E] {L : Matrix E E ℝ}
    {piHatE alpha beta : E → ℝ} (e₀ : E)
    (halpha : ∀ d, 0 < alpha d) (hbeta : ∀ e, 0 < beta e)
    (hfix : IsScalingFixedPoint L piHatE alpha beta) :
    let alpha' : E → ℝ := fun d ↦ beta e₀ * alpha d
    let beta' : E → ℝ := fun e ↦ beta e / beta e₀
    (∀ d, 0 < alpha' d) ∧
      (∀ e, 0 < beta' e) ∧
      beta' e₀ = 1 ∧
      IsScalingFixedPoint L piHatE alpha' beta' ∧
      diagonalCompletion L alpha' beta' = diagonalCompletion L alpha beta := by
  intro alpha' beta'
  have hbeta0_ne : beta e₀ ≠ 0 := (hbeta e₀).ne'
  have hsum_inv : ∀ d : E,
      (∑ e : E, (if L d e = 1 then 1 else 0) * beta' e)⁻¹ =
        beta e₀ * (∑ e : E, (if L d e = 1 then 1 else 0) * beta e)⁻¹ := by
    intro d
    have hsum : ∑ e : E, (if L d e = 1 then 1 else 0) * beta' e =
        (beta e₀)⁻¹ * ∑ e : E, (if L d e = 1 then 1 else 0) * beta e := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      dsimp [beta']
      ring
    rw [hsum, mul_inv, inv_inv]
  have hfix1 : ∀ d : E, alpha' d = (∑ e : E, (if L d e = 1 then 1 else 0) * beta' e)⁻¹ := by
    intro d
    rw [hsum_inv d, ← hfix.1 d]
  have hfix2 : ∀ e : E,
      beta' e =
        piHatE e /
          ∑ d : E, piHatE d *
            ((∑ c : E, (if L d c = 1 then 1 else 0) * beta' c)⁻¹ *
              (if L d e = 1 then 1 else 0)) := by
    intro e
    have hden :
        ∑ d : E, piHatE d *
            ((∑ c : E, (if L d c = 1 then 1 else 0) * beta' c)⁻¹ *
              (if L d e = 1 then 1 else 0)) =
          beta e₀ * ∑ d : E, piHatE d *
            ((∑ c : E, (if L d c = 1 then 1 else 0) * beta c)⁻¹ *
              (if L d e = 1 then 1 else 0)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [hsum_inv d]
      ring
    rw [hden]
    calc
      beta' e = (piHatE e /
          ∑ d : E, piHatE d *
            ((∑ c : E, (if L d c = 1 then 1 else 0) * beta c)⁻¹ *
              (if L d e = 1 then 1 else 0))) / beta e₀ := by
            rw [← hfix.2 e]
      _ = piHatE e /
          (beta e₀ * ∑ d : E, piHatE d *
            ((∑ c : E, (if L d c = 1 then 1 else 0) * beta c)⁻¹ *
              (if L d e = 1 then 1 else 0))) := by
            rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
            ring
  have hcomp : diagonalCompletion L alpha' beta' = diagonalCompletion L alpha beta := by
    ext d e
    simp only [diagonalCompletion_apply, alpha', beta']
    field_simp [hbeta0_ne]
  exact ⟨fun d ↦ mul_pos (hbeta e₀) (halpha d),
    fun e ↦ div_pos (hbeta e) (hbeta e₀),
    div_self hbeta0_ne, ⟨hfix1, hfix2⟩, hcomp⟩

/-- Boundary-feasible counterexample on `Fin 2`: with $L = \begin{pmatrix} 1 & 1 \\ 1 & 0
\end{pmatrix}$ and $\widehat{\pi}_{\mathcal{E}} = (1/2, 1/2)$, the permutation matrix
$\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ is feasible, yet no strictly positive diagonal
scaling of $L$ is feasible because any feasible completion forces $\widehat{P}(0, 0) = 0$. -/
theorem counterexample_maintheorem_boundary :
    let muHat : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let L : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 0]
    Matrix.IsZeroOneMatrix L ∧
      L.IsIrreducible ∧
      IsPositiveDist muHat ∧
      LabyrinthFeasible L muHat !![0, 1; 1, 0] ∧
      ¬ ∃ alpha beta : Fin 2 → ℝ,
        (∀ d, 0 < alpha d) ∧
        (∀ e, 0 < beta e) ∧
        LabyrinthFeasible L muHat (diagonalCompletion L alpha beta) := by
  intro muHat L
  have hL01 : Matrix.IsZeroOneMatrix L := by
    intro d e
    fin_cases d <;> fin_cases e <;> simp [L]
  have hL_irr : L.IsIrreducible := by
    refine ⟨fun d e ↦ by fin_cases d <;> fin_cases e <;> norm_num [L], fun i j ↦ ?_⟩
    let : Quiver (Fin 2) := Matrix.toQuiver L
    have e00 : (0 : Fin 2) ⟶ (0 : Fin 2) := PLift.up (by norm_num [L])
    have e01 : (0 : Fin 2) ⟶ (1 : Fin 2) := PLift.up (by norm_num [L])
    have e10 : (1 : Fin 2) ⟶ (0 : Fin 2) := PLift.up (by norm_num [L])
    fin_cases i <;> fin_cases j
    · exact ⟨Quiver.Path.nil.cons e00, by simp⟩
    · exact ⟨Quiver.Path.nil.cons e01, by simp⟩
    · exact ⟨Quiver.Path.nil.cons e10, by simp⟩
    · exact ⟨(Quiver.Path.nil.cons e10).cons e01, by simp⟩
  have hpi : IsPositiveDist muHat := by
    refine ⟨fun d ↦ by fin_cases d <;> norm_num [muHat], ?_⟩
    simp only [Fin.sum_univ_two, muHat, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hfeas : LabyrinthFeasible L muHat !![0, 1; 1, 0] := by
    refine ⟨fun d e ↦ by fin_cases d <;> fin_cases e <;> norm_num,
      fun d ↦ by fin_cases d <;> simp [Fin.sum_univ_two],
      fun e ↦ by fin_cases e <;> simp [Fin.sum_univ_two, muHat],
      fun d e h0 ↦ ?_⟩
    fin_cases d <;> fin_cases e <;> simp [L] at h0 ⊢
  refine ⟨hL01, hL_irr, hpi, hfeas, ?_⟩
  rintro ⟨alpha, beta, halpha, hbeta, _, hrow, hstat, hH3⟩
  have h11 : diagonalCompletion L alpha beta 1 1 = 0 :=
    hH3 1 1 (by norm_num [L])
  have hr1 := hrow 1
  simp only [Fin.sum_univ_two, h11, add_zero] at hr1
  have hs0 := hstat 0
  simp only [Fin.sum_univ_two, muHat, Matrix.cons_val_zero, Matrix.cons_val_one,
    hr1, mul_one] at hs0
  have h00 : diagonalCompletion L alpha beta 0 0 = 0 := by linarith
  have h00_pos : 0 < diagonalCompletion L alpha beta 0 0 := by
    simp [diagonalCompletion_apply, L, mul_pos (halpha 0) (hbeta 0)]
  linarith

/-- Full stationary irreducible Markov chain on `Fin 1 ⊕ Fin 2` realizing the `2 × 2` boundary
counterexample: `P` and `pi` satisfy all standing assumptions (`IsStochasticMatrix`,
`IsPositiveDist`, `IsStationaryMeasure`, `P.IsIrreducible`, `(blockII P).IsIrreducible`, positive
exit mass, `(H1)`, `(H2)`) and `L` is `0`–`1` irreducible with feasible rescaled labyrinth
completion $\widehat{P}$, yet no strictly positive diagonal scaling of `L` is feasible. -/
theorem counterexample_maintheorem_boundary_full_chain :
    let pi : Fin 1 ⊕ Fin 2 → ℝ := Sum.elim (fun _ ↦ 1 / 2) ![1 / 4, 1 / 4]
    let P : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ :=
      Sum.elim
        (fun i ↦ Sum.elim (!![1 / 2] i) (!![1 / 4, 1 / 4] i))
        (fun d ↦ Sum.elim (!![1 / 2; 1 / 2] d) (!![0, 1 / 2; 1 / 2, 0] d))
    let L : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 0]
    IsStochasticMatrix P ∧
      IsPositiveDist pi ∧
      IsStationaryMeasure P pi ∧
      P.IsIrreducible ∧
      (blockII P).IsIrreducible ∧
      (∃ i : Fin 1, 0 < ∑ d : Fin 2, blockIE P i d) ∧
      SatisfiesH1 P pi ∧
      SatisfiesH2 P pi ∧
      Matrix.IsZeroOneMatrix L ∧
      L.IsIrreducible ∧
      SatisfiesH3 L (rescaledLabyrinthMatrix P pi) ∧
      LabyrinthFeasible L (piHatE pi) (rescaledLabyrinthMatrix P pi) ∧
      ¬ ∃ alpha beta : Fin 2 → ℝ,
        (∀ d, 0 < alpha d) ∧
        (∀ e, 0 < beta e) ∧
        LabyrinthFeasible L (piHatE pi) (diagonalCompletion L alpha beta) := by
  intro pi P L
  have hP : IsStochasticMatrix P := by
    refine ⟨fun a b ↦ ?_, fun a ↦ ?_⟩
    · rcases a with i | d <;> rcases b with j | e
      · fin_cases i; fin_cases j; norm_num [P]
      · fin_cases i; fin_cases e <;> norm_num [P]
      · fin_cases d <;> fin_cases j <;> norm_num [P]
      · fin_cases d <;> fin_cases e <;> norm_num [P]
    · rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two]
      rcases a with i | d
      · fin_cases i; norm_num [P]
      · fin_cases d <;> norm_num [P]
  have hpi : IsPositiveDist pi := by
    refine ⟨fun a ↦ ?_, ?_⟩
    · rcases a with i | d
      · fin_cases i; norm_num [pi]
      · fin_cases d <;> norm_num [pi]
    · rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two]
      norm_num [pi]
  have hstat : IsStationaryMeasure P pi := by
    funext b
    change ∑ a : Fin 1 ⊕ Fin 2, pi a * P a b = pi b
    rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two]
    rcases b with j | e
    · fin_cases j; norm_num [P, pi]
    · fin_cases e <;> norm_num [P, pi]
  have hP_irr : P.IsIrreducible := by
    refine ⟨hP.1, fun a b ↦ ?_⟩
    let : Quiver (Fin 1 ⊕ Fin 2) := Matrix.toQuiver P
    have hpos_inl : ∀ b' : Fin 1 ⊕ Fin 2, 0 < P (.inl 0) b' := by
      intro b'
      rcases b' with j | e
      · fin_cases j; norm_num [P]
      · fin_cases e <;> norm_num [P]
    have hpos_to_inl : ∀ d : Fin 2, 0 < P (.inr d) (.inl 0) := by
      intro d
      fin_cases d <;> norm_num [P]
    rcases a with i | d
    · fin_cases i
      exact ⟨Quiver.Path.nil.cons (PLift.up (hpos_inl b)), by simp⟩
    · exact ⟨(Quiver.Path.nil.cons (PLift.up (hpos_to_inl d))).cons
        (PLift.up (hpos_inl b)), by simp⟩
  have hPII_irr : (blockII P).IsIrreducible := by
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · fin_cases i; fin_cases j; simp only [blockII_apply]; norm_num [P]
    · fin_cases i; fin_cases j
      let : Quiver (Fin 1) := Matrix.toQuiver (blockII P)
      have h00 : 0 < blockII P 0 0 := by
        simp only [blockII_apply]
        norm_num [P]
      exact ⟨Quiver.Path.nil.cons (PLift.up h00), Nat.zero_lt_succ _⟩
  have hexit : ∃ i : Fin 1, 0 < ∑ d : Fin 2, blockIE P i d :=
    ⟨0, by rw [Fin.sum_univ_two]; simp only [blockIE_apply]; norm_num [P]⟩
  have hH1 : SatisfiesH1 P pi := by
    intro d i
    fin_cases d <;> fin_cases i <;> norm_num [P, pi]
  have hmassE : piMassE pi = 1 / 2 := by
    rw [piMassE_def, Fin.sum_univ_two]
    norm_num [pi]
  have hH2 : SatisfiesH2 P pi := by
    intro e
    rw [hmassE, Fin.sum_univ_two]
    fin_cases e <;> norm_num [P, pi]
  have hpiHat : piHatE pi = ![1 / 2, 1 / 2] := by
    ext e
    rw [piHatE_apply, hmassE]
    fin_cases e <;> norm_num [pi]
  have hrescaled : rescaledLabyrinthMatrix P pi = !![0, 1; 1, 0] := by
    ext d e
    rw [rescaledLabyrinthMatrix_apply, hmassE]
    fin_cases d <;> fin_cases e <;> norm_num [P]
  obtain ⟨hL01, hL_irr, _, hfeas_base, hno_diag⟩ := counterexample_maintheorem_boundary
  have hfeas : LabyrinthFeasible L (piHatE pi) (rescaledLabyrinthMatrix P pi) := by
    rw [hpiHat, hrescaled]
    exact hfeas_base
  have hH3 : SatisfiesH3 L (rescaledLabyrinthMatrix P pi) := hfeas.2.2.2
  have hno : ¬ ∃ alpha beta : Fin 2 → ℝ,
      (∀ d, 0 < alpha d) ∧
      (∀ e, 0 < beta e) ∧
      LabyrinthFeasible L (piHatE pi) (diagonalCompletion L alpha beta) := by
    rw [hpiHat]
    exact hno_diag
  exact ⟨hP, hpi, hstat, hP_irr, hPII_irr, hexit, hH1, hH2, hL01, hL_irr, hH3, hfeas, hno⟩

end DiagonalScalingMaxEntropy

section NonFeasibilityExample

/-- On a `3`-state cycle-free-diagonal communication graph $L(d, e) = \mathbf{1}_{d \ne e}$,
$L$ is irreducible, yet no transition matrix satisfying `(H3)` has stationary distribution
$\widehat{\pi}_{\mathcal{E}}$ whenever $\widehat{\pi}_{\mathcal{E}}(0) >
\widehat{\pi}_{\mathcal{E}}(1) + \widehat{\pi}_{\mathcal{E}}(2)$. -/
theorem not_labyrinthFeasible_three_state_example {piHatE : Fin 3 → ℝ}
    (hpi : IsPositiveDist piHatE) (hdom : piHatE 0 > piHatE 1 + piHatE 2) :
    let L : Matrix (Fin 3) (Fin 3) ℝ := fun d e ↦ if d ≠ e then 1 else 0
    L.IsIrreducible ∧ ¬ ∃ PHat, LabyrinthFeasible L piHatE PHat := by
  intro L
  have hL_irr : L.IsIrreducible := by
    refine ⟨fun d e ↦ by dsimp [L]; split_ifs <;> norm_num, fun i j ↦ ?_⟩
    let : Quiver (Fin 3) := Matrix.toQuiver L
    by_cases hij : i = j
    · subst hij
      let k : Fin 3 := if i = 0 then 1 else 0
      have hik : i ≠ k := by fin_cases i <;> decide
      have hki : k ≠ i := hik.symm
      have eik : i ⟶ k := PLift.up (by simp [L, hik])
      have eki : k ⟶ i := PLift.up (by simp [L, hki])
      exact ⟨(Quiver.Path.nil.cons eik).cons eki, by simp⟩
    · have eij : i ⟶ j := PLift.up (by simp [L, hij])
      exact ⟨Quiver.Path.nil.cons eij, by simp⟩
  refine ⟨hL_irr, ?_⟩
  rintro ⟨PHat, hnonneg, hrow, hstat, hH3⟩
  have h00 : PHat 0 0 = 0 := hH3 0 0 (by simp [L])
  have h10_le : PHat 1 0 ≤ 1 := by
    have hr1 := hrow 1
    simp only [Fin.sum_univ_three] at hr1
    linarith [hnonneg 1 1, hnonneg 1 2]
  have h20_le : PHat 2 0 ≤ 1 := by
    have hr2 := hrow 2
    simp only [Fin.sum_univ_three] at hr2
    linarith [hnonneg 2 1, hnonneg 2 2]
  have hs0 := hstat 0
  simp only [Fin.sum_univ_three, h00, mul_zero, zero_add] at hs0
  have h1 : piHatE 1 * PHat 1 0 ≤ piHatE 1 :=
    mul_le_of_le_one_right (hpi.1 1).le h10_le
  have h2 : piHatE 2 * PHat 2 0 ≤ piHatE 2 :=
    mul_le_of_le_one_right (hpi.1 2).le h20_le
  linarith

end NonFeasibilityExample

section ParryMarkovChain

variable {E : Type*}

/-- Parry transition matrix $\widehat{P}(d, e) = \lambda^{-1} (\varphi(e) / \varphi(d)) L(d, e)$
associated with a `0`–`1` adjacency matrix $L$ and positive right Perron–Frobenius eigenvector
$\varphi$ of eigenvalue $\lambda$. -/
@[expose] noncomputable def parryMatrix (L : Matrix E E ℝ) (lam : ℝ) (phi : E → ℝ) :
    Matrix E E ℝ :=
  fun d e ↦ lam⁻¹ * (phi e / phi d) * if L d e = 1 then 1 else 0

theorem parryMatrix_def (L : Matrix E E ℝ) (lam : ℝ) (phi : E → ℝ) :
    parryMatrix L lam phi = fun d e ↦ lam⁻¹ * (phi e / phi d) * if L d e = 1 then 1 else 0 := rfl

@[simp]
theorem parryMatrix_apply (L : Matrix E E ℝ) (lam : ℝ) (phi : E → ℝ) (d e : E) :
    parryMatrix L lam phi d e = lam⁻¹ * (phi e / phi d) * if L d e = 1 then 1 else 0 := rfl

/-- Parry stationary distribution $m(d) = \nu(d)\varphi(d)$ formed from normalized left and right
Perron–Frobenius eigenvectors $\nu$ and $\varphi$. -/
@[expose] def parryDist (nu phi : E → ℝ) : E → ℝ :=
  fun d ↦ nu d * phi d

theorem parryDist_def (nu phi : E → ℝ) :
    parryDist nu phi = fun d ↦ nu d * phi d := rfl

@[simp]
theorem parryDist_apply (nu phi : E → ℝ) (d : E) :
    parryDist nu phi d = nu d * phi d := rfl

/-- For a `0`–`1` communication matrix $L$ with positive eigenvalue $\lambda$ and normalized
positive left and right eigenvectors $\nu, \varphi$, the Parry Markov chain is row-stochastic,
has stationary distribution $\nu \cdot \varphi$, respects `(H3)`, achieves entropy rate
$\log \lambda$, and maximizes $h(Q, \mu)$ among all stationary Markov chains satisfying `(H3)`. -/
theorem parry_markov_max_entropy [Fintype E] {L : Matrix E E ℝ} {lam : ℝ} {phi nu : E → ℝ}
    (hL : Matrix.IsZeroOneMatrix L) (hlam : 0 < lam)
    (hphi : ∀ d, 0 < phi d) (hnu : ∀ d, 0 < nu d)
    (hnorm : ∑ d, nu d * phi d = 1)
    (hright : ∀ d, ∑ e, L d e * phi e = lam * phi d)
    (hleft : ∀ e, ∑ d, nu d * L d e = lam * nu e) :
    IsStochasticMatrix (parryMatrix L lam phi) ∧
      IsPositiveDist (parryDist nu phi) ∧
      IsStationaryMeasure (parryMatrix L lam phi) (parryDist nu phi) ∧
      SatisfiesH3 L (parryMatrix L lam phi) ∧
      markovEntropyRate (parryDist nu phi) (parryMatrix L lam phi) = Real.log lam ∧
      ∀ (Q : Matrix E E ℝ) (mu : E → ℝ),
        IsStochasticMatrix Q → IsProbDist mu → IsStationaryMeasure Q mu → SatisfiesH3 L Q →
          markovEntropyRate mu Q ≤ Real.log lam := by
  have hP_eq : ∀ d e, parryMatrix L lam phi d e = lam⁻¹ * (phi e / phi d) * L d e := by
    intro d e
    rw [parryMatrix_apply, zero_one_indicator_eq hL]
  have hP_nonneg : ∀ d e, 0 ≤ parryMatrix L lam phi d e := by
    intro d e
    rw [parryMatrix_apply]
    refine mul_nonneg (mul_nonneg (inv_nonneg.mpr hlam.le)
      (div_nonneg (hphi e).le (hphi d).le)) ?_
    split_ifs <;> norm_num
  have hP_row : ∀ d, ∑ e, parryMatrix L lam phi d e = 1 := by
    intro d
    simp_rw [hP_eq]
    calc
      ∑ e, lam⁻¹ * (phi e / phi d) * L d e
        = lam⁻¹ * (phi d)⁻¹ * ∑ e, L d e * phi e := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [div_eq_mul_inv]
            ring
      _ = lam⁻¹ * (phi d)⁻¹ * (lam * phi d) := by rw [hright d]
      _ = 1 := by field_simp [hlam.ne', (hphi d).ne']
  have hdist : IsPositiveDist (parryDist nu phi) :=
    ⟨fun d ↦ mul_pos (hnu d) (hphi d), hnorm⟩
  have hstat : IsStationaryMeasure (parryMatrix L lam phi) (parryDist nu phi) := by
    funext e
    change ∑ d, parryDist nu phi d * parryMatrix L lam phi d e = parryDist nu phi e
    simp_rw [parryDist_apply, hP_eq]
    calc
      ∑ d, nu d * phi d * (lam⁻¹ * (phi e / phi d) * L d e)
        = lam⁻¹ * phi e * ∑ d, nu d * L d e := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            have hphid : phi d ≠ 0 := (hphi d).ne'
            field_simp [hphid]
      _ = lam⁻¹ * phi e * (lam * nu e) := by rw [hleft e]
      _ = nu e * phi e := by field_simp [hlam.ne']
  have hH3 : SatisfiesH3 L (parryMatrix L lam phi) := by
    intro d e h0
    simp [parryMatrix_apply, h0]
  have hent : markovEntropyRate (parryDist nu phi) (parryMatrix L lam phi) = Real.log lam := by
    rw [markovEntropyRate_def]
    have hcell : ∀ d e : E,
        parryDist nu phi d * parryMatrix L lam phi d e *
            Real.log (parryMatrix L lam phi d e) =
          lam⁻¹ * (nu d * (L d e * phi e)) * (-Real.log lam) +
            lam⁻¹ * ((nu d * L d e) * (phi e * Real.log (phi e))) -
            lam⁻¹ * (nu d * Real.log (phi d) * (L d e * phi e)) := by
      intro d e
      rcases hL d e with h0 | h1
      · simp [parryMatrix_apply, h0]
      · have hPval : parryMatrix L lam phi d e = lam⁻¹ * (phi e / phi d) := by
          simp [parryMatrix_apply, h1]
        have hlog : Real.log (parryMatrix L lam phi d e) =
            -Real.log lam + Real.log (phi e) - Real.log (phi d) := by
          rw [hPval, Real.log_mul (inv_ne_zero hlam.ne')
              (div_ne_zero (hphi e).ne' (hphi d).ne'),
            Real.log_inv, Real.log_div (hphi e).ne' (hphi d).ne']
          ring
        have hphid : phi d ≠ 0 := (hphi d).ne'
        rw [hlog, parryDist_apply, hPval, h1]
        field_simp [hphid]
    have hinner_sum : ∀ d : E,
        ∑ e : E,
            parryDist nu phi d * parryMatrix L lam phi d e *
              Real.log (parryMatrix L lam phi d e) =
          (∑ e : E, lam⁻¹ * (nu d * (L d e * phi e)) * (-Real.log lam)) +
            (∑ e : E, lam⁻¹ * ((nu d * L d e) * (phi e * Real.log (phi e)))) -
            (∑ e : E, lam⁻¹ * (nu d * Real.log (phi d) * (L d e * phi e))) := by
      intro d
      simp_rw [hcell, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl fun d _ ↦ hinner_sum d, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ d : E, ∑ e : E, lam⁻¹ * (nu d * (L d e * phi e)) * (-Real.log lam) =
        -Real.log lam := by
      have hinner : ∀ d : E,
          ∑ e : E, lam⁻¹ * (nu d * (L d e * phi e)) * (-Real.log lam) =
            nu d * phi d * (-Real.log lam) := by
        intro d
        have hfact : ∀ e : E,
            lam⁻¹ * (nu d * (L d e * phi e)) * (-Real.log lam) =
              lam⁻¹ * nu d * (-Real.log lam) * (L d e * phi e) := by
          intro e
          ring
        simp_rw [hfact, ← Finset.mul_sum, hright d]
        field_simp [hlam.ne']
      simp_rw [hinner, ← Finset.sum_mul, hnorm, one_mul]
    have h2 : ∑ d : E, ∑ e : E, lam⁻¹ * ((nu d * L d e) * (phi e * Real.log (phi e))) =
        ∑ e : E, nu e * phi e * Real.log (phi e) := by
      rw [Finset.sum_comm]
      have hinner : ∀ e : E,
          ∑ d : E, lam⁻¹ * ((nu d * L d e) * (phi e * Real.log (phi e))) =
            nu e * phi e * Real.log (phi e) := by
        intro e
        have hfact : ∀ d : E,
            lam⁻¹ * ((nu d * L d e) * (phi e * Real.log (phi e))) =
              lam⁻¹ * (phi e * Real.log (phi e)) * (nu d * L d e) := by
          intro d
          ring
        simp_rw [hfact, ← Finset.mul_sum, hleft e]
        field_simp [hlam.ne']
      simp_rw [hinner]
    have h3 : ∑ d : E, ∑ e : E, lam⁻¹ * (nu d * Real.log (phi d) * (L d e * phi e)) =
        ∑ d : E, nu d * phi d * Real.log (phi d) := by
      have hinner : ∀ d : E,
          ∑ e : E, lam⁻¹ * (nu d * Real.log (phi d) * (L d e * phi e)) =
            nu d * phi d * Real.log (phi d) := by
        intro d
        rw [← Finset.mul_sum, ← Finset.mul_sum, hright d]
        field_simp [hlam.ne']
      simp_rw [hinner]
    rw [h1, h2, h3]
    ring
  refine ⟨⟨hP_nonneg, hP_row⟩, hdist, hstat, hH3, hent, ?_⟩
  intro Q mu hQ hmu hQstat hQH3
  rw [markovEntropyRate_def]
  have hcell : ∀ d e : E,
      mu d * (-(Q d e * Real.log (Q d e))) ≤
        mu d * parryMatrix L lam phi d e - mu d * Q d e +
          mu d * Q d e * Real.log lam -
          (mu d * Q d e) * Real.log (phi e) +
          mu d * (Q d e * Real.log (phi d)) := by
    intro d e
    rcases hL d e with h0 | h1
    · have hQ0 : Q d e = 0 := hQH3 d e h0
      have hP0 : parryMatrix L lam phi d e = 0 := hH3 d e h0
      rw [hQ0, hP0]
      simp
    · have hPval : parryMatrix L lam phi d e = lam⁻¹ * (phi e / phi d) := by
        simp [parryMatrix_apply, h1]
      have hPpos : 0 < parryMatrix L lam phi d e := by
        rw [hPval]
        exact mul_pos (inv_pos.mpr hlam) (div_pos (hphi e) (hphi d))
      have hlog : Real.log (parryMatrix L lam phi d e) =
          -Real.log lam + Real.log (phi e) - Real.log (phi d) := by
        rw [hPval, Real.log_mul (inv_ne_zero hlam.ne')
            (div_ne_zero (hphi e).ne' (hphi d).ne'),
          Real.log_inv, Real.log_div (hphi e).ne' (hphi d).ne']
        ring
      have hg := neg_mul_log_le_sub_sub_mul_log (hQ.1 d e) hPpos
      rw [hlog] at hg
      have hmul := mul_le_mul_of_nonneg_left hg (hmu.1 d)
      calc
        mu d * (-(Q d e * Real.log (Q d e)))
          ≤ mu d * (parryMatrix L lam phi d e - Q d e -
              Q d e * (-Real.log lam + Real.log (phi e) - Real.log (phi d))) := hmul
        _ = mu d * parryMatrix L lam phi d e - mu d * Q d e +
              mu d * Q d e * Real.log lam -
              (mu d * Q d e) * Real.log (phi e) +
              mu d * (Q d e * Real.log (phi d)) := by ring
  have hlhs :
      -∑ d : E, ∑ e : E, mu d * Q d e * Real.log (Q d e) =
        ∑ d : E, ∑ e : E, mu d * (-(Q d e * Real.log (Q d e))) := by
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun e _ ↦ by ring
  have hrhs :
      ∑ d : E, ∑ e : E,
          (mu d * parryMatrix L lam phi d e - mu d * Q d e +
            mu d * Q d e * Real.log lam -
            (mu d * Q d e) * Real.log (phi e) +
            mu d * (Q d e * Real.log (phi d))) =
        Real.log lam := by
    have h1 : ∑ d : E, ∑ e : E, mu d * parryMatrix L lam phi d e = 1 := by
      simp_rw [← Finset.mul_sum, hP_row, mul_one, hmu.2]
    have h2 : ∑ d : E, ∑ e : E, mu d * Q d e = 1 := by
      simp_rw [← Finset.mul_sum, hQ.2, mul_one, hmu.2]
    have h3 : ∑ d : E, ∑ e : E, mu d * Q d e * Real.log lam = Real.log lam := by
      have hinner : ∀ d : E,
          ∑ e : E, mu d * Q d e * Real.log lam = mu d * Real.log lam := by
        intro d
        rw [← Finset.sum_mul, ← Finset.mul_sum, hQ.2 d, mul_one]
      simp_rw [hinner, ← Finset.sum_mul, hmu.2, one_mul]
    have h4 : ∑ d : E, ∑ e : E, (mu d * Q d e) * Real.log (phi e) =
        ∑ e : E, mu e * Real.log (phi e) := by
      rw [Finset.sum_comm]
      have hinner : ∀ e : E,
          ∑ d : E, (mu d * Q d e) * Real.log (phi e) = mu e * Real.log (phi e) := by
        intro e
        have hst := congr_fun hQstat e
        change ∑ d : E, mu d * Q d e = mu e at hst
        rw [← Finset.sum_mul, hst]
      simp_rw [hinner]
    have h5 : ∑ d : E, ∑ e : E, mu d * (Q d e * Real.log (phi d)) =
        ∑ d : E, mu d * Real.log (phi d) := by
      have hinner : ∀ d : E,
          ∑ e : E, mu d * (Q d e * Real.log (phi d)) = mu d * Real.log (phi d) := by
        intro d
        have hfact : ∀ e : E, mu d * (Q d e * Real.log (phi d)) =
            mu d * Real.log (phi d) * Q d e := fun e ↦ by ring
        simp_rw [hfact, ← Finset.mul_sum]
        rw [hQ.2 d, mul_one]
      simp_rw [hinner]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [h1, h2, h3, h4, h5]
    ring
  rw [hlhs, ← hrhs]
  exact Finset.sum_le_sum fun d _ ↦ Finset.sum_le_sum fun e _ ↦ hcell d e

/-- For any irreducible `0`–`1` communication matrix $L$ on a nonempty finite state space,
Perron–Frobenius theory (`Matrix.IsIrreducible.exists_normalized_perron_eigenvectors`) supplies
positive normalized eigenvectors for `L.perronRoot`, yielding the Parry Markov chain maximizing
`markovEntropyRate` over all stationary `(H3)`-compatible chains at entropy `Real.log L.perronRoot`.
-/
theorem parry_markov_max_entropy_of_isIrreducible [Fintype E] [Nonempty E]
    {L : Matrix E E ℝ} (hL : Matrix.IsZeroOneMatrix L) (hL_irr : L.IsIrreducible) :
    let lam := L.perronRoot
    0 < lam ∧
      ∃ phi nu : E → ℝ,
        (∀ d, 0 < phi d) ∧
        (∀ d, 0 < nu d) ∧
        (∑ d, nu d * phi d = 1) ∧
        IsStochasticMatrix (parryMatrix L lam phi) ∧
        IsPositiveDist (parryDist nu phi) ∧
        IsStationaryMeasure (parryMatrix L lam phi) (parryDist nu phi) ∧
        SatisfiesH3 L (parryMatrix L lam phi) ∧
        markovEntropyRate (parryDist nu phi) (parryMatrix L lam phi) = Real.log lam ∧
        ∀ (Q : Matrix E E ℝ) (mu : E → ℝ),
          IsStochasticMatrix Q → IsProbDist mu → IsStationaryMeasure Q mu →
            SatisfiesH3 L Q → markovEntropyRate mu Q ≤ Real.log lam := by
  intro lam
  obtain ⟨r, hr, hr_eq, phi, nu, hphi, hnu, hright_mv, hleft_mv, hdot⟩ :=
    hL_irr.exists_normalized_perron_eigenvectors
  have hlam : 0 < lam := by
    dsimp [lam]
    rw [← hr_eq]
    exact hr
  have hright : ∀ d, ∑ e, L d e * phi e = lam * phi d := fun d ↦ by
    dsimp [lam]
    rw [← hr_eq]
    simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using
      congr_fun hright_mv d
  have hleft : ∀ e, ∑ d, nu d * L d e = lam * nu e := fun e ↦ by
    dsimp [lam]
    rw [← hr_eq]
    have h1 := congr_fun hleft_mv e
    change ∑ d, L d e * nu d = r * nu e at h1
    simpa only [mul_comm] using h1
  have hnorm : ∑ d, nu d * phi d = 1 := hdot
  exact ⟨hlam, phi, nu, hphi, hnu, hnorm,
    parry_markov_max_entropy hL hlam hphi hnu hnorm hright hleft⟩

/-- When the visible state set $I$ is empty, $\pi(\mathcal{E}) = 1$, $\widehat{P} =
P_{\mathcal{E}\times\mathcal{E}}$, and $\widehat{\pi}_{\mathcal{E}} = \pi_{\mathcal{E}}$;
for any `0`–`1` matrix $L$ with positive Perron–Frobenius eigenvalue $\lambda$ and normalized
eigenvectors $\nu, \varphi$, extending the Parry Markov chain to $I \sqcup \mathcal{E}$ yields
a stationary chain realizing topological entropy $\log \lambda$ and maximizing
$H'(Q_{\mathcal{E}\times\mathcal{E}})$ among all stationary chains $(Q, \pi_Q)$ satisfying
`(H3)`. -/
theorem remark_empty_I_parry {I E : Type*} [IsEmpty I] [Fintype I] [Fintype E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} {pi : I ⊕ E → ℝ} (hpi : IsProbDist pi)
    {L : Matrix E E ℝ} {lam : ℝ} {phi nu : E → ℝ}
    (hL : Matrix.IsZeroOneMatrix L) (hlam : 0 < lam)
    (hphi : ∀ d, 0 < phi d) (hnu : ∀ d, 0 < nu d)
    (hnorm : ∑ d, nu d * phi d = 1)
    (hright : ∀ d, ∑ e, L d e * phi e = lam * phi d)
    (hleft : ∀ e, ∑ d, nu d * L d e = lam * nu e) :
    let PParry : Matrix (I ⊕ E) (I ⊕ E) ℝ :=
      Sum.elim isEmptyElim fun d ↦ Sum.elim isEmptyElim (parryMatrix L lam phi d)
    let piParry : I ⊕ E → ℝ := Sum.elim isEmptyElim (parryDist nu phi)
    piMassE pi = 1 ∧
      rescaledLabyrinthMatrix P pi = blockEE P ∧
      piHatE pi = piE pi ∧
      piMassE piParry = 1 ∧
      rescaledLabyrinthMatrix PParry piParry = parryMatrix L lam phi ∧
      piHatE piParry = parryDist nu phi ∧
      IsStochasticMatrix PParry ∧
      IsPositiveDist piParry ∧
      IsStationaryMeasure PParry piParry ∧
      SatisfiesH3 L (parryMatrix L lam phi) ∧
      labyrinthEntropy (parryMatrix L lam phi) piParry = Real.log lam ∧
      ∀ (Q : Matrix (I ⊕ E) (I ⊕ E) ℝ) (piQ : I ⊕ E → ℝ),
        IsStochasticMatrix Q → IsProbDist piQ → IsStationaryMeasure Q piQ →
          SatisfiesH3 L (blockEE Q) →
            labyrinthEntropy (blockEE Q) piQ ≤ Real.log lam ∧
              labyrinthEntropy (blockEE Q) piQ ≤
                labyrinthEntropy (parryMatrix L lam phi) piParry := by
  intro PParry piParry
  have hmass : piMassE pi = 1 := empty_I_piMassE_eq_one hpi
  have hres : rescaledLabyrinthMatrix P pi = blockEE P := by
    rw [rescaledLabyrinthMatrix_def, hmass, inv_one, one_smul]
  have hpiHat : piHatE pi = piE pi := by
    ext d
    rw [piHatE_apply, hmass, inv_one, one_mul, piE_apply]
  obtain ⟨hPRow, hPDist, hPStat, hPH3, hPEnt, hPMax⟩ :=
    parry_markov_max_entropy hL hlam hphi hnu hnorm hright hleft
  have hParryDist : IsPositiveDist piParry := by
    refine ⟨fun a ↦ ?_, ?_⟩
    · cases a with
      | inl i => exact isEmptyElim i
      | inr d => exact hPDist.1 d
    · rw [Fintype.sum_sum_type, Fintype.sum_empty, zero_add]
      exact hPDist.2
  have hParryMass : piMassE piParry = 1 :=
    empty_I_piMassE_eq_one hParryDist.isProbDist
  have hParryBlock : blockEE PParry = parryMatrix L lam phi := rfl
  have hParryRes : rescaledLabyrinthMatrix PParry piParry = parryMatrix L lam phi := by
    rw [rescaledLabyrinthMatrix_def, hParryMass, inv_one, one_smul, hParryBlock]
  have hParryHat : piHatE piParry = parryDist nu phi := by
    ext d
    rw [piHatE_apply, hParryMass, inv_one, one_mul]
    rfl
  have hParryRow : IsStochasticMatrix PParry := by
    refine ⟨fun a b ↦ ?_, fun a ↦ ?_⟩
    · cases a with
      | inl i => exact isEmptyElim i
      | inr d =>
        cases b with
        | inl j => exact isEmptyElim j
        | inr e => exact hPRow.1 d e
    · cases a with
      | inl i => exact isEmptyElim i
      | inr d =>
        rw [Fintype.sum_sum_type, Fintype.sum_empty, zero_add]
        exact hPRow.2 d
  have hParryStat : IsStationaryMeasure PParry piParry := by
    funext b
    cases b with
    | inl j => exact isEmptyElim j
    | inr e =>
      change ∑ a : I ⊕ E, piParry a * PParry a (.inr e) = piParry (.inr e)
      rw [Fintype.sum_sum_type, Fintype.sum_empty, zero_add]
      exact congr_fun hPStat e
  have hParryEnt : labyrinthEntropy (parryMatrix L lam phi) piParry = Real.log lam := by
    have heq : labyrinthEntropy (parryMatrix L lam phi) piParry =
        markovEntropyRate (parryDist nu phi) (parryMatrix L lam phi) := by
      rw [labyrinthEntropy_def, markovEntropyRate_def]
      congr 1
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ ↦ by simp [piParry, parryDist_apply, mul_assoc]
    rw [heq, hPEnt]
  refine ⟨hmass, hres, hpiHat, hParryMass, hParryRes, hParryHat,
    hParryRow, hParryDist, hParryStat, hPH3, hParryEnt, fun Q piQ hQ hpiQ hQstat hQH3 ↦ ?_⟩
  have hle : labyrinthEntropy (blockEE Q) piQ ≤ Real.log lam := by
    have heq : labyrinthEntropy (blockEE Q) piQ =
        markovEntropyRate (piE piQ) (blockEE Q) := by
      rw [labyrinthEntropy_def, markovEntropyRate_def]
      congr 1
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ ↦ by simp [piE_apply, mul_assoc]
    rw [heq]
    exact hPMax (blockEE Q) (piE piQ)
      (empty_I_blockEE_isRowStochastic hQ)
      (empty_I_piE_isProbDist hpiQ)
      (empty_I_blockEE_isStationary hQstat) hQH3
  exact ⟨hle, hParryEnt ▸ hle⟩

end ParryMarkovChain

end Papers.arxiv_2402_14019
