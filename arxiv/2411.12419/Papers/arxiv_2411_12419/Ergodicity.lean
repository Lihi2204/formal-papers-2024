module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marina V. Yashina, Alexander G. Tatashev,
   "Synchronous Heterogeneous Exclusion Processes on Open Lattice", arXiv:2411.12419,
   https://arxiv.org/abs/2411.12419v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import PaperLib.LinearAlgebra.Matrix.StochasticChain.Ergodic
public import Papers.arxiv_2411_12419.Model
public import TauCeti.Probability.Kernel.Matrix.Invariance

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ergodicity, Stationary Distributions, and Boundary Sharpness for Open-Lattice Exclusion Processes

This module establishes the communication structure, irreducibility, primitivity, Doeblin
contraction ergodicity, stationary probability uniqueness, asymptotic transition-probability
convergence, and boundary counterexamples for the discrete-time synchronous heterogeneous exclusion
process $S$ and its harmonic-mean single-type auxiliary process $S^*$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_12419.transitionMatrix_diag_pos`,
  `Papers.arxiv_2411_12419.transitionMatrix_empty_diag_pos`: strict positivity of diagonal
  self-loop probabilities for $\alpha, p_k, \beta_k \in [0, 1)$ and at $0$ for
  $\alpha \in [0, 1)$, $p_k, \beta_k \in [0, 1]$.
- `Papers.arxiv_2411_12419.exists_pow_pos_to_zero`,
  `Papers.arxiv_2411_12419.exists_pow_pos_from_zero`: constructive drainage to $0$ and
  particle-by-particle injection and advancement from $0$ to every state.
- `Papers.arxiv_2411_12419.isIrreducible_transitionMatrix`,
  `Papers.arxiv_2411_12419.isPrimitive_transitionMatrix`: irreducibility and primitivity in the
  interior parameter regime.
- `Papers.arxiv_2411_12419.isErgodicChain_transitionMatrix`,
  `Papers.arxiv_2411_12419.existsUnique_stationaryDist`,
  `Papers.arxiv_2411_12419.isProbDist_stationaryDist`,
  `Papers.arxiv_2411_12419.stationaryDist_vecMul`,
  `Papers.arxiv_2411_12419.stationaryDist_offDiag_balance`,
  `Papers.arxiv_2411_12419.tendsto_pow_transitionMatrix_stationaryDist`,
  `Papers.arxiv_2411_12419.tendsto_vecMul_pow_transitionMatrix_stationaryDist`,
  `Papers.arxiv_2411_12419.tendsto_transitionKernel_pow_singleton`,
  `Papers.arxiv_2411_12419.invariant_transitionKernel_stationaryDist`: sharp Doeblin ergodicity,
  unique stationary distribution, balance equations, and convergence for $\alpha \in [0, 1)$,
  $p_k, \beta_k \in (0, 1]$.
- `Papers.arxiv_2411_12419.stationaryDist_pos`,
  `Papers.arxiv_2411_12419.theorem1_ergodic_interior`: strict positivity of stationary
  probabilities and bundled ergodic theorem in the interior regime.
- `Papers.arxiv_2411_12419.isErgodicChain_auxTransitionMatrix`,
  `Papers.arxiv_2411_12419.existsUnique_auxStationaryDist`,
  `Papers.arxiv_2411_12419.isProbDist_auxStationaryDist`,
  `Papers.arxiv_2411_12419.auxStationaryDist_vecMul`,
  `Papers.arxiv_2411_12419.tendsto_pow_auxTransitionMatrix`,
  `Papers.arxiv_2411_12419.auxStationaryDist_pos`: ergodicity and stationary distribution of the
  auxiliary single-type system $S^*$.
- `Papers.arxiv_2411_12419.not_isErgodicChain_all_one_twoCell`,
  `Papers.arxiv_2411_12419.not_isIrreducible_exit_one_twoCell`,
  `Papers.arxiv_2411_12419.not_isErgodicChain_zero_rates_twoCell`: two-cell boundary sharpness
  counterexamples.

## Source correspondence

Source file: `sinch.tex` (`arXiv:2411.12419v1`):

- Section 4, Theorem 1 and proof (lines 116–118): communication via $(0, \dots, 0)$
  (`exists_pow_pos_to_zero`, `exists_pow_pos_from_zero`), positive self-loops
  (`transitionMatrix_diag_pos`, `transitionMatrix_empty_diag_pos`), irreducibility and primitivity
  (`isIrreducible_transitionMatrix`, `isPrimitive_transitionMatrix`), and convergence to an
  initial-state-independent stationary limit (`tendsto_pow_transitionMatrix_stationaryDist`,
  `theorem1_ergodic_interior`).
- Section 4, stationary balance system (lines 120–126): uniqueness, normalization, and off-diagonal
  equations $P_l \sum_{r \ne l} p_{lr} = \sum_{r \ne l} P_r p_{rl}$ (`existsUnique_stationaryDist`,
  `isProbDist_stationaryDist`, `stationaryDist_offDiag_balance`).
- Section 5 (lines 130–141): ergodicity and stationary distribution of $S^*$
  (`isErgodicChain_auxTransitionMatrix`, `existsUnique_auxStationaryDist`,
  `tendsto_pow_auxTransitionMatrix`).

## Formalization Notes

Section 4 (`arXiv:2411.12419v1`, lines 98–118) states Theorem 1 without excluding boundary rates:
at $\alpha = p_k = \beta_k = 1$ ($N = 2, K = 2$), the chain is periodic of period $2$ and fails to
converge (`not_isErgodicChain_all_one_twoCell`); at $\beta_k = 1$, state $(1, 1)$ is unreachable so
the chain is reducible (`not_isIrreducible_exit_one_twoCell`) though still ergodic
(`isErgodicChain_exit_one_twoCell`); and at $\alpha = p_k = \beta_k = 0$, the chain is the identity
(`not_isErgodicChain_zero_rates_twoCell`). See `README.md#formalization-notes`.
-/

@[expose] public section

open Filter PaperLib ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix Topology

namespace Papers.arxiv_2411_12419

/-! ### 1. Positive Self-Loops and Constructive Communication via the Empty State -/

private theorem arrivalWeight_zero_pos {N K : ℕ} {α : ℝ} (hα : α < 1) (a : Fin K → ℝ)
    (x : State N K) : 0 < arrivalWeight α a x 0 := by
  by_cases hN : 0 < N
  · by_cases hx : x ⟨0, hN⟩ = 0
    · rw [arrivalWeight_zero_of_vacant α a hN hx]; linarith
    · rw [arrivalWeight_of_occupied α a hN hx 0]; simp
  · rw [arrivalWeight_def]; simp [hN]

private theorem hopWeight_false_pos {N K : ℕ} {p : Fin K → ℝ} (hp : ∀ k, p k < 1)
    (x : State N K) (b : Fin (N - 1)) : 0 < hopWeight p x b false := by
  rw [hopWeight_def]
  by_cases hnext : x ⟨b.1 + 1, by omega⟩ = 0
  · simp only [hnext, ↓reduceIte, Bool.false_eq_true]
    exact Fin.cases zero_lt_one (fun k ↦ by simp only [Fin.cases_succ]; linarith [hp k])
      (x ⟨b.1, by omega⟩)
  · simp [hnext]

private theorem exitWeight_false_pos {N K : ℕ} {β : Fin K → ℝ} (hβ : ∀ k, β k < 1)
    (x : State N K) : 0 < exitWeight β x false := by
  rw [exitWeight_def]
  by_cases hN : 0 < N
  · simp only [hN, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
    exact Fin.cases zero_lt_one (fun k ↦ by simp only [Fin.cases_succ]; linarith [hβ k])
      (x ⟨N - 1, by omega⟩)
  · simp [hN]

/-- When $\alpha \in [0, 1)$, $a$ is a probability distribution, and all hop and exit probabilities
lie in $[0, 1)$, every configuration `x : State N K` has a strictly positive one-step self-loop
probability `transitionMatrix N α a p β x x > 0`. -/
theorem transitionMatrix_diag_pos {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hα : α ∈ Set.Ico 0 1) (ha : IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ico 0 1) (hβ : ∀ k, β k ∈ Set.Ico 0 1) (x : State N K) :
    0 < transitionMatrix N α a p β x x := by
  have hc : 0 < choiceWeight α a p β x (idleChoice N K) := by
    rw [choiceWeight_def, idleChoice_fst, idleChoice_ext]
    refine mul_pos (mul_pos (arrivalWeight_zero_pos hα.2 a x) ?_)
      (exitWeight_false_pos (fun k ↦ (hβ k).2) x)
    exact Finset.prod_pos fun b _ ↦ by
      rw [idleChoice_hop]; exact hopWeight_false_pos (fun k ↦ (hp k).2) x b
  have hpos := transitionMatrix_pos_of_choiceWeight_pos (Set.Ico_subset_Icc_self hα) ha.nonneg
    (fun k ↦ Set.Ico_subset_Icc_self (hp k)) (fun k ↦ Set.Ico_subset_Icc_self (hβ k)) hc
  rwa [nextState_idleChoice] at hpos

/-- At the all-vacant state $0$, the self-loop probability `transitionMatrix N α a p β 0 0` is
strictly positive whenever $\alpha \in [0, 1)$ and $p_k, \beta_k \in [0, 1]$, including the boundary
cases $p_k = 1$ or $\beta_k = 1$. -/
theorem transitionMatrix_empty_diag_pos {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hα : α ∈ Set.Ico 0 1) (ha : IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Icc 0 1) (hβ : ∀ k, β k ∈ Set.Icc 0 1) :
    0 < transitionMatrix N α a p β 0 0 := by
  have hc : 0 < choiceWeight α a p β (0 : State N K) (idleChoice N K) := by
    rw [choiceWeight_def, idleChoice_fst, idleChoice_ext]
    refine mul_pos (mul_pos (arrivalWeight_zero_pos hα.2 a 0) ?_) ?_
    · exact Finset.prod_pos fun b _ ↦ by rw [idleChoice_hop, hopWeight_def]; simp
    · rw [exitWeight_def]; by_cases hN : 0 < N <;> simp [hN]
  have hpos := transitionMatrix_pos_of_choiceWeight_pos (Set.Ico_subset_Icc_self hα) ha.nonneg
    hp hβ hc
  rwa [nextState_idleChoice] at hpos

private def drainPotential {N K : ℕ} (x : State N K) : ℕ :=
  ∑ j : Fin N, if x j = 0 then 0 else N - j.1

private def drainChoice {N K : ℕ} (x : State N K) : StepChoice N K :=
  (0, fun b ↦ decide (x ⟨b.1, by omega⟩ ≠ 0 ∧ x ⟨b.1 + 1, by omega⟩ = 0),
   if hN : 0 < N then decide (x ⟨N - 1, by omega⟩ ≠ 0) else false)

private theorem choiceWeight_drainChoice_pos {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hα : α < 1) (hp : ∀ k, 0 < p k) (hβ : ∀ k, 0 < β k) (x : State N K) :
    0 < choiceWeight α a p β x (drainChoice x) := by
  rw [choiceWeight_def]
  refine mul_pos (mul_pos (arrivalWeight_zero_pos hα a x) (Finset.prod_pos fun b _ ↦ ?_)) ?_
  · change 0 < hopWeight p x b (decide (x ⟨b.1, by omega⟩ ≠ 0 ∧ x ⟨b.1 + 1, by omega⟩ = 0))
    rw [hopWeight_def]
    by_cases hnext : x ⟨b.1 + 1, by omega⟩ = 0
    · rcases Fin.eq_zero_or_eq_succ (x ⟨b.1, by omega⟩) with h0 | ⟨k, hk⟩
      · simp [hnext, h0]
      · simp [hnext, hk, Fin.succ_ne_zero, hp k]
    · simp [hnext]
  · change 0 < exitWeight β x (if hN : 0 < N then decide (x ⟨N - 1, by omega⟩ ≠ 0) else false)
    rw [exitWeight_def]
    by_cases hN : 0 < N
    · rcases Fin.eq_zero_or_eq_succ (x ⟨N - 1, by omega⟩) with h0 | ⟨k, hk⟩
      · simp [hN, h0]
      · simp [hN, hk, Fin.succ_ne_zero, hβ k]
    · simp [hN]

private def occInt {K : ℕ} (v : Fin (K + 1)) : ℤ := if v = 0 then 0 else 1

private def hopMoveInt {N K : ℕ} (x : State N K) (b : Fin (N - 1)) : ℤ :=
  if x ⟨b.1, by omega⟩ ≠ 0 ∧ x ⟨b.1 + 1, by omega⟩ = 0 then 1 else 0

private def exitMoveInt {N K : ℕ} (x : State N K) : ℤ :=
  if hN : 0 < N then (if x ⟨N - 1, by omega⟩ ≠ 0 then 1 else 0) else 0

private theorem occInt_nextState_drainChoice {N K : ℕ} (x : State N K) (j : Fin N) :
    occInt (nextState x (drainChoice x) j) =
      occInt (x j) + (if hprev : 0 < j.1 then hopMoveInt x ⟨j.1 - 1, by omega⟩ else 0) -
        (if hnext : j.1 + 1 < N then hopMoveInt x ⟨j.1, by omega⟩ else exitMoveInt x) := by
  have hj_lt : j.1 < N := j.isLt
  rw [nextState_apply]
  by_cases hxj : x j = 0
  · have hout :
        (if hnext : j.1 + 1 < N then hopMoveInt x ⟨j.1, by omega⟩ else exitMoveInt x) = 0 := by
      split_ifs with hnext
      · simp [hopMoveInt, hxj]
      · have hN : 0 < N := by omega
        have hj_eq : (⟨N - 1, by omega⟩ : Fin N) = j := by ext; simp; omega
        simp [exitMoveInt, hN, hj_eq, hxj]
    rw [hout, sub_zero]
    by_cases hprev : 0 < j.1
    · have hj_eq : (⟨j.1 - 1 + 1, by omega⟩ : Fin N) = j := by ext; simp; omega
      by_cases hprev_occ : x ⟨j.1 - 1, by omega⟩ = 0 <;>
        simp [drainChoice, hxj, hprev, hj_eq, hprev_occ, occInt, hopMoveInt]
    · simp [drainChoice, hxj, hprev, occInt]
  · have hin : (if hprev : 0 < j.1 then hopMoveInt x ⟨j.1 - 1, by omega⟩ else 0) = 0 := by
      split_ifs with hprev
      · have hj_eq : (⟨j.1 - 1 + 1, by omega⟩ : Fin N) = j := by ext; simp; omega
        simp [hopMoveInt, hj_eq, hxj]
      · rfl
    rw [hin, add_zero]
    by_cases hnext : j.1 + 1 < N
    · by_cases hxnext : x ⟨j.1 + 1, hnext⟩ = 0 <;>
        simp [drainChoice, hxj, hnext, hxnext, occInt, hopMoveInt]
    · have hN : 0 < N := by omega
      have hj_eq : (⟨N - 1, by omega⟩ : Fin N) = j := by ext; simp; omega
      simp [drainChoice, hxj, hnext, hN, hj_eq, occInt, exitMoveInt]

private theorem drainPotential_sub_nextState_drainChoice {M K : ℕ} (x : State (M + 1) K) :
    (drainPotential x : ℤ) - (drainPotential (nextState x (drainChoice x)) : ℤ) =
      (∑ b : Fin M, hopMoveInt x b) + exitMoveInt x := by
  have hcast : ∀ y : State (M + 1) K,
      (drainPotential y : ℤ) = ∑ j : Fin (M + 1), ((M + 1 - j.1 : ℤ) * occInt (y j)) := fun y ↦ by
    rw [drainPotential, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : j.1 ≤ M + 1 := by omega
    by_cases hyj : y j = 0 <;> simp [occInt, hyj, Nat.cast_sub hj]
  rw [hcast x, hcast (nextState x (drainChoice x)), ← Finset.sum_sub_distrib]
  have hterm : ∀ j : Fin (M + 1),
      (M + 1 - j.1 : ℤ) * occInt (x j) -
          (M + 1 - j.1 : ℤ) * occInt (nextState x (drainChoice x) j) =
        (M + 1 - j.1 : ℤ) *
            (if hnext : j.1 + 1 < M + 1 then hopMoveInt x ⟨j.1, by omega⟩ else exitMoveInt x) -
          (M + 1 - j.1 : ℤ) *
            (if hprev : 0 < j.1 then hopMoveInt x ⟨j.1 - 1, by omega⟩ else 0) := fun j ↦ by
    rw [occInt_nextState_drainChoice x j]; ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hout :
      (∑ j : Fin (M + 1), (M + 1 - j.1 : ℤ) *
          (if hnext : j.1 + 1 < M + 1 then hopMoveInt x ⟨j.1, by omega⟩ else exitMoveInt x)) =
        (∑ b : Fin M, (M + 1 - b.1 : ℤ) * hopMoveInt x b) + exitMoveInt x := by
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hb : b.1 + 1 < M + 1 := by omega
      simp [Fin.val_castSucc, hb]
    · simp
  have hin :
      (∑ j : Fin (M + 1), (M + 1 - j.1 : ℤ) *
          (if hprev : 0 < j.1 then hopMoveInt x ⟨j.1 - 1, by omega⟩ else 0)) =
        ∑ b : Fin M, (M - b.1 : ℤ) * hopMoveInt x b := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_irrefl, ↓reduceDIte, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hpos : 0 < b.1 + 1 := Nat.succ_pos _
    simp only [Fin.val_succ, hpos, ↓reduceDIte]
    have hb_eq : (⟨b.1 + 1 - 1, by omega⟩ : Fin M) = b := by ext; simp
    rw [hb_eq]; push_cast; ring
  rw [hout, hin]
  have hdiff : (∑ b : Fin M, (M + 1 - b.1 : ℤ) * hopMoveInt x b) -
      (∑ b : Fin M, (M - b.1 : ℤ) * hopMoveInt x b) = ∑ b : Fin M, hopMoveInt x b := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun b _ ↦ by ring
  linarith

private theorem drainPotential_nextState_lt {N K : ℕ} {x : State N K} (hx : x ≠ 0) :
    drainPotential (nextState x (drainChoice x)) < drainPotential x := by
  have hN : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0; exact hx (funext fun j ↦ Fin.elim0 j)
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hdiff := drainPotential_sub_nextState_drainChoice x
  have hhop_nn : ∀ b : Fin M, 0 ≤ hopMoveInt x b := fun b ↦ by
    unfold hopMoveInt; split_ifs <;> norm_num
  have hexit_nn : 0 ≤ exitMoveInt x := by unfold exitMoveInt; split_ifs <;> norm_num
  suffices hpos : 0 < (∑ b : Fin M, hopMoveInt x b) + exitMoveInt x by omega
  by_contra! hle
  have hsum_zero : ∑ b : Fin M, hopMoveInt x b = 0 := by
    linarith [Finset.sum_nonneg fun b (_ : b ∈ Finset.univ) ↦ hhop_nn b]
  have hexit_zero : exitMoveInt x = 0 := by
    linarith [Finset.sum_nonneg fun b (_ : b ∈ Finset.univ) ↦ hhop_nn b]
  have hhop_all : ∀ b : Fin M, hopMoveInt x b = 0 := fun b ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun b' _ ↦ hhop_nn b').mp hsum_zero b (Finset.mem_univ b)
  have hlast_zero : x ⟨M, by omega⟩ = 0 := by
    unfold exitMoveInt at hexit_zero
    simp only [Nat.succ_pos, ↓reduceDIte] at hexit_zero
    by_cases hlast : x ⟨M, by omega⟩ = 0
    · exact hlast
    · simp [hlast] at hexit_zero
  have hall_zero : ∀ d : ℕ, (hd : d < M + 1) → x ⟨M - d, by omega⟩ = 0 := fun d ↦ by
    induction d with
    | zero => intro _; simpa using hlast_zero
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      let b : Fin M := ⟨M - (d + 1), by omega⟩
      have hb := hhop_all b
      unfold hopMoveInt at hb
      have hb1 : (⟨b.1 + 1, by omega⟩ : Fin (M + 1)) = ⟨M - d, by omega⟩ := by
        ext; simp [b]; omega
      rw [hb1, hprev] at hb
      by_cases hcurr : x ⟨b.1, by omega⟩ = 0
      · simpa [b] using hcurr
      · simp [hcurr] at hb
  refine hx (funext fun j ↦ ?_)
  have hj := hall_zero (M - j.1) (by omega)
  have hjeq : (⟨M - (M - j.1), by omega⟩ : Fin (M + 1)) = j := by ext; simp; omega
  rwa [hjeq] at hj

private theorem pow_mul_pos_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {t : ℕ} {i m j : ι}
    (him : 0 < A i m) (hmj : 0 < (A ^ t) m j) : 0 < (A ^ (t + 1)) i j := by
  rw [pow_succ', Matrix.mul_apply]
  exact Finset.sum_pos' (fun z _ ↦ mul_nonneg (hA i z) (Matrix.pow_apply_nonneg hA t z j))
    ⟨m, Finset.mem_univ m, mul_pos him hmj⟩

private theorem pow_add_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {t₁ t₂ : ℕ} {i m j : ι}
    (h1 : 0 < (A ^ t₁) i m) (h2 : 0 < (A ^ t₂) m j) : 0 < (A ^ (t₁ + t₂)) i j := by
  rw [pow_add, Matrix.mul_apply]
  exact Finset.sum_pos'
    (fun z _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hA t₁ i z) (Matrix.pow_apply_nonneg hA t₂ z j))
    ⟨m, Finset.mem_univ m, mul_pos h1 h2⟩

/-- From every initial configuration `x : State N K`, the system reaches the all-vacant state $0$
with strictly positive probability in finitely many steps whenever $\alpha \in [0, 1)$, $a$ is a
probability distribution, and $p_k, \beta_k \in (0, 1]$. -/
theorem exists_pow_pos_to_zero {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hα : α ∈ Set.Ico 0 1) (ha : IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ioc 0 1) (hβ : ∀ k, β k ∈ Set.Ioc 0 1) (x : State N K) :
    ∃ t : ℕ, 0 < (transitionMatrix N α a p β ^ t) x 0 := by
  have hnn := transitionMatrix_nonneg (N := N) (Set.Ico_subset_Icc_self hα) ha.nonneg
    (fun k ↦ Set.Ioc_subset_Icc_self (hp k)) (fun k ↦ Set.Ioc_subset_Icc_self (hβ k))
  suffices ∀ n : ℕ, ∀ y : State N K, drainPotential y = n →
      ∃ t : ℕ, 0 < (transitionMatrix N α a p β ^ t) y 0 from this (drainPotential x) x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro y hy
    by_cases hy0 : y = 0
    · subst hy0; exact ⟨0, by simp⟩
    · let y' := nextState y (drainChoice y)
      have hstep : 0 < transitionMatrix N α a p β y y' :=
        transitionMatrix_pos_of_choiceWeight_pos (Set.Ico_subset_Icc_self hα) ha.nonneg
          (fun k ↦ Set.Ioc_subset_Icc_self (hp k)) (fun k ↦ Set.Ioc_subset_Icc_self (hβ k))
          (choiceWeight_drainChoice_pos hα.2 (fun k ↦ (hp k).1) (fun k ↦ (hβ k).1) y)
      have hlt : drainPotential y' < n := by rw [← hy]; exact drainPotential_nextState_lt hy0
      obtain ⟨t, ht⟩ := ih (drainPotential y') hlt y' rfl
      exact ⟨t + 1, pow_mul_pos_step hnn hstep ht⟩

private def suffixState {N K : ℕ} (y : State N K) (m : ℕ) : State N K :=
  fun j ↦ if j.1 < m then 0 else y j

private def injectAdvanceState {N K : ℕ} (y : State N K) (m : ℕ) (v : Fin (K + 1))
    (r : ℕ) : State N K :=
  fun j ↦ if j.1 = r then v else if j.1 < m + 1 then 0 else y j

private theorem suffixState_self {N K : ℕ} (y : State N K) : suffixState y N = 0 := by
  ext j; simp [suffixState, j.isLt]

private theorem suffixState_zero {N K : ℕ} (y : State N K) : suffixState y 0 = y := by
  ext j; simp [suffixState]

private theorem suffixState_eq_succ_of_eq_zero {N K : ℕ} (y : State N K) {m : ℕ} (hm : m < N)
    (hy : y ⟨m, hm⟩ = 0) : suffixState y m = suffixState y (m + 1) := by
  funext j
  by_cases hlt : j.1 < m
  · have hlt' : j.1 < m + 1 := by omega
    simp [suffixState, hlt, hlt']
  · by_cases heq : j.1 = m
    · have hj : j = ⟨m, hm⟩ := by ext; exact heq
      subst hj; simp [suffixState, hy]
    · have hnotlt : ¬ j.1 < m + 1 := by omega
      simp [suffixState, hlt, hnotlt]

private theorem injectAdvanceState_self {N K : ℕ} (y : State N K) {m : ℕ} (hm : m < N) :
    injectAdvanceState y m (y ⟨m, hm⟩) m = suffixState y m := by
  funext j
  by_cases heq : j.1 = m
  · have hj : j = ⟨m, hm⟩ := by ext; exact heq
    subst hj; simp [injectAdvanceState, suffixState]
  · by_cases hlt : j.1 < m
    · have hlt' : j.1 < m + 1 := by omega
      simp [injectAdvanceState, suffixState, heq, hlt, hlt']
    · have hnotlt : ¬ j.1 < m + 1 := by omega
      simp [injectAdvanceState, suffixState, heq, hlt, hnotlt]

private theorem step_pos_inject {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hα : α ∈ Set.Ioo 0 1) (ha : IsProbDist a) (ha_pos : ∀ k, 0 < a k)
    (hp : ∀ k, p k ∈ Set.Ioo 0 1) (hβ : ∀ k, β k ∈ Set.Ioo 0 1)
    (y : State N K) {m : ℕ} (hm : m < N) (k : Fin K) :
    0 < transitionMatrix N α a p β (suffixState y (m + 1)) (injectAdvanceState y m k.succ 0) := by
  let x := suffixState y (m + 1)
  let c : StepChoice N K := (k.succ, fun _ ↦ false, false)
  have hN : 0 < N := by omega
  have hx0 : x ⟨0, hN⟩ = 0 := by simp [x, suffixState]
  have hc_pos : 0 < choiceWeight α a p β x c := by
    rw [choiceWeight_def]
    refine mul_pos (mul_pos ?_ ?_) (exitWeight_false_pos (fun k' ↦ (hβ k').2) x)
    · change 0 < arrivalWeight α a x k.succ
      rw [arrivalWeight_succ_of_vacant α a hN hx0 k]; exact mul_pos hα.1 (ha_pos k)
    · exact Finset.prod_pos fun b _ ↦ hopWeight_false_pos (fun k' ↦ (hp k').2) x b
  have hnext_eq : nextState x c = injectAdvanceState y m k.succ 0 := by
    funext j
    by_cases hj0 : j.1 = 0
    · have hxj : x j = 0 := by simp [x, suffixState, hj0]
      rw [nextState_apply_of_vacant_zero c hj0 hxj]; simp [c, injectAdvanceState, hj0]
    · have hjpos : 0 < j.1 := by omega
      have hsame : nextState x c j = nextState x (idleChoice N K) j := by
        rw [nextState_apply, nextState_apply]
        by_cases hxj : x j = 0
        · simp [c, idleChoice_def, hxj, hjpos]
        · by_cases hjn : j.1 + 1 < N <;> simp [c, idleChoice_def, hxj, hjn]
      rw [hsame, nextState_idleChoice]
      simp only [x, suffixState, injectAdvanceState, hj0, ↓reduceIte]
  rw [← hnext_eq]
  exact transitionMatrix_pos_of_choiceWeight_pos (Set.Ioo_subset_Icc_self hα) ha.nonneg
    (fun k' ↦ Set.Ioo_subset_Icc_self (hp k')) (fun k' ↦ Set.Ioo_subset_Icc_self (hβ k')) hc_pos

private theorem step_pos_advance {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hα : α ∈ Set.Ioo 0 1) (ha : IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ioo 0 1) (hβ : ∀ k, β k ∈ Set.Ioo 0 1)
    (y : State N K) {m r : ℕ} (hm : m < N) (hr : r < m) (k : Fin K) :
    0 < transitionMatrix N α a p β (injectAdvanceState y m k.succ r)
      (injectAdvanceState y m k.succ (r + 1)) := by
  let x := injectAdvanceState y m k.succ r
  let c : StepChoice N K := (0, fun b ↦ decide (b.1 = r), false)
  have hc_pos : 0 < choiceWeight α a p β x c := by
    rw [choiceWeight_def]
    refine mul_pos (mul_pos (arrivalWeight_zero_pos hα.2 a x) ?_)
      (exitWeight_false_pos (fun k' ↦ (hβ k').2) x)
    refine Finset.prod_pos fun b _ ↦ ?_
    change 0 < hopWeight p x b (decide (b.1 = r))
    by_cases hbr : b.1 = r
    · have hx_curr : x ⟨b.1, by omega⟩ = k.succ := by simp [x, injectAdvanceState, hbr]
      have hx_next : x ⟨b.1 + 1, by omega⟩ = 0 := by
        have hne : b.1 + 1 ≠ r := by omega
        have hlt : b.1 + 1 < m + 1 := by omega
        simp [x, injectAdvanceState, hne, hlt]
      rw [hopWeight_def]
      simp only [hx_next, ↓reduceIte, hx_curr, Fin.cases_succ]
      simp [hbr, (hp k).1]
    · simp only [hbr, decide_false]
      exact hopWeight_false_pos (fun k' ↦ (hp k').2) x b
  have hnext_eq : nextState x c = injectAdvanceState y m k.succ (r + 1) := by
    funext j
    by_cases hjr : j.1 = r
    · have hxj : x j = k.succ := by simp [x, injectAdvanceState, hjr]
      have hjn : j.1 + 1 < N := by omega
      have hxnext : x ⟨j.1 + 1, hjn⟩ = 0 := by
        have hne : j.1 + 1 ≠ r := by omega
        have hlt : j.1 + 1 < m + 1 := by omega
        simp [x, injectAdvanceState, hne, hlt]
      have hne1 : j.1 ≠ r + 1 := by omega
      have hlt1 : j.1 < m + 1 := by omega
      rw [nextState_apply_of_occupied_lt c hjn (by rw [hxj]; exact Fin.succ_ne_zero k)]
      have hhop : c.2.1 ⟨j.1, by omega⟩ = true := by simp [c, hjr]
      simp only [hxnext, hhop, and_self, ↓reduceIte, injectAdvanceState, hne1, hlt1]
    · by_cases hjr1 : j.1 = r + 1
      · have hlt1 : j.1 < m + 1 := by omega
        have hxj : x j = 0 := by simp [x, injectAdvanceState, hjr, hlt1]
        have hjpos : 0 < j.1 := by omega
        have hsub : j.1 - 1 = r := by omega
        have hxprev : x ⟨j.1 - 1, by omega⟩ = k.succ := by simp [x, injectAdvanceState, hsub]
        have hhop : c.2.1 ⟨j.1 - 1, by omega⟩ = true := by simp [c, hsub]
        rw [nextState_apply_of_vacant_pos c hjpos hxj]
        simp only [hhop, ↓reduceIte, hxprev]
        simp only [injectAdvanceState, hjr1, ↓reduceIte]
      · have hx_same : x j = injectAdvanceState y m k.succ (r + 1) j := by
          simp only [x, injectAdvanceState, hjr, hjr1, ↓reduceIte]
        rw [← hx_same]
        by_cases hxj : x j = 0
        · by_cases hjpos : 0 < j.1
          · have hsub_ne : j.1 - 1 ≠ r := by omega
            have hhop : c.2.1 ⟨j.1 - 1, by omega⟩ = false := by simp [c, hsub_ne]
            rw [nextState_apply_of_vacant_pos c hjpos hxj]
            simp [hhop, hxj]
          · have hj0 : j.1 = 0 := by omega
            rw [nextState_apply_of_vacant_zero c hj0 hxj, hxj]
        · by_cases hjn : j.1 + 1 < N
          · have hhop : c.2.1 ⟨j.1, by omega⟩ = false := by simp [c, hjr]
            rw [nextState_apply_of_occupied_lt c hjn hxj]; simp [hhop]
          · have hjlast : j.1 + 1 = N := by omega
            rw [nextState_apply_of_occupied_last c hjlast hxj]; simp [c]
  rw [← hnext_eq]
  exact transitionMatrix_pos_of_choiceWeight_pos (Set.Ioo_subset_Icc_self hα) ha.nonneg
    (fun k' ↦ Set.Ioo_subset_Icc_self (hp k')) (fun k' ↦ Set.Ioo_subset_Icc_self (hβ k')) hc_pos

private theorem exists_pow_pos_suffix_step {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hα : α ∈ Set.Ioo 0 1) (ha : IsProbDist a) (ha_pos : ∀ k, 0 < a k)
    (hp : ∀ k, p k ∈ Set.Ioo 0 1) (hβ : ∀ k, β k ∈ Set.Ioo 0 1)
    (y : State N K) {m : ℕ} (hm : m < N) :
    ∃ t : ℕ, 0 < (transitionMatrix N α a p β ^ t) (suffixState y (m + 1)) (suffixState y m) := by
  have hnn := transitionMatrix_nonneg (N := N) (Set.Ioo_subset_Icc_self hα) ha.nonneg
    (fun k' ↦ Set.Ioo_subset_Icc_self (hp k')) (fun k' ↦ Set.Ioo_subset_Icc_self (hβ k'))
  rcases Fin.eq_zero_or_eq_succ (y ⟨m, hm⟩) with hy0 | ⟨k, hyk⟩
  · rw [suffixState_eq_succ_of_eq_zero y hm hy0]; exact ⟨0, by simp⟩
  · have hadv : ∀ r : ℕ, r ≤ m →
        ∃ t : ℕ, 0 < (transitionMatrix N α a p β ^ t) (suffixState y (m + 1))
          (injectAdvanceState y m k.succ r) := fun r ↦ by
      induction r with
      | zero => intro _; exact ⟨1, by simpa using step_pos_inject hα ha ha_pos hp hβ y hm k⟩
      | succ r ih =>
        intro hrm
        obtain ⟨t, ht⟩ := ih (by omega)
        have hstep := step_pos_advance hα ha hp hβ y hm (by omega : r < m) k
        exact ⟨t + 1, by
          rw [pow_succ, Matrix.mul_apply]
          exact Finset.sum_pos'
            (fun z _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hnn t _ z) (hnn z _))
            ⟨injectAdvanceState y m k.succ r, Finset.mem_univ _, mul_pos ht hstep⟩⟩
    obtain ⟨t, ht⟩ := hadv m le_rfl
    rw [← hyk, injectAdvanceState_self y hm] at ht
    exact ⟨t, ht⟩

/-- In the interior parameter regime ($\alpha \in (0, 1)$, $a$ a strictly positive probability
distribution, and $p_k, \beta_k \in (0, 1)$), the all-vacant state $0$ reaches every target
configuration `y : State N K` in at least one step with strictly positive probability. -/
theorem exists_pow_pos_from_zero {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hα : α ∈ Set.Ioo 0 1) (ha : IsProbDist a) (ha_pos : ∀ k, 0 < a k)
    (hp : ∀ k, p k ∈ Set.Ioo 0 1) (hβ : ∀ k, β k ∈ Set.Ioo 0 1) (y : State N K) :
    ∃ t ≥ 1, 0 < (transitionMatrix N α a p β ^ t) 0 y := by
  have hnn := transitionMatrix_nonneg (N := N) (Set.Ioo_subset_Icc_self hα) ha.nonneg
    (fun k' ↦ Set.Ioo_subset_Icc_self (hp k')) (fun k' ↦ Set.Ioo_subset_Icc_self (hβ k'))
  have hreach : ∀ d : ℕ, d ≤ N →
      ∃ t : ℕ, 0 < (transitionMatrix N α a p β ^ t) 0 (suffixState y (N - d)) := fun d ↦ by
    induction d with
    | zero => intro _; rw [Nat.sub_zero, suffixState_self]; exact ⟨0, by simp⟩
    | succ d ih =>
      intro hd
      obtain ⟨t₁, ht₁⟩ := ih (by omega)
      have hm_lt : N - (d + 1) < N := by omega
      have hsub_eq : N - (d + 1) + 1 = N - d := by omega
      obtain ⟨t₂, ht₂⟩ := exists_pow_pos_suffix_step hα ha ha_pos hp hβ y hm_lt
      rw [hsub_eq] at ht₂
      exact ⟨t₁ + t₂, pow_add_pos hnn ht₁ ht₂⟩
  obtain ⟨t, ht⟩ := hreach N le_rfl
  rw [Nat.sub_self, suffixState_zero] at ht
  have hself := transitionMatrix_diag_pos (Set.Ioo_subset_Ico_self hα) ha
    (fun k ↦ Set.Ioo_subset_Ico_self (hp k)) (fun k ↦ Set.Ioo_subset_Ico_self (hβ k))
    (0 : State N K)
  exact ⟨t + 1, by omega, pow_mul_pos_step hnn hself ht⟩

/-! ### 2. Irreducibility and Primitivity in the Interior Regime -/

/-- In the interior parameter regime ($\alpha \in (0, 1)$, $a$ a probability distribution with
$a_k > 0$, and $p_k, \beta_k \in (0, 1)$), `transitionMatrix N α a p β` is irreducible. -/
theorem isIrreducible_transitionMatrix {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hα : α ∈ Set.Ioo 0 1) (ha : IsProbDist a) (ha_pos : ∀ k, 0 < a k)
    (hp : ∀ k, p k ∈ Set.Ioo 0 1) (hβ : ∀ k, β k ∈ Set.Ioo 0 1) :
    (transitionMatrix N α a p β).IsIrreducible := by
  have hnn := transitionMatrix_nonneg (N := N) (Set.Ioo_subset_Icc_self hα) ha.nonneg
    (fun k ↦ Set.Ioo_subset_Icc_self (hp k)) (fun k ↦ Set.Ioo_subset_Icc_self (hβ k))
  refine (Matrix.isIrreducible_iff_forall_hasAccess hnn).mpr fun x y ↦ ?_
  obtain ⟨t₁, ht₁⟩ := exists_pow_pos_to_zero (Set.Ioo_subset_Ico_self hα) ha
    (fun k ↦ Set.Ioo_subset_Ioc_self (hp k)) (fun k ↦ Set.Ioo_subset_Ioc_self (hβ k)) x
  obtain ⟨t₂, ht₂_ge, ht₂⟩ := exists_pow_pos_from_zero hα ha ha_pos hp hβ y
  exact ⟨t₁ + t₂, by omega, pow_add_pos hnn ht₁ ht₂⟩

/-- In the interior parameter regime ($\alpha \in (0, 1)$, $a$ a probability distribution with
$a_k > 0$, and $p_k, \beta_k \in (0, 1)$), `transitionMatrix N α a p β` is primitive. -/
theorem isPrimitive_transitionMatrix {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hα : α ∈ Set.Ioo 0 1) (ha : IsProbDist a) (ha_pos : ∀ k, 0 < a k)
    (hp : ∀ k, p k ∈ Set.Ioo 0 1) (hβ : ∀ k, β k ∈ Set.Ioo 0 1) :
    (transitionMatrix N α a p β).IsPrimitive :=
  Matrix.isPrimitive_of_isIrreducible_of_pos_diag
    (isIrreducible_transitionMatrix hα ha ha_pos hp hβ)
    ⟨0, transitionMatrix_diag_pos (Set.Ioo_subset_Ico_self hα) ha
      (fun k ↦ Set.Ioo_subset_Ico_self (hp k)) (fun k ↦ Set.Ioo_subset_Ico_self (hβ k)) 0⟩

/-! ### 3. Sharp Doeblin Contraction, Stationary Uniqueness, and Asymptotic Convergence -/

private noncomputable def vecL1 {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ := ∑ i : ι, |v i|

private theorem abs_le_vecL1 {ι : Type*} [Fintype ι] (v : ι → ℝ) (i : ι) : |v i| ≤ vecL1 v :=
  Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j)) (Finset.mem_univ i)

private theorem vecL1_smul {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 ≤ c) (v : ι → ℝ) :
    vecL1 (c • v) = c * vecL1 v := by
  simp only [vecL1, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc, ← Finset.mul_sum]

private theorem vecL1_sub_probDist_le_two {ι : Type*} [Fintype ι] {u v : ι → ℝ}
    (hu : IsProbDist u) (hv : IsProbDist v) : vecL1 (u - v) ≤ 2 := by
  calc
    ∑ i : ι, |u i - v i| ≤ ∑ i : ι, (|u i| + |v i|) :=
      Finset.sum_le_sum fun i _ ↦ abs_sub (u i) (v i)
    _ = (∑ i : ι, u i) + (∑ i : ι, v i) := by
      rw [Finset.sum_add_distrib]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg ?_
      · exact hu.nonneg i
      · exact hv.nonneg i
    _ = 2 := by rw [hu.sum_eq_one, hv.sum_eq_one]; norm_num

private theorem sum_vecMul_of_mem_rowStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M ∈ Matrix.rowStochastic ℝ ι) (v : ι → ℝ) :
    ∑ j : ι, (v ᵥ* M) j = ∑ i : ι, v i := by
  simp only [Matrix.vecMul, dotProduct]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← Finset.mul_sum, Matrix.sum_row_of_mem_rowStochastic hM i, mul_one]

private theorem vecL1_vecMul_le_of_mem_rowStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M ∈ Matrix.rowStochastic ℝ ι) (v : ι → ℝ) :
    vecL1 (v ᵥ* M) ≤ vecL1 v := by
  calc
    ∑ j : ι, |(v ᵥ* M) j|
        ≤ ∑ j : ι, ∑ i : ι, |v i * M i j| :=
          Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : ι, ∑ i : ι, |v i| * M i j := by
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (Matrix.nonneg_of_mem_rowStochastic hM)]
    _ = ∑ i : ι, |v i| * (∑ j : ι, M i j) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    _ = vecL1 v := Finset.sum_congr rfl fun i _ ↦ by
      rw [Matrix.sum_row_of_mem_rowStochastic hM i, mul_one]

private theorem pi_single_one_vecMul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (i : ι) : Pi.single i (1 : ℝ) ᵥ* M = M i := by
  ext j; simp [Matrix.vecMul, dotProduct, Pi.single_apply]

private theorem pow_pos_to_center_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hnn : ∀ i j, 0 ≤ M i j) {s₀ : ι} (hdiag : 0 < M s₀ s₀)
    {i : ι} {t m : ℕ} (ht : 0 < (M ^ t) i s₀) (hle : t ≤ m) : 0 < (M ^ m) i s₀ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle; clear hle
  induction k with
  | zero => simpa using ht
  | succ k ih =>
    rw [← Nat.add_assoc, pow_succ, Matrix.mul_apply]
    exact Finset.sum_pos'
      (fun z _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hnn (t + k) i z) (hnn z s₀))
      ⟨s₀, Finset.mem_univ s₀, mul_pos ih hdiag⟩

private theorem isErgodicChain_const_of_doeblin_center {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M ∈ Matrix.rowStochastic ℝ ι) {s₀ : ι}
    (hdiag : 0 < M s₀ s₀) (hreach : ∀ i : ι, ∃ t : ℕ, 0 < (M ^ t) i s₀) :
    Matrix.IsErgodicChain (fun _ ↦ M) := by
  choose t_fn ht_fn using hreach
  let T : ℕ := Finset.univ.sup t_fn + 1
  have hT_pos : 0 < T := Nat.succ_pos _
  let A : Matrix ι ι ℝ := M ^ T
  have hpow_sto : ∀ n : ℕ, M ^ n ∈ Matrix.rowStochastic ℝ ι := fun n ↦ by
    have hbp := Matrix.backwardProd_mem_rowStochastic (Q := fun _ ↦ M) (fun _ ↦ hM) n 0
    rwa [Matrix.backwardProd_const M (Nat.zero_le n), Nat.sub_zero] at hbp
  have hA_sto : A ∈ Matrix.rowStochastic ℝ ι := hpow_sto T
  have hA_pos : ∀ i : ι, 0 < A i s₀ := fun i ↦
    pow_pos_to_center_mono hM.1 hdiag (ht_fn i)
      ((Finset.le_sup (Finset.mem_univ i)).trans (Nat.le_succ _))
  let cMin : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i ↦ A i s₀
  have hcMin_pos : 0 < cMin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hA_pos i
  let δ : ℝ := min (1 / 2) cMin
  have hδ_pos : 0 < δ := lt_min (by norm_num) hcMin_pos
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_A : ∀ i : ι, δ ≤ A i s₀ := fun i ↦
    (min_le_right (1 / 2) cMin).trans (Finset.inf'_le (fun j ↦ A j s₀) (Finset.mem_univ i))
  have h1δ_pos : 0 < 1 - δ := by linarith
  have h1δ_lt : 1 - δ < 1 := by linarith
  let R : Matrix ι ι ℝ := Matrix.of fun i j ↦ (1 - δ)⁻¹ * (A i j - if j = s₀ then δ else 0)
  have hR_sto : R ∈ Matrix.rowStochastic ℝ ι := by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · simp only [R, Matrix.of_apply]
      refine mul_nonneg (inv_nonneg.mpr h1δ_pos.le) ?_
      by_cases hj : j = s₀
      · subst hj; simp only [↓reduceIte]; linarith [hδ_le_A i]
      · simp [hj, Matrix.nonneg_of_mem_rowStochastic hA_sto]
    · simp only [R, Matrix.of_apply, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Matrix.sum_row_of_mem_rowStochastic hA_sto i, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      exact inv_mul_cancel₀ h1δ_pos.ne'
  have hcontract_one : ∀ d : ι → ℝ, ∑ i, d i = 0 → vecL1 (d ᵥ* A) ≤ (1 - δ) * vecL1 d := by
    intro d hd
    have hdA : d ᵥ* A = (1 - δ) • (d ᵥ* R) := by
      ext j
      simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, R, Matrix.of_apply]
      have hsplit : ∀ i : ι, d i * A i j =
          (1 - δ) * (d i * ((1 - δ)⁻¹ * (A i j - if j = s₀ then δ else 0))) +
            d i * (if j = s₀ then δ else 0) := fun i ↦ by
        have hcancel : (1 - δ) * (1 - δ)⁻¹ = 1 := mul_inv_cancel₀ h1δ_pos.ne'
        calc d i * A i j = d i * ((1 - δ) * ((1 - δ)⁻¹ * (A i j - if j = s₀ then δ else 0)) +
                (if j = s₀ then δ else 0)) := by
              rw [← mul_assoc, hcancel, one_mul, sub_add_cancel]
          _ = _ := by ring
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hd, zero_mul,
        add_zero]
    rw [hdA, vecL1_smul h1δ_pos.le]
    exact mul_le_mul_of_nonneg_left (vecL1_vecMul_le_of_mem_rowStochastic hR_sto d) h1δ_pos.le
  have hcontract_pow : ∀ (q : ℕ) (d : ι → ℝ), ∑ i, d i = 0 →
      vecL1 (d ᵥ* (A ^ q)) ≤ (1 - δ) ^ q * vecL1 d := fun q ↦ by
    induction q with
    | zero => intro d _; simp
    | succ q ih =>
      intro d hd
      have hAq_sto : A ^ q ∈ Matrix.rowStochastic ℝ ι := by
        simpa [A, pow_mul] using hpow_sto (T * q)
      have hsum_q : ∑ i, (d ᵥ* (A ^ q)) i = 0 := by rw [sum_vecMul_of_mem_rowStochastic hAq_sto, hd]
      rw [pow_succ, ← Matrix.vecMul_vecMul, pow_succ']
      calc vecL1 ((d ᵥ* (A ^ q)) ᵥ* A) ≤ (1 - δ) * vecL1 (d ᵥ* (A ^ q)) := hcontract_one _ hsum_q
        _ ≤ (1 - δ) * ((1 - δ) ^ q * vecL1 d) := mul_le_mul_of_nonneg_left (ih d hd) h1δ_pos.le
        _ = (1 - δ) * (1 - δ) ^ q * vecL1 d := by ring
  have hcontract_nat : ∀ (n : ℕ) (d : ι → ℝ), ∑ i, d i = 0 →
      vecL1 (d ᵥ* (M ^ n)) ≤ (1 - δ) ^ (n / T) * vecL1 d := fun n d hd ↦ by
    have hdiv : M ^ n = (A ^ (n / T)) * (M ^ (n % T)) := by
      conv_lhs => rw [← Nat.div_add_mod n T]
      rw [pow_add, pow_mul]
    rw [hdiv, ← Matrix.vecMul_vecMul]
    exact (vecL1_vecMul_le_of_mem_rowStochastic (hpow_sto (n % T)) _).trans
      (hcontract_pow (n / T) d hd)
  obtain ⟨ψ, hψ⟩ := Matrix.exists_isAbsProbSeq (Q := fun _ ↦ M) (fun _ ↦ hM)
  have hψ10_zero : vecL1 (ψ 1 - ψ 0) ≤ 0 := by
    have hbound : ∀ q : ℕ, vecL1 (ψ 1 - ψ 0) ≤ (1 - δ) ^ q * 2 := fun q ↦ by
      let n := T * q
      have h0 : ψ n ᵥ* (M ^ n) = ψ 0 := by
        have hb := hψ.vecMul_backwardProd (Nat.zero_le n)
        rwa [Matrix.backwardProd_const M (Nat.zero_le n), Nat.sub_zero] at hb
      have h1 : ψ (n + 1) ᵥ* (M ^ n) = ψ 1 := by
        have hb := hψ.vecMul_backwardProd (by omega : 1 ≤ n + 1)
        rwa [Matrix.backwardProd_const M (by omega : 1 ≤ n + 1), Nat.add_sub_cancel] at hb
      have hdiff_eq : (ψ (n + 1) - ψ n) ᵥ* (M ^ n) = ψ 1 - ψ 0 := by rw [Matrix.sub_vecMul, h1, h0]
      have hsum_zero : ∑ i, (ψ (n + 1) - ψ n) i = 0 := by
        simp [Finset.sum_sub_distrib, (hψ.isProbDist (n + 1)).sum_eq_one,
          (hψ.isProbDist n).sum_eq_one]
      rw [← hdiff_eq]
      calc vecL1 ((ψ (n + 1) - ψ n) ᵥ* (M ^ n))
            ≤ (1 - δ) ^ (n / T) * vecL1 (ψ (n + 1) - ψ n) := hcontract_nat n _ hsum_zero
        _ = (1 - δ) ^ q * vecL1 (ψ (n + 1) - ψ n) := by rw [Nat.mul_div_right q hT_pos]
        _ ≤ (1 - δ) ^ q * 2 := mul_le_mul_of_nonneg_left
            (vecL1_sub_probDist_le_two (hψ.isProbDist (n + 1)) (hψ.isProbDist n))
            (pow_nonneg h1δ_pos.le q)
    have hlim : Tendsto (fun q : ℕ ↦ (1 - δ) ^ q * 2) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h1δ_pos.le h1δ_lt).mul_const (2 : ℝ)
    exact ge_of_tendsto hlim (Eventually.of_forall hbound)
  have hψ1_eq : ψ 1 = ψ 0 := funext fun j ↦
    sub_eq_zero.mp (abs_nonpos_iff.mp ((abs_le_vecL1 (ψ 1 - ψ 0) j).trans hψ10_zero))
  let π : ι → ℝ := ψ 0
  have hπ_prob : IsProbDist π := hψ.isProbDist 0
  have hπ_stat : π ᵥ* M = π := by have heq := hψ.vecMul_eq 0; rwa [hψ1_eq] at heq
  have hπ_pow : ∀ n : ℕ, π ᵥ* (M ^ n) = π := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hπ_stat]
  have hdiv_tendsto : Tendsto (fun n : ℕ ↦ n / T) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨T * b, fun n hn ↦ by
      calc b = (T * b) / T := (Nat.mul_div_right b hT_pos).symm
        _ ≤ n / T := Nat.div_le_div_right hn⟩
  have hgeom_div : Tendsto (fun n : ℕ ↦ (1 - δ) ^ (n / T) * 2) atTop (𝓝 0) := by
    simpa using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one h1δ_pos.le h1δ_lt).comp hdiv_tendsto).mul_const
        (2 : ℝ)
  have hpow_lim : Tendsto (fun n : ℕ ↦ M ^ n) atTop (𝓝 (Matrix.vecMulVec 1 π)) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    rw [Matrix.vecMulVec_apply, Pi.one_apply, one_mul, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom_div
    let d : ι → ℝ := Pi.single i 1 - π
    have hd_sum : ∑ k, d k = 0 := by simp [d, Finset.sum_sub_distrib, hπ_prob.sum_eq_one]
    have hd_entry : (d ᵥ* (M ^ n)) j = (M ^ n) i j - π j := by
      rw [Matrix.sub_vecMul, Pi.sub_apply, pi_single_one_vecMul, hπ_pow n]
    rw [Real.norm_eq_abs, ← hd_entry]
    calc |(d ᵥ* (M ^ n)) j| ≤ vecL1 (d ᵥ* (M ^ n)) := abs_le_vecL1 _ j
      _ ≤ (1 - δ) ^ (n / T) * vecL1 d := hcontract_nat n d hd_sum
      _ ≤ (1 - δ) ^ (n / T) * 2 := mul_le_mul_of_nonneg_left
          (vecL1_sub_probDist_le_two (isProbDist_pi_single i) hπ_prob)
          (pow_nonneg h1δ_pos.le (n / T))
  refine ⟨fun _ ↦ hM, fun t₀ ↦ ⟨π, hπ_prob, ?_⟩⟩
  have hsub : Tendsto (fun t : ℕ ↦ t - t₀) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + t₀, fun a ha ↦ by omega⟩
  have hev : (fun t : ℕ ↦ M ^ (t - t₀)) =ᶠ[atTop] fun t ↦ Matrix.backwardProd (fun _ ↦ M) t t₀ := by
    filter_upwards [eventually_ge_atTop t₀] with t ht
    exact (Matrix.backwardProd_const M ht).symm
  exact (hpow_lim.comp hsub).congr' hev

private theorem existsUnique_stationary_of_isErgodicChain_const {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M : Matrix ι ι ℝ} (herg : Matrix.IsErgodicChain (fun _ ↦ M)) :
    (IsProbDist (herg.limitVec 0) ∧ herg.limitVec 0 ᵥ* M = herg.limitVec 0) ∧
      ∀ π : ι → ℝ, IsProbDist π ∧ π ᵥ* M = π → π = herg.limitVec 0 := by
  have habs := herg.isAbsProbSeq_limitVec
  have hshift_abs : Matrix.IsAbsProbSeq (fun _ ↦ M) (fun t ↦ herg.limitVec (t + 1)) :=
    ⟨fun t ↦ habs.isProbDist (t + 1), fun t ↦ habs.vecMul_eq (t + 1)⟩
  have hshift_eq := congrFun (herg.eq_limitVec_of_isAbsProbSeq hshift_abs) 0
  have hstat : herg.limitVec 0 ᵥ* M = herg.limitVec 0 := by
    calc herg.limitVec 0 ᵥ* M = herg.limitVec 1 ᵥ* M := by rw [← hshift_eq]
      _ = herg.limitVec 0 := habs.vecMul_eq 0
  refine ⟨⟨herg.isProbDist_limitVec 0, hstat⟩, fun π ⟨hπ_prob, hπ_stat⟩ ↦ ?_⟩
  exact congrFun (herg.eq_limitVec_of_isAbsProbSeq ⟨fun _ ↦ hπ_prob, fun _ ↦ hπ_stat⟩) 0

/-- For $\alpha \in [0, 1)$, a probability distribution $a$, and hop and exit probabilities
$p_k, \beta_k \in (0, 1]$, the constant Markov chain generated by `transitionMatrix N α a p β` is
ergodic (`Matrix.IsErgodicChain`). -/
theorem isErgodicChain_transitionMatrix {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hα : α ∈ Set.Ico 0 1) (ha : IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ioc 0 1) (hβ : ∀ k, β k ∈ Set.Ioc 0 1) :
    Matrix.IsErgodicChain (fun _ ↦ transitionMatrix N α a p β) :=
  isErgodicChain_const_of_doeblin_center
    (transitionMatrix_mem_rowStochastic (Set.Ico_subset_Icc_self hα) ha
      (fun k ↦ Set.Ioc_subset_Icc_self (hp k)) (fun k ↦ Set.Ioc_subset_Icc_self (hβ k)))
    (transitionMatrix_empty_diag_pos hα ha
      (fun k ↦ Set.Ioc_subset_Icc_self (hp k)) (fun k ↦ Set.Ioc_subset_Icc_self (hβ k)))
    (exists_pow_pos_to_zero hα ha hp hβ)

/-- For $\alpha \in [0, 1)$, a probability distribution $a$, and hop and exit probabilities
$p_k, \beta_k \in (0, 1]$, system $S$ admits a unique stationary probability distribution on
`State N K`. -/
theorem existsUnique_stationaryDist {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hα : α ∈ Set.Ico 0 1) (ha : IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ioc 0 1) (hβ : ∀ k, β k ∈ Set.Ioc 0 1) :
    ∃! π : State N K → ℝ, IsProbDist π ∧ π ᵥ* transitionMatrix N α a p β = π := by
  have herg := isErgodicChain_transitionMatrix (N := N) hα ha hp hβ
  obtain ⟨hstat, huniq⟩ := existsUnique_stationary_of_isErgodicChain_const herg
  exact ⟨herg.limitVec 0, hstat, huniq⟩

private theorem stationaryDist_eq_limitVec {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hα : α ∈ Set.Ico 0 1) (ha : IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ioc 0 1) (hβ : ∀ k, β k ∈ Set.Ioc 0 1) :
    stationaryDist N α a p β =
      (isErgodicChain_transitionMatrix (N := N) hα ha hp hβ).limitVec 0 := by
  have herg := isErgodicChain_transitionMatrix (N := N) hα ha hp hβ
  obtain ⟨hstat, _⟩ := existsUnique_stationary_of_isErgodicChain_const herg
  exact (eq_stationaryDist_of_stationary (existsUnique_stationaryDist hα ha hp hβ)
    hstat.1 hstat.2).symm

/-- `stationaryDist N α a p β` is a probability distribution whenever $\alpha \in [0, 1)$, $a$ is a
probability distribution, and $p_k, \beta_k \in (0, 1]$. -/
theorem isProbDist_stationaryDist {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hα : α ∈ Set.Ico 0 1) (ha : IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ioc 0 1) (hβ : ∀ k, β k ∈ Set.Ioc 0 1) :
    IsProbDist (stationaryDist N α a p β) :=
  isProbDist_stationaryDist_of_existsUnique (existsUnique_stationaryDist hα ha hp hβ)

/-- `stationaryDist N α a p β` satisfies the left stationarity equation $\pi Q = \pi$ whenever
$\alpha \in [0, 1)$, $a$ is a probability distribution, and $p_k, \beta_k \in (0, 1]$. -/
theorem stationaryDist_vecMul {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hα : α ∈ Set.Ico 0 1) (ha : IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ioc 0 1) (hβ : ∀ k, β k ∈ Set.Ioc 0 1) :
    stationaryDist N α a p β ᵥ* transitionMatrix N α a p β = stationaryDist N α a p β :=
  stationaryDist_vecMul_of_existsUnique (existsUnique_stationaryDist hα ha hp hβ)

/-- `stationaryDist N α a p β` satisfies the off-diagonal linear balance equations
$\pi(x) \sum_{y \ne x} Q(x, y) = \sum_{y \ne x} \pi(y) Q(y, x)$ at every state $x$ whenever
$\alpha \in [0, 1)$, $a$ is a probability distribution, and $p_k, \beta_k \in (0, 1]$. -/
theorem stationaryDist_offDiag_balance {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hα : α ∈ Set.Ico 0 1) (ha : IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ioc 0 1) (hβ : ∀ k, β k ∈ Set.Ioc 0 1) (x : State N K) :
    stationaryDist N α a p β x *
        (∑ y ∈ Finset.univ.erase x, transitionMatrix N α a p β x y) =
      ∑ y ∈ Finset.univ.erase x,
        stationaryDist N α a p β y * transitionMatrix N α a p β y x :=
  (vecMul_transitionMatrix_eq_iff_offDiag ha.sum_eq_one (stationaryDist N α a p β)).mp
    (stationaryDist_vecMul hα ha hp hβ) x

/-- Ergodic convergence of $t$-step transition probabilities: for $\alpha \in [0, 1)$, $a$ a
probability distribution, and $p_k, \beta_k \in (0, 1]$, `(transitionMatrix N α a p β ^ t) x₀ x`
converges as $t \to \infty$ to `stationaryDist N α a p β x`, independently of the initial state
`x₀`. -/
theorem tendsto_pow_transitionMatrix_stationaryDist {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hα : α ∈ Set.Ico 0 1) (ha : IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ioc 0 1) (hβ : ∀ k, β k ∈ Set.Ioc 0 1) (x₀ x : State N K) :
    Tendsto (fun t : ℕ ↦ (transitionMatrix N α a p β ^ t) x₀ x) atTop
      (𝓝 (stationaryDist N α a p β x)) := by
  have herg := isErgodicChain_transitionMatrix (N := N) hα ha hp hβ
  rw [stationaryDist_eq_limitVec hα ha hp hβ]
  have hlim := herg.tendsto_backwardProd_apply 0 x₀ x
  have heq : (fun t : ℕ ↦ Matrix.backwardProd (fun _ ↦ transitionMatrix N α a p β) t 0 x₀ x) =
      fun t : ℕ ↦ (transitionMatrix N α a p β ^ t) x₀ x := by
    ext t; rw [Matrix.backwardProd_const _ (Nat.zero_le t), Nat.sub_zero]
  rwa [heq] at hlim

/-- From any initial probability distribution `μ₀` on `State N K`, the evolved time-$t$ marginal
`(μ₀ ᵥ* (transitionMatrix N α a p β ^ t)) x` converges as $t \to \infty$ to
`stationaryDist N α a p β x` whenever $\alpha \in [0, 1)$, $a$ is a probability distribution, and
$p_k, \beta_k \in (0, 1]$. -/
theorem tendsto_vecMul_pow_transitionMatrix_stationaryDist {N K : ℕ} {α : ℝ}
    {a p β : Fin K → ℝ} (hα : α ∈ Set.Ico 0 1) (ha : IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ioc 0 1) (hβ : ∀ k, β k ∈ Set.Ioc 0 1)
    {μ₀ : State N K → ℝ} (hμ₀ : IsProbDist μ₀) (x : State N K) :
    Tendsto (fun t : ℕ ↦ (μ₀ ᵥ* (transitionMatrix N α a p β ^ t)) x) atTop
      (𝓝 (stationaryDist N α a p β x)) := by
  have herg := isErgodicChain_transitionMatrix (N := N) hα ha hp hβ
  rw [stationaryDist_eq_limitVec hα ha hp hβ]
  have hlim := tendsto_pi_nhds.mp (herg.tendsto_seq_vecMul_backwardProd (fun _ ↦ hμ₀) 0) x
  have heq : (fun t : ℕ ↦ (μ₀ ᵥ* Matrix.backwardProd (fun _ ↦ transitionMatrix N α a p β) t 0) x) =
      fun t : ℕ ↦ (μ₀ ᵥ* (transitionMatrix N α a p β ^ t)) x := by
    ext t; rw [Matrix.backwardProd_const _ (Nat.zero_le t), Nat.sub_zero]
  rwa [heq] at hlim

/-- Measure-theoretic Markov kernel singleton convergence: the $t$-step kernel probability
`(((transitionKernel ...) ^ t) x₀ {x}).toReal` converges as $t \to \infty$ to
`stationaryDist N α a p β x`. -/
theorem tendsto_transitionKernel_pow_singleton {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hα : α ∈ Set.Ico 0 1) (ha : IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ioc 0 1) (hβ : ∀ k, β k ∈ Set.Ioc 0 1) (x₀ x : State N K) :
    Tendsto
      (fun t : ℕ ↦
        (((transitionKernel N α a p β (Set.Ico_subset_Icc_self hα) ha
          (fun k ↦ Set.Ioc_subset_Icc_self (hp k))
          (fun k ↦ Set.Ioc_subset_Icc_self (hβ k))) ^ t) x₀ {x}).toReal)
      atTop (𝓝 (stationaryDist N α a p β x)) := by
  simp_rw [toReal_transitionKernel_pow_apply_singleton]
  exact tendsto_pow_transitionMatrix_stationaryDist hα ha hp hβ x₀ x

/-- The probability measure associated to `stationaryDist N α a p β` is invariant under
`transitionKernel`. -/
theorem invariant_transitionKernel_stationaryDist {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hα : α ∈ Set.Ico 0 1) (ha : IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ioc 0 1) (hβ : ∀ k, β k ∈ Set.Ioc 0 1) :
    (transitionKernel N α a p β (Set.Ico_subset_Icc_self hα) ha
      (fun k ↦ Set.Ioc_subset_Icc_self (hp k))
      (fun k ↦ Set.Ioc_subset_Icc_self (hβ k))).Invariant
        (isProbDist_stationaryDist (N := N) hα ha hp hβ).toPMF.toMeasure := by
  rw [transitionKernel_def, Matrix.rowStochastic.invariant_toKernel_toMeasure_iff_vecMul]
  have hprob := isProbDist_stationaryDist (N := N) hα ha hp hβ
  have hstat := stationaryDist_vecMul (N := N) hα ha hp hβ
  refine funext fun y ↦ NNReal.coe_injective ?_
  have hpmf : ∀ z : State N K, ((hprob.toPMF z).toNNReal : ℝ) = stationaryDist N α a p β z :=
    fun z ↦ hprob.toReal_toPMF_apply z
  simp only [Matrix.vecMul, dotProduct, NNReal.coe_sum, NNReal.coe_mul, hpmf,
    coe_transitionMatrixNNReal_apply]
  exact congrFun hstat y

/-- In the interior parameter regime ($\alpha \in (0, 1)$, $a_k > 0$, $p_k, \beta_k \in (0, 1)$),
every configuration has strictly positive stationary probability
`0 < stationaryDist N α a p β x`. -/
theorem stationaryDist_pos {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hα : α ∈ Set.Ioo 0 1) (ha : IsProbDist a) (ha_pos : ∀ k, 0 < a k)
    (hp : ∀ k, p k ∈ Set.Ioo 0 1) (hβ : ∀ k, β k ∈ Set.Ioo 0 1) (x : State N K) :
    0 < stationaryDist N α a p β x := by
  have hsto := transitionMatrix_mem_rowStochastic (N := N) (Set.Ioo_subset_Icc_self hα) ha
    (fun k ↦ Set.Ioo_subset_Icc_self (hp k)) (fun k ↦ Set.Ioo_subset_Icc_self (hβ k))
  have hirr := isIrreducible_transitionMatrix (N := N) hα ha ha_pos hp hβ
  obtain ⟨π₀, ⟨hπ₀_pos, hπ₀_sum, hπ₀_stat⟩, _⟩ :=
    Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic hsto hirr
  have hπ₀_prob : IsProbDist π₀ := isProbDist_iff.mpr ⟨fun z ↦ (hπ₀_pos z).le, hπ₀_sum⟩
  have heq := eq_stationaryDist_of_stationary
    (existsUnique_stationaryDist (Set.Ioo_subset_Ico_self hα) ha
      (fun k ↦ Set.Ioo_subset_Ioc_self (hp k)) (fun k ↦ Set.Ioo_subset_Ioc_self (hβ k)))
    hπ₀_prob hπ₀_stat
  rw [← heq]; exact hπ₀_pos x

/-- Bundled interior ergodic theorem for system $S$: when $\alpha \in (0, 1)$, $a$ is a strictly
positive probability distribution, and $p_k, \beta_k \in (0, 1)$, `transitionMatrix` is irreducible
and primitive, `stationaryDist` is a strictly positive stationary probability distribution, and all
rows of `transitionMatrix ^ t` converge entrywise to `stationaryDist`. -/
theorem theorem1_ergodic_interior {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hα : α ∈ Set.Ioo 0 1) (ha : IsProbDist a) (ha_pos : ∀ k, 0 < a k)
    (hp : ∀ k, p k ∈ Set.Ioo 0 1) (hβ : ∀ k, β k ∈ Set.Ioo 0 1) :
    (transitionMatrix N α a p β).IsIrreducible ∧
      (transitionMatrix N α a p β).IsPrimitive ∧
      IsProbDist (stationaryDist N α a p β) ∧
      (∀ x : State N K, 0 < stationaryDist N α a p β x) ∧
      stationaryDist N α a p β ᵥ* transitionMatrix N α a p β = stationaryDist N α a p β ∧
      ∀ x₀ x : State N K,
        Tendsto (fun t : ℕ ↦ (transitionMatrix N α a p β ^ t) x₀ x) atTop
          (𝓝 (stationaryDist N α a p β x)) :=
  ⟨isIrreducible_transitionMatrix hα ha ha_pos hp hβ,
   isPrimitive_transitionMatrix hα ha ha_pos hp hβ,
   isProbDist_stationaryDist (Set.Ioo_subset_Ico_self hα) ha
     (fun k ↦ Set.Ioo_subset_Ioc_self (hp k)) (fun k ↦ Set.Ioo_subset_Ioc_self (hβ k)),
   stationaryDist_pos hα ha ha_pos hp hβ,
   stationaryDist_vecMul (Set.Ioo_subset_Ico_self hα) ha
     (fun k ↦ Set.Ioo_subset_Ioc_self (hp k)) (fun k ↦ Set.Ioo_subset_Ioc_self (hβ k)),
   tendsto_pow_transitionMatrix_stationaryDist (Set.Ioo_subset_Ico_self hα) ha
     (fun k ↦ Set.Ioo_subset_Ioc_self (hp k)) (fun k ↦ Set.Ioo_subset_Ioc_self (hβ k))⟩

/-! ### 4. Ergodicity and Stationary Distribution of the Auxiliary Single-Type System -/

/-- For $\alpha \in [0, 1)$, a probability distribution $a$, and $p_k, \beta_k \in (0, 1]$, the
auxiliary single-type transition matrix `auxTransitionMatrix N α a p β` generates an ergodic
constant stochastic chain on `State N 1`. -/
theorem isErgodicChain_auxTransitionMatrix {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hα : α ∈ Set.Ico 0 1) (ha : IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ioc 0 1) (hβ : ∀ k, β k ∈ Set.Ioc 0 1) :
    Matrix.IsErgodicChain (fun _ ↦ auxTransitionMatrix N α a p β) := by
  rw [auxTransitionMatrix_def, singleTypeMatrix_def]
  exact isErgodicChain_transitionMatrix hα isProbDist_const_one
    (fun _ ↦ harmonicRate_mem_Ioc ha hp) (fun _ ↦ harmonicRate_mem_Ioc ha hβ)

/-- For $\alpha \in [0, 1)$, a probability distribution $a$, and $p_k, \beta_k \in (0, 1]$, the
auxiliary single-type system $S^*$ admits a unique stationary probability distribution on
`State N 1`. -/
theorem existsUnique_auxStationaryDist {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hα : α ∈ Set.Ico 0 1) (ha : IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ioc 0 1) (hβ : ∀ k, β k ∈ Set.Ioc 0 1) :
    ∃! π : State N 1 → ℝ, IsProbDist π ∧ π ᵥ* auxTransitionMatrix N α a p β = π := by
  rw [auxTransitionMatrix_def, singleTypeMatrix_def]
  exact existsUnique_stationaryDist hα isProbDist_const_one
    (fun _ ↦ harmonicRate_mem_Ioc ha hp) (fun _ ↦ harmonicRate_mem_Ioc ha hβ)

/-- `auxStationaryDist N α a p β` is a probability distribution on `State N 1` whenever
$\alpha \in [0, 1)$, $a$ is a probability distribution, and $p_k, \beta_k \in (0, 1]$. -/
theorem isProbDist_auxStationaryDist {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hα : α ∈ Set.Ico 0 1) (ha : IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ioc 0 1) (hβ : ∀ k, β k ∈ Set.Ioc 0 1) :
    IsProbDist (auxStationaryDist N α a p β) := by
  rw [auxStationaryDist_def]
  exact isProbDist_stationaryDist hα isProbDist_const_one
    (fun _ ↦ harmonicRate_mem_Ioc ha hp) (fun _ ↦ harmonicRate_mem_Ioc ha hβ)

/-- `auxStationaryDist N α a p β` satisfies the left stationarity equation
$\pi^* Q^* = \pi^*$ whenever $\alpha \in [0, 1)$, $a$ is a probability distribution, and
$p_k, \beta_k \in (0, 1]$. -/
theorem auxStationaryDist_vecMul {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hα : α ∈ Set.Ico 0 1) (ha : IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ioc 0 1) (hβ : ∀ k, β k ∈ Set.Ioc 0 1) :
    auxStationaryDist N α a p β ᵥ* auxTransitionMatrix N α a p β =
      auxStationaryDist N α a p β := by
  rw [auxStationaryDist_def, auxTransitionMatrix_def, singleTypeMatrix_def]
  exact stationaryDist_vecMul hα isProbDist_const_one
    (fun _ ↦ harmonicRate_mem_Ioc ha hp) (fun _ ↦ harmonicRate_mem_Ioc ha hβ)

/-- Entrywise convergence of `(auxTransitionMatrix N α a p β ^ t) x₀ x` to
`auxStationaryDist N α a p β x` as $t \to \infty$ whenever $\alpha \in [0, 1)$, $a$ is a
probability distribution, and $p_k, \beta_k \in (0, 1]$. -/
theorem tendsto_pow_auxTransitionMatrix {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hα : α ∈ Set.Ico 0 1) (ha : IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ioc 0 1) (hβ : ∀ k, β k ∈ Set.Ioc 0 1) (x₀ x : State N 1) :
    Tendsto (fun t : ℕ ↦ (auxTransitionMatrix N α a p β ^ t) x₀ x) atTop
      (𝓝 (auxStationaryDist N α a p β x)) := by
  rw [auxTransitionMatrix_def, singleTypeMatrix_def, auxStationaryDist_def]
  exact tendsto_pow_transitionMatrix_stationaryDist hα isProbDist_const_one
    (fun _ ↦ harmonicRate_mem_Ioc ha hp) (fun _ ↦ harmonicRate_mem_Ioc ha hβ) x₀ x

/-- In the interior regime ($\alpha \in (0, 1)$, $a$ a probability distribution, and
$p_k, \beta_k \in (0, 1)$), every auxiliary configuration has strictly positive stationary
probability `0 < auxStationaryDist N α a p β x`. -/
theorem auxStationaryDist_pos {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hα : α ∈ Set.Ioo 0 1) (ha : IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ioo 0 1) (hβ : ∀ k, β k ∈ Set.Ioo 0 1) (x : State N 1) :
    0 < auxStationaryDist N α a p β x := by
  rw [auxStationaryDist_def]
  exact stationaryDist_pos hα isProbDist_const_one (fun _ ↦ zero_lt_one)
    (fun _ ↦ harmonicRate_mem_Ioo ha hp) (fun _ ↦ harmonicRate_mem_Ioo ha hβ) x

/-! ### 5. Two-Cell Boundary Sharpness Counterexamples -/

private theorem eq_pi_single_of_mem_rowStochastic_of_one_le {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M ∈ Matrix.rowStochastic ℝ ι) {x y₀ : ι}
    (h1 : 1 ≤ M x y₀) : M x = Pi.single y₀ 1 := by
  have hnn : ∀ y, 0 ≤ M x y := fun y ↦ Matrix.nonneg_of_mem_rowStochastic hM
  have hsum := Matrix.sum_row_of_mem_rowStochastic hM x
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y₀)] at hsum
  have herase_nn : 0 ≤ ∑ y ∈ Finset.univ.erase y₀, M x y := Finset.sum_nonneg fun y _ ↦ hnn y
  have hy0_eq : M x y₀ = 1 := by linarith
  have herase_eq : ∑ y ∈ Finset.univ.erase y₀, M x y = 0 := by linarith
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hnn y).mp herase_eq
  ext y
  by_cases hy : y = y₀
  · subst hy; simp [hy0_eq]
  · simp [hy, hall_zero y (Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩)]

private theorem eq_half_pair_of_mem_rowStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M ∈ Matrix.rowStochastic ℝ ι) {x y₁ y₂ : ι}
    (hne : y₁ ≠ y₂) (hy₁ : 1 / 2 ≤ M x y₁) (hy₂ : 1 / 2 ≤ M x y₂) :
    M x = (1 / 2 : ℝ) • Pi.single y₁ 1 + (1 / 2 : ℝ) • Pi.single y₂ 1 := by
  have hnn : ∀ y, 0 ≤ M x y := fun y ↦ Matrix.nonneg_of_mem_rowStochastic hM
  have hsum := Matrix.sum_row_of_mem_rowStochastic hM x
  let s : Finset ι := {y₁, y₂}
  have hs_sum : ∑ y ∈ s, M x y = M x y₁ + M x y₂ := Finset.sum_pair hne
  have hsplit := Finset.sum_sdiff (s₁ := s) (s₂ := Finset.univ) (Finset.subset_univ s)
    (f := fun y ↦ M x y)
  have hrest_nn : 0 ≤ ∑ y ∈ Finset.univ \ s, M x y := Finset.sum_nonneg fun y _ ↦ hnn y
  have hy₁_eq : M x y₁ = 1 / 2 := by linarith
  have hy₂_eq : M x y₂ = 1 / 2 := by linarith
  have hrest_eq : ∑ y ∈ Finset.univ \ s, M x y = 0 := by linarith
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hnn y).mp hrest_eq
  ext y
  by_cases h1 : y = y₁
  · subst h1; simp [hy₁_eq, Pi.single_eq_of_ne hne]
  · by_cases h2 : y = y₂
    · subst h2; simp [hy₂_eq, Pi.single_eq_of_ne hne.symm]
    · have hmem : y ∈ Finset.univ \ s := by simp [s, h1, h2]
      simp [h1, h2, hall_zero y hmem]

private theorem isProbDist_half_fin2 : IsProbDist (![1 / 2, 1 / 2] : Fin 2 → ℝ) := by
  rw [isProbDist_iff]
  exact ⟨fun k ↦ by fin_cases k <;> norm_num, by norm_num [Fin.sum_univ_two]⟩

private theorem all_one_row_vacant0 {x : State 2 2} (hx0 : x 0 = 0)
    (ext : Bool) (hext : exitWeight (![1, 1] : Fin 2 → ℝ) x ext = 1) :
    transitionMatrix 2 1 (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![1, 1] ![1, 1] x =
      (1 / 2 : ℝ) • Pi.single (![1, 0] : State 2 2) 1 +
        (1 / 2 : ℝ) • Pi.single (![2, 0] : State 2 2) 1 := by
  let a : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let r1 : Fin 2 → ℝ := ![1, 1]
  have ha : IsProbDist a := isProbDist_half_fin2
  have hr1 : ∀ k, r1 k ∈ Set.Icc 0 1 := fun k ↦ by fin_cases k <;> exact ⟨zero_le_one, le_rfl⟩
  have hQ_sto := transitionMatrix_mem_rowStochastic (N := 2) ⟨zero_le_one, le_rfl⟩ ha hr1 hr1
  have hs_ne : (![1, 0] : State 2 2) ≠ ![2, 0] := fun h ↦ by
    have h0 := congrFun h 0; revert h0; decide
  have hhop : hopWeight r1 x 0 false = 1 := by
    have h1_idx : (⟨(0 : Fin 1).1 + 1, by omega⟩ : Fin 2) = 1 := rfl
    have h0_idx : (⟨(0 : Fin 1).1, by omega⟩ : Fin 2) = 0 := rfl
    rw [hopWeight_def, h1_idx, h0_idx]
    by_cases hx1 : x 1 = 0 <;> simp [hx1, hx0]
  have hstep : ∀ k : Fin 2, nextState x (k.succ, fun _ ↦ false, ext) = ![k.succ, 0] ∧
      choiceWeight 1 a r1 r1 x (k.succ, fun _ ↦ false, ext) = 1 / 2 := fun k ↦ by
    refine ⟨funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩), ?_⟩
    · simpa using nextState_apply_of_vacant_zero _ rfl hx0
    · by_cases hx1 : x 1 = 0
      · rw [nextState_apply_of_vacant_pos _ (by decide) hx1]; simp
      · rw [nextState_apply_of_occupied_last _ rfl hx1]
        have hext_true : ext = true := by
          by_contra hf
          have hfalse : ext = false := by revert hf; cases ext <;> simp
          obtain ⟨k', hk'⟩ := Fin.eq_succ_of_ne_zero hx1
          rw [hfalse, exitWeight_def] at hext
          have hlast : (⟨2 - 1, by omega⟩ : Fin 2) = 1 := rfl
          simp only [Nat.ofNat_pos, ↓reduceDIte, hlast, hk', Fin.cases_succ,
            Bool.false_eq_true, ↓reduceIte] at hext
          fin_cases k' <;> norm_num at hext
        simp [hext_true]
    · rw [choiceWeight_def, Fin.prod_univ_one,
        arrivalWeight_succ_of_vacant 1 a (by decide) hx0 k, hhop, hext]
      fin_cases k <;> norm_num [a]
  refine eq_half_pair_of_mem_rowStochastic hQ_sto hs_ne ?_ ?_
  · exact (hstep 0).2.symm.le.trans
      (choiceWeight_le_transitionMatrix ⟨zero_le_one, le_rfl⟩ ha.nonneg hr1 hr1 (hstep 0).1)
  · exact (hstep 1).2.symm.le.trans
      (choiceWeight_le_transitionMatrix ⟨zero_le_one, le_rfl⟩ ha.nonneg hr1 hr1 (hstep 1).1)

private theorem all_one_row_occ0 (k : Fin 2) :
    transitionMatrix 2 1 (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![1, 1] ![1, 1] ![k.succ, 0] =
      Pi.single (![0, k.succ] : State 2 2) 1 := by
  let a : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let r1 : Fin 2 → ℝ := ![1, 1]
  have ha : IsProbDist a := isProbDist_half_fin2
  have hr1 : ∀ k', r1 k' ∈ Set.Icc 0 1 := fun k' ↦ by fin_cases k' <;> exact ⟨zero_le_one, le_rfl⟩
  have hQ_sto := transitionMatrix_mem_rowStochastic (N := 2) ⟨zero_le_one, le_rfl⟩ ha hr1 hr1
  refine eq_pi_single_of_mem_rowStochastic_of_one_le hQ_sto ?_
  have hc : nextState (![k.succ, 0] : State 2 2) (0, fun _ ↦ true, false) = ![0, k.succ] := by
    funext j; fin_cases j <;> fin_cases k <;> rfl
  have hw : choiceWeight 1 a r1 r1 ![k.succ, 0] (0, fun _ ↦ true, false) = 1 := by
    have harr : arrivalWeight 1 a (![k.succ, 0] : State 2 2) 0 = 1 := by
      rw [arrivalWeight_of_occupied 1 a (by decide) (by simp [Fin.succ_ne_zero]) 0]; rfl
    have hhop : hopWeight r1 (![k.succ, 0] : State 2 2) 0 true = 1 := by
      have h1_idx : (⟨(0 : Fin 1).1 + 1, by omega⟩ : Fin 2) = 1 := rfl
      have h0_idx : (⟨(0 : Fin 1).1, by omega⟩ : Fin 2) = 0 := rfl
      rw [hopWeight_def, h1_idx, h0_idx]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, ↓reduceIte, Fin.cases_succ]
      fin_cases k <;> norm_num [r1]
    have hext : exitWeight r1 (![k.succ, 0] : State 2 2) false = 1 := by
      rw [exitWeight_def]; simp
    rw [choiceWeight_def, Fin.prod_univ_one, harr, hhop, hext, mul_one, mul_one]
  exact hw.symm.le.trans
    (choiceWeight_le_transitionMatrix ⟨zero_le_one, le_rfl⟩ ha.nonneg hr1 hr1 hc)

/-- Parameter-validity check for the two-cell deterministic boundary witness: $a = (1/2, 1/2)$ is a
strictly positive probability distribution on `Fin 2`, all rates $\alpha = 1$, $p_k = 1$,
$\beta_k = 1$ lie in $(0, 1]$, and both harmonic-mean rates $p^*$ and $\beta^*$ equal $1$. -/
theorem all_one_twoCell_parameters :
    (1 : ℝ) ∈ Set.Ioc 0 1 ∧
      IsProbDist (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∧
      (∀ k : Fin 2, 0 < (![1 / 2, 1 / 2] : Fin 2 → ℝ) k) ∧
      (∀ k : Fin 2, (![1, 1] : Fin 2 → ℝ) k ∈ Set.Ioc 0 1) ∧
      harmonicRate (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![1, 1] = 1 := by
  refine ⟨⟨zero_lt_one, le_rfl⟩, isProbDist_half_fin2, fun k ↦ by fin_cases k <;> norm_num,
    fun k ↦ by fin_cases k <;> exact ⟨zero_lt_one, le_rfl⟩, ?_⟩
  rw [harmonicRate_def, Fin.sum_univ_two]; norm_num

/-- Boundary counterexample at $N = 2, K = 2$, $\alpha = 1$, $a = (1/2, 1/2)$, $p = (1, 1)$,
$\beta = (1, 1)$: despite all model rates being strictly positive in $(0, 1]$, the transition matrix
is periodic of period $2$, so neither ergodicity (`Matrix.IsErgodicChain`) nor convergence of the
$t$-step transition probability $(Q^t)_{(0,0),(1,0)}$ holds. -/
theorem not_isErgodicChain_all_one_twoCell :
    ¬ Matrix.IsErgodicChain
        (fun _ ↦ transitionMatrix 2 1 (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![1, 1] ![1, 1]) ∧
      ¬ ∃ L : ℝ, Tendsto
        (fun t : ℕ ↦ (transitionMatrix 2 1 (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![1, 1] ![1, 1] ^ t)
          ![0, 0] ![1, 0])
        atTop (𝓝 L) := by
  let Q : Matrix (State 2 2) (State 2 2) ℝ :=
    transitionMatrix 2 1 (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![1, 1] ![1, 1]
  have hs_ne : (![1, 0] : State 2 2) ≠ ![2, 0] := fun h ↦ by
    have h0 := congrFun h 0; revert h0; decide
  let u₁ : State 2 2 → ℝ :=
    (1 / 2 : ℝ) • Pi.single (![1, 0] : State 2 2) 1 +
      (1 / 2 : ℝ) • Pi.single (![2, 0] : State 2 2) 1
  let u₂ : State 2 2 → ℝ :=
    (1 / 2 : ℝ) • Pi.single (![0, 1] : State 2 2) 1 +
      (1 / 2 : ℝ) • Pi.single (![0, 2] : State 2 2) 1
  have hrow_00 : Q ![0, 0] = u₁ := all_one_row_vacant0 rfl false (by rw [exitWeight_def]; simp)
  have hrow_01 : Q ![0, 1] = u₁ := all_one_row_vacant0 rfl true (by
    rw [exitWeight_def]
    have hlast : (![(0 : Fin 3), 1] : State 2 2) ⟨2 - 1, by omega⟩ = Fin.succ (0 : Fin 2) := rfl
    simp only [Nat.ofNat_pos, ↓reduceDIte, hlast, Fin.cases_succ, ↓reduceIte]; norm_num)
  have hrow_02 : Q ![0, 2] = u₁ := all_one_row_vacant0 rfl true (by
    rw [exitWeight_def]
    have hlast : (![(0 : Fin 3), 2] : State 2 2) ⟨2 - 1, by omega⟩ = Fin.succ (1 : Fin 2) := rfl
    simp only [Nat.ofNat_pos, ↓reduceDIte, hlast, Fin.cases_succ, ↓reduceIte]; norm_num)
  have hrow_10 : Q ![1, 0] = Pi.single (![0, 1] : State 2 2) 1 := all_one_row_occ0 0
  have hrow_20 : Q ![2, 0] = Pi.single (![0, 2] : State 2 2) 1 := all_one_row_occ0 1
  have hu₁_step : u₁ ᵥ* Q = u₂ := by
    simp only [u₁, Matrix.add_vecMul, Matrix.smul_vecMul, pi_single_one_vecMul, hrow_10, hrow_20,
      u₂]
  have hu₂_step : u₂ ᵥ* Q = u₁ := by
    ext y
    simp only [u₂, Matrix.add_vecMul, Matrix.smul_vecMul, pi_single_one_vecMul, hrow_01, hrow_02,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hcycle : ∀ m : ℕ,
      Pi.single (![0, 0] : State 2 2) (1 : ℝ) ᵥ* (Q ^ (2 * m + 1)) = u₁ ∧
        Pi.single (![0, 0] : State 2 2) (1 : ℝ) ᵥ* (Q ^ (2 * m + 2)) = u₂ := fun m ↦ by
    induction m with
    | zero =>
      refine ⟨by rw [Nat.mul_zero, zero_add, pow_one, pi_single_one_vecMul]; exact hrow_00, ?_⟩
      rw [show (2 * 0 + 2 : ℕ) = 1 + 1 by rfl, pow_add, pow_one, ← Matrix.vecMul_vecMul,
        pi_single_one_vecMul, hrow_00, hu₁_step]
    | succ m ih =>
      have hodd : Pi.single (![0, 0] : State 2 2) (1 : ℝ) ᵥ* (Q ^ (2 * (m + 1) + 1)) = u₁ := by
        rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega, pow_succ, ← Matrix.vecMul_vecMul,
          ih.2, hu₂_step]
      refine ⟨hodd, ?_⟩
      rw [show 2 * (m + 1) + 2 = (2 * (m + 1) + 1) + 1 by omega, pow_succ, ← Matrix.vecMul_vecMul,
        hodd, hu₁_step]
  have hnot_lim : ¬ ∃ L : ℝ, Tendsto (fun t : ℕ ↦ (Q ^ t) ![0, 0] ![1, 0]) atTop (𝓝 L) := by
    rintro ⟨L, hL⟩
    have hodd_val : ∀ m : ℕ, (Q ^ (2 * m + 1)) ![0, 0] ![1, 0] = 1 / 2 := fun m ↦ by
      have h := congrFun (hcycle m).1 ![1, 0]
      rw [pi_single_one_vecMul] at h
      simpa [u₁, Pi.single_eq_of_ne hs_ne] using h
    have heven_val : ∀ m : ℕ, (Q ^ (2 * m + 2)) ![0, 0] ![1, 0] = 0 := fun m ↦ by
      have h := congrFun (hcycle m).2 ![1, 0]
      rw [pi_single_one_vecMul] at h
      have hne01 : (![1, 0] : State 2 2) ≠ ![0, 1] := fun hc ↦ by
        have h0 := congrFun hc 0; revert h0; decide
      have hne02 : (![1, 0] : State 2 2) ≠ ![0, 2] := fun hc ↦ by
        have h0 := congrFun hc 0; revert h0; decide
      simpa [u₂, Pi.single_eq_of_ne hne01, Pi.single_eq_of_ne hne02] using h
    have h1 := hL.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m (_ : b ≤ m) ↦ by omega⟩ :
      Tendsto (fun m : ℕ ↦ 2 * m + 1) atTop atTop)
    have h2 := hL.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m (_ : b ≤ m) ↦ by omega⟩ :
      Tendsto (fun m : ℕ ↦ 2 * m + 2) atTop atTop)
    simp only [Function.comp_def, hodd_val] at h1
    simp only [Function.comp_def, heven_val] at h2
    have hL_half := tendsto_nhds_unique h1 tendsto_const_nhds
    have hL_zero := tendsto_nhds_unique h2 tendsto_const_nhds
    linarith
  refine ⟨fun herg ↦ hnot_lim ⟨herg.limitVec 0 ![1, 0], ?_⟩, hnot_lim⟩
  have hbp := herg.tendsto_backwardProd_apply 0 ![0, 0] ![1, 0]
  have heq : (fun t : ℕ ↦ Matrix.backwardProd (fun _ ↦ Q) t 0 ![0, 0] ![1, 0]) =
      fun t : ℕ ↦ (Q ^ t) ![0, 0] ![1, 0] := by
    ext t; rw [Matrix.backwardProd_const _ (Nat.zero_le t), Nat.sub_zero]
  rwa [heq] at hbp

/-- Boundary counterexample at $N = 2, K = 2$, $\alpha = 1/2$, $a = (1/2, 1/2)$, $p = (1/2, 1/2)$,
$\beta = (1, 1)$: every incoming transition probability into state $(1, 1)$ is zero, so
`transitionMatrix` is not irreducible even though the chain is ergodic under
`isErgodicChain_transitionMatrix`. -/
theorem not_isIrreducible_exit_one_twoCell :
    (∀ x : State 2 2,
      transitionMatrix 2 (1 / 2) (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![1 / 2, 1 / 2] ![1, 1]
        x ![1, 1] = 0) ∧
    ¬ (transitionMatrix 2 (1 / 2) (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![1 / 2, 1 / 2]
      ![1, 1]).IsIrreducible := by
  have hcol_zero : ∀ x : State 2 2,
      transitionMatrix 2 (1 / 2) (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![1 / 2, 1 / 2] ![1, 1]
        x ![1, 1] = 0 := fun x ↦ by
    rw [transitionMatrix_apply]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    split_ifs with hns
    · have hns0 : nextState x c 0 = 1 := by simpa using congrFun hns 0
      have hns1 : nextState x c 1 = 1 := by simpa using congrFun hns 1
      by_cases hx1 : x 1 = 0
      · rw [nextState_apply_of_vacant_pos c (by decide) hx1] at hns1
        have hb0 : (⟨(1 : Fin 2).1 - 1, by omega⟩ : Fin 1) = 0 := rfl
        have hj0 : (⟨(1 : Fin 2).1 - 1, by omega⟩ : Fin 2) = 0 := rfl
        rw [hb0, hj0] at hns1
        have hhop_true : c.2.1 0 = true := by by_contra hh; simp [hh] at hns1
        have hx0_ne : x 0 ≠ 0 := fun hx0 ↦ by simp [hhop_true, hx0] at hns1
        rw [nextState_apply_of_occupied_lt c (by decide) hx0_ne] at hns0
        have h1_eq : (⟨(0 : Fin 2).1 + 1, by decide⟩ : Fin 2) = 1 := rfl
        have hb0_eq : (⟨(0 : Fin 2).1, by omega⟩ : Fin 1) = 0 := rfl
        rw [h1_eq, hb0_eq] at hns0
        simp only [hx1, hhop_true, and_self, ↓reduceIte] at hns0
        exact absurd hns0 (by decide)
      · rw [nextState_apply_of_occupied_last c rfl hx1] at hns1
        have hext_false : c.2.2 = false := by
          cases hc2 : c.2.2
          · rfl
          · rw [hc2] at hns1; simp at hns1
        obtain ⟨k, hxk⟩ := Fin.eq_succ_of_ne_zero hx1
        have hexit0 : exitWeight (![1, 1] : Fin 2 → ℝ) x c.2.2 = 0 := by
          rw [hext_false, exitWeight_def]
          have hlast : (⟨2 - 1, by omega⟩ : Fin 2) = 1 := rfl
          simp only [Nat.ofNat_pos, ↓reduceDIte, hlast, hxk, Fin.cases_succ,
            Bool.false_eq_true, ↓reduceIte]
          fin_cases k <;> norm_num
        rw [choiceWeight_def, hexit0, mul_zero]
    · rfl
  refine ⟨hcol_zero, fun hirr ↦ ?_⟩
  obtain ⟨m, hm_ge, hm_pos⟩ := hirr.hasAccess (![0, 0] : State 2 2) ![1, 1]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm_ge
  rw [pow_succ, Matrix.mul_apply] at hm_pos
  simp only [hcol_zero, mul_zero, Finset.sum_const_zero] at hm_pos
  exact lt_irrefl 0 hm_pos

/-- Although `transitionMatrix` at $N = 2, K = 2, \alpha = 1/2, p = (1/2, 1/2), \beta = (1, 1)$ is
reducible (`not_isIrreducible_exit_one_twoCell`), it remains ergodic with zero stationary mass at
$(1, 1)$. -/
theorem isErgodicChain_exit_one_twoCell :
    Matrix.IsErgodicChain
      (fun _ ↦ transitionMatrix 2 (1 / 2) (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![1 / 2, 1 / 2] ![1, 1]) ∧
    stationaryDist 2 (1 / 2) (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![1 / 2, 1 / 2] ![1, 1] ![1, 1] = 0 := by
  have hα : (1 / 2 : ℝ) ∈ Set.Ico 0 1 := by constructor <;> norm_num
  have hp : ∀ k : Fin 2, (![1 / 2, 1 / 2] : Fin 2 → ℝ) k ∈ Set.Ioc 0 1 := fun k ↦ by
    fin_cases k <;> constructor <;> norm_num
  have hβ : ∀ k : Fin 2, (![1, 1] : Fin 2 → ℝ) k ∈ Set.Ioc 0 1 := fun k ↦ by
    fin_cases k <;> exact ⟨zero_lt_one, le_rfl⟩
  refine ⟨isErgodicChain_transitionMatrix hα isProbDist_half_fin2 hp hβ, ?_⟩
  have hstat := congrFun (stationaryDist_vecMul (N := 2) hα isProbDist_half_fin2 hp hβ) ![1, 1]
  simp only [Matrix.vecMul, dotProduct, not_isIrreducible_exit_one_twoCell.1, mul_zero,
    Finset.sum_const_zero] at hstat
  exact hstat.symm

/-- At $\alpha = 0$, $p = (0, 0)$, $\beta = (0, 0)$, the two-cell transition matrix equals the
identity matrix `1`. -/
theorem transitionMatrix_zero_rates_twoCell :
    transitionMatrix 2 0 (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![0, 0] ![0, 0] = 1 := by
  have ha := isProbDist_half_fin2
  have hr0 : ∀ k : Fin 2, (![0, 0] : Fin 2 → ℝ) k ∈ Set.Icc 0 1 := fun k ↦ by
    fin_cases k <;> exact ⟨le_rfl, zero_le_one⟩
  have hsto := transitionMatrix_mem_rowStochastic (N := 2) ⟨le_rfl, zero_le_one⟩ ha hr0 hr0
  have hrow : ∀ x : State 2 2,
      transitionMatrix 2 0 (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![0, 0] ![0, 0] x = Pi.single x 1 := by
    intro x
    refine eq_pi_single_of_mem_rowStochastic_of_one_le hsto ?_
    have hw : choiceWeight 0 (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![0, 0] ![0, 0] x
        (idleChoice 2 2) = 1 := by
      rw [choiceWeight_def, idleChoice_fst, idleChoice_ext, Fin.prod_univ_one, idleChoice_hop]
      have harr : arrivalWeight 0 (![1 / 2, 1 / 2] : Fin 2 → ℝ) x 0 = 1 := by
        by_cases hx0 : x 0 = 0
        · rw [arrivalWeight_zero_of_vacant 0 _ (by decide) hx0, sub_zero]
        · rw [arrivalWeight_of_occupied 0 _ (by decide) hx0 0]; rfl
      have hhop : hopWeight (![0, 0] : Fin 2 → ℝ) x 0 false = 1 := by
        have h1_idx : (⟨(0 : Fin 1).1 + 1, by omega⟩ : Fin 2) = 1 := rfl
        have h0_idx : (⟨(0 : Fin 1).1, by omega⟩ : Fin 2) = 0 := rfl
        rw [hopWeight_def, h1_idx, h0_idx]
        by_cases hx1 : x 1 = 0
        · simp only [hx1, ↓reduceIte, Bool.false_eq_true]
          rcases Fin.eq_zero_or_eq_succ (x 0) with h0 | ⟨k, hk⟩
          · rw [h0]; rfl
          · rw [hk, Fin.cases_succ]; fin_cases k <;> norm_num
        · simp [hx1]
      have hext : exitWeight (![0, 0] : Fin 2 → ℝ) x false = 1 := by
        have hlast : (⟨2 - 1, by omega⟩ : Fin 2) = 1 := rfl
        rw [exitWeight_def]
        simp only [Nat.ofNat_pos, ↓reduceDIte, hlast, Bool.false_eq_true, ↓reduceIte]
        rcases Fin.eq_zero_or_eq_succ (x 1) with h0 | ⟨k, hk⟩
        · rw [h0]; rfl
        · rw [hk, Fin.cases_succ]; fin_cases k <;> norm_num
      rw [harr, hhop, hext, mul_one, mul_one]
    exact hw.symm.le.trans (choiceWeight_le_transitionMatrix ⟨le_rfl, zero_le_one⟩ ha.nonneg hr0 hr0
      (nextState_idleChoice x))
  ext x y
  rw [hrow x]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [Pi.single_eq_of_ne (Ne.symm hxy), Matrix.one_apply_ne hxy]

/-- Boundary counterexample at $N = 2, K = 2$, $\alpha = 0$, $a = (1/2, 1/2)$, $p = (0, 0)$,
$\beta = (0, 0)$: the constant chain generated by `transitionMatrix` is the identity chain and is
not ergodic. -/
theorem not_isErgodicChain_zero_rates_twoCell :
    ¬ Matrix.IsErgodicChain
      (fun _ ↦ transitionMatrix 2 0 (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![0, 0] ![0, 0]) := by
  rw [transitionMatrix_zero_rates_twoCell]
  intro herg
  have h0 : herg.limitVec 0 ![0, 0] = 1 := by
    have hlim0 := herg.tendsto_backwardProd_apply 0 ![0, 0] ![0, 0]
    have hconst0 :
        (fun t : ℕ ↦ Matrix.backwardProd (fun _ ↦ (1 : Matrix (State 2 2) (State 2 2) ℝ))
          t 0 ![0, 0] ![0, 0]) = fun _ ↦ 1 := by ext t; simp
    rw [hconst0] at hlim0
    exact tendsto_nhds_unique hlim0 tendsto_const_nhds
  have h1 : herg.limitVec 0 ![0, 0] = 0 := by
    have hlim1 := herg.tendsto_backwardProd_apply 0 ![1, 0] ![0, 0]
    have hne : (![1, 0] : State 2 2) ≠ ![0, 0] := fun h ↦ by
      have hc := congrFun h 0; revert hc; decide
    have hconst1 :
        (fun t : ℕ ↦ Matrix.backwardProd (fun _ ↦ (1 : Matrix (State 2 2) (State 2 2) ℝ))
          t 0 ![1, 0] ![0, 0]) = fun _ ↦ 0 := by
      ext t; rw [Matrix.backwardProd_const _ (Nat.zero_le t), one_pow, Matrix.one_apply_ne hne]
    rw [hconst1] at hlim1
    exact tendsto_nhds_unique hlim1 tendsto_const_nhds
  linarith

end Papers.arxiv_2411_12419
