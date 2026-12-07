module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nataliya A. Balabanova, Manh Hong Duong,
   Christian Hilbe, "Adaptive dynamics of direct reciprocity with N rounds of memory",
   arXiv:2411.09535 (v2), https://arxiv.org/abs/2411.09535v2. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Core Definitions for Memory-$N$ Repeated Prisoner's Dilemma and Adaptive Dynamics

This module defines the canonical mathematical carriers and core constructions for
`arXiv:2411.09535v2` (*Adaptive dynamics of direct reciprocity with $N$ rounds of memory*):

## Main declarations

* `Papers.arxiv_2411_09535.StrategySpace`: the Euclidean strategy and payoff vector space
  $\mathbb{R}^{2^{2N}}$, represented on `EuclideanSpace ℝ (Fin (2 ^ (2 * N)))`.
* `Papers.arxiv_2411_09535.roundPair`, `Papers.arxiv_2411_09535.dualState`: lexicographic
  encoding of $N$-round action histories $(i_1, \dots, i_{2N}) \in \{C, D\}^{2N}$ (`0 = CC`,
  `1 = CD`, `2 = DC`, `3 = DD`) and the player-perspective involution $\bar{i}$ (`main.tex:294`).
* `Papers.arxiv_2411_09535.transitionMatrix`: the $2^{2N} \times 2^{2N}$ Markov transition
  matrix $\mathbf{M}_N(\mathbf{p}, \mathbf{q})$ of a memory-$N$ game (`main.tex:241, 302`).
* `Papers.arxiv_2411_09535.IsPrisonersDilemma`, `Papers.arxiv_2411_09535.HasEqualGains`,
  `Papers.arxiv_2411_09535.donationStageMatrix`, `Papers.arxiv_2411_09535.payoffVec`,
  `Papers.arxiv_2411_09535.rawPayoffVec`: one-shot stage payoff matrices and memory-$N$
  payoff vectors $\mathbf{f}_N$ and $\widetilde{\mathbf{f}}_N$ (`main.tex:150-168, 371-392`).
* `Papers.arxiv_2411_09535.pressDysonMatrix`, `Papers.arxiv_2411_09535.payoffDet`,
  `Papers.arxiv_2411_09535.symmPayoffDet`, `Papers.arxiv_2411_09535.antisymmPayoffDet`:
  Press-Dyson column-replaced matrix $(\widetilde{\mathbf{M}}_N \;\; \mathbf{v})$ and payoff
  functions $A$, $A_s$, $A_a$ (`main.tex:416-424, 639-655`).
* `Papers.arxiv_2411_09535.symmMatrix1`, `Papers.arxiv_2411_09535.symmMatrix`,
  `Papers.arxiv_2411_09535.playerSwapMatrix`, `Papers.arxiv_2411_09535.actionSwapMatrix`,
  `Papers.arxiv_2411_09535.actionSwapStrategy`, `Papers.arxiv_2411_09535.skewTranspose`:
  the eight symmetry permutation matrices $J_N^1, \dots, J_N^8$, action-relabelling map
  $\varphi(\mathbf{p}) = \mathbf{1}_N - J_N^8 \mathbf{p}$, and skew-transpose $M^\tau$
  (`main.tex:444-463, 618-636, 842-985`).
* `Papers.arxiv_2411_09535.adaptiveField`, `Papers.arxiv_2411_09535.symmAdaptiveField`,
  `Papers.arxiv_2411_09535.antisymmAdaptiveField`,
  `Papers.arxiv_2411_09535.desingAntisymmField`, `Papers.arxiv_2411_09535.tftStrategy`:
  adaptive dynamics vector fields $\dot{\mathbf{p}}$, $\dot{\mathbf{p}}_s$, $\dot{\mathbf{p}}_a$,
  the polynomial-desingularized anti-symmetric field, and Tit-for-Tat (`main.tex:251-254, 1659`).

## Source correspondence

* `main.tex` (`arXiv:2411.09535v2`), Sections 2-5, lines 106-1745.

## Formalization notes

* Statement discrepancies in downstream theorems and lemmas are documented in their respective
  modules and under `## Formalization Notes` in `Papers/arxiv_2411_09535/README.md`.
-/

public section

namespace Papers.arxiv_2411_09535

open Matrix BigOperators

/-! ### Strategy Spaces, Coordinate Helpers, and Strategy Cubes -/

/-- The Euclidean space $\mathbb{R}^{2^{2N}}$ of memory-$N$ strategies and payoff vectors. -/
abbrev StrategySpace (N : ℕ) : Type :=
  EuclideanSpace ℝ (Fin (2 ^ (2 * N)))

/-- Construct a vector in `StrategySpace N` from a coordinate function `Fin (2 ^ (2 * N)) → ℝ`. -/
noncomputable def toStrategy {N : ℕ} (v : Fin (2 ^ (2 * N)) → ℝ) : StrategySpace N :=
  WithLp.toLp 2 v

theorem toStrategy_def {N : ℕ} (v : Fin (2 ^ (2 * N)) → ℝ) :
    toStrategy v = WithLp.toLp 2 v := by rfl

@[simp]
theorem toStrategy_apply {N : ℕ} (v : Fin (2 ^ (2 * N)) → ℝ) (i : Fin (2 ^ (2 * N))) :
    (toStrategy v).ofLp i = v i := by rfl

@[simp]
theorem toStrategy_ofLp {N : ℕ} (p : StrategySpace N) :
    toStrategy p.ofLp = p := by rfl

theorem strategySpace_ext {N : ℕ} {p q : StrategySpace N}
    (h : ∀ i, p.ofLp i = q.ofLp i) : p = q := by
  ext i
  exact h i

/-- The all-ones vector $\mathbf{1}_N \in \mathbb{R}^{2^{2N}}$. -/
noncomputable def onesVec (N : ℕ) : StrategySpace N :=
  toStrategy fun _ ↦ 1

theorem onesVec_def (N : ℕ) : onesVec N = toStrategy fun _ ↦ 1 := by rfl

@[simp]
theorem onesVec_apply (N : ℕ) (i : Fin (2 ^ (2 * N))) :
    (onesVec N).ofLp i = 1 := by rfl

/-- The closed memory-$N$ strategy cube $[0, 1]^{2^{2N}}$. -/
def closedStrategyCube (N : ℕ) : Set (StrategySpace N) :=
  {p | ∀ i, p.ofLp i ∈ Set.Icc (0 : ℝ) 1}

theorem closedStrategyCube_def (N : ℕ) :
    closedStrategyCube N = {p | ∀ i, p.ofLp i ∈ Set.Icc (0 : ℝ) 1} := by rfl

@[simp]
theorem mem_closedStrategyCube_iff {N : ℕ} {p : StrategySpace N} :
    p ∈ closedStrategyCube N ↔ ∀ i, 0 ≤ p.ofLp i ∧ p.ofLp i ≤ 1 := by rfl

/-- The open interior strategy cube $C_N = (0, 1)^{2^{2N}}$ of strictly stochastic strategies. -/
def openStrategyCube (N : ℕ) : Set (StrategySpace N) :=
  {p | ∀ i, p.ofLp i ∈ Set.Ioo (0 : ℝ) 1}

theorem openStrategyCube_def (N : ℕ) :
    openStrategyCube N = {p | ∀ i, p.ofLp i ∈ Set.Ioo (0 : ℝ) 1} := by rfl

@[simp]
theorem mem_openStrategyCube_iff {N : ℕ} {p : StrategySpace N} :
    p ∈ openStrategyCube N ↔ ∀ i, 0 < p.ofLp i ∧ p.ofLp i < 1 := by rfl

theorem openStrategyCube_subset_closedStrategyCube (N : ℕ) :
    openStrategyCube N ⊆ closedStrategyCube N := by
  intro p hp i
  exact ⟨(hp i).1.le, (hp i).2.le⟩

/-! ### Lexicographic $N$-Round History Indexing and Player-Swap Involution $\bar{i}$ -/

private theorem two_pow_two_mul_pos (N : ℕ) : 0 < 2 ^ (2 * N) := by
  positivity

private theorem two_pow_two_mul_succ (N : ℕ) : 2 ^ (2 * (N + 1)) = 4 * 2 ^ (2 * N) := by
  rw [Nat.mul_add, pow_add]
  ring

/-- The outcome of round `k` (`k = 0` oldest, `k = N - 1` most recent) in state `i`, encoded
lexicographically in `Fin 4` as `0 = CC`, `1 = CD`, `2 = DC`, `3 = DD`. -/
def roundPair (N : ℕ) (i : Fin (2 ^ (2 * N))) (k : Fin N) : Fin 4 :=
  ⟨(i.val / 4 ^ (N - 1 - k.val)) % 4, Nat.mod_lt _ (by decide)⟩

theorem roundPair_def (N : ℕ) (i : Fin (2 ^ (2 * N))) (k : Fin N) :
    roundPair N i k = ⟨(i.val / 4 ^ (N - 1 - k.val)) % 4, Nat.mod_lt _ (by decide)⟩ := by rfl

@[simp]
theorem val_roundPair (N : ℕ) (i : Fin (2 ^ (2 * N))) (k : Fin N) :
    (roundPair N i k).val = (i.val / 4 ^ (N - 1 - k.val)) % 4 := by rfl

/-- The involution on `Fin 4` swapping `1` ($CD$) and `2` ($DC$) while fixing `0` ($CC$)
and `3` ($DD$). -/
def swapCDDC : Equiv.Perm (Fin 4) where
  toFun
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 1
    | ⟨3, _⟩ => 3
  invFun
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 1
    | ⟨3, _⟩ => 3
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

@[simp] theorem swapCDDC_zero : swapCDDC 0 = 0 := by rfl
@[simp] theorem swapCDDC_one : swapCDDC 1 = 2 := by rfl
@[simp] theorem swapCDDC_two : swapCDDC 2 = 1 := by rfl
@[simp] theorem swapCDDC_three : swapCDDC 3 = 3 := by rfl

@[simp]
theorem swapCDDC_symm : swapCDDC.symm = swapCDDC := by
  ext x
  fin_cases x <;> rfl

@[simp]
theorem swapCDDC_apply_swapCDDC (x : Fin 4) : swapCDDC (swapCDDC x) = x := by
  fin_cases x <;> rfl

/-- Canonical equivalence splitting a memory-`(N + 1)` state into its oldest round in `Fin 4`
and its remaining `N`-round suffix in `Fin (2 ^ (2 * N))`. -/
def splitOldestRound (N : ℕ) : Fin (2 ^ (2 * (N + 1))) ≃ Fin 4 × Fin (2 ^ (2 * N)) where
  toFun i :=
    ⟨⟨i.val / 2 ^ (2 * N), by
        have hi : i.val < 4 * 2 ^ (2 * N) := by simpa [two_pow_two_mul_succ] using i.isLt
        exact Nat.div_lt_of_lt_mul (by linarith)⟩,
     ⟨i.val % 2 ^ (2 * N), Nat.mod_lt _ (two_pow_two_mul_pos N)⟩⟩
  invFun p :=
    ⟨p.1.val * 2 ^ (2 * N) + p.2.val, by
      rw [two_pow_two_mul_succ]
      have h1 : p.1.val ≤ 3 := Nat.le_of_lt_succ p.1.isLt
      have h2 : p.2.val < 2 ^ (2 * N) := p.2.isLt
      nlinarith⟩
  left_inv i := by
    ext
    dsimp
    have := Nat.div_add_mod i.val (2 ^ (2 * N))
    linarith
  right_inv p := by
    ext <;> dsimp
    · have hpos : 0 < 2 ^ (2 * N) := two_pow_two_mul_pos N
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt p.2.isLt, zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.isLt]

@[simp]
theorem splitOldestRound_fst_val (N : ℕ) (i : Fin (2 ^ (2 * (N + 1)))) :
    ((splitOldestRound N i).1).val = i.val / 2 ^ (2 * N) := by rfl

@[simp]
theorem splitOldestRound_snd_val (N : ℕ) (i : Fin (2 ^ (2 * (N + 1)))) :
    ((splitOldestRound N i).2).val = i.val % 2 ^ (2 * N) := by rfl

@[simp]
theorem splitOldestRound_symm_val (N : ℕ) (d : Fin 4) (r : Fin (2 ^ (2 * N))) :
    ((splitOldestRound N).symm (d, r)).val = d.val * 2 ^ (2 * N) + r.val := by rfl

/-- Prepend a first-round outcome `d : Fin 4` onto an `(N - 1)`-round suffix `r` (`N ≥ 1`). -/
def prependOldestRound {N : ℕ} (hN : 1 ≤ N) (d : Fin 4)
    (r : Fin (2 ^ (2 * (N - 1)))) : Fin (2 ^ (2 * N)) :=
  ⟨d.val * 2 ^ (2 * (N - 1)) + r.val, by
    have hpow : 2 ^ (2 * N) = 4 * 2 ^ (2 * (N - 1)) := by
      conv_lhs => rw [← Nat.sub_add_cancel hN]
      exact two_pow_two_mul_succ (N - 1)
    rw [hpow]
    have hd : d.val ≤ 3 := Nat.le_of_lt_succ d.isLt
    have hr : r.val < 2 ^ (2 * (N - 1)) := r.isLt
    nlinarith⟩

theorem prependOldestRound_def {N : ℕ} (hN : 1 ≤ N) (d : Fin 4)
    (r : Fin (2 ^ (2 * (N - 1)))) :
    (prependOldestRound hN d r).val = d.val * 2 ^ (2 * (N - 1)) + r.val := by rfl

@[simp]
theorem val_prependOldestRound {N : ℕ} (hN : 1 ≤ N) (d : Fin 4)
    (r : Fin (2 ^ (2 * (N - 1)))) :
    (prependOldestRound hN d r).val = d.val * 2 ^ (2 * (N - 1)) + r.val := by rfl

/-- The dual history permutation $\bar{i}$ (`main.tex:294-300`), which leaves $CC$ and $DD$
unchanged in every round while exchanging $CD$ and $DC$. -/
def dualState : (N : ℕ) → Equiv.Perm (Fin (2 ^ (2 * N)))
  | 0 => Equiv.refl _
  | N + 1 =>
    (splitOldestRound N).trans
      ((Equiv.prodCongr swapCDDC (dualState N)).trans (splitOldestRound N).symm)

theorem dualState_zero : dualState 0 = Equiv.refl _ := by rfl

theorem dualState_succ (N : ℕ) :
    dualState (N + 1) =
      (splitOldestRound N).trans
        ((Equiv.prodCongr swapCDDC (dualState N)).trans (splitOldestRound N).symm) := by rfl

@[simp]
theorem dualState_involutive (N : ℕ) (i : Fin (2 ^ (2 * N))) :
    dualState N (dualState N i) = i := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [dualState_succ, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.apply_symm_apply]
    rcases hp : splitOldestRound n i with ⟨d, r⟩
    simp only [Prod.map, swapCDDC_apply_swapCDDC, ih, ← hp, Equiv.symm_apply_apply]

@[simp]
theorem dualState_symm (N : ℕ) : (dualState N).symm = dualState N := by
  exact Equiv.ext fun i ↦
    (dualState N).injective (by rw [Equiv.apply_symm_apply, dualState_involutive])

/-- Predicate stating that in an `M`-round history `r`, both players chose the same action ($CC$
or $DD$) in every round (`main.tex:1735`). -/
def IsSameDecisionHistory (M : ℕ) (r : Fin (2 ^ (2 * M))) : Prop :=
  ∀ k : Fin M, roundPair M r k = 0 ∨ roundPair M r k = 3

theorem isSameDecisionHistory_def (M : ℕ) (r : Fin (2 ^ (2 * M))) :
    IsSameDecisionHistory M r =
      ∀ k : Fin M, roundPair M r k = 0 ∨ roundPair M r k = 3 := by rfl

@[simp]
theorem isSameDecisionHistory_iff {M : ℕ} {r : Fin (2 ^ (2 * M))} :
    IsSameDecisionHistory M r ↔
      ∀ k : Fin M, roundPair M r k = 0 ∨ roundPair M r k = 3 := by rfl

/-! ### Memory-$N$ Markov Transition Matrix $\mathbf{M}_N(\mathbf{p}, \mathbf{q})$ -/

/-- One-round joint outcome probability in `(0, 1, 2, 3) = (CC, CD, DC, DD)` when player 1
cooperates with probability `y` and player 2 cooperates with probability `z` (`main.tex:346`). -/
def quadrupleProb (y z : ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => y * z
  | ⟨1, _⟩ => y * (1 - z)
  | ⟨2, _⟩ => (1 - y) * z
  | ⟨3, _⟩ => (1 - y) * (1 - z)

@[simp] theorem quadrupleProb_zero (y z : ℝ) : quadrupleProb y z 0 = y * z := by rfl
@[simp] theorem quadrupleProb_one (y z : ℝ) : quadrupleProb y z 1 = y * (1 - z) := by rfl
@[simp] theorem quadrupleProb_two (y z : ℝ) : quadrupleProb y z 2 = (1 - y) * z := by rfl
@[simp] theorem quadrupleProb_three (y z : ℝ) : quadrupleProb y z 3 = (1 - y) * (1 - z) := by rfl

theorem sum_quadrupleProb (y z : ℝ) : ∑ d : Fin 4, quadrupleProb y z d = 1 := by
  rw [Fin.sum_univ_four]
  simp only [quadrupleProb_zero, quadrupleProb_one, quadrupleProb_two, quadrupleProb_three]
  ring

/-- The $2^{2N} \times 2^{2N}$ transition matrix $\mathbf{M}_N(\mathbf{p}, \mathbf{q})$ of a
memory-$N$ repeated game (`main.tex:241, 302-369`). From state `i`, the oldest round is discarded
(leaving suffix `i.val % 2 ^ (2 * (N - 1))`) and the new round outcome `j.val % 4` occurs with
probability `quadrupleProb (p_i) (q_{\bar{i}})`. -/
noncomputable def transitionMatrix (N : ℕ) (p q : StrategySpace N) :
    Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ :=
  Matrix.of fun i j ↦
    if j.val / 4 = i.val % 2 ^ (2 * (N - 1)) then
      quadrupleProb (p.ofLp i) (q.ofLp (dualState N i)) ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩
    else 0

theorem transitionMatrix_def (N : ℕ) (p q : StrategySpace N) :
    transitionMatrix N p q = Matrix.of fun i j ↦
      if j.val / 4 = i.val % 2 ^ (2 * (N - 1)) then
        quadrupleProb (p.ofLp i) (q.ofLp (dualState N i)) ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩
      else 0 := by rfl

@[simp]
theorem transitionMatrix_apply (N : ℕ) (p q : StrategySpace N)
    (i j : Fin (2 ^ (2 * N))) :
    transitionMatrix N p q i j =
      if j.val / 4 = i.val % 2 ^ (2 * (N - 1)) then
        quadrupleProb (p.ofLp i) (q.ofLp (dualState N i)) ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩
      else 0 := by rfl

/-! ### Stage Payoff Matrices and Memory-$N$ Payoff Vectors $\mathbf{f}_N$ -/

/-- Standard Prisoner's Dilemma inequalities $T > R > P > S$ and $2R > T + S$ on a $2 \times 2$
payoff matrix $\begin{pmatrix} R & S \\ T & P \end{pmatrix}$ (`main.tex:150-159`). -/
def IsPrisonersDilemma (U : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  U 0 1 < U 1 1 ∧ U 1 1 < U 0 0 ∧ U 0 0 < U 1 0 ∧ U 1 0 + U 0 1 < 2 * U 0 0

theorem isPrisonersDilemma_def (U : Matrix (Fin 2) (Fin 2) ℝ) :
    IsPrisonersDilemma U =
      (U 0 1 < U 1 1 ∧ U 1 1 < U 0 0 ∧ U 0 0 < U 1 0 ∧ U 1 0 + U 0 1 < 2 * U 0 0) := by rfl

@[simp]
theorem isPrisonersDilemma_iff {U : Matrix (Fin 2) (Fin 2) ℝ} :
    IsPrisonersDilemma U ↔
      U 0 1 < U 1 1 ∧ U 1 1 < U 0 0 ∧ U 0 0 < U 1 0 ∧ U 1 0 + U 0 1 < 2 * U 0 0 := by rfl

/-- Equal gains from switching condition $R + P = T + S$ (`main.tex:160-164`). -/
def HasEqualGains (U : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  U 0 0 + U 1 1 = U 1 0 + U 0 1

theorem hasEqualGains_def (U : Matrix (Fin 2) (Fin 2) ℝ) :
    HasEqualGains U = (U 0 0 + U 1 1 = U 1 0 + U 0 1) := by rfl

@[simp]
theorem hasEqualGains_iff {U : Matrix (Fin 2) (Fin 2) ℝ} :
    HasEqualGains U ↔ U 0 0 + U 1 1 = U 1 0 + U 0 1 := by rfl

/-- The one-shot donation game payoff matrix $\begin{pmatrix} b - c & -c \\ b & 0 \end{pmatrix}$
with benefit `b` and cost `c` (`main.tex:165-167`). -/
def donationStageMatrix (b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => b - c
    | ⟨0, _⟩, ⟨1, _⟩ => -c
    | ⟨1, _⟩, ⟨0, _⟩ => b
    | ⟨1, _⟩, ⟨1, _⟩ => 0

theorem donationStageMatrix_def (b c : ℝ) :
    donationStageMatrix b c = Matrix.of fun i j ↦
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => b - c
      | ⟨0, _⟩, ⟨1, _⟩ => -c
      | ⟨1, _⟩, ⟨0, _⟩ => b
      | ⟨1, _⟩, ⟨1, _⟩ => 0 := by rfl

@[simp] theorem donationStageMatrix_00 (b c : ℝ) : donationStageMatrix b c 0 0 = b - c := by rfl
@[simp] theorem donationStageMatrix_01 (b c : ℝ) : donationStageMatrix b c 0 1 = -c := by rfl
@[simp] theorem donationStageMatrix_10 (b c : ℝ) : donationStageMatrix b c 1 0 = b := by rfl
@[simp] theorem donationStageMatrix_11 (b c : ℝ) : donationStageMatrix b c 1 1 = 0 := by rfl

theorem hasEqualGains_donationStageMatrix (b c : ℝ) :
    HasEqualGains (donationStageMatrix b c) := by
  simp [HasEqualGains]
  ring

theorem isPrisonersDilemma_donationStageMatrix {b c : ℝ} (hc : 0 < c) (hbc : c < b) :
    IsPrisonersDilemma (donationStageMatrix b c) := by
  simp only [isPrisonersDilemma_iff, donationStageMatrix_01, donationStageMatrix_11,
    donationStageMatrix_00, donationStageMatrix_10]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Player 1's stage payoff for a single round outcome `d : Fin 4` (`CC, CD, DC, DD`). -/
def stageRoundPayoff (U : Matrix (Fin 2) (Fin 2) ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => U 0 0
  | ⟨1, _⟩ => U 0 1
  | ⟨2, _⟩ => U 1 0
  | ⟨3, _⟩ => U 1 1

@[simp] theorem stageRoundPayoff_zero (U : Matrix (Fin 2) (Fin 2) ℝ) :
    stageRoundPayoff U 0 = U 0 0 := by rfl
@[simp] theorem stageRoundPayoff_one (U : Matrix (Fin 2) (Fin 2) ℝ) :
    stageRoundPayoff U 1 = U 0 1 := by rfl
@[simp] theorem stageRoundPayoff_two (U : Matrix (Fin 2) (Fin 2) ℝ) :
    stageRoundPayoff U 2 = U 1 0 := by rfl
@[simp] theorem stageRoundPayoff_three (U : Matrix (Fin 2) (Fin 2) ℝ) :
    stageRoundPayoff U 3 = U 1 1 := by rfl

/-- The normalized memory-$N$ payoff vector $\mathbf{f}_N \in \mathbb{R}^{2^{2N}}$ whose `i`-th
entry is player 1's average one-round payoff across the $N$ rounds of history `i`
(`main.tex:245, 394-396`). -/
noncomputable def payoffVec (N : ℕ) (U : Matrix (Fin 2) (Fin 2) ℝ) : StrategySpace N :=
  toStrategy fun i ↦ (1 / (N : ℝ)) * ∑ k : Fin N, stageRoundPayoff U (roundPair N i k)

theorem payoffVec_def (N : ℕ) (U : Matrix (Fin 2) (Fin 2) ℝ) :
    payoffVec N U =
      toStrategy fun i ↦ (1 / (N : ℝ)) * ∑ k : Fin N, stageRoundPayoff U (roundPair N i k) := by
  rfl

@[simp]
theorem payoffVec_apply (N : ℕ) (U : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin (2 ^ (2 * N))) :
    (payoffVec N U).ofLp i =
      (1 / (N : ℝ)) * ∑ k : Fin N, stageRoundPayoff U (roundPair N i k) := by rfl

/-- Unnormalized recursively constructed payoff vector $\widetilde{\mathbf{f}}_N$ from
`main.tex:383-385`. -/
noncomputable def rawPayoffVec : (N : ℕ) → Matrix (Fin 2) (Fin 2) ℝ → StrategySpace N
  | 0, _ => 0
  | 1, U => toStrategy fun i ↦ stageRoundPayoff U ⟨i.val, i.isLt⟩
  | n + 2, U =>
    toStrategy fun i ↦
      let sp := splitOldestRound (n + 1) i
      (rawPayoffVec (n + 1) U).ofLp sp.2 + stageRoundPayoff U sp.1

@[simp]
theorem rawPayoffVec_one_apply (U : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin (2 ^ (2 * 1))) :
    (rawPayoffVec 1 U).ofLp i = stageRoundPayoff U ⟨i.val, i.isLt⟩ := by rfl

@[simp]
theorem rawPayoffVec_succ_succ_apply (n : ℕ) (U : Matrix (Fin 2) (Fin 2) ℝ)
    (i : Fin (2 ^ (2 * (n + 2)))) :
    (rawPayoffVec (n + 2) U).ofLp i =
      (rawPayoffVec (n + 1) U).ofLp (splitOldestRound (n + 1) i).2 +
        stageRoundPayoff U (splitOldestRound (n + 1) i).1 := by rfl

/-! ### Symmetry Matrices $J_N^1, \dots, J_N^8$, Action Relabelling $\varphi$, Skew-Transpose -/

/-- The eight admissible permutations of `Fin 4` corresponding to $J^1, \dots, J^8$ in
`main.tex:848-905`. Note `J^k` has a `1` at `(i, symmPerm1 k i)`
so that `symmMatrix1 k i j = 1 ↔ j = symmPerm1 k i`. -/
def symmPerm1 : Fin 8 → Equiv.Perm (Fin 4)
  | ⟨0, _⟩ => Equiv.refl _
  | ⟨1, _⟩ => swapCDDC
  | ⟨2, _⟩ =>
    { toFun := ![1, 0, 3, 2]
      invFun := ![1, 0, 3, 2]
      left_inv := fun x ↦ by fin_cases x <;> rfl
      right_inv := fun x ↦ by fin_cases x <;> rfl }
  | ⟨3, _⟩ =>
    { toFun := ![1, 3, 0, 2]
      invFun := ![2, 0, 3, 1]
      left_inv := fun x ↦ by fin_cases x <;> rfl
      right_inv := fun x ↦ by fin_cases x <;> rfl }
  | ⟨4, _⟩ =>
    { toFun := ![2, 0, 3, 1]
      invFun := ![1, 3, 0, 2]
      left_inv := fun x ↦ by fin_cases x <;> rfl
      right_inv := fun x ↦ by fin_cases x <;> rfl }
  | ⟨5, _⟩ =>
    { toFun := ![2, 3, 0, 1]
      invFun := ![2, 3, 0, 1]
      left_inv := fun x ↦ by fin_cases x <;> rfl
      right_inv := fun x ↦ by fin_cases x <;> rfl }
  | ⟨6, _⟩ =>
    { toFun := ![3, 1, 2, 0]
      invFun := ![3, 1, 2, 0]
      left_inv := fun x ↦ by fin_cases x <;> rfl
      right_inv := fun x ↦ by fin_cases x <;> rfl }
  | ⟨7, _⟩ =>
    { toFun := ![3, 2, 1, 0]
      invFun := ![3, 2, 1, 0]
      left_inv := fun x ↦ by fin_cases x <;> rfl
      right_inv := fun x ↦ by fin_cases x <;> rfl }

@[simp] theorem symmPerm1_zero : symmPerm1 0 = Equiv.refl _ := by rfl
@[simp] theorem symmPerm1_one : symmPerm1 1 = swapCDDC := by rfl

@[simp]
theorem symmPerm1_two_apply (x : Fin 4) : symmPerm1 2 x = ![1, 0, 3, 2] x := by
  fin_cases x <;> rfl

@[simp]
theorem symmPerm1_three_apply (x : Fin 4) : symmPerm1 3 x = ![1, 3, 0, 2] x := by
  fin_cases x <;> rfl

@[simp]
theorem symmPerm1_four_apply (x : Fin 4) : symmPerm1 4 x = ![2, 0, 3, 1] x := by
  fin_cases x <;> rfl

@[simp]
theorem symmPerm1_five_apply (x : Fin 4) : symmPerm1 5 x = ![2, 3, 0, 1] x := by
  fin_cases x <;> rfl

@[simp]
theorem symmPerm1_six_apply (x : Fin 4) : symmPerm1 6 x = ![3, 1, 2, 0] x := by
  fin_cases x <;> rfl

@[simp]
theorem symmPerm1_seven_apply (x : Fin 4) : symmPerm1 7 x = Fin.rev x := by
  fin_cases x <;> rfl

/-- Recursive $N$-round permutation on `Fin (2 ^ (2 * N))` applying `σ : Equiv.Perm (Fin 4)`
to every round independently (`main.tex:959-985`). -/
def kronPerm (σ : Equiv.Perm (Fin 4)) : (N : ℕ) → Equiv.Perm (Fin (2 ^ (2 * N)))
  | 0 => Equiv.refl _
  | N + 1 =>
    (splitOldestRound N).trans
      ((Equiv.prodCongr σ (kronPerm σ N)).trans (splitOldestRound N).symm)

theorem kronPerm_zero (σ : Equiv.Perm (Fin 4)) : kronPerm σ 0 = Equiv.refl _ := by rfl

theorem kronPerm_succ (σ : Equiv.Perm (Fin 4)) (N : ℕ) :
    kronPerm σ (N + 1) =
      (splitOldestRound N).trans
        ((Equiv.prodCongr σ (kronPerm σ N)).trans (splitOldestRound N).symm) := by rfl

@[simp]
theorem kronPerm_refl (N : ℕ) : kronPerm (Equiv.refl (Fin 4)) N = Equiv.refl _ := by
  induction N with
  | zero => rfl
  | succ n ih =>
    ext i
    simp [kronPerm_succ, ih]

@[simp]
theorem kronPerm_swapCDDC (N : ℕ) : kronPerm swapCDDC N = dualState N := by
  induction N with
  | zero => rfl
  | succ n ih => simp [kronPerm_succ, dualState_succ, ih]

/-- The $4 \times 4$ memory-1 symmetry matrices $J^1, \dots, J^8$ (`main.tex:848-905`), indexed
by `k : Fin 8` (`k = 0` is $J^1$, `k = 1` is $J^2$, ..., `k = 7` is $J^8$). -/
def symmMatrix1 (k : Fin 8) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if symmPerm1 k i = j then 1 else 0

theorem symmMatrix1_def (k : Fin 8) :
    symmMatrix1 k = Matrix.of fun i j ↦ if symmPerm1 k i = j then 1 else 0 := by rfl

@[simp]
theorem symmMatrix1_apply (k : Fin 8) (i j : Fin 4) :
    symmMatrix1 k i j = if symmPerm1 k i = j then 1 else 0 := by rfl

/-- The $2^{2N} \times 2^{2N}$ symmetry matrices $J_N^1, \dots, J_N^8$ (`main.tex:959-985`),
indexed by `k : Fin 8`. -/
def symmMatrix (N : ℕ) (k : Fin 8) :
    Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ :=
  Matrix.of fun i j ↦ if kronPerm (symmPerm1 k) N i = j then 1 else 0

theorem symmMatrix_def (N : ℕ) (k : Fin 8) :
    symmMatrix N k =
      Matrix.of fun i j ↦ if kronPerm (symmPerm1 k) N i = j then 1 else 0 := by rfl

@[simp]
theorem symmMatrix_apply (N : ℕ) (k : Fin 8) (i j : Fin (2 ^ (2 * N))) :
    symmMatrix N k i j = if kronPerm (symmPerm1 k) N i = j then 1 else 0 := by rfl

/-- The player-exchange permutation matrix $J_N^2$ (`main.tex:618-636`, `k = 1`). -/
abbrev playerSwapMatrix (N : ℕ) : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ :=
  symmMatrix N 1

/-- The skew-diagonal action-exchange matrix $J_N^8$ (`main.tex:452-460`, `k = 7`). -/
abbrev actionSwapMatrix (N : ℕ) : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ :=
  symmMatrix N 7

/-- The strategy transformation $\varphi(\mathbf{p}) = (1 - p_{D\ldots D}, \dots, 1 - p_{C\ldots C})
= \mathbf{1}_N - J_N^8 \mathbf{p}$ exchanging $C$ and $D$ (`main.tex:444-446`). -/
noncomputable def actionSwapStrategy {N : ℕ} (p : StrategySpace N) : StrategySpace N :=
  toStrategy fun i ↦ 1 - p.ofLp (Fin.rev i)

theorem actionSwapStrategy_def {N : ℕ} (p : StrategySpace N) :
    actionSwapStrategy p = toStrategy fun i ↦ 1 - p.ofLp (Fin.rev i) := by rfl

@[simp]
theorem actionSwapStrategy_apply {N : ℕ} (p : StrategySpace N) (i : Fin (2 ^ (2 * N))) :
    (actionSwapStrategy p).ofLp i = 1 - p.ofLp (Fin.rev i) := by rfl

@[simp]
theorem actionSwapStrategy_involutive {N : ℕ} (p : StrategySpace N) :
    actionSwapStrategy (actionSwapStrategy p) = p := by
  ext i
  simp

/-- Reflection $M^\tau$ of an $n \times n$ matrix across its skew-diagonal (anti-diagonal),
sending entry `(i, j)` to `(Fin.rev j, Fin.rev i)` (`main.tex:462`). -/
def skewTranspose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ M (Fin.rev j) (Fin.rev i)

theorem skewTranspose_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    skewTranspose M = Matrix.of fun i j ↦ M (Fin.rev j) (Fin.rev i) := by rfl

@[simp]
theorem skewTranspose_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    skewTranspose M i j = M (Fin.rev j) (Fin.rev i) := by rfl

@[simp]
theorem skewTranspose_involutive {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    skewTranspose (skewTranspose M) = M := by
  ext i j
  simp

/-! ### Press-Dyson Matrices, Payoff Functions $A, A_s, A_a$, and Adaptive Dynamics -/

/-- The last state index $DD\ldots DD$ (`2 ^ (2 * N) - 1`) in `Fin (2 ^ (2 * N))`. -/
def lastState (N : ℕ) : Fin (2 ^ (2 * N)) :=
  ⟨2 ^ (2 * N) - 1, Nat.sub_lt (by positivity) (by decide)⟩

theorem lastState_def (N : ℕ) :
    lastState N = ⟨2 ^ (2 * N) - 1, Nat.sub_lt (by positivity) (by decide)⟩ := by rfl

@[simp]
theorem val_lastState (N : ℕ) : (lastState N).val = 2 ^ (2 * N) - 1 := by rfl

/-- The Press-Dyson matrix $\begin{pmatrix} \widetilde{\mathbf{M}}_N(\mathbf{p}, \mathbf{q}) &
\mathbf{v} \end{pmatrix}$ obtained from $\mathbf{M}_N(\mathbf{p}, \mathbf{q}) - I$ by replacing
its last column with $\mathbf{v}$ (`main.tex:418`). -/
noncomputable def pressDysonMatrix (N : ℕ) (p q v : StrategySpace N) :
    Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ :=
  Matrix.of fun i j ↦
    if j = lastState N then v.ofLp i else (transitionMatrix N p q - 1) i j

theorem pressDysonMatrix_def (N : ℕ) (p q v : StrategySpace N) :
    pressDysonMatrix N p q v = Matrix.of fun i j ↦
      if j = lastState N then v.ofLp i else (transitionMatrix N p q - 1) i j := by rfl

@[simp]
theorem pressDysonMatrix_apply (N : ℕ) (p q v : StrategySpace N)
    (i j : Fin (2 ^ (2 * N))) :
    pressDysonMatrix N p q v i j =
      if j = lastState N then v.ofLp i else (transitionMatrix N p q - 1) i j := by rfl

/-- Determinant $\begin{vmatrix} \widetilde{\mathbf{M}}_N(\mathbf{p}, \mathbf{q}) & \mathbf{v}
\end{vmatrix}$ of the Press-Dyson matrix (`main.tex:421`). -/
noncomputable def pressDysonDet (N : ℕ) (v p q : StrategySpace N) : ℝ :=
  (pressDysonMatrix N p q v).det

theorem pressDysonDet_def (N : ℕ) (v p q : StrategySpace N) :
    pressDysonDet N v p q = (pressDysonMatrix N p q v).det := by rfl

/-- The Press-Dyson payoff function $A(\mathbf{p}, \mathbf{q}, \mathbf{f}) =
\frac{\det(\widetilde{\mathbf{M}}_N(\mathbf{p}, \mathbf{q}), \mathbf{f})}
{\det(\widetilde{\mathbf{M}}_N(\mathbf{p}, \mathbf{q}), \mathbf{1}_N)}$ (`main.tex:421, 1297`). -/
noncomputable def payoffDet (N : ℕ) (f p q : StrategySpace N) : ℝ :=
  pressDysonDet N f p q / pressDysonDet N (onesVec N) p q

theorem payoffDet_def (N : ℕ) (f p q : StrategySpace N) :
    payoffDet N f p q = pressDysonDet N f p q / pressDysonDet N (onesVec N) p q := by rfl

/-- Symmetric part $A_s(\mathbf{p}, \mathbf{q}) = \frac{1}{2}(A(\mathbf{p}, \mathbf{q}) +
A(\mathbf{q}, \mathbf{p}))$ of the payoff function (`main.tex:647`). -/
noncomputable def symmPayoffDet (N : ℕ) (f p q : StrategySpace N) : ℝ :=
  (1 / 2 : ℝ) * (payoffDet N f p q + payoffDet N f q p)

theorem symmPayoffDet_def (N : ℕ) (f p q : StrategySpace N) :
    symmPayoffDet N f p q = (1 / 2 : ℝ) * (payoffDet N f p q + payoffDet N f q p) := by rfl

/-- Anti-symmetric part $A_a(\mathbf{p}, \mathbf{q}) = \frac{1}{2}(A(\mathbf{p}, \mathbf{q}) -
A(\mathbf{q}, \mathbf{p}))$ of the payoff function (`main.tex:652`). -/
noncomputable def antisymmPayoffDet (N : ℕ) (f p q : StrategySpace N) : ℝ :=
  (1 / 2 : ℝ) * (payoffDet N f p q - payoffDet N f q p)

theorem antisymmPayoffDet_def (N : ℕ) (f p q : StrategySpace N) :
    antisymmPayoffDet N f p q = (1 / 2 : ℝ) * (payoffDet N f p q - payoffDet N f q p) := by rfl

/-- Action of a $2^{2N} \times 2^{2N}$ matrix on `StrategySpace N`. -/
noncomputable def matVec {N : ℕ}
    (M : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ) (v : StrategySpace N) :
    StrategySpace N :=
  toStrategy (M *ᵥ v.ofLp)

theorem matVec_def {N : ℕ}
    (M : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ) (v : StrategySpace N) :
    matVec M v = toStrategy (M *ᵥ v.ofLp) := by rfl

@[simp]
theorem matVec_apply {N : ℕ}
    (M : Matrix (Fin (2 ^ (2 * N))) (Fin (2 ^ (2 * N))) ℝ) (v : StrategySpace N)
    (i : Fin (2 ^ (2 * N))) :
    (matVec M v).ofLp i = (M *ᵥ v.ofLp) i := by rfl

/-- Adaptive dynamics vector field $\dot{\mathbf{p}} = \left.\frac{\partial A(\mathbf{p},
\mathbf{q}, \mathbf{f})}{\partial \mathbf{p}}\right|_{\mathbf{p}=\mathbf{q}}$ (`main.tex:253`). -/
noncomputable def adaptiveField (N : ℕ) (f p : StrategySpace N) : StrategySpace N :=
  gradient (fun x ↦ payoffDet N f x p) p

theorem adaptiveField_def (N : ℕ) (f p : StrategySpace N) :
    adaptiveField N f p = gradient (fun x ↦ payoffDet N f x p) p := by rfl

/-- Symmetric part $\dot{\mathbf{p}}_s = \left.\frac{\partial A_s(\mathbf{p}, \mathbf{q})}
{\partial \mathbf{p}}\right|_{\mathbf{p}=\mathbf{q}}$ of the adaptive dynamics (`main.tex:1628`). -/
noncomputable def symmAdaptiveField (N : ℕ) (f p : StrategySpace N) : StrategySpace N :=
  gradient (fun x ↦ symmPayoffDet N f x p) p

theorem symmAdaptiveField_def (N : ℕ) (f p : StrategySpace N) :
    symmAdaptiveField N f p = gradient (fun x ↦ symmPayoffDet N f x p) p := by rfl

/-- Anti-symmetric part $\dot{\mathbf{p}}_a = \left.\frac{\partial A_a(\mathbf{p}, \mathbf{q})}
{\partial \mathbf{p}}\right|_{\mathbf{p}=\mathbf{q}}$ of the adaptive dynamics (`main.tex:1628`). -/
noncomputable def antisymmAdaptiveField (N : ℕ) (f p : StrategySpace N) : StrategySpace N :=
  gradient (fun x ↦ antisymmPayoffDet N f x p) p

theorem antisymmAdaptiveField_def (N : ℕ) (f p : StrategySpace N) :
    antisymmAdaptiveField N f p = gradient (fun x ↦ antisymmPayoffDet N f x p) p := by rfl

/-- Polynomial-reparameterized anti-symmetric vector field
$\left.\frac{\partial}{\partial \mathbf{p}} \det(\widetilde{\mathbf{M}}_N(\mathbf{p}, \mathbf{q}),
\mathbf{f} - J_N^2 \mathbf{f})\right|_{\mathbf{p}=\mathbf{q}}$ (`main.tex:1721`). -/
noncomputable def desingAntisymmField (N : ℕ) (f p : StrategySpace N) : StrategySpace N :=
  gradient (fun x ↦ pressDysonDet N (f - matVec (playerSwapMatrix N) f) x p) p

theorem desingAntisymmField_def (N : ℕ) (f p : StrategySpace N) :
    desingAntisymmField N f p =
      gradient (fun x ↦ pressDysonDet N (f - matVec (playerSwapMatrix N) f) x p) p := by rfl

/-- The memory-$N$ Tit-for-Tat strategy $\mathrm{TFT} \in [0, 1]^{2^{2N}}$, which cooperates
(`1`) if and only if the opponent cooperated in the most recent round (`i.val % 2 = 0`,
`main.tex:58, 1514, 1659`). -/
noncomputable def tftStrategy (N : ℕ) : StrategySpace N :=
  toStrategy fun i ↦ if i.val % 2 = 0 then 1 else 0

theorem tftStrategy_def (N : ℕ) :
    tftStrategy N = toStrategy fun i ↦ if i.val % 2 = 0 then 1 else 0 := by rfl

@[simp]
theorem tftStrategy_apply (N : ℕ) (i : Fin (2 ^ (2 * N))) :
    (tftStrategy N).ofLp i = if i.val % 2 = 0 then 1 else 0 := by rfl

theorem tftStrategy_mem_closedStrategyCube (N : ℕ) :
    tftStrategy N ∈ closedStrategyCube N := by
  intro i
  simp only [tftStrategy_apply]
  split_ifs <;> norm_num

/-- Predicate stating that `γ : ℝ → StrategySpace N` is a trajectory of the vector field `F` on
the time set `I ⊆ ℝ`. -/
def IsTrajectoryOn {N : ℕ} (F : StrategySpace N → StrategySpace N)
    (I : Set ℝ) (γ : ℝ → StrategySpace N) : Prop :=
  ∀ t ∈ I, HasDerivAt γ (F (γ t)) t

theorem isTrajectoryOn_def {N : ℕ} (F : StrategySpace N → StrategySpace N)
    (I : Set ℝ) (γ : ℝ → StrategySpace N) :
    IsTrajectoryOn F I γ = ∀ t ∈ I, HasDerivAt γ (F (γ t)) t := by rfl

@[simp]
theorem isTrajectoryOn_iff {N : ℕ} {F : StrategySpace N → StrategySpace N}
    {I : Set ℝ} {γ : ℝ → StrategySpace N} :
    IsTrajectoryOn F I γ ↔ ∀ t ∈ I, HasDerivAt γ (F (γ t)) t := by rfl

/-! ### Counting Strategies (`main.tex:280-287, 1568-1615, 2088-2094`) -/

/-- Space $\mathbb{R}^3$ of memory-1 counting strategies, indexed by the number `k ∈ {0, 1, 2}`
of cooperating players in the previous round (`q 0 = q_0 = p_{DD}`, `q 1 = q_1 = p_{CD} = p_{DC}`,
`q 2 = q_2 = p_{CC}`, `main.tex:286`). -/
abbrev CountingSpace : Type := EuclideanSpace ℝ (Fin 3)

/-- Embedding of a counting strategy `(q_0, q_1, q_2)` into `StrategySpace 1` as
`(p_{CC}, p_{CD}, p_{DC}, p_{DD}) = (q_2, q_1, q_1, q_0)` (`main.tex:286`). -/
noncomputable def countingToMemory1 (q : CountingSpace) : StrategySpace 1 :=
  toStrategy ![q.ofLp 2, q.ofLp 1, q.ofLp 1, q.ofLp 0]

theorem countingToMemory1_def (q : CountingSpace) :
    countingToMemory1 q = toStrategy ![q.ofLp 2, q.ofLp 1, q.ofLp 1, q.ofLp 0] := by rfl

@[simp] theorem countingToMemory1_zero (q : CountingSpace) :
    (countingToMemory1 q).ofLp 0 = q.ofLp 2 := by rfl
@[simp] theorem countingToMemory1_one (q : CountingSpace) :
    (countingToMemory1 q).ofLp 1 = q.ofLp 1 := by rfl
@[simp] theorem countingToMemory1_two (q : CountingSpace) :
    (countingToMemory1 q).ofLp 2 = q.ofLp 1 := by rfl
@[simp] theorem countingToMemory1_three (q : CountingSpace) :
    (countingToMemory1 q).ofLp 3 = q.ofLp 0 := by rfl

end Papers.arxiv_2411_09535
