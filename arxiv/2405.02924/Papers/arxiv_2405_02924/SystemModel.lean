module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaomeng Chen, Aimin Li, Shaohua Wu,
   "Optimal Sampling for Uncertainty-of-Information Minimization in a Remote Monitoring System",
   arXiv:2405.02924, https://arxiv.org/abs/2405.02924. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Xiaomeng Chen, Aimin Li, Shaohua Wu,
"Optimal Sampling for Uncertainty-of-Information Minimization in a Remote Monitoring System",
arXiv:2405.02924 (v1), https://arxiv.org/abs/2405.02924.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2405_02924/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Composition.Comp
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# System Model, Packet Kinematics, Binary Entropy, and Belief-State Evolution

This module formalizes the discrete-time remote monitoring system model, binary Markov source
dynamics and canonical Markov chain law, packet sampling and reception kinematics, binary Shannon
entropy and Uncertainty of Information (UoI), and belief-state evolution from Sections II and III-A
(with Appendix A) of Xiaomeng Chen, Aimin Li, and Shaohua Wu, *"Optimal Sampling for
Uncertainty-of-Information Minimization in a Remote Monitoring System"* (`arXiv:2405.02924v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_02924.IsValidMarkovSource`: standing parameter assumptions
  $0 < p \le q < 1$ and $p + q \ne 1$ on the binary Markov source, with concrete numerical
  instances `isValidMarkovSource_fig1` ($p = 0.05, q = 0.2$) and `isValidMarkovSource_fig3`
  ($p = 0.7, q = 0.95$).
* `Papers.arxiv_2405_02924.transitionMatrix`, `pStep`, `qStep`, `transitionMatrix_pow`,
  `pStep_ne_one_sub_qStep`: one-step transition matrix $\mathbf{P}$ and closed-form $n$-step
  transition matrix $\mathbf{P}^n$.
* `Papers.arxiv_2405_02924.samplingTime`, `receptionTime`, `existsUnique_waitingTime_iff`:
  packet sampling timestamps $G_i$, reception timestamps $R_i = G_i + Y_i$, and waiting times
  $Z_i = G_{i+1} - R_i$.
* `Papers.arxiv_2405_02924.binaryEntropy`, `strictConcaveOn_binaryEntropy`,
  `abs_binaryEntropy_sub_le_of_mem_Icc`, `condStateEntropy`, `uoiAtAge`: canonical binary Shannon
  entropy $H(x) = \mathrm{binEntropy}(x) / \ln 2$ and Uncertainty of Information $U(t)$.
* `Papers.arxiv_2405_02924.beliefAtAge`, `reachableBeliefs`, `beliefStep`, `beliefEvol`,
  `beliefMargin`, `equilibriumBelief`, `tendsto_beliefEvol_equilibriumBelief`,
  `stationary_entropy_lt_equilibrium`: belief-state dynamics $\tau^k(\omega)$, invariant compact
  margin $[\delta_0, 1 - \delta_0]$, convergence to $\omega^* = p / (p + q)$, and strict Jensen
  entropy gap.
* `Papers.arxiv_2405_02924.binaryMarkovKernel`, `binaryMarkovChainLaw`,
  `binaryMarkovKernel_pow_apply`, `binaryMarkovChainLaw_dirac_eval_one`,
  `binaryMarkovChainLaw_cond_eval_one`: canonical two-state Markov kernel and path law connecting
  $\mathbf{P}^n$, `beliefAtAge`, and `beliefEvol` to `TauCeti.Probability.markovChainLaw`.

## Source correspondence

* `\label{section II}`, `\label{eq2-2}` (Sec. II, Eqs. (1)–(2)):
  `IsValidMarkovSource`, `transitionMatrix`, `pStep`, `qStep`, `transitionMatrix_pow`, and
  `binaryMarkovKernel`.
* `\label{eq2-3}`, `\label{eq2-7}` (Sec. II, Eqs. (4)–(7)):
  `binaryEntropy`, `condStateEntropy`, `uoiAtAge`, and `condStateEntropy_eq_uoiAtAge`.
* `\label{section III}`, `\label{eq3-2}` (Sec. III-A, Eq. (9)): `beliefAtAge` and
  `reachableBeliefs`.
* `\label{lemmabs}`, `\label{AA}` (Lemma 1, Eq. (10), App. A): `beliefEvol`,
  `markov_belief_update_eq_beliefEvol`, `iterate_beliefStep_eq_beliefEvol`, and `beliefAtAge_add`.
* `\label{eq3-4}`, `\label{eq3-5}` (Corollary 1, Eqs. (11)–(13)): `equilibriumBelief`,
  `tendsto_beliefEvol_equilibriumBelief`, `uoiAtAge_eq_binaryEntropy_beliefAtAge`, and
  `condStateEntropy_eq_binaryEntropy_beliefAtAge`.
-/

public section

namespace Papers.arxiv_2405_02924

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

/-! ### 1. Standing Markov Source Parameters and Intended-Domain Instances -/

/-- Standing parameter constraints on the two-state discrete-time Markov source transition
probabilities $p = \mathrm{P}[S(t+1) = 1 \mid S(t) = 0]$ and
$q = \mathrm{P}[S(t+1) = 0 \mid S(t) = 1]$: $0 < p \le q < 1$ and $p + q \ne 1$. -/
structure IsValidMarkovSource (p q : ℝ) : Prop where
  /-- The transition probability $p$ from state $0$ to state $1$ is strictly positive. -/
  p_pos : 0 < p
  /-- Without loss of generality, $p \le q$. -/
  p_le_q : p ≤ q
  /-- The transition probability $q$ from state $1$ to state $0$ is strictly less than $1$. -/
  q_lt_one : q < 1
  /-- The sum $p + q$ is not equal to $1$, excluding the degenerate memoryless case. -/
  add_ne_one : p + q ≠ 1

/-- Under `IsValidMarkovSource p q`, the transition probability $q$ is strictly positive. -/
theorem IsValidMarkovSource.q_pos {p q : ℝ} (h : IsValidMarkovSource p q) : 0 < q :=
  lt_of_lt_of_le h.p_pos h.p_le_q

/-- Under `IsValidMarkovSource p q`, the transition probability $p$ is strictly less than $1$. -/
theorem IsValidMarkovSource.p_lt_one {p q : ℝ} (h : IsValidMarkovSource p q) : p < 1 :=
  lt_of_le_of_lt h.p_le_q h.q_lt_one

/-- Under `IsValidMarkovSource p q`, the sum $p + q$ is strictly positive. -/
theorem IsValidMarkovSource.add_pos {p q : ℝ} (h : IsValidMarkovSource p q) : 0 < p + q :=
  _root_.add_pos h.p_pos h.q_pos

/-- Under `IsValidMarkovSource p q`, the sum $p + q$ is strictly less than $2$. -/
theorem IsValidMarkovSource.add_lt_two {p q : ℝ} (h : IsValidMarkovSource p q) : p + q < 2 := by
  linarith [h.p_lt_one, h.q_lt_one]

/-- Under `IsValidMarkovSource p q`, the sum $p + q$ is nonzero. -/
theorem IsValidMarkovSource.add_ne_zero {p q : ℝ} (h : IsValidMarkovSource p q) : p + q ≠ 0 :=
  ne_of_gt h.add_pos

/-- Under `IsValidMarkovSource p q`, the eigenvalue $1 - p - q$ has absolute value strictly
less than $1$. -/
theorem IsValidMarkovSource.abs_one_sub_add_lt_one {p q : ℝ} (h : IsValidMarkovSource p q) :
    |1 - p - q| < 1 := by
  rw [abs_lt]
  constructor <;> linarith [h.p_pos, h.p_le_q, h.q_lt_one]

/-- Under `IsValidMarkovSource p q`, the eigenvalue $1 - p - q$ is nonzero. -/
theorem IsValidMarkovSource.one_sub_add_ne_zero {p q : ℝ} (h : IsValidMarkovSource p q) :
    1 - p - q ≠ 0 := by
  intro heq
  apply h.add_ne_one
  linarith

/-- Concrete Markov source parameters $p = 0.05$ and $q = 0.2$ ($p + q = 0.25 < 1$) used in the
numerical evaluations of the slow-mixing monotone regime. -/
theorem isValidMarkovSource_fig1 : IsValidMarkovSource (5 / 100) (20 / 100) where
  p_pos := by norm_num
  p_le_q := by norm_num
  q_lt_one := by norm_num
  add_ne_one := by norm_num

/-- Concrete Markov source parameters $p = 0.7$ and $q = 0.95$ ($p + q = 1.65 > 1$) used in the
numerical evaluations of the oscillatory regime. -/
theorem isValidMarkovSource_fig3 : IsValidMarkovSource (70 / 100) (95 / 100) where
  p_pos := by norm_num
  p_le_q := by norm_num
  q_lt_one := by norm_num
  add_ne_one := by norm_num

/-! ### 2. One-Step and $n$-Step Transition Matrices -/

/-- The one-step state transition matrix $\mathbf{P} = \begin{bmatrix} 1 - p & p \\ q & 1 - q
\end{bmatrix}$ of the binary discrete-time Markov source on states $\mathrm{Fin}\;2$. -/
def transitionMatrix (p q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 - p, p], ![q, 1 - q]]

/-- Definitional unfolding of `transitionMatrix`. -/
theorem transitionMatrix_def (p q : ℝ) :
    transitionMatrix p q = Matrix.of ![![1 - p, p], ![q, 1 - q]] := by
  rfl

@[simp]
theorem transitionMatrix_zero_zero (p q : ℝ) : transitionMatrix p q 0 0 = 1 - p := by rfl

@[simp]
theorem transitionMatrix_zero_one (p q : ℝ) : transitionMatrix p q 0 1 = p := by rfl

@[simp]
theorem transitionMatrix_one_zero (p q : ℝ) : transitionMatrix p q 1 0 = q := by rfl

@[simp]
theorem transitionMatrix_one_one (p q : ℝ) : transitionMatrix p q 1 1 = 1 - q := by rfl

/-- The top row of `transitionMatrix p q` sums to $1$. -/
theorem transitionMatrix_row_sum_zero (p q : ℝ) :
    ∑ j : Fin 2, transitionMatrix p q 0 j = 1 := by
  simp [Fin.sum_univ_two]

/-- The bottom row of `transitionMatrix p q` sums to $1$. -/
theorem transitionMatrix_row_sum_one (p q : ℝ) :
    ∑ j : Fin 2, transitionMatrix p q 1 j = 1 := by
  simp [Fin.sum_univ_two]

/-- The $n$-step transition probability $p^{(n)} = \frac{p - p(1 - p - q)^n}{p + q}$ from state
$0$ to state $1$. -/
noncomputable def pStep (p q : ℝ) (n : ℕ) : ℝ :=
  (p - p * (1 - p - q) ^ n) / (p + q)

/-- Definitional unfolding of `pStep`. -/
theorem pStep_def (p q : ℝ) (n : ℕ) :
    pStep p q n = (p - p * (1 - p - q) ^ n) / (p + q) := by
  rfl

/-- The $n$-step transition probability $q^{(n)} = \frac{q - q(1 - p - q)^n}{p + q}$ from state
$1$ to state $0$. -/
noncomputable def qStep (p q : ℝ) (n : ℕ) : ℝ :=
  (q - q * (1 - p - q) ^ n) / (p + q)

/-- Definitional unfolding of `qStep`. -/
theorem qStep_def (p q : ℝ) (n : ℕ) :
    qStep p q n = (q - q * (1 - p - q) ^ n) / (p + q) := by
  rfl

/-- Parameter-swap symmetry between $q^{(n)}$ and $p^{(n)}$. -/
theorem qStep_eq_pStep_swap (p q : ℝ) (n : ℕ) : qStep p q n = pStep q p n := by
  rw [qStep_def, pStep_def]
  ring_nf

@[simp]
theorem pStep_zero (p q : ℝ) : pStep p q 0 = 0 := by
  simp [pStep_def]

@[simp]
theorem qStep_zero (p q : ℝ) : qStep p q 0 = 0 := by
  simp [qStep_def]

/-- For $p + q \ne 0$, the $1$-step transition probability $p^{(1)}$ equals $p$. -/
theorem pStep_one {p q : ℝ} (hpq : p + q ≠ 0) : pStep p q 1 = p := by
  rw [pStep_def, pow_one]
  field_simp [hpq]
  ring

/-- For $p + q \ne 0$, the $1$-step transition probability $q^{(1)}$ equals $q$. -/
theorem qStep_one {p q : ℝ} (hpq : p + q ≠ 0) : qStep p q 1 = q := by
  rw [qStep_def, pow_one]
  field_simp [hpq]
  ring

/-- For $p + q \ne 0$, $p^{(n)} + q^{(n)} = 1 - (1 - p - q)^n$. -/
theorem pStep_add_qStep {p q : ℝ} (hpq : p + q ≠ 0) (n : ℕ) :
    pStep p q n + qStep p q n = 1 - (1 - p - q) ^ n := by
  rw [pStep_def, qStep_def]
  field_simp [hpq]

/-- For $p + q \ne 0$, $1 - p^{(n)} - q^{(n)} = (1 - p - q)^n$. -/
theorem one_sub_pStep_sub_qStep {p q : ℝ} (hpq : p + q ≠ 0) (n : ℕ) :
    1 - pStep p q n - qStep p q n = (1 - p - q) ^ n := by
  linarith [pStep_add_qStep hpq n]

/-- Under `IsValidMarkovSource p q`, $p^{(n)} \ne 1 - q^{(n)}$ for every $n \in \mathbb{N}$ since
$1 - q^{(n)} - p^{(n)} = (1 - p - q)^n \ne 0$. -/
theorem pStep_ne_one_sub_qStep {p q : ℝ} (h : IsValidMarkovSource p q) (n : ℕ) :
    pStep p q n ≠ 1 - qStep p q n := by
  intro heq
  have hpow : (1 - p - q) ^ n = 0 := by
    rw [← one_sub_pStep_sub_qStep h.add_ne_zero n]
    linarith
  exact pow_ne_zero n h.one_sub_add_ne_zero hpow

private theorem pStep_succ {p q : ℝ} (hpq : p + q ≠ 0) (n : ℕ) :
    pStep p q (n + 1) = pStep p q n * (1 - q) + (1 - pStep p q n) * p := by
  rw [pStep_def, pStep_def, pow_succ]
  field_simp [hpq]
  ring

private theorem convex_step_pos_and_lt_one {p q ω : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) :
    0 < ω * (1 - q) + (1 - ω) * p ∧ ω * (1 - q) + (1 - ω) * p < 1 := by
  constructor
  · rcases eq_or_lt_of_le hω0 with rfl | hω_pos
    · linarith
    · linarith [mul_pos hω_pos (sub_pos.mpr hq1), mul_nonneg (sub_nonneg.mpr hω1) hp0.le]
  · have hsub : 1 - (ω * (1 - q) + (1 - ω) * p) = ω * q + (1 - ω) * (1 - p) := by ring
    suffices 0 < 1 - (ω * (1 - q) + (1 - ω) * p) by linarith
    rw [hsub]
    rcases eq_or_lt_of_le hω0 with rfl | hω_pos
    · linarith
    · linarith [mul_pos hω_pos hq0, mul_nonneg (sub_nonneg.mpr hω1) (sub_pos.mpr hp1).le]

private theorem pStep_bounds_aux {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ n : ℕ, (0 ≤ pStep p q n ∧ pStep p q n ≤ 1) ∧
      (1 ≤ n → 0 < pStep p q n ∧ pStep p q n < 1)
  | 0 => by simp
  | n + 1 => by
    obtain ⟨⟨h0, h1⟩, _⟩ := pStep_bounds_aux hp0 hp1 hq0 hq1 n
    rw [pStep_succ (by linarith) n]
    have hstep := convex_step_pos_and_lt_one hp0 hp1 hq0 hq1 h0 h1
    exact ⟨⟨hstep.1.le, hstep.2.le⟩, fun _ ↦ hstep⟩

/-- For $p, q \in (0, 1)$, the $n$-step transition probability $p^{(n)}$ is nonnegative. -/
theorem pStep_nonneg {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (n : ℕ) : 0 ≤ pStep p q n :=
  (pStep_bounds_aux hp0 hp1 hq0 hq1 n).1.1

/-- For $p, q \in (0, 1)$, the $n$-step transition probability $p^{(n)}$ is at most $1$. -/
theorem pStep_le_one {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (n : ℕ) : pStep p q n ≤ 1 :=
  (pStep_bounds_aux hp0 hp1 hq0 hq1 n).1.2

/-- For $p, q \in (0, 1)$, the $n$-step transition probability $q^{(n)}$ is nonnegative. -/
theorem qStep_nonneg {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (n : ℕ) : 0 ≤ qStep p q n := by
  rw [qStep_eq_pStep_swap]
  exact pStep_nonneg hq0 hq1 hp0 hp1 n

/-- For $p, q \in (0, 1)$, the $n$-step transition probability $q^{(n)}$ is at most $1$. -/
theorem qStep_le_one {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (n : ℕ) : qStep p q n ≤ 1 := by
  rw [qStep_eq_pStep_swap]
  exact pStep_le_one hq0 hq1 hp0 hp1 n

/-- For $p, q \in (0, 1)$ and $1 \le n$, $p^{(n)}$ is strictly positive. -/
theorem pStep_pos {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    {n : ℕ} (hn : 1 ≤ n) : 0 < pStep p q n :=
  ((pStep_bounds_aux hp0 hp1 hq0 hq1 n).2 hn).1

/-- For $p, q \in (0, 1)$ and $1 \le n$, $p^{(n)}$ is strictly less than $1$. -/
theorem pStep_lt_one {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    {n : ℕ} (hn : 1 ≤ n) : pStep p q n < 1 :=
  ((pStep_bounds_aux hp0 hp1 hq0 hq1 n).2 hn).2

/-- For $p, q \in (0, 1)$ and $1 \le n$, $q^{(n)}$ is strictly positive. -/
theorem qStep_pos {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    {n : ℕ} (hn : 1 ≤ n) : 0 < qStep p q n := by
  rw [qStep_eq_pStep_swap]
  exact pStep_pos hq0 hq1 hp0 hp1 hn

/-- For $p, q \in (0, 1)$ and $1 \le n$, $q^{(n)}$ is strictly less than $1$. -/
theorem qStep_lt_one {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    {n : ℕ} (hn : 1 ≤ n) : qStep p q n < 1 := by
  rw [qStep_eq_pStep_swap]
  exact pStep_lt_one hq0 hq1 hp0 hp1 hn

/-- Closed-form expression for the $n$-step transition matrix $\mathbf{P}^n$ of the binary
Markov source when $p + q \ne 0$. -/
theorem transitionMatrix_pow {p q : ℝ} (hpq : p + q ≠ 0) (n : ℕ) :
    (transitionMatrix p q) ^ n =
      Matrix.of ![![1 - pStep p q n, pStep p q n], ![qStep p q n, 1 - qStep p q n]] := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          transitionMatrix_zero_zero, transitionMatrix_zero_one,
          transitionMatrix_one_zero, transitionMatrix_one_one, pStep_def, qStep_def, pow_succ]
        field_simp [hpq]
        ring

/-! ### 3. Packet Sampling, Reception, and Waiting Time Kinematics -/

/-- The sampling timestamp $G_i = \sum_{j=0}^{i-1} (Y_j + Z_j)$ of the $i$-th packet (with
$G_0 = 0$), given transmission delay sequence `Y` and post-reception waiting-time sequence `Z`. -/
def samplingTime (Y Z : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, (Y j + Z j)

/-- Definitional unfolding of `samplingTime`. -/
theorem samplingTime_def (Y Z : ℕ → ℕ) (i : ℕ) :
    samplingTime Y Z i = ∑ j ∈ Finset.range i, (Y j + Z j) := by
  rfl

/-- The reception timestamp $R_i = G_i + Y_i$ of the $i$-th packet at the receiver. -/
def receptionTime (Y Z : ℕ → ℕ) (i : ℕ) : ℕ :=
  samplingTime Y Z i + Y i

/-- Definitional unfolding of `receptionTime`. -/
theorem receptionTime_def (Y Z : ℕ → ℕ) (i : ℕ) :
    receptionTime Y Z i = samplingTime Y Z i + Y i := by
  rfl

@[simp]
theorem samplingTime_zero (Y Z : ℕ → ℕ) : samplingTime Y Z 0 = 0 := by
  simp [samplingTime_def]

/-- The $i$-th reception time equals the $i$-th sampling time plus the $i$-th transmission
delay. -/
theorem receptionTime_eq_add (Y Z : ℕ → ℕ) (i : ℕ) :
    receptionTime Y Z i = samplingTime Y Z i + Y i := by
  rfl

/-- The $(i+1)$-th sampling time equals the $i$-th reception time plus the waiting time $Z_i$. -/
theorem samplingTime_succ (Y Z : ℕ → ℕ) (i : ℕ) :
    samplingTime Y Z (i + 1) = receptionTime Y Z i + Z i := by
  simp only [samplingTime_def, Finset.sum_range_succ, receptionTime_def, add_assoc]

@[simp]
theorem samplingTime_succ_sub_receptionTime (Y Z : ℕ → ℕ) (i : ℕ) :
    samplingTime Y Z (i + 1) - receptionTime Y Z i = Z i := by
  rw [samplingTime_succ, Nat.add_sub_cancel_left]

@[simp]
theorem receptionTime_succ_sub_receptionTime (Y Z : ℕ → ℕ) (i : ℕ) :
    receptionTime Y Z (i + 1) - receptionTime Y Z i = Z i + Y (i + 1) := by
  rw [receptionTime_def, samplingTime_succ, add_assoc, Nat.add_sub_cancel_left]

/-- When every packet experiences a transmission delay of at least one time slot ($Y_i \ge 1$),
the sequence of reception timestamps $R_i$ is strictly increasing. -/
theorem receptionTime_strictMono {Y Z : ℕ → ℕ} (hY : ∀ i, 1 ≤ Y i) :
    StrictMono (receptionTime Y Z) := by
  refine strictMono_nat_of_lt_succ (fun i ↦ ?_)
  have h1 := hY (i + 1)
  simp only [receptionTime_def, samplingTime_succ]
  omega

/-- Reconstructing `samplingTime` from any sampling timestamp sequence $G$ satisfying $G_0 = 0$
and $G_i + Y_i \le G_{i+1}$ via the waiting times $Z_i = G_{i+1} - (G_i + Y_i)$. -/
theorem samplingTime_sub_eq_self (Y : ℕ → ℕ) {G : ℕ → ℕ} (hG0 : G 0 = 0)
    (hGY : ∀ i, G i + Y i ≤ G (i + 1)) :
    samplingTime Y (fun i ↦ G (i + 1) - (G i + Y i)) = G := by
  ext i
  induction i with
  | zero => simp [hG0]
  | succ i ih =>
    rw [samplingTime_succ, receptionTime_def, ih]
    have hle := hGY i
    omega

/-- Given the delay sequence `Y`, the waiting-time sequence `Z` is uniquely determined by its
associated sampling-time sequence `samplingTime Y Z`. -/
theorem waitingTime_unique {Y Z₁ Z₂ : ℕ → ℕ}
    (h : samplingTime Y Z₁ = samplingTime Y Z₂) : Z₁ = Z₂ := by
  ext i
  have hi := congr_fun h i
  have hi1 := congr_fun h (i + 1)
  have hrec1 := samplingTime_succ_sub_receptionTime Y Z₁ i
  have hrec2 := samplingTime_succ_sub_receptionTime Y Z₂ i
  rw [receptionTime_def] at hrec1 hrec2
  omega

/-- Given a transmission delay sequence `Y`, a sampling-time sequence `G` is generated by a
unique waiting-time sequence `Z` (namely $Z_i = G_{i+1} - (G_i + Y_i)$) if and only if
$G_0 = 0$ and $G_i + Y_i \le G_{i+1}$ for all $i$. -/
theorem existsUnique_waitingTime_iff (Y G : ℕ → ℕ) :
    (∃! Z : ℕ → ℕ, G = samplingTime Y Z) ↔ G 0 = 0 ∧ ∀ i, G i + Y i ≤ G (i + 1) := by
  constructor
  · rintro ⟨Z, rfl, _⟩
    refine ⟨samplingTime_zero Y Z, fun i ↦ ?_⟩
    rw [samplingTime_succ, receptionTime_def]
    omega
  · rintro ⟨hG0, hGY⟩
    refine ⟨fun i ↦ G (i + 1) - (G i + Y i), (samplingTime_sub_eq_self Y hG0 hGY).symm, ?_⟩
    intro Z' hZ'
    apply waitingTime_unique (Y := Y)
    rw [← hZ', samplingTime_sub_eq_self Y hG0 hGY]

/-! ### 4. Canonical Binary Shannon Entropy and Uncertainty of Information (UoI) -/

/-- Binary Shannon entropy $H(x) = \mathrm{binEntropy}(x) / \ln 2$ in bits, defined via
Mathlib's canonical `Real.binEntropy`. -/
noncomputable def binaryEntropy (x : ℝ) : ℝ :=
  Real.binEntropy x / Real.log 2

/-- Definitional unfolding of `binaryEntropy`. -/
theorem binaryEntropy_def (x : ℝ) : binaryEntropy x = Real.binEntropy x / Real.log 2 := by
  rfl

/-- Explicit base-$2$ logarithm formula $H(x) = -x \log_2 x - (1 - x) \log_2 (1 - x)$. -/
theorem binaryEntropy_eq_logb (x : ℝ) :
    binaryEntropy x = -x * Real.logb 2 x - (1 - x) * Real.logb 2 (1 - x) := by
  rw [binaryEntropy_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.negMulLog, Real.negMulLog, Real.logb, Real.logb]
  ring

@[simp]
theorem binaryEntropy_zero : binaryEntropy 0 = 0 := by
  simp [binaryEntropy_def]

@[simp]
theorem binaryEntropy_one : binaryEntropy 1 = 0 := by
  simp [binaryEntropy_def]

@[simp]
theorem binaryEntropy_one_sub (x : ℝ) : binaryEntropy (1 - x) = binaryEntropy x := by
  rw [binaryEntropy_def, binaryEntropy_def, Real.binEntropy_one_sub]

/-- The binary Shannon entropy at $x = 1/2$ equals $1$ bit. -/
theorem binaryEntropy_half : binaryEntropy (1 / 2) = 1 := by
  rw [binaryEntropy_def, one_div, Real.binEntropy_two_inv,
    div_self (Real.log_pos one_lt_two).ne']

/-- For $x \in [0, 1]$, the binary Shannon entropy $H(x)$ is nonnegative. -/
theorem binaryEntropy_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ binaryEntropy x :=
  div_nonneg (Real.binEntropy_nonneg hx0 hx1) (Real.log_pos one_lt_two).le

/-- For $x \in (0, 1)$, the binary Shannon entropy $H(x)$ is strictly positive. -/
theorem binaryEntropy_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < binaryEntropy x :=
  div_pos (Real.binEntropy_pos hx0 hx1) (Real.log_pos one_lt_two)

/-- For $x \in [0, 1]$, the binary Shannon entropy $H(x)$ is at most $1$ bit. -/
theorem binaryEntropy_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    binaryEntropy x ≤ 1 := by
  have hconc := Real.strictConcave_binEntropy.concaveOn.2
    ⟨hx0, hx1⟩ ⟨sub_nonneg.mpr hx1, sub_le_self 1 hx0⟩
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * (1 - x) = 1 / 2 := by ring
  simp only [smul_eq_mul, hmid, Real.binEntropy_one_sub] at hconc
  rw [binaryEntropy_def, div_le_one (Real.log_pos one_lt_two)]
  have h2inv : Real.binEntropy (1 / 2) = Real.log 2 := by
    rw [one_div, Real.binEntropy_two_inv]
  linarith [h2inv]

/-- Whenever $x \ne 1/2$, the binary Shannon entropy $H(x)$ is strictly less than $1$ bit. -/
theorem binaryEntropy_lt_one {x : ℝ} (hx : x ≠ 1 / 2) : binaryEntropy x < 1 := by
  rw [binaryEntropy_def, div_lt_one (Real.log_pos one_lt_two), Real.binEntropy_lt_log_two]
  simpa [one_div] using hx

/-- Binary Shannon entropy $H(x)$ is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_binaryEntropy : Continuous binaryEntropy :=
  Real.binEntropy_continuous.div_const _

/-- Binary Shannon entropy $H(x)$ is strictly concave on $[0, 1]$. -/
theorem strictConcaveOn_binaryEntropy : StrictConcaveOn ℝ (Set.Icc 0 1) binaryEntropy := by
  refine ⟨convex_Icc 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsc := Real.strictConcave_binEntropy.2 hx hy hxy ha hb hab
  simp only [binaryEntropy_def, smul_eq_mul] at hsc ⊢
  calc
    a * (Real.binEntropy x / Real.log 2) + b * (Real.binEntropy y / Real.log 2)
      = (a * Real.binEntropy x + b * Real.binEntropy y) / Real.log 2 := by ring
    _ < Real.binEntropy (a * x + b * y) / Real.log 2 :=
        div_lt_div_of_pos_right hsc hlog

/-- Lipschitz bound for `binaryEntropy` on any compact subinterval $[\delta, 1 - \delta]$ with
$0 < \delta \le 1/2$. -/
theorem abs_binaryEntropy_sub_le_of_mem_Icc {δ x y : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hx : x ∈ Set.Icc δ (1 - δ)) (hy : y ∈ Set.Icc δ (1 - δ)) :
    |binaryEntropy x - binaryEntropy y| ≤ (2 * |Real.log δ| / Real.log 2) * |x - y| := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogδ : Real.log δ ≤ 0 := Real.log_nonpos hδ0.le (by linarith)
  have hderiv : ∀ t ∈ Set.Icc δ (1 - δ),
      HasDerivWithinAt binaryEntropy ((Real.log (1 - t) - Real.log t) / Real.log 2)
        (Set.Icc δ (1 - δ)) t := fun t ht ↦ by
    have ht0 : t ≠ 0 := (lt_of_lt_of_le hδ0 ht.1).ne'
    have ht1 : t ≠ 1 := (lt_of_le_of_lt ht.2 (by linarith)).ne
    have hfun : binaryEntropy = fun u ↦ Real.binEntropy u / Real.log 2 := funext binaryEntropy_def
    rw [hfun]
    exact ((Real.hasDerivAt_binEntropy ht0 ht1).div_const (Real.log 2)).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc δ (1 - δ),
      ‖(Real.log (1 - t) - Real.log t) / Real.log 2‖ ≤ 2 * |Real.log δ| / Real.log 2 := by
    intro t ht
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hlog2]
    refine div_le_div_of_nonneg_right ?_ hlog2.le
    have h1 : |Real.log t| ≤ |Real.log δ| := by
      rw [abs_of_nonpos (Real.log_nonpos (le_trans hδ0.le ht.1) (by linarith [ht.2])),
        abs_of_nonpos hlogδ]
      linarith [Real.log_le_log hδ0 ht.1]
    have h2 : |Real.log (1 - t)| ≤ |Real.log δ| := by
      rw [abs_of_nonpos (Real.log_nonpos (by linarith [ht.2]) (by linarith [ht.1])),
        abs_of_nonpos hlogδ]
      linarith [Real.log_le_log hδ0 (by linarith [ht.2] : δ ≤ 1 - t)]
    calc
      |Real.log (1 - t) - Real.log t| ≤ |Real.log (1 - t)| + |Real.log t| := abs_sub _ _
      _ ≤ |Real.log δ| + |Real.log δ| := add_le_add h2 h1
      _ = 2 * |Real.log δ| := by ring
  simpa [Real.norm_eq_abs] using
    (convex_Icc δ (1 - δ)).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hy hx

/-- Conditional Shannon entropy $-\sum_{j \in \{0, 1\}} \mathbf{P}^d_{s, j} \log_2
\mathbf{P}^d_{s, j}$ of the source state at age $d = t - G_i$ given observed state $s$. -/
noncomputable def condStateEntropy (p q : ℝ) (s : Fin 2) (d : ℕ) : ℝ :=
  -∑ j : Fin 2, ((transitionMatrix p q ^ d) s j) * Real.logb 2 ((transitionMatrix p q ^ d) s j)

/-- Definitional unfolding of `condStateEntropy`. -/
theorem condStateEntropy_def (p q : ℝ) (s : Fin 2) (d : ℕ) :
    condStateEntropy p q s d =
      -∑ j : Fin 2,
        ((transitionMatrix p q ^ d) s j) * Real.logb 2 ((transitionMatrix p q ^ d) s j) := by
  rfl

/-- Uncertainty of Information (UoI) at age $d = t - G_i$ given latest observed state
$s \in \mathrm{Fin}\;2$: $H(p^{(d)})$ if $s = 0$ and $H(q^{(d)})$ if $s = 1$. -/
noncomputable def uoiAtAge (p q : ℝ) (s : Fin 2) (d : ℕ) : ℝ :=
  if s = 0 then binaryEntropy (pStep p q d) else binaryEntropy (qStep p q d)

/-- Definitional unfolding of `uoiAtAge`. -/
theorem uoiAtAge_def (p q : ℝ) (s : Fin 2) (d : ℕ) :
    uoiAtAge p q s d =
      if s = 0 then binaryEntropy (pStep p q d) else binaryEntropy (qStep p q d) := by
  rfl

@[simp]
theorem uoiAtAge_zero (p q : ℝ) (d : ℕ) :
    uoiAtAge p q 0 d = binaryEntropy (pStep p q d) := by rfl

@[simp]
theorem uoiAtAge_one (p q : ℝ) (d : ℕ) :
    uoiAtAge p q 1 d = binaryEntropy (qStep p q d) := by rfl

/-- The conditional Shannon entropy of the binary Markov source at age $d$ given observed state
$s$ equals `uoiAtAge p q s d`. -/
theorem condStateEntropy_eq_uoiAtAge {p q : ℝ} (hpq : p + q ≠ 0) (s : Fin 2) (d : ℕ) :
    condStateEntropy p q s d = uoiAtAge p q s d := by
  rw [condStateEntropy_def, uoiAtAge_def, transitionMatrix_pow hpq d, Fin.sum_univ_two]
  fin_cases s <;>
    · simp [binaryEntropy_eq_logb]
      ring

/-- When the latest observed state is $s = 0$, the conditional state entropy at age $d$ is
$H(p^{(d)})$. -/
theorem condStateEntropy_zero {p q : ℝ} (hpq : p + q ≠ 0) (d : ℕ) :
    condStateEntropy p q 0 d = binaryEntropy (pStep p q d) := by
  rw [condStateEntropy_eq_uoiAtAge hpq, uoiAtAge_zero]

/-- When the latest observed state is $s = 1$, the conditional state entropy at age $d$ is
$H(q^{(d)})$. -/
theorem condStateEntropy_one {p q : ℝ} (hpq : p + q ≠ 0) (d : ℕ) :
    condStateEntropy p q 1 d = binaryEntropy (qStep p q d) := by
  rw [condStateEntropy_eq_uoiAtAge hpq, uoiAtAge_one]

/-! ### 5. Belief State Evolution, Invariant Margin, Equilibrium, and Jensen Gap -/

/-- The belief state $\Omega(t) = \mathrm{P}[S(t) = 1 \mid \mathbf{W}(t)]$ at age $d = t - G_i$
given the latest observed state $s$: $p^{(d)}$ if $s = 0$ and $1 - q^{(d)}$ if $s = 1$. -/
noncomputable def beliefAtAge (p q : ℝ) (s : Fin 2) (d : ℕ) : ℝ :=
  if s = 0 then pStep p q d else 1 - qStep p q d

/-- Definitional unfolding of `beliefAtAge`. -/
theorem beliefAtAge_def (p q : ℝ) (s : Fin 2) (d : ℕ) :
    beliefAtAge p q s d = if s = 0 then pStep p q d else 1 - qStep p q d := by
  rfl

@[simp]
theorem beliefAtAge_zero (p q : ℝ) (d : ℕ) : beliefAtAge p q 0 d = pStep p q d := by rfl

@[simp]
theorem beliefAtAge_one (p q : ℝ) (d : ℕ) : beliefAtAge p q 1 d = 1 - qStep p q d := by rfl

/-- The countable set $\{p^{(n)} : n \in \mathbb{N}\} \cup \{1 - q^{(n)} : n \in \mathbb{N}\}$
of reachable belief states of the binary Markov source. -/
noncomputable def reachableBeliefs (p q : ℝ) : Set ℝ :=
  Set.range (pStep p q) ∪ Set.range (fun n : ℕ ↦ 1 - qStep p q n)

/-- Definitional unfolding of `reachableBeliefs`. -/
theorem reachableBeliefs_def (p q : ℝ) :
    reachableBeliefs p q = Set.range (pStep p q) ∪ Set.range (fun n : ℕ ↦ 1 - qStep p q n) := by
  rfl

/-- Every $n$-step transition probability $p^{(n)}$ belongs to `reachableBeliefs p q`. -/
theorem pStep_mem_reachableBeliefs (p q : ℝ) (n : ℕ) : pStep p q n ∈ reachableBeliefs p q :=
  Set.mem_union_left _ ⟨n, rfl⟩

/-- Every complementary $n$-step probability $1 - q^{(n)}$ belongs to `reachableBeliefs p q`. -/
theorem one_sub_qStep_mem_reachableBeliefs (p q : ℝ) (n : ℕ) :
    1 - qStep p q n ∈ reachableBeliefs p q :=
  Set.mem_union_right _ ⟨n, rfl⟩

/-- For $p + q \ne 0$, $p = p^{(1)}$ belongs to `reachableBeliefs p q`. -/
theorem p_mem_reachableBeliefs {p q : ℝ} (hpq : p + q ≠ 0) : p ∈ reachableBeliefs p q :=
  Set.mem_union_left _ ⟨1, pStep_one hpq⟩

/-- For $p + q \ne 0$, $1 - q = 1 - q^{(1)}$ belongs to `reachableBeliefs p q`. -/
theorem one_sub_q_mem_reachableBeliefs {p q : ℝ} (hpq : p + q ≠ 0) :
    1 - q ∈ reachableBeliefs p q :=
  Set.mem_union_right _ ⟨1, by dsimp; rw [qStep_one hpq]⟩

/-- For every observed state $s$ and age $d$, `beliefAtAge p q s d` belongs to
`reachableBeliefs p q`. -/
theorem beliefAtAge_mem_reachableBeliefs (p q : ℝ) (s : Fin 2) (d : ℕ) :
    beliefAtAge p q s d ∈ reachableBeliefs p q := by
  fin_cases s
  · exact pStep_mem_reachableBeliefs p q d
  · exact one_sub_qStep_mem_reachableBeliefs p q d

/-- The one-step belief update operator $\tau(\omega) = \omega (1 - q) + (1 - \omega) p$. -/
def beliefStep (p q : ℝ) (ω : ℝ) : ℝ :=
  ω * (1 - q) + (1 - ω) * p

/-- Definitional unfolding of `beliefStep`. -/
theorem beliefStep_def (p q : ℝ) (ω : ℝ) :
    beliefStep p q ω = ω * (1 - q) + (1 - ω) * p := by
  rfl

/-- The closed-form $k$-step belief evolution operator
$\tau^k(\omega) = \frac{p - p(1 - p - q)^k}{p + q} + \omega (1 - p - q)^k$. -/
noncomputable def beliefEvol (p q : ℝ) (k : ℕ) (ω : ℝ) : ℝ :=
  (p - p * (1 - p - q) ^ k) / (p + q) + ω * (1 - p - q) ^ k

/-- Definitional unfolding of `beliefEvol`. -/
theorem beliefEvol_def (p q : ℝ) (k : ℕ) (ω : ℝ) :
    beliefEvol p q k ω = (p - p * (1 - p - q) ^ k) / (p + q) + ω * (1 - p - q) ^ k := by
  rfl

/-- Decomposition of `beliefEvol p q k ω` as $p^{(k)} + \omega (1 - p - q)^k$. -/
theorem beliefEvol_eq_pStep_add (p q : ℝ) (k : ℕ) (ω : ℝ) :
    beliefEvol p q k ω = pStep p q k + ω * (1 - p - q) ^ k := by
  rfl

/-- At $k = 0$ steps, the belief evolution operator leaves $\omega$ unchanged. -/
theorem beliefEvol_zero {p q : ℝ} (hpq : p + q ≠ 0) (ω : ℝ) : beliefEvol p q 0 ω = ω := by
  rw [beliefEvol_eq_pStep_add, ← one_sub_pStep_sub_qStep hpq 0, pStep_zero, qStep_zero]
  ring

/-- At $k = 1$ step, `beliefEvol p q 1 ω` coincides with `beliefStep p q ω`. -/
theorem beliefEvol_one {p q : ℝ} (hpq : p + q ≠ 0) (ω : ℝ) :
    beliefEvol p q 1 ω = beliefStep p q ω := by
  rw [beliefEvol_eq_pStep_add, pStep_one hpq, pow_one, beliefStep_def]
  ring

/-- Closed-form $k$-step Markov belief update formula:
$\omega (1 - q^{(k)}) + (1 - \omega) p^{(k)} = \tau^k(\omega)$. -/
theorem markov_belief_update_eq_beliefEvol {p q : ℝ} (hpq : p + q ≠ 0) (k : ℕ) (ω : ℝ) :
    ω * (1 - qStep p q k) + (1 - ω) * pStep p q k = beliefEvol p q k ω := by
  calc
    ω * (1 - qStep p q k) + (1 - ω) * pStep p q k
      = pStep p q k + ω * (1 - pStep p q k - qStep p q k) := by ring
    _ = pStep p q k + ω * (1 - p - q) ^ k := by rw [one_sub_pStep_sub_qStep hpq k]
    _ = beliefEvol p q k ω := by rfl

/-- Iterating `beliefStep p q` $k$ times yields `beliefEvol p q k`. -/
theorem iterate_beliefStep_eq_beliefEvol {p q : ℝ} (hpq : p + q ≠ 0) (k : ℕ) (ω : ℝ) :
    (beliefStep p q)^[k] ω = beliefEvol p q k ω := by
  induction k generalizing ω with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    exact (beliefEvol_zero hpq ω).symm
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, beliefStep_def, beliefEvol_def, beliefEvol_def, pow_succ]
    field_simp [hpq]
    ring

/-- Semigroup composition law $\tau^j(\tau^k(\omega)) = \tau^{j+k}(\omega)$. -/
theorem beliefEvol_add {p q : ℝ} (hpq : p + q ≠ 0) (j k : ℕ) (ω : ℝ) :
    beliefEvol p q j (beliefEvol p q k ω) = beliefEvol p q (j + k) ω := by
  rw [← iterate_beliefStep_eq_beliefEvol hpq, ← iterate_beliefStep_eq_beliefEvol hpq,
    ← iterate_beliefStep_eq_beliefEvol hpq, Function.iterate_add_apply]

/-- Advancing the belief $p^{(n)}$ by $k$ steps yields $p^{(n+k)}$. -/
theorem beliefEvol_pStep {p q : ℝ} (hpq : p + q ≠ 0) (k n : ℕ) :
    beliefEvol p q k (pStep p q n) = pStep p q (n + k) := by
  rw [beliefEvol_def, pStep_def, pStep_def, add_comm n k, pow_add]
  field_simp [hpq]
  ring

/-- Advancing the belief $1 - q^{(n)}$ by $k$ steps yields $1 - q^{(n+k)}$. -/
theorem beliefEvol_one_sub_qStep {p q : ℝ} (hpq : p + q ≠ 0) (k n : ℕ) :
    beliefEvol p q k (1 - qStep p q n) = 1 - qStep p q (n + k) := by
  rw [beliefEvol_def, qStep_def, qStep_def, add_comm n k, pow_add]
  field_simp [hpq]
  ring

/-- The belief state at age $d + k$ equals the $k$-step belief evolution applied to age $d$. -/
theorem beliefAtAge_add {p q : ℝ} (hpq : p + q ≠ 0) (s : Fin 2) (d k : ℕ) :
    beliefAtAge p q s (d + k) = beliefEvol p q k (beliefAtAge p q s d) := by
  fin_cases s
  · exact (beliefEvol_pStep hpq k d).symm
  · exact (beliefEvol_one_sub_qStep hpq k d).symm

/-- The reachable belief set `reachableBeliefs p q` is invariant under `beliefEvol p q k`. -/
theorem beliefEvol_mem_reachableBeliefs {p q : ℝ} (hpq : p + q ≠ 0) {ω : ℝ}
    (hω : ω ∈ reachableBeliefs p q) (k : ℕ) :
    beliefEvol p q k ω ∈ reachableBeliefs p q := by
  rcases hω with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · rw [beliefEvol_pStep hpq k n]
    exact pStep_mem_reachableBeliefs p q (n + k)
  · rw [beliefEvol_one_sub_qStep hpq k n]
    exact one_sub_qStep_mem_reachableBeliefs p q (n + k)

/-- For $p, q \in (0, 1)$, the interval $[0, 1]$ is invariant under $k$-step belief evolution. -/
theorem beliefEvol_mem_Icc {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) (k : ℕ) :
    beliefEvol p q k ω ∈ Set.Icc 0 1 := by
  rw [← iterate_beliefStep_eq_beliefEvol (by linarith)]
  induction k with
  | zero => exact hω
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hstep := convex_step_pos_and_lt_one hp0 hp1 hq0 hq1 ih.1 ih.2
    exact ⟨hstep.1.le, hstep.2.le⟩

/-- The invariant compact belief margin $\delta_0 = \min(p, 1 - q) \in (0, 1/2]$. -/
def beliefMargin (p q : ℝ) : ℝ :=
  min p (1 - q)

/-- Definitional unfolding of `beliefMargin`. -/
theorem beliefMargin_def (p q : ℝ) : beliefMargin p q = min p (1 - q) := by
  rfl

/-- Under `IsValidMarkovSource p q`, `beliefMargin p q` is strictly positive. -/
theorem beliefMargin_pos {p q : ℝ} (h : IsValidMarkovSource p q) : 0 < beliefMargin p q :=
  lt_min h.p_pos (sub_pos.mpr h.q_lt_one)

/-- Under `IsValidMarkovSource p q`, `beliefMargin p q` is at most $1/2$. -/
theorem beliefMargin_le_half {p q : ℝ} (h : IsValidMarkovSource p q) :
    beliefMargin p q ≤ 1 / 2 := by
  rw [beliefMargin_def]
  by_cases hp : p ≤ 1 / 2
  · exact le_trans (min_le_left _ _) hp
  · exact le_trans (min_le_right _ _) (by linarith [h.p_le_q])

/-- One belief step maps $[0, 1]$ into $[\delta_0, 1 - \delta_0]$. -/
theorem beliefStep_mem_Icc_margin {p q : ℝ} (h : IsValidMarkovSource p q) {ω : ℝ}
    (hω : ω ∈ Set.Icc 0 1) :
    beliefStep p q ω ∈ Set.Icc (beliefMargin p q) (1 - beliefMargin p q) := by
  have hδp : beliefMargin p q ≤ p := min_le_left _ _
  have hδ1q : beliefMargin p q ≤ 1 - q := min_le_right _ _
  have hδq : beliefMargin p q ≤ q := le_trans hδp h.p_le_q
  have hδ1p : beliefMargin p q ≤ 1 - p := le_trans hδ1q (by linarith [h.p_le_q])
  rw [Set.mem_Icc, beliefStep_def]
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hδ1q hω.1
    have h2 := mul_le_mul_of_nonneg_left hδp (sub_nonneg.mpr hω.2)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hδq hω.1
    have h2 := mul_le_mul_of_nonneg_left hδ1p (sub_nonneg.mpr hω.2)
    linarith

/-- Any positive number $k \ge 1$ of belief steps maps $[0, 1]$ into $[\delta_0, 1 - \delta_0]$. -/
theorem beliefEvol_mem_Icc_margin_of_pos {p q : ℝ} (h : IsValidMarkovSource p q) {ω : ℝ}
    (hω : ω ∈ Set.Icc 0 1) {k : ℕ} (hk : 1 ≤ k) :
    beliefEvol p q k ω ∈ Set.Icc (beliefMargin p q) (1 - beliefMargin p q) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [← iterate_beliefStep_eq_beliefEvol h.add_ne_zero, Function.iterate_succ_apply',
    iterate_beliefStep_eq_beliefEvol h.add_ne_zero]
  exact beliefStep_mem_Icc_margin h
    (beliefEvol_mem_Icc h.p_pos h.p_lt_one h.q_pos h.q_lt_one hω m)

/-- For every observed state $s$ and positive age $d \ge 1$, `beliefAtAge p q s d` lies in
$[\delta_0, 1 - \delta_0]$. -/
theorem beliefAtAge_mem_Icc_margin {p q : ℝ} (h : IsValidMarkovSource p q) (s : Fin 2)
    {d : ℕ} (hd : 1 ≤ d) :
    beliefAtAge p q s d ∈ Set.Icc (beliefMargin p q) (1 - beliefMargin p q) := by
  have h0 : beliefAtAge p q s 0 ∈ Set.Icc 0 1 := by
    fin_cases s <;> simp
  have hadd := beliefAtAge_add h.add_ne_zero s 0 d
  rw [zero_add] at hadd
  rw [hadd]
  exact beliefEvol_mem_Icc_margin_of_pos h h0 hd

/-- The compact margin interval $[\delta_0, 1 - \delta_0]$ is invariant under `beliefEvol p q k`
for all $k \in \mathbb{N}$. -/
theorem beliefEvol_mem_Icc_margin {p q : ℝ} (h : IsValidMarkovSource p q) {ω : ℝ}
    (hω : ω ∈ Set.Icc (beliefMargin p q) (1 - beliefMargin p q)) (k : ℕ) :
    beliefEvol p q k ω ∈ Set.Icc (beliefMargin p q) (1 - beliefMargin p q) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rwa [beliefEvol_zero h.add_ne_zero]
  · have hδ := beliefMargin_pos h
    exact beliefEvol_mem_Icc_margin_of_pos h ⟨by linarith [hω.1], by linarith [hω.2]⟩ hk

/-- Under `IsValidMarkovSource p q`, the open interval $(0, 1)$ is invariant under
`beliefEvol p q k`. -/
theorem beliefEvol_mem_Ioo {p q : ℝ} (h : IsValidMarkovSource p q) {ω : ℝ}
    (hω : ω ∈ Set.Ioo 0 1) (k : ℕ) : beliefEvol p q k ω ∈ Set.Ioo 0 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rwa [beliefEvol_zero h.add_ne_zero]
  · have hm := beliefEvol_mem_Icc_margin_of_pos h ⟨hω.1.le, hω.2.le⟩ hk
    have hδ := beliefMargin_pos h
    exact ⟨lt_of_lt_of_le hδ hm.1, lt_of_le_of_lt hm.2 (by linarith)⟩

/-- The stationary (equilibrium) belief state $\omega^* = \frac{p}{p + q}$ of the binary Markov
source. -/
noncomputable def equilibriumBelief (p q : ℝ) : ℝ :=
  p / (p + q)

/-- Definitional unfolding of `equilibriumBelief`. -/
theorem equilibriumBelief_def (p q : ℝ) : equilibriumBelief p q = p / (p + q) := by
  rfl

/-- Under `IsValidMarkovSource p q`, the equilibrium belief $\omega^*$ is strictly positive. -/
theorem IsValidMarkovSource.equilibriumBelief_pos {p q : ℝ} (h : IsValidMarkovSource p q) :
    0 < equilibriumBelief p q :=
  div_pos h.p_pos h.add_pos

/-- Under `IsValidMarkovSource p q`, $\omega^*$ is strictly less than $1$. -/
theorem IsValidMarkovSource.equilibriumBelief_lt_one {p q : ℝ} (h : IsValidMarkovSource p q) :
    equilibriumBelief p q < 1 := by
  rw [equilibriumBelief_def, div_lt_one h.add_pos]
  linarith [h.q_pos]

/-- Exact geometric decay identity $\tau^k(\omega) - \omega^* = (\omega - \omega^*)(1 - p - q)^k$.
-/
theorem beliefEvol_sub_equilibriumBelief {p q : ℝ} (hpq : p + q ≠ 0) (k : ℕ) (ω : ℝ) :
    beliefEvol p q k ω - equilibriumBelief p q =
      (ω - equilibriumBelief p q) * (1 - p - q) ^ k := by
  apply mul_right_cancel₀ hpq
  rw [beliefEvol_def, equilibriumBelief_def]
  field_simp [hpq]
  ring

/-- The equilibrium belief $\omega^*$ is a fixed point of $\tau^k$ for every $k \in \mathbb{N}$. -/
theorem beliefEvol_equilibriumBelief {p q : ℝ} (hpq : p + q ≠ 0) (k : ℕ) :
    beliefEvol p q k (equilibriumBelief p q) = equilibriumBelief p q := by
  linarith [beliefEvol_sub_equilibriumBelief hpq k (equilibriumBelief p q)]

/-- Whenever $p + q \ne 0$ and $|1 - p - q| < 1$, $\tau^k(\omega) \to \omega^*$ as $k \to \infty$.
-/
theorem tendsto_beliefEvol_equilibriumBelief_of_abs_lt_one {p q : ℝ} (hpq : p + q ≠ 0)
    (habs : |1 - p - q| < 1) (ω : ℝ) :
    Tendsto (fun k : ℕ ↦ beliefEvol p q k ω) atTop (𝓝 (equilibriumBelief p q)) := by
  have hrew : (fun k : ℕ ↦ beliefEvol p q k ω) =
      fun k : ℕ ↦ equilibriumBelief p q + (ω - equilibriumBelief p q) * (1 - p - q) ^ k := by
    ext k
    linarith [beliefEvol_sub_equilibriumBelief hpq k ω]
  rw [hrew]
  simpa using tendsto_const_nhds.add
    (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs))

/-- Under `IsValidMarkovSource p q`, $\tau^k(\omega) \to \omega^*$ as $k \to \infty$. -/
theorem tendsto_beliefEvol_equilibriumBelief {p q : ℝ} (h : IsValidMarkovSource p q) (ω : ℝ) :
    Tendsto (fun k : ℕ ↦ beliefEvol p q k ω) atTop (𝓝 (equilibriumBelief p q)) :=
  tendsto_beliefEvol_equilibriumBelief_of_abs_lt_one h.add_ne_zero h.abs_one_sub_add_lt_one ω

/-- In the positive-eigenvalue regime $p + q < 1$, $\omega \ge \omega^*$ implies
$\tau^k(\omega) \ge \omega^*$ for all $k$. -/
theorem beliefEvol_sub_equilibriumBelief_nonneg_of_add_lt_one {p q : ℝ} (hpq : p + q ≠ 0)
    (hlt : p + q < 1) {ω : ℝ} (hω : equilibriumBelief p q ≤ ω) (k : ℕ) :
    0 ≤ beliefEvol p q k ω - equilibriumBelief p q := by
  rw [beliefEvol_sub_equilibriumBelief hpq k ω]
  exact mul_nonneg (sub_nonneg.mpr hω) (pow_nonneg (by linarith) k)

/-- In the oscillatory regime $1 < p + q$, consecutive deviations $\tau^{k+1}(\omega) - \omega^*$
and $\tau^k(\omega) - \omega^*$ have opposite signs. -/
theorem beliefEvol_sub_equilibriumBelief_alternating_of_one_lt_add {p q : ℝ} (hpq : p + q ≠ 0)
    (hgt : 1 < p + q) (ω : ℝ) (k : ℕ) :
    (beliefEvol p q (k + 1) ω - equilibriumBelief p q) *
      (beliefEvol p q k ω - equilibriumBelief p q) ≤ 0 := by
  rw [beliefEvol_sub_equilibriumBelief hpq (k + 1) ω,
    beliefEvol_sub_equilibriumBelief hpq k ω, pow_succ]
  have hrew :
      (ω - equilibriumBelief p q) * ((1 - p - q) ^ k * (1 - p - q)) *
        ((ω - equilibriumBelief p q) * (1 - p - q) ^ k) =
      ((ω - equilibriumBelief p q) * (1 - p - q) ^ k) ^ 2 * (1 - p - q) := by
    ring
  rw [hrew]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)

/-- Stationary convex-combination identity for the $d$-step beliefs $1 - q^{(d)}$ and $p^{(d)}$:
$\omega^*(1 - q^{(d)}) + (1 - \omega^*)p^{(d)} = \omega^*$. -/
theorem stationary_belief_convex_comb {p q : ℝ} (h : IsValidMarkovSource p q) (d : ℕ) :
    equilibriumBelief p q * (1 - qStep p q d) + (1 - equilibriumBelief p q) * pStep p q d =
      equilibriumBelief p q := by
  rw [markov_belief_update_eq_beliefEvol h.add_ne_zero d,
    beliefEvol_equilibriumBelief h.add_ne_zero d]

/-- Strict Jensen entropy gap: for every age $d \ge 1$, the stationary-weighted conditional
entropy $\omega^* H(1 - q^{(d)}) + (1 - \omega^*) H(p^{(d)})$ is strictly less than the
equilibrium entropy $H(\omega^*)$. -/
theorem stationary_entropy_lt_equilibrium {p q : ℝ} (h : IsValidMarkovSource p q) {d : ℕ}
    (hd : 1 ≤ d) :
    equilibriumBelief p q * binaryEntropy (1 - qStep p q d) +
        (1 - equilibriumBelief p q) * binaryEntropy (pStep p q d) <
      binaryEntropy (equilibriumBelief p q) := by
  have hx : 1 - qStep p q d ∈ Set.Icc 0 1 :=
    ⟨by linarith [qStep_lt_one h.p_pos h.p_lt_one h.q_pos h.q_lt_one hd],
      by linarith [qStep_pos h.p_pos h.p_lt_one h.q_pos h.q_lt_one hd]⟩
  have hy : pStep p q d ∈ Set.Icc 0 1 :=
    ⟨(pStep_pos h.p_pos h.p_lt_one h.q_pos h.q_lt_one hd).le,
      (pStep_lt_one h.p_pos h.p_lt_one h.q_pos h.q_lt_one hd).le⟩
  have hsc := strictConcaveOn_binaryEntropy.2 hx hy (pStep_ne_one_sub_qStep h d).symm
    h.equilibriumBelief_pos (sub_pos.mpr h.equilibriumBelief_lt_one) (by ring)
  simpa only [smul_eq_mul, stationary_belief_convex_comb h d] using hsc

/-- Uncertainty of Information at age $d$ and observed state $s$ equals $H(\Omega(t))$. -/
theorem uoiAtAge_eq_binaryEntropy_beliefAtAge (p q : ℝ) (s : Fin 2) (d : ℕ) :
    uoiAtAge p q s d = binaryEntropy (beliefAtAge p q s d) := by
  fin_cases s
  · rfl
  · simp [uoiAtAge_def, beliefAtAge_def]

/-- For $p + q \ne 0$, the conditional state entropy at age $d$ and observed state $s$ equals
$H(\Omega(t))$. -/
theorem condStateEntropy_eq_binaryEntropy_beliefAtAge {p q : ℝ} (hpq : p + q ≠ 0)
    (s : Fin 2) (d : ℕ) :
    condStateEntropy p q s d = binaryEntropy (beliefAtAge p q s d) := by
  rw [condStateEntropy_eq_uoiAtAge hpq, uoiAtAge_eq_binaryEntropy_beliefAtAge]

/-! ### 6. Canonical Binary Markov Chain Connection -/

private theorem transitionMatrix_entry_nonneg {p q : ℝ} (h : IsValidMarkovSource p q)
    (s j : Fin 2) : 0 ≤ transitionMatrix p q s j := by
  fin_cases s <;> fin_cases j <;> simp <;> linarith [h.p_pos, h.p_lt_one, h.q_pos, h.q_lt_one]

private theorem transitionMatrix_pow_entry_nonneg {p q : ℝ} (h : IsValidMarkovSource p q)
    (n : ℕ) (s j : Fin 2) : 0 ≤ (transitionMatrix p q ^ n) s j := by
  rw [transitionMatrix_pow h.add_ne_zero n]
  fin_cases s <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  · linarith [pStep_le_one h.p_pos h.p_lt_one h.q_pos h.q_lt_one n]
  · exact pStep_nonneg h.p_pos h.p_lt_one h.q_pos h.q_lt_one n
  · exact qStep_nonneg h.p_pos h.p_lt_one h.q_pos h.q_lt_one n
  · linarith [qStep_le_one h.p_pos h.p_lt_one h.q_pos h.q_lt_one n]

private theorem transitionMatrix_row_sum_ofReal {p q : ℝ} (h : IsValidMarkovSource p q)
    (s : Fin 2) : ∑ j : Fin 2, ENNReal.ofReal (transitionMatrix p q s j) = 1 := by
  rw [Fin.sum_univ_two, ← ENNReal.ofReal_add (transitionMatrix_entry_nonneg h s 0)
    (transitionMatrix_entry_nonneg h s 1)]
  fin_cases s <;> simp

/-- The canonical one-step Markov transition kernel on `Fin 2` associated with
`transitionMatrix p q` under `IsValidMarkovSource p q`. -/
noncomputable def binaryMarkovKernel (p q : ℝ) (h : IsValidMarkovSource p q) :
    Kernel (Fin 2) (Fin 2) :=
  Kernel.ofFunOfCountable fun s ↦
    (PMF.ofFintype (fun j : Fin 2 ↦ ENNReal.ofReal (transitionMatrix p q s j))
      (transitionMatrix_row_sum_ofReal h s)).toMeasure

/-- The kernel `binaryMarkovKernel p q h` is a Markov kernel. -/
instance isMarkovKernel_binaryMarkovKernel (p q : ℝ) (h : IsValidMarkovSource p q) :
    IsMarkovKernel (binaryMarkovKernel p q h) where
  isProbabilityMeasure s := by
    change IsProbabilityMeasure (PMF.toMeasure _)
    infer_instance

/-- Singleton evaluation of `binaryMarkovKernel p q h`. -/
@[simp]
theorem binaryMarkovKernel_apply_singleton {p q : ℝ} (h : IsValidMarkovSource p q)
    (s j : Fin 2) :
    binaryMarkovKernel p q h s {j} = ENNReal.ofReal (transitionMatrix p q s j) := by
  change (PMF.ofFintype _ _).toMeasure {j} = _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton j), PMF.ofFintype_apply]

/-- Row-measure representation of `binaryMarkovKernel p q h` as a weighted sum of Dirac masses. -/
theorem binaryMarkovKernel_apply {p q : ℝ} (h : IsValidMarkovSource p q) (s : Fin 2) :
    binaryMarkovKernel p q h s =
      Measure.sum fun j : Fin 2 ↦ ENNReal.ofReal (transitionMatrix p q s j) • Measure.dirac j := by
  ext A _
  rw [Measure.sum_apply _ (MeasurableSet.of_discrete)]
  change (PMF.ofFintype _ _).toMeasure A = _
  rw [PMF.toMeasure_ofFintype_apply _ _ MeasurableSet.of_discrete, tsum_fintype, tsum_fintype]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ A <;> simp [Set.indicator, hj]

/-- Definitional representation of `binaryMarkovKernel p q h` via `Kernel.ofFunOfCountable`. -/
theorem binaryMarkovKernel_def (p q : ℝ) (h : IsValidMarkovSource p q) :
    binaryMarkovKernel p q h =
      Kernel.ofFunOfCountable fun s ↦
        Measure.sum fun j : Fin 2 ↦
          ENNReal.ofReal (transitionMatrix p q s j) • Measure.dirac j := by
  ext s A _
  rw [binaryMarkovKernel_apply]
  rfl

/-- The canonical path-space law of the binary Markov source on `ℕ → Fin 2` with initial state
distribution `μ`, built from `TauCeti.Probability.markovChainLaw`. -/
noncomputable def binaryMarkovChainLaw (p q : ℝ) (h : IsValidMarkovSource p q)
    (μ : Measure (Fin 2)) : Measure (ℕ → Fin 2) :=
  TauCeti.Probability.markovChainLaw μ (binaryMarkovKernel p q h)

/-- Definitional unfolding of `binaryMarkovChainLaw`. -/
theorem binaryMarkovChainLaw_def (p q : ℝ) (h : IsValidMarkovSource p q)
    (μ : Measure (Fin 2)) :
    binaryMarkovChainLaw p q h μ =
      TauCeti.Probability.markovChainLaw μ (binaryMarkovKernel p q h) := by
  rfl

/-- The $n$-th power of `binaryMarkovKernel p q h` has singleton transition probabilities given by
the $n$-th matrix power `(transitionMatrix p q ^ n) s j`. -/
theorem binaryMarkovKernel_pow_apply {p q : ℝ} (h : IsValidMarkovSource p q) (n : ℕ)
    (s j : Fin 2) :
    ((binaryMarkovKernel p q h) ^ n) s {j} = ENNReal.ofReal ((transitionMatrix p q ^ n) s j) := by
  induction n generalizing j with
  | zero =>
    change Kernel.id s {j} = ENNReal.ofReal ((1 : Matrix (Fin 2) (Fin 2) ℝ) s j)
    rw [Kernel.id_apply]
    fin_cases s <;> fin_cases j <;> simp
  | succ n ih =>
    rw [Kernel.pow_succ_apply_eq_lintegral _ _ _ (measurableSet_singleton j), lintegral_fintype,
      Fin.sum_univ_two, ih 0, ih 1, binaryMarkovKernel_apply_singleton,
      binaryMarkovKernel_apply_singleton]
    rw [← ENNReal.ofReal_mul (transitionMatrix_entry_nonneg h 0 j),
      ← ENNReal.ofReal_mul (transitionMatrix_entry_nonneg h 1 j),
      ← ENNReal.ofReal_add (mul_nonneg (transitionMatrix_entry_nonneg h 0 j)
        (transitionMatrix_pow_entry_nonneg h n s 0))
        (mul_nonneg (transitionMatrix_entry_nonneg h 1 j)
          (transitionMatrix_pow_entry_nonneg h n s 1))]
    congr 1
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
    ring

private theorem binaryMarkovKernel_pow_comp_dirac_one {p q : ℝ} (h : IsValidMarkovSource p q)
    (n : ℕ) (s : Fin 2) :
    ((binaryMarkovKernel p q h ^ n) ∘ₘ Measure.dirac s) {1} =
      ENNReal.ofReal ((transitionMatrix p q ^ n) s 1) := by
  rw [Measure.comp_eq_sum_of_countable, Measure.sum_apply _ (measurableSet_singleton 1),
    tsum_fintype, Fin.sum_univ_two]
  fin_cases s <;> simp [binaryMarkovKernel_pow_apply]

/-- Starting from a deterministic state $s \in \mathrm{Fin}\;2$, the probability under
`binaryMarkovChainLaw` that the source is in state $1$ after $n$ steps equals `beliefAtAge`. -/
theorem binaryMarkovChainLaw_dirac_eval_one {p q : ℝ} (h : IsValidMarkovSource p q)
    (s : Fin 2) (n : ℕ) :
    binaryMarkovChainLaw p q h (Measure.dirac s) {x | x n = 1} =
      ENNReal.ofReal (beliefAtAge p q s n) := by
  rw [binaryMarkovChainLaw_def, Measure.markovChainLaw_setOf_apply_eq_comp,
    binaryMarkovKernel_pow_comp_dirac_one h n s, transitionMatrix_pow h.add_ne_zero n]
  fin_cases s <;> simp [beliefAtAge_def]

/-- Starting from the initial distribution $(1 - \omega)\delta_0 + \omega\delta_1$ with
$\omega \in [0, 1]$, the probability under `binaryMarkovChainLaw` that the source is in state $1$
after $k$ steps equals `beliefEvol p q k ω`. -/
theorem binaryMarkovChainLaw_cond_eval_one {p q : ℝ} (h : IsValidMarkovSource p q)
    {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) (k : ℕ) :
    binaryMarkovChainLaw p q h
      (ENNReal.ofReal (1 - ω) • Measure.dirac (0 : Fin 2) +
        ENNReal.ofReal ω • Measure.dirac 1)
      {x | x k = 1} =
      ENNReal.ofReal (beliefEvol p q k ω) := by
  rw [binaryMarkovChainLaw_def, Measure.markovChainLaw_setOf_apply_eq_comp,
    Measure.comp_add, Measure.comp_smul, Measure.comp_smul, FunLike.coe_add, Pi.add_apply,
    FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    binaryMarkovKernel_pow_comp_dirac_one h k 0, binaryMarkovKernel_pow_comp_dirac_one h k 1,
    transitionMatrix_pow h.add_ne_zero k]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
  have hp0 : 0 ≤ pStep p q k := pStep_nonneg h.p_pos h.p_lt_one h.q_pos h.q_lt_one k
  have hq1 : 0 ≤ 1 - qStep p q k :=
    sub_nonneg.mpr (qStep_le_one h.p_pos h.p_lt_one h.q_pos h.q_lt_one k)
  rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hω.2), ← ENNReal.ofReal_mul hω.1,
    ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hω.2) hp0) (mul_nonneg hω.1 hq1),
    add_comm, markov_belief_update_eq_beliefEvol h.add_ne_zero k ω]

end Papers.arxiv_2405_02924
