module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: The Anh Han, Manh Hong Duong, and Matjaz Perc,
"Evolutionary mechanisms that promote cooperation may not promote social welfare",
arXiv:2408.05373 (v1), https://arxiv.org/abs/2408.05373 (J. R. Soc. Interface 21, 20240547, 2024,
DOI 10.1098/rsif.2024.0547). Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
equations, and analytical results translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2408_05373.PrisonersDilemma
public import Papers.arxiv_2408_05373.StationaryDistribution

/-!
# Peer Incentives: Cooperation vs. Social Welfare in the Three-Strategy Prisoner's Dilemma

This module formalizes Section 3.1 (*Peer incentives*, lines 291–327) and Figure 1 (lines 282–288)
of Han, Duong, and Perc (`arXiv:2408.05373v1`):

- **Three-strategy peer incentive payoff matrices**: `peerPunishmentMatrix R S T P δ ε` on
  `Fin 3` (`0` = unconditional cooperator $C$, `1` = unconditional defector $D$, `2` = peer
  punisher $SP$) and `peerRewardMatrix R S T P δ ε` (`0` = $C$, `1` = $D$, `2` = peer rewarder
  $SR$), with entrywise evaluation lemmas and restriction to the two-strategy Prisoner's Dilemma.
- **Total cooperation frequency and social welfare observables**: `peerCoopFreq` summing the
  stationary frequencies of $C$ and $SP$ (or $SR$), together with `peerPunishWelfare` and
  `peerRewardWelfare`.
- **Neutral drift theorem ($\beta = 0$)**: `peerCoopFreq_stationaryDist_zero_beta` proving that for
  all population sizes $N \ge 1$, mutation rates $\mu \in (0, 1]$, and fitness profiles, the total
  equilibrium cooperation frequency equals $2 / 3$.
- **Exact statewise payoff and social welfare decompositions**: expressing
  `matrixStateTotalPayoff` for peer punishment and peer reward in terms of the baseline cooperative
  three-strategy PD payoff `pdThreeStateTotalPayoff`, deriving statewise dominance of peer reward
  over peer punishment for efficient incentives $0 \le \varepsilon \le \delta$ whenever $n_2 \ge 1$,
  and proving the boundary reversal when $\delta < \varepsilon$.
- **Universal asymptotic welfare divergence**: proving positive mutation-path lower bounds on
  mixed $(D, SP)$ and $(SR, C/SR)$ stationary weights across all $N \ge 2$, $\mu \in (0, 1]$, and
  $\beta \in \mathbb{R}$, implying $SW_{PP}(\delta) \to -\infty$ and $SW_{PR}(\delta) \to +\infty$
  as $\delta \to +\infty$.
- **Exact rational misalignment witnesses**: computing the exact rational stationary distributions
  on the benchmark Donation game $(R, S, T, P) = (1, -1, 2, 0)$ at $N = 2$, $\varepsilon = 1$,
  $\beta = \log 2$ to prove strict cooperation-welfare misalignment between peer punishment and
  peer reward ($\mu = 1/100$, $\delta = 2$) as well as monotone divergence of cooperation and
  welfare under stronger peer punishment ($\mu = 1/2$, $\delta = 1$ vs. $\delta = 2$).

## Main declarations

- `peerPunishmentMatrix`, `peerRewardMatrix`: $3 \times 3$ payoff matrices for peer punishment and
  peer reward.
- `peerCoopFreq`, `peerPunishWelfare`, `peerRewardWelfare`: total cooperation frequency and
  stationary per-capita social welfare observables.
- `peerCoopFreq_stationaryDist_zero_beta`: exact $2 / 3$ neutral-drift cooperation frequency.
- `pdThreeStateTotalPayoff`, `matrixStateTotalPayoff_peerPunishmentMatrix`,
  `matrixStateTotalPayoff_peerRewardMatrix`, `matrixStateTotalPayoff_peerPunishment_le_peerReward`,
  `peerPunishWelfare_eq`, `peerRewardWelfare_eq`: exact payoff and welfare decompositions.
- `tendsto_peerPunishWelfare_atTop`, `tendsto_peerRewardWelfare_atTop`: universal asymptotic
  divergence of social welfare as $\delta \to +\infty$.
- `peerPunish_vs_peerReward_misalignment_benchmark`,
  `peerPunish_delta_increase_misalignment_benchmark`: exact rational misalignment witnesses on the
  benchmark Donation game.

## Source correspondence

Anchored to `revised1_-_clean.tex` (`arXiv:2408.05373v1`),
Section 3.1 (*Peer incentives*, lines 291–327) and Figure 1
(`\label{fig:peerincentives_vary_impact}`, lines 282–288).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_05373

open scoped BigOperators Matrix Topology
open Filter Finset ProbabilityTheory

section PeerIncentiveMatrices

/-- Three-strategy payoff matrix on `Fin 3` (`0` = $C$, `1` = $D$, `2` = $SP$) for peer
punishment, where $SP$ cooperates in the Prisoner's Dilemma and pays cost $\varepsilon$ to reduce
a defective co-player's payoff by $\delta$. -/
def peerPunishmentMatrix (R S T P δ ε : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 1 then S else R)
    else if i = 1 then (if j = 0 then T else if j = 1 then P else T - δ)
    else (if j = 1 then S - ε else R)

/-- Definitional equality for `peerPunishmentMatrix`. -/
theorem peerPunishmentMatrix_def (R S T P δ ε : ℝ) :
    peerPunishmentMatrix R S T P δ ε =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 1 then S else R)
        else if i = 1 then (if j = 0 then T else if j = 1 then P else T - δ)
        else (if j = 1 then S - ε else R) :=
  rfl

/-- Entrywise evaluation of `peerPunishmentMatrix`. -/
@[simp, grind =]
theorem peerPunishmentMatrix_apply (R S T P δ ε : ℝ) (i j : Fin 3) :
    peerPunishmentMatrix R S T P δ ε i j =
      if i = 0 then (if j = 1 then S else R)
      else if i = 1 then (if j = 0 then T else if j = 1 then P else T - δ)
      else (if j = 1 then S - ε else R) :=
  rfl

/-- Three-strategy payoff matrix on `Fin 3` (`0` = $C$, `1` = $D$, `2` = $SR$) for peer reward,
where $SR$ cooperates in the Prisoner's Dilemma and pays cost $\varepsilon$ to increase a
cooperative co-player's payoff by $\delta$. -/
def peerRewardMatrix (R S T P δ ε : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then R else if j = 1 then S else R + δ)
    else if i = 1 then (if j = 0 then T else if j = 1 then P else T)
    else (if j = 0 then R - ε else if j = 1 then S else R - ε + δ)

/-- Definitional equality for `peerRewardMatrix`. -/
theorem peerRewardMatrix_def (R S T P δ ε : ℝ) :
    peerRewardMatrix R S T P δ ε =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then R else if j = 1 then S else R + δ)
        else if i = 1 then (if j = 0 then T else if j = 1 then P else T)
        else (if j = 0 then R - ε else if j = 1 then S else R - ε + δ) :=
  rfl

/-- Entrywise evaluation of `peerRewardMatrix`. -/
@[simp, grind =]
theorem peerRewardMatrix_apply (R S T P δ ε : ℝ) (i j : Fin 3) :
    peerRewardMatrix R S T P δ ε i j =
      if i = 0 then (if j = 0 then R else if j = 1 then S else R + δ)
      else if i = 1 then (if j = 0 then T else if j = 1 then P else T)
      else (if j = 0 then R - ε else if j = 1 then S else R - ε + δ) :=
  rfl

/-- The $(C, D)$ top-left $2 \times 2$ submatrix of `peerPunishmentMatrix` coincides with
`pdPayoffMatrix R S T P`. -/
theorem peerPunishmentMatrix_submatrix_two (R S T P δ ε : ℝ) (i j : Fin 2) :
    peerPunishmentMatrix R S T P δ ε ⟨i, by omega⟩ ⟨j, by omega⟩ = pdPayoffMatrix R S T P i j := by
  fin_cases i <;> fin_cases j <;> simp

/-- The $(C, D)$ top-left $2 \times 2$ submatrix of `peerRewardMatrix` coincides with
`pdPayoffMatrix R S T P`. -/
theorem peerRewardMatrix_submatrix_two (R S T P δ ε : ℝ) (i j : Fin 2) :
    peerRewardMatrix R S T P δ ε ⟨i, by omega⟩ ⟨j, by omega⟩ = pdPayoffMatrix R S T P i j := by
  fin_cases i <;> fin_cases j <;> simp

/-- At zero incentive impact and cost ($\delta = 0, \varepsilon = 0$), `peerPunishmentMatrix` and
`peerRewardMatrix` coincide identically. -/
theorem peerPunishmentMatrix_zero_eq_peerRewardMatrix_zero (R S T P : ℝ) :
    peerPunishmentMatrix R S T P 0 0 = peerRewardMatrix R S T P 0 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end PeerIncentiveMatrices

section ObservablesAndNeutralDrift

/-- Total long-term cooperation frequency $f_C + f_{SP}$ (or $f_C + f_{SR}$) summing the
stationary frequencies of unconditional cooperators (`0`) and peer incentivizers (`2`). -/
noncomputable def peerCoopFreq {N : ℕ} (p : PopulationState 3 N → ℝ) : ℝ :=
  strategyFreq p 0 + strategyFreq p 2

/-- Definitional equality for `peerCoopFreq`. -/
theorem peerCoopFreq_def {N : ℕ} (p : PopulationState 3 N → ℝ) :
    peerCoopFreq p = strategyFreq p 0 + strategyFreq p 2 :=
  rfl

/-- `peerCoopFreq p` is nonnegative for any probability distribution `p`. -/
theorem peerCoopFreq_nonneg {N : ℕ} {p : PopulationState 3 N → ℝ} (hp : IsProbDist p) :
    0 ≤ peerCoopFreq p :=
  add_nonneg (strategyFreq_nonneg hp 0) (strategyFreq_nonneg hp 2)

/-- Total cooperation frequency and defection frequency sum to `1` when `1 ≤ N`. -/
theorem peerCoopFreq_add_defectFreq {N : ℕ} (hN : 1 ≤ N) {p : PopulationState 3 N → ℝ}
    (hp : IsProbDist p) : peerCoopFreq p + strategyFreq p 1 = 1 := by
  have hsum := sum_strategyFreq_eq_one hN hp
  rw [Fin.sum_univ_three] at hsum
  rw [peerCoopFreq_def]
  linarith

/-- `peerCoopFreq p` is at most `1` when `1 ≤ N` and `p` is a probability distribution. -/
theorem peerCoopFreq_le_one {N : ℕ} (hN : 1 ≤ N) {p : PopulationState 3 N → ℝ}
    (hp : IsProbDist p) : peerCoopFreq p ≤ 1 := by
  linarith [peerCoopFreq_add_defectFreq hN hp, strategyFreq_nonneg hp 1]

/-- Stationary per-capita social welfare $SW_{PP}$ under peer punishment. -/
noncomputable def peerPunishWelfare {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (β R S T P δ ε : ℝ) : ℝ :=
  socialWelfare (matrixStateTotalPayoff (peerPunishmentMatrix R S T P δ ε))
    (stationaryDist (by omega) hN hμ0 hμ1 β
      (pairwiseFitness (peerPunishmentMatrix R S T P δ ε)))

/-- Definitional equality for `peerPunishWelfare`. -/
theorem peerPunishWelfare_def {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (β R S T P δ ε : ℝ) :
    peerPunishWelfare hN hμ0 hμ1 β R S T P δ ε =
      socialWelfare (matrixStateTotalPayoff (peerPunishmentMatrix R S T P δ ε))
        (stationaryDist (by omega) hN hμ0 hμ1 β
          (pairwiseFitness (peerPunishmentMatrix R S T P δ ε))) :=
  rfl

/-- Stationary per-capita social welfare $SW_{PR}$ under peer reward. -/
noncomputable def peerRewardWelfare {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (β R S T P δ ε : ℝ) : ℝ :=
  socialWelfare (matrixStateTotalPayoff (peerRewardMatrix R S T P δ ε))
    (stationaryDist (by omega) hN hμ0 hμ1 β
      (pairwiseFitness (peerRewardMatrix R S T P δ ε)))

/-- Definitional equality for `peerRewardWelfare`. -/
theorem peerRewardWelfare_def {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (β R S T P δ ε : ℝ) :
    peerRewardWelfare hN hμ0 hμ1 β R S T P δ ε =
      socialWelfare (matrixStateTotalPayoff (peerRewardMatrix R S T P δ ε))
        (stationaryDist (by omega) hN hμ0 hμ1 β
          (pairwiseFitness (peerRewardMatrix R S T P δ ε))) :=
  rfl

/-- **Neutral drift theorem ($\beta = 0$)**: for all $N \ge 1$, $\mu \in (0, 1]$, and any fitness
profile `f`, total equilibrium cooperation frequency equals $2 / 3$. -/
theorem peerCoopFreq_stationaryDist_zero_beta {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (f : PopulationState 3 N → Fin 3 → ℝ) :
    peerCoopFreq (stationaryDist (by omega) hN hμ0 hμ1 0 f) = 2 / 3 := by
  rw [peerCoopFreq_def, strategyFreq_stationaryDist_zero_beta,
    strategyFreq_stationaryDist_zero_beta]
  norm_num

end ObservablesAndNeutralDrift

section PayoffAndWelfareDecompositions

/-- Baseline three-strategy Prisoner's Dilemma total population payoff when strategy `2`
cooperates in the underlying PD without paying or conferring incentives. -/
noncomputable def pdThreeStateTotalPayoff (R S T P : ℝ) {N : ℕ} (n : PopulationState 3 N) : ℝ :=
  (((n.1 0 : ℕ) + (n.1 2 : ℕ) : ℝ) *
      (((n.1 0 : ℕ) + (n.1 2 : ℕ) - 1 : ℝ) * R + (n.1 1 : ℕ) * S) +
    (n.1 1 : ℕ) * (((n.1 0 : ℕ) + (n.1 2 : ℕ) : ℝ) * T + ((n.1 1 : ℕ) - 1 : ℝ) * P)) /
    ((N : ℝ) - 1)

/-- Definitional equality for `pdThreeStateTotalPayoff`. -/
theorem pdThreeStateTotalPayoff_def (R S T P : ℝ) {N : ℕ} (n : PopulationState 3 N) :
    pdThreeStateTotalPayoff R S T P n =
      (((n.1 0 : ℕ) + (n.1 2 : ℕ) : ℝ) *
          (((n.1 0 : ℕ) + (n.1 2 : ℕ) - 1 : ℝ) * R + (n.1 1 : ℕ) * S) +
        (n.1 1 : ℕ) * (((n.1 0 : ℕ) + (n.1 2 : ℕ) : ℝ) * T + ((n.1 1 : ℕ) - 1 : ℝ) * P)) /
        ((N : ℝ) - 1) :=
  rfl

private lemma cast_mul_cast_sub_one (k : ℕ) :
    ((k : ℝ) * (((k - 1 : ℕ) : ℝ))) = (k : ℝ) * ((k : ℝ) - 1) := by
  cases k with
  | zero => simp
  | succ m =>
    push_cast
    ring

private lemma matrixStateTotalPayoff_three_expand (A : Matrix (Fin 3) (Fin 3) ℝ) {N : ℕ}
    (n : PopulationState 3 N) :
    matrixStateTotalPayoff A n =
      (((n.1 0 : ℕ) : ℝ) *
          ((((n.1 0 : ℕ) : ℝ) - 1) * A 0 0 +
            ((n.1 1 : ℕ) : ℝ) * A 0 1 + ((n.1 2 : ℕ) : ℝ) * A 0 2) +
        ((n.1 1 : ℕ) : ℝ) *
          (((n.1 0 : ℕ) : ℝ) * A 1 0 +
            (((n.1 1 : ℕ) : ℝ) - 1) * A 1 1 + ((n.1 2 : ℕ) : ℝ) * A 1 2) +
        ((n.1 2 : ℕ) : ℝ) *
          (((n.1 0 : ℕ) : ℝ) * A 2 0 +
            ((n.1 1 : ℕ) : ℝ) * A 2 1 + (((n.1 2 : ℕ) : ℝ) - 1) * A 2 2)) / ((N : ℝ) - 1) := by
  rw [matrixStateTotalPayoff_def, stateTotalPayoff_def, Fin.sum_univ_three]
  simp only [pairwiseFitness_def]
  have he0 : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
  have he2 : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
  rw [he0, he1, he2, Finset.sum_pair (by decide), Finset.sum_pair (by decide),
    Finset.sum_pair (by decide)]
  simp_rw [← mul_div_assoc]
  rw [← add_div, ← add_div]
  congr 1
  have h0 := cast_mul_cast_sub_one (n.1 0 : ℕ)
  have h1 := cast_mul_cast_sub_one (n.1 1 : ℕ)
  have h2 := cast_mul_cast_sub_one (n.1 2 : ℕ)
  calc ((n.1 0 : ℕ) : ℝ) *
          ((((n.1 0 : ℕ) - 1 : ℕ) : ℝ) * A 0 0 +
            (((n.1 1 : ℕ) : ℝ) * A 0 1 + ((n.1 2 : ℕ) : ℝ) * A 0 2)) +
        ((n.1 1 : ℕ) : ℝ) *
          ((((n.1 1 : ℕ) - 1 : ℕ) : ℝ) * A 1 1 +
            (((n.1 0 : ℕ) : ℝ) * A 1 0 + ((n.1 2 : ℕ) : ℝ) * A 1 2)) +
        ((n.1 2 : ℕ) : ℝ) *
          ((((n.1 2 : ℕ) - 1 : ℕ) : ℝ) * A 2 2 +
            (((n.1 0 : ℕ) : ℝ) * A 2 0 + ((n.1 1 : ℕ) : ℝ) * A 2 1)) =
      ((n.1 0 : ℕ) : ℝ) * (((n.1 0 : ℕ) - 1 : ℕ) : ℝ) * A 0 0 +
        ((n.1 0 : ℕ) : ℝ) * (((n.1 1 : ℕ) : ℝ) * A 0 1 + ((n.1 2 : ℕ) : ℝ) * A 0 2) +
        (((n.1 1 : ℕ) : ℝ) * (((n.1 1 : ℕ) - 1 : ℕ) : ℝ) * A 1 1 +
          ((n.1 1 : ℕ) : ℝ) * (((n.1 0 : ℕ) : ℝ) * A 1 0 + ((n.1 2 : ℕ) : ℝ) * A 1 2)) +
        (((n.1 2 : ℕ) : ℝ) * (((n.1 2 : ℕ) - 1 : ℕ) : ℝ) * A 2 2 +
          ((n.1 2 : ℕ) : ℝ) * (((n.1 0 : ℕ) : ℝ) * A 2 0 + ((n.1 1 : ℕ) : ℝ) * A 2 1)) := by
        ring
    _ = ((n.1 0 : ℕ) : ℝ) * ((n.1 0 : ℝ) - 1) * A 0 0 +
        ((n.1 0 : ℕ) : ℝ) * (((n.1 1 : ℕ) : ℝ) * A 0 1 + ((n.1 2 : ℕ) : ℝ) * A 0 2) +
        (((n.1 1 : ℕ) : ℝ) * ((n.1 1 : ℝ) - 1) * A 1 1 +
          ((n.1 1 : ℕ) : ℝ) * (((n.1 0 : ℕ) : ℝ) * A 1 0 + ((n.1 2 : ℕ) : ℝ) * A 1 2)) +
        (((n.1 2 : ℕ) : ℝ) * ((n.1 2 : ℝ) - 1) * A 2 2 +
          ((n.1 2 : ℕ) : ℝ) * (((n.1 0 : ℕ) : ℝ) * A 2 0 + ((n.1 1 : ℕ) : ℝ) * A 2 1)) := by
        rw [h0, h1, h2]
    _ = ((n.1 0 : ℕ) : ℝ) *
          ((((n.1 0 : ℕ) : ℝ) - 1) * A 0 0 +
            ((n.1 1 : ℕ) : ℝ) * A 0 1 + ((n.1 2 : ℕ) : ℝ) * A 0 2) +
        ((n.1 1 : ℕ) : ℝ) *
          (((n.1 0 : ℕ) : ℝ) * A 1 0 +
            (((n.1 1 : ℕ) : ℝ) - 1) * A 1 1 + ((n.1 2 : ℕ) : ℝ) * A 1 2) +
        ((n.1 2 : ℕ) : ℝ) *
          (((n.1 0 : ℕ) : ℝ) * A 2 0 +
            ((n.1 1 : ℕ) : ℝ) * A 2 1 + (((n.1 2 : ℕ) : ℝ) - 1) * A 2 2) := by
        ring

/-- **Exact statewise payoff decomposition for peer punishment**: total state payoff equals the
baseline three-strategy PD payoff minus the bilateral punishment loss
$n_1 n_2 (\delta + \varepsilon) / (N - 1)$. -/
theorem matrixStateTotalPayoff_peerPunishmentMatrix (R S T P δ ε : ℝ) {N : ℕ}
    (n : PopulationState 3 N) :
    matrixStateTotalPayoff (peerPunishmentMatrix R S T P δ ε) n =
      pdThreeStateTotalPayoff R S T P n -
        (((n.1 1 : ℕ) : ℝ) * ((n.1 2 : ℕ) : ℝ) / ((N : ℝ) - 1)) * (δ + ε) := by
  rw [matrixStateTotalPayoff_three_expand, pdThreeStateTotalPayoff_def]
  simp only [peerPunishmentMatrix_apply, (by decide : (0 : Fin 3) ≠ 1),
    (by decide : (1 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 0),
    (by decide : (2 : Fin 3) ≠ 1), ↓reduceIte]
  ring

/-- **Exact statewise payoff decomposition for peer reward**: total state payoff equals the
baseline three-strategy PD payoff plus the cooperative reward gain
$n_2 (n_0 + n_2 - 1)(\delta - \varepsilon) / (N - 1)$. -/
theorem matrixStateTotalPayoff_peerRewardMatrix (R S T P δ ε : ℝ) {N : ℕ}
    (n : PopulationState 3 N) :
    matrixStateTotalPayoff (peerRewardMatrix R S T P δ ε) n =
      pdThreeStateTotalPayoff R S T P n +
        (((n.1 2 : ℕ) : ℝ) * (((n.1 0 : ℕ) : ℝ) + ((n.1 2 : ℕ) : ℝ) - 1) / ((N : ℝ) - 1)) *
          (δ - ε) := by
  rw [matrixStateTotalPayoff_three_expand, pdThreeStateTotalPayoff_def]
  simp only [peerRewardMatrix_apply, (by decide : (1 : Fin 3) ≠ 0),
    (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1), ↓reduceIte]
  ring

/-- **Statewise welfare dominance of efficient peer reward over peer punishment**: for $N \ge 2$,
$0 \le \varepsilon \le \delta$, and any state with at least one peer incentivizer ($n_2 \ge 1$),
peer reward achieves at least the total payoff of peer punishment, with strict inequality whenever
$n_1 \ge 1$ and $\delta + \varepsilon > 0$, or $n_0 + n_2 \ge 2$ and $\delta > \varepsilon$. -/
theorem matrixStateTotalPayoff_peerPunishment_le_peerReward {N : ℕ} (hN : 2 ≤ N)
    (R S T P : ℝ) {δ ε : ℝ} (hε : 0 ≤ ε) (hεδ : ε ≤ δ) {n : PopulationState 3 N}
    (hn2 : 1 ≤ (n.1 2 : ℕ)) :
    matrixStateTotalPayoff (peerPunishmentMatrix R S T P δ ε) n ≤
      matrixStateTotalPayoff (peerRewardMatrix R S T P δ ε) n ∧
    ((1 ≤ (n.1 1 : ℕ) ∧ 0 < δ + ε) ∨ (2 ≤ (n.1 0 : ℕ) + (n.1 2 : ℕ) ∧ ε < δ) →
      matrixStateTotalPayoff (peerPunishmentMatrix R S T P δ ε) n <
        matrixStateTotalPayoff (peerRewardMatrix R S T P δ ε) n) := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hn2_pos : (0 : ℝ) < ((n.1 2 : ℕ) : ℝ) := by exact_mod_cast hn2
  have hn02_ge : (0 : ℝ) ≤ ((n.1 0 : ℕ) : ℝ) + ((n.1 2 : ℕ) : ℝ) - 1 := by
    have : (1 : ℝ) ≤ ((n.1 2 : ℕ) : ℝ) := by exact_mod_cast hn2
    linarith [Nat.cast_nonneg (α := ℝ) (n.1 0 : ℕ)]
  have hpun_term :
      0 ≤ (((n.1 1 : ℕ) : ℝ) * ((n.1 2 : ℕ) : ℝ) / ((N : ℝ) - 1)) * (δ + ε) :=
    mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hn2_pos.le) hN1.le) (by linarith)
  have hrew_term :
      0 ≤ (((n.1 2 : ℕ) : ℝ) * (((n.1 0 : ℕ) : ℝ) + ((n.1 2 : ℕ) : ℝ) - 1) / ((N : ℝ) - 1)) *
        (δ - ε) :=
    mul_nonneg (div_nonneg (mul_nonneg hn2_pos.le hn02_ge) hN1.le) (by linarith)
  rw [matrixStateTotalPayoff_peerPunishmentMatrix, matrixStateTotalPayoff_peerRewardMatrix]
  refine ⟨by linarith, fun hstrict ↦ ?_⟩
  rcases hstrict with ⟨hn1, hde_pos⟩ | ⟨hn02, hlt⟩
  · have hn1_pos : (0 : ℝ) < ((n.1 1 : ℕ) : ℝ) := by exact_mod_cast hn1
    have hpun_pos :
        0 < (((n.1 1 : ℕ) : ℝ) * ((n.1 2 : ℕ) : ℝ) / ((N : ℝ) - 1)) * (δ + ε) :=
      mul_pos (div_pos (mul_pos hn1_pos hn2_pos) hN1) hde_pos
    linarith
  · have hn02_pos : (0 : ℝ) < ((n.1 0 : ℕ) : ℝ) + ((n.1 2 : ℕ) : ℝ) - 1 := by
      have : (2 : ℝ) ≤ ((n.1 0 : ℕ) : ℝ) + ((n.1 2 : ℕ) : ℝ) := by exact_mod_cast hn02
      linarith
    have hrew_pos :
        0 < (((n.1 2 : ℕ) : ℝ) * (((n.1 0 : ℕ) : ℝ) + ((n.1 2 : ℕ) : ℝ) - 1) / ((N : ℝ) - 1)) *
          (δ - ε) :=
      mul_pos (div_pos (mul_pos hn2_pos hn02_pos) hN1) (sub_pos.mpr hlt)
    linarith

/-- Boundary reversal when incentive impact is strictly smaller than cost ($\delta < \varepsilon$):
in the homogeneous peer-rewarder state `(0, 0, 2)` ($N = 2$), peer reward achieves strictly lower
total payoff than peer punishment. -/
theorem matrixStateTotalPayoff_peerReward_lt_peerPunishment_of_lt (R S T P : ℝ) {δ ε : ℝ}
    (hδε : δ < ε) :
    let n002 : PopulationState 3 2 :=
      Subtype.mk ![0, 0, 2] (by simp [Fin.sum_univ_three])
    matrixStateTotalPayoff (peerRewardMatrix R S T P δ ε) n002 <
      matrixStateTotalPayoff (peerPunishmentMatrix R S T P δ ε) n002 := by
  intro n002
  rw [matrixStateTotalPayoff_peerPunishmentMatrix, matrixStateTotalPayoff_peerRewardMatrix]
  have h0 : (n002.1 0 : ℕ) = 0 := rfl
  have h1 : (n002.1 1 : ℕ) = 0 := rfl
  have h2 : (n002.1 2 : ℕ) = 2 := rfl
  simp only [h0, h1, h2, Nat.cast_zero, Nat.cast_ofNat]
  linarith

/-- Stationary social welfare decomposition for peer punishment. -/
theorem peerPunishWelfare_eq {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (β R S T P δ ε : ℝ) :
    let p := stationaryDist (by omega) hN hμ0 hμ1 β
      (pairwiseFitness (peerPunishmentMatrix R S T P δ ε))
    peerPunishWelfare hN hμ0 hμ1 β R S T P δ ε =
      socialWelfare (pdThreeStateTotalPayoff R S T P) p -
        ((δ + ε) / ((N : ℝ) * ((N : ℝ) - 1))) *
          ∑ n : PopulationState 3 N, ((n.1 1 : ℕ) : ℝ) * ((n.1 2 : ℕ) : ℝ) * p n := by
  intro p
  rw [peerPunishWelfare_def, socialWelfare_def, socialWelfare_def]
  simp_rw [matrixStateTotalPayoff_peerPunishmentMatrix, sub_mul, sub_div, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  dsimp only [p]
  have hden : ((N : ℝ) * ((N : ℝ) - 1))⁻¹ = ((N : ℝ) - 1)⁻¹ * (N : ℝ)⁻¹ := mul_inv_rev _ _
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, hden]
  ring

/-- Stationary social welfare decomposition for peer reward. -/
theorem peerRewardWelfare_eq {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (β R S T P δ ε : ℝ) :
    let p := stationaryDist (by omega) hN hμ0 hμ1 β
      (pairwiseFitness (peerRewardMatrix R S T P δ ε))
    peerRewardWelfare hN hμ0 hμ1 β R S T P δ ε =
      socialWelfare (pdThreeStateTotalPayoff R S T P) p +
        ((δ - ε) / ((N : ℝ) * ((N : ℝ) - 1))) *
          ∑ n : PopulationState 3 N,
            ((n.1 2 : ℕ) : ℝ) * (((n.1 0 : ℕ) : ℝ) + ((n.1 2 : ℕ) : ℝ) - 1) * p n := by
  intro p
  rw [peerRewardWelfare_def, socialWelfare_def, socialWelfare_def]
  simp_rw [matrixStateTotalPayoff_peerRewardMatrix, add_mul, add_div, Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  dsimp only [p]
  have hden : ((N : ℝ) * ((N : ℝ) - 1))⁻¹ = ((N : ℝ) - 1)⁻¹ * (N : ℝ)⁻¹ := mul_inv_rev _ _
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, hden]
  ring

end PayoffAndWelfareDecompositions

section AsymptoticWelfareDivergence

private lemma mutation_step_lower_bound {N : ℕ} (hN : 2 ≤ N) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (β : ℝ) (f : PopulationState 3 N → Fin 3 → ℝ) (n : PopulationState 3 N) (i j : Fin 3)
    (hij : i ≠ j) (hi : 1 ≤ (n.1 i : ℕ)) :
    μ / (2 * (N : ℝ)) ≤
      evolTransitionMatrix 3 N μ β f n (popStep n i j hij hi) := by
  rw [evolTransitionMatrix_popStep, stepTransitionProb_def]
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hni : (1 : ℝ) / (N : ℝ) ≤ ((n.1 i : ℕ) : ℝ) / (N : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ hNpos.le
    exact_mod_cast hi
  have himit :
      0 ≤ (1 - μ) * (((n.1 j : ℕ) : ℝ) / (N : ℝ)) * fermiProb β (f n i) (f n j) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hμ1) (div_nonneg (Nat.cast_nonneg _) hNpos.le))
      (fermiProb_nonneg β _ _)
  have hmut : μ / (2 * (N : ℝ)) = (1 / (N : ℝ)) * (μ / ((3 : ℝ) - 1)) := by ring
  rw [hmut]
  calc (1 / (N : ℝ)) * (μ / ((3 : ℝ) - 1)) ≤
        (((n.1 i : ℕ) : ℝ) / (N : ℝ)) * (μ / ((3 : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_right hni (div_nonneg hμ0.le (by norm_num))
    _ ≤ (((n.1 i : ℕ) : ℝ) / (N : ℝ)) *
          (μ / ((3 : ℝ) - 1) +
            (1 - μ) * (((n.1 j : ℕ) : ℝ) / (N : ℝ)) * fermiProb β (f n i) (f n j)) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (Nat.cast_nonneg _) hNpos.le)

private lemma exists_reach_defect_and_inc_le_two {N : ℕ} (hN : 2 ≤ N) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (β : ℝ) (f : PopulationState 3 N → Fin 3 → ℝ) (n : PopulationState 3 N) :
    ∃ (k : ℕ) (target : PopulationState 3 N),
      k ≤ 2 ∧ 1 ≤ (target.1 1 : ℕ) ∧ 1 ≤ (target.1 2 : ℕ) ∧
        (μ / (2 * (N : ℝ))) ^ k ≤ (evolTransitionMatrix 3 N μ β f ^ k) n target := by
  have hStoch := isStochasticMatrix_evolTransitionMatrix (by omega : 2 ≤ 3)
    (by omega : 1 ≤ N) hμ0.le hμ1 β f
  have hsum := n.2
  rw [Fin.sum_univ_three] at hsum
  by_cases h1 : 1 ≤ (n.1 1 : ℕ)
  · by_cases h2 : 1 ≤ (n.1 2 : ℕ)
    · exact ⟨0, n, by omega, h1, h2, by simp⟩
    · have h20 : (n.1 2 : ℕ) = 0 := by omega
      by_cases h0 : 1 ≤ (n.1 0 : ℕ)
      · let t := popStep n 0 2 (by decide) h0
        refine ⟨1, t, by omega, ?_, ?_, ?_⟩
        · simp [t, h1]
        · simp [t]
        · rw [pow_one, pow_one]
          exact mutation_step_lower_bound hN hμ0 hμ1 β f n 0 2 (by decide) h0
      · have h1ge2 : 2 ≤ (n.1 1 : ℕ) := by omega
        let t := popStep n 1 2 (by decide) (by omega)
        refine ⟨1, t, by omega, ?_, ?_, ?_⟩
        · simp [t]
          omega
        · simp [t]
        · rw [pow_one, pow_one]
          exact mutation_step_lower_bound hN hμ0 hμ1 β f n 1 2 (by decide) (by omega)
  · have h10 : (n.1 1 : ℕ) = 0 := by omega
    by_cases h2 : 1 ≤ (n.1 2 : ℕ)
    · by_cases h0 : 1 ≤ (n.1 0 : ℕ)
      · let t := popStep n 0 1 (by decide) h0
        refine ⟨1, t, by omega, ?_, ?_, ?_⟩
        · simp [t]
        · simp [t, h2]
        · rw [pow_one, pow_one]
          exact mutation_step_lower_bound hN hμ0 hμ1 β f n 0 1 (by decide) h0
      · have h2ge2 : 2 ≤ (n.1 2 : ℕ) := by omega
        let t := popStep n 2 1 (by decide) (by omega)
        refine ⟨1, t, by omega, ?_, ?_, ?_⟩
        · simp [t]
        · simp [t]
          omega
        · rw [pow_one, pow_one]
          exact mutation_step_lower_bound hN hμ0 hμ1 β f n 2 1 (by decide) (by omega)
    · have h20 : (n.1 2 : ℕ) = 0 := by omega
      have h0ge2 : 2 ≤ (n.1 0 : ℕ) := by omega
      let t1 := popStep n 0 1 (by decide) (by omega)
      have ht1_0 : 1 ≤ (t1.1 0 : ℕ) := by
        simp only [t1, popStep_apply_left]
        omega
      let t2 := popStep t1 0 2 (by decide) ht1_0
      refine ⟨2, t2, by omega, ?_, ?_, ?_⟩
      · simp [t2, t1]
      · simp [t2]
      · rw [pow_two, pow_two, Matrix.mul_apply]
        have hs1 := mutation_step_lower_bound hN hμ0 hμ1 β f n 0 1 (by decide) (by omega)
        have hs2 := mutation_step_lower_bound hN hμ0 hμ1 β f t1 0 2 (by decide) ht1_0
        have hnonneg : 0 ≤ μ / (2 * (N : ℝ)) := div_nonneg hμ0.le (by positivity)
        calc (μ / (2 * (N : ℝ))) * (μ / (2 * (N : ℝ))) ≤
              evolTransitionMatrix 3 N μ β f n t1 * evolTransitionMatrix 3 N μ β f t1 t2 :=
                mul_le_mul hs1 hs2 hnonneg (hStoch.nonneg n t1)
          _ ≤ ∑ u : PopulationState 3 N,
                evolTransitionMatrix 3 N μ β f n u * evolTransitionMatrix 3 N μ β f u t2 :=
              Finset.single_le_sum (fun u _ ↦ mul_nonneg (hStoch.nonneg n u) (hStoch.nonneg u t2))
                (Finset.mem_univ t1)

private lemma exists_reach_two_inc_le_two {N : ℕ} (hN : 2 ≤ N) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (β : ℝ) (f : PopulationState 3 N → Fin 3 → ℝ) (n : PopulationState 3 N) :
    ∃ (k : ℕ) (target : PopulationState 3 N),
      k ≤ 2 ∧ 2 ≤ (target.1 2 : ℕ) ∧
        (μ / (2 * (N : ℝ))) ^ k ≤ (evolTransitionMatrix 3 N μ β f ^ k) n target := by
  have hStoch := isStochasticMatrix_evolTransitionMatrix (by omega : 2 ≤ 3)
    (by omega : 1 ≤ N) hμ0.le hμ1 β f
  have hsum := n.2
  rw [Fin.sum_univ_three] at hsum
  by_cases h2ge2 : 2 ≤ (n.1 2 : ℕ)
  · exact ⟨0, n, by omega, h2ge2, by simp⟩
  · have hex_step (s : PopulationState 3 N) (hs2 : (s.1 2 : ℕ) < 2) :
        ∃ (i : Fin 3) (hi2 : i ≠ 2) (hi : 1 ≤ (s.1 i : ℕ)),
          ((popStep s i 2 hi2 hi).1 2 : ℕ) = (s.1 2 : ℕ) + 1 := by
      have hssum := s.2
      rw [Fin.sum_univ_three] at hssum
      by_cases hs0 : 1 ≤ (s.1 0 : ℕ)
      · exact ⟨0, by decide, hs0, by simp⟩
      · exact ⟨1, by decide, by omega, by simp⟩
    by_cases h2eq1 : (n.1 2 : ℕ) = 1
    · obtain ⟨i, hi2, hi, hstep2⟩ := hex_step n (by omega)
      refine ⟨1, popStep n i 2 hi2 hi, by omega, by omega, ?_⟩
      rw [pow_one, pow_one]
      exact mutation_step_lower_bound hN hμ0 hμ1 β f n i 2 hi2 hi
    · have h2eq0 : (n.1 2 : ℕ) = 0 := by omega
      obtain ⟨i₁, hi₁2, hi₁, hstep₁⟩ := hex_step n (by omega)
      let t1 := popStep n i₁ 2 hi₁2 hi₁
      obtain ⟨i₂, hi₂2, hi₂, hstep₂⟩ := hex_step t1 (by dsimp only [t1]; omega)
      let t2 := popStep t1 i₂ 2 hi₂2 hi₂
      refine ⟨2, t2, by omega, ?_, ?_⟩
      · dsimp only [t2]
        rw [hstep₂]
        dsimp only [t1]
        omega
      · rw [pow_two, pow_two, Matrix.mul_apply]
        have hs1 := mutation_step_lower_bound hN hμ0 hμ1 β f n i₁ 2 hi₁2 hi₁
        have hs2 := mutation_step_lower_bound hN hμ0 hμ1 β f t1 i₂ 2 hi₂2 hi₂
        have hnonneg : 0 ≤ μ / (2 * (N : ℝ)) := div_nonneg hμ0.le (by positivity)
        calc (μ / (2 * (N : ℝ))) * (μ / (2 * (N : ℝ))) ≤
              evolTransitionMatrix 3 N μ β f n t1 * evolTransitionMatrix 3 N μ β f t1 t2 :=
                mul_le_mul hs1 hs2 hnonneg (hStoch.nonneg n t1)
          _ ≤ ∑ u : PopulationState 3 N,
                evolTransitionMatrix 3 N μ β f n u * evolTransitionMatrix 3 N μ β f u t2 :=
              Finset.single_le_sum (fun u _ ↦ mul_nonneg (hStoch.nonneg n u) (hStoch.nonneg u t2))
                (Finset.mem_univ t1)

private lemma stationaryDist_pow_sum {m N : ℕ} (hm : 2 ≤ m) (hN : 1 ≤ N) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (β : ℝ) (f : PopulationState m N → Fin m → ℝ) (k : ℕ)
    (target : PopulationState m N) :
    ∑ n : PopulationState m N,
        stationaryDist hm hN hμ0 hμ1 β f n * (evolTransitionMatrix m N μ β f ^ k) n target =
      stationaryDist hm hN hμ0 hμ1 β f target := by
  induction k generalizing target with
  | zero =>
    simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ]
    simp_rw [Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.sum_mul, ih]
    exact congrFun (stationaryDist_isStationary hm hN hμ0 hμ1 β f) target

private lemma stationary_subset_lower_bound_of_reach_le_two {N : ℕ} (hN : 2 ≤ N) {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (β : ℝ) (f : PopulationState 3 N → Fin 3 → ℝ)
    (T : Finset (PopulationState 3 N))
    (hreach : ∀ n : PopulationState 3 N, ∃ (k : ℕ) (target : PopulationState 3 N),
      k ≤ 2 ∧ target ∈ T ∧
        (μ / (2 * (N : ℝ))) ^ k ≤ (evolTransitionMatrix 3 N μ β f ^ k) n target) :
    (μ / (2 * (N : ℝ))) ^ 2 / 3 ≤
      ∑ target ∈ T, stationaryDist (by omega) (by omega : 1 ≤ N) hμ0 hμ1 β f target := by
  let p := stationaryDist (by omega) (by omega : 1 ≤ N) hμ0 hμ1 β f
  have hp_prob := stationaryDist_isProbDist (by omega) (by omega : 1 ≤ N) hμ0 hμ1 β f
  have hStoch := isStochasticMatrix_evolTransitionMatrix (by omega : 2 ≤ 3)
    (by omega : 1 ≤ N) hμ0.le hμ1 β f
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hα0 : 0 < μ / (2 * (N : ℝ)) := div_pos hμ0 (by positivity)
  have hα1 : μ / (2 * (N : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hrow (n : PopulationState 3 N) :
      (μ / (2 * (N : ℝ))) ^ 2 ≤
        ∑ k ∈ Finset.range 3, ∑ target ∈ T, (evolTransitionMatrix 3 N μ β f ^ k) n target := by
    obtain ⟨k, target, hk, htT, hpow⟩ := hreach n
    calc (μ / (2 * (N : ℝ))) ^ 2 ≤ (μ / (2 * (N : ℝ))) ^ k :=
          pow_le_pow_of_le_one hα0.le hα1 hk
      _ ≤ (evolTransitionMatrix 3 N μ β f ^ k) n target := hpow
      _ ≤ ∑ u ∈ T, (evolTransitionMatrix 3 N μ β f ^ k) n u :=
          Finset.single_le_sum (fun u _ ↦ Matrix.pow_apply_nonneg hStoch.nonneg k n u) htT
      _ ≤ ∑ j ∈ Finset.range 3, ∑ u ∈ T, (evolTransitionMatrix 3 N μ β f ^ j) n u :=
          Finset.single_le_sum (fun j _ ↦ Finset.sum_nonneg fun u _ ↦
            Matrix.pow_apply_nonneg hStoch.nonneg j n u)
            (Finset.mem_range.mpr (by omega))
  have htot :
      (μ / (2 * (N : ℝ))) ^ 2 ≤ 3 * ∑ target ∈ T, p target := by
    calc (μ / (2 * (N : ℝ))) ^ 2 =
          (μ / (2 * (N : ℝ))) ^ 2 * ∑ n : PopulationState 3 N, p n := by
            rw [hp_prob.sum_eq_one, mul_one]
      _ = ∑ n : PopulationState 3 N, p n * (μ / (2 * (N : ℝ))) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ ↦ mul_comm _ _
      _ ≤ ∑ n : PopulationState 3 N,
            p n * ∑ k ∈ Finset.range 3, ∑ target ∈ T,
              (evolTransitionMatrix 3 N μ β f ^ k) n target :=
            Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (hrow n) (hp_prob.nonneg n)
      _ = ∑ k ∈ Finset.range 3, ∑ target ∈ T,
            ∑ n : PopulationState 3 N, p n * (evolTransitionMatrix 3 N μ β f ^ k) n target := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
      _ = ∑ k ∈ Finset.range 3, ∑ target ∈ T, p target := by
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun target _ ↦ ?_
            exact stationaryDist_pow_sum (by omega) (by omega) hμ0 hμ1 β f k target
      _ = 3 * ∑ target ∈ T, p target := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            norm_num
  linarith

/-- Uniform positive lower bound (independent of `f`, $\beta$, and $\delta$) on the expected
bilateral $(D, SP)$ interaction weight across all $N \ge 2$ and $\mu \in (0, 1]$. -/
theorem sum_defect_punish_stationaryDist_ge {N : ℕ} (hN : 2 ≤ N) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (β : ℝ) (f : PopulationState 3 N → Fin 3 → ℝ) :
    (μ / (2 * (N : ℝ))) ^ 2 / 3 ≤
      ∑ n : PopulationState 3 N,
        ((n.1 1 : ℕ) : ℝ) * ((n.1 2 : ℕ) : ℝ) *
          stationaryDist (by omega) (by omega : 1 ≤ N) hμ0 hμ1 β f n := by
  let p := stationaryDist (by omega) (by omega : 1 ≤ N) hμ0 hμ1 β f
  have hp_prob := stationaryDist_isProbDist (by omega) (by omega : 1 ≤ N) hμ0 hμ1 β f
  let T : Finset (PopulationState 3 N) :=
    Finset.univ.filter fun n ↦ 1 ≤ (n.1 1 : ℕ) ∧ 1 ≤ (n.1 2 : ℕ)
  have hT := stationary_subset_lower_bound_of_reach_le_two hN hμ0 hμ1 β f T fun n ↦ by
    obtain ⟨k, target, hk, h1, h2, hpow⟩ := exists_reach_defect_and_inc_le_two hN hμ0 hμ1 β f n
    exact ⟨k, target, hk, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, hpow⟩
  calc (μ / (2 * (N : ℝ))) ^ 2 / 3 ≤ ∑ n ∈ T, p n := hT
    _ ≤ ∑ n ∈ T, ((n.1 1 : ℕ) : ℝ) * ((n.1 2 : ℕ) : ℝ) * p n := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hn).2
        have h1r : (1 : ℝ) ≤ ((n.1 1 : ℕ) : ℝ) := by exact_mod_cast h1
        have h2r : (1 : ℝ) ≤ ((n.1 2 : ℕ) : ℝ) := by exact_mod_cast h2
        have hprod : (1 : ℝ) ≤ ((n.1 1 : ℕ) : ℝ) * ((n.1 2 : ℕ) : ℝ) := by nlinarith
        nlinarith [hprod, (show 0 ≤ p n from hp_prob.nonneg n)]
    _ ≤ ∑ n : PopulationState 3 N, ((n.1 1 : ℕ) : ℝ) * ((n.1 2 : ℕ) : ℝ) * p n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun n _ _ ↦
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hp_prob.nonneg n)

/-- Uniform positive lower bound (independent of `f`, $\beta$, and $\delta$) on the expected
cooperative reward-recipient interaction weight across all $N \ge 2$ and $\mu \in (0, 1]$. -/
theorem sum_reward_coop_stationaryDist_ge {N : ℕ} (hN : 2 ≤ N) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (β : ℝ) (f : PopulationState 3 N → Fin 3 → ℝ) :
    2 * ((μ / (2 * (N : ℝ))) ^ 2 / 3) ≤
      ∑ n : PopulationState 3 N,
        ((n.1 2 : ℕ) : ℝ) * (((n.1 0 : ℕ) : ℝ) + ((n.1 2 : ℕ) : ℝ) - 1) *
          stationaryDist (by omega) (by omega : 1 ≤ N) hμ0 hμ1 β f n := by
  let p := stationaryDist (by omega) (by omega : 1 ≤ N) hμ0 hμ1 β f
  have hp_prob := stationaryDist_isProbDist (by omega) (by omega : 1 ≤ N) hμ0 hμ1 β f
  let T : Finset (PopulationState 3 N) := Finset.univ.filter fun n ↦ 2 ≤ (n.1 2 : ℕ)
  have hT := stationary_subset_lower_bound_of_reach_le_two hN hμ0 hμ1 β f T fun n ↦ by
    obtain ⟨k, target, hk, h2, hpow⟩ := exists_reach_two_inc_le_two hN hμ0 hμ1 β f n
    exact ⟨k, target, hk, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, hpow⟩
  have hterm_nonneg (n : PopulationState 3 N) :
      0 ≤ ((n.1 2 : ℕ) : ℝ) * (((n.1 0 : ℕ) : ℝ) + ((n.1 2 : ℕ) : ℝ) - 1) * p n := by
    by_cases h20 : (n.1 2 : ℕ) = 0
    · simp [h20]
    · have h2ge1 : (1 : ℝ) ≤ ((n.1 2 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h20
      have hsub : 0 ≤ ((n.1 0 : ℕ) : ℝ) + ((n.1 2 : ℕ) : ℝ) - 1 := by
        linarith [Nat.cast_nonneg (α := ℝ) (n.1 0 : ℕ)]
      exact mul_nonneg (mul_nonneg (by linarith) hsub) (hp_prob.nonneg n)
  calc 2 * ((μ / (2 * (N : ℝ))) ^ 2 / 3) ≤ 2 * ∑ n ∈ T, p n := by linarith
    _ = ∑ n ∈ T, 2 * p n := Finset.mul_sum _ _ _
    _ ≤ ∑ n ∈ T, ((n.1 2 : ℕ) : ℝ) * (((n.1 0 : ℕ) : ℝ) + ((n.1 2 : ℕ) : ℝ) - 1) * p n := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have h2 : (2 : ℝ) ≤ ((n.1 2 : ℕ) : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hn).2
        have h0 : (0 : ℝ) ≤ ((n.1 0 : ℕ) : ℝ) := Nat.cast_nonneg _
        have hprod : (2 : ℝ) ≤ ((n.1 2 : ℕ) : ℝ) * (((n.1 0 : ℕ) : ℝ) + ((n.1 2 : ℕ) : ℝ) - 1) := by
          nlinarith
        nlinarith [hprod, (show 0 ≤ p n from hp_prob.nonneg n)]
    _ ≤ ∑ n : PopulationState 3 N,
          ((n.1 2 : ℕ) : ℝ) * (((n.1 0 : ℕ) : ℝ) + ((n.1 2 : ℕ) : ℝ) - 1) * p n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun n _ _ ↦ hterm_nonneg n

private lemma pdThreeStateTotalPayoff_bound (R S T P : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (n : PopulationState 3 N) :
    |pdThreeStateTotalPayoff R S T P n| ≤
      ((N : ℝ) * (((N : ℝ) + 1) * |R| + (N : ℝ) * |S|) +
        (N : ℝ) * ((N : ℝ) * |T| + ((N : ℝ) + 1) * |P|)) / ((N : ℝ) - 1) := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have h0le : ((n.1 0 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast popCount_le n 0
  have h1le : ((n.1 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast popCount_le n 1
  have h2le : ((n.1 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast popCount_le n 2
  have h02le : ((n.1 0 : ℕ) : ℝ) + ((n.1 2 : ℕ) : ℝ) ≤ (N : ℝ) := by
    have hsum : ∑ i : Fin 3, ((n.1 i : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast n.2
    rw [Fin.sum_univ_three] at hsum
    linarith [Nat.cast_nonneg (α := ℝ) (n.1 1 : ℕ)]
  have h02_sub : |((n.1 0 : ℕ) : ℝ) + ((n.1 2 : ℕ) : ℝ) - 1| ≤ (N : ℝ) + 1 := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · linarith [Nat.cast_nonneg (α := ℝ) (n.1 0 : ℕ), Nat.cast_nonneg (α := ℝ) (n.1 2 : ℕ),
        (show (2 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN)]
    · linarith
  have h1_sub : |((n.1 1 : ℕ) : ℝ) - 1| ≤ (N : ℝ) + 1 := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · linarith [Nat.cast_nonneg (α := ℝ) (n.1 1 : ℕ),
        (show (2 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN)]
    · linarith
  rw [pdThreeStateTotalPayoff_def, abs_div, abs_of_pos hN1]
  refine div_le_div_of_nonneg_right ?_ hN1.le
  have htri1 := abs_add_le
    ((((n.1 0 : ℕ) + (n.1 2 : ℕ) : ℝ) *
      (((n.1 0 : ℕ) + (n.1 2 : ℕ) - 1 : ℝ) * R + (n.1 1 : ℕ) * S)))
    (((n.1 1 : ℕ) : ℝ) * (((n.1 0 : ℕ) + (n.1 2 : ℕ) : ℝ) * T + ((n.1 1 : ℕ) - 1 : ℝ) * P))
  have hn02_nonneg : (0 : ℝ) ≤ ((n.1 0 : ℕ) : ℝ) + ((n.1 2 : ℕ) : ℝ) :=
    add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hn1_nonneg : (0 : ℝ) ≤ ((n.1 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [abs_mul, abs_mul, abs_of_nonneg hn02_nonneg, abs_of_nonneg hn1_nonneg] at htri1
  have hb1 : |(((n.1 0 : ℕ) + (n.1 2 : ℕ) - 1 : ℝ) * R + (n.1 1 : ℕ) * S)| ≤
      ((N : ℝ) + 1) * |R| + (N : ℝ) * |S| := by
    calc |(((n.1 0 : ℕ) + (n.1 2 : ℕ) - 1 : ℝ) * R + (n.1 1 : ℕ) * S)| ≤
          |((n.1 0 : ℕ) + (n.1 2 : ℕ) - 1 : ℝ) * R| + |((n.1 1 : ℕ) : ℝ) * S| := abs_add_le _ _
      _ = |((n.1 0 : ℕ) : ℝ) + ((n.1 2 : ℕ) : ℝ) - 1| * |R| + ((n.1 1 : ℕ) : ℝ) * |S| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hn1_nonneg]
      _ ≤ ((N : ℝ) + 1) * |R| + (N : ℝ) * |S| := by
          nlinarith [abs_nonneg R, abs_nonneg S]
  have hb2 : |(((n.1 0 : ℕ) + (n.1 2 : ℕ) : ℝ) * T + ((n.1 1 : ℕ) - 1 : ℝ) * P)| ≤
      (N : ℝ) * |T| + ((N : ℝ) + 1) * |P| := by
    calc |(((n.1 0 : ℕ) + (n.1 2 : ℕ) : ℝ) * T + ((n.1 1 : ℕ) - 1 : ℝ) * P)| ≤
          |((n.1 0 : ℕ) + (n.1 2 : ℕ) : ℝ) * T| + |((n.1 1 : ℕ) - 1 : ℝ) * P| := abs_add_le _ _
      _ = (((n.1 0 : ℕ) : ℝ) + ((n.1 2 : ℕ) : ℝ)) * |T| +
            |((n.1 1 : ℕ) : ℝ) - 1| * |P| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hn02_nonneg]
      _ ≤ (N : ℝ) * |T| + ((N : ℝ) + 1) * |P| := by
          nlinarith [abs_nonneg T, abs_nonneg P]
  have h1_mul :
      (((n.1 0 : ℕ) : ℝ) + ((n.1 2 : ℕ) : ℝ)) *
        |(((n.1 0 : ℕ) + (n.1 2 : ℕ) - 1 : ℝ) * R + (n.1 1 : ℕ) * S)| ≤
      (N : ℝ) * (((N : ℝ) + 1) * |R| + (N : ℝ) * |S|) :=
    mul_le_mul h02le hb1 (abs_nonneg _) (by positivity)
  have h2_mul :
      ((n.1 1 : ℕ) : ℝ) *
        |(((n.1 0 : ℕ) + (n.1 2 : ℕ) : ℝ) * T + ((n.1 1 : ℕ) - 1 : ℝ) * P)| ≤
      (N : ℝ) * ((N : ℝ) * |T| + ((N : ℝ) + 1) * |P|) :=
    mul_le_mul h1le hb2 (abs_nonneg _) (by positivity)
  linarith

private lemma socialWelfare_pdThree_bound (R S T P : ℝ) {N : ℕ} (hN : 2 ≤ N)
    {p : PopulationState 3 N → ℝ} (hp : IsProbDist p) :
    |socialWelfare (pdThreeStateTotalPayoff R S T P) p| ≤
      (((N : ℝ) * (((N : ℝ) + 1) * |R| + (N : ℝ) * |S|) +
        (N : ℝ) * ((N : ℝ) * |T| + ((N : ℝ) + 1) * |P|)) / ((N : ℝ) - 1)) / (N : ℝ) := by
  set M := ((N : ℝ) * (((N : ℝ) + 1) * |R| + (N : ℝ) * |S|) +
    (N : ℝ) * ((N : ℝ) * |T| + ((N : ℝ) + 1) * |P|)) / ((N : ℝ) - 1)
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  rw [socialWelfare_def]
  calc |∑ n : PopulationState 3 N, pdThreeStateTotalPayoff R S T P n * p n / (N : ℝ)| ≤
        ∑ n : PopulationState 3 N, |pdThreeStateTotalPayoff R S T P n * p n / (N : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n : PopulationState 3 N, (M * p n) / (N : ℝ) := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        rw [abs_div, abs_mul, abs_of_nonneg (hp.nonneg n), abs_of_pos hNpos]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pdThreeStateTotalPayoff_bound R S T P hN n) (hp.nonneg n))
          hNpos.le
    _ = M / (N : ℝ) := by
        rw [← Finset.sum_div, ← Finset.mul_sum, hp.sum_eq_one, mul_one]

/-- **Universal asymptotic social welfare collapse under peer punishment**: for ALL population
sizes $N \ge 2$, mutation rates $\mu \in (0, 1]$, selection intensities $\beta \in \mathbb{R}$,
PD payoffs $(R, S, T, P)$, and cost $\varepsilon \in \mathbb{R}$,
$\lim_{\delta \to +\infty} SW_{PP}(\delta) = -\infty$. -/
theorem tendsto_peerPunishWelfare_atTop {N : ℕ} (hN : 2 ≤ N) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (β R S T P ε : ℝ) :
    Tendsto (fun δ ↦ peerPunishWelfare (by omega : 1 ≤ N) hμ0 hμ1 β R S T P δ ε)
      atTop atBot := by
  let C := (((N : ℝ) * (((N : ℝ) + 1) * |R| + (N : ℝ) * |S|) +
    (N : ℝ) * ((N : ℝ) * |T| + ((N : ℝ) + 1) * |P|)) / ((N : ℝ) - 1)) / (N : ℝ)
  let c := ((μ / (2 * (N : ℝ))) ^ 2 / 3) / ((N : ℝ) * ((N : ℝ) - 1))
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hc_pos : 0 < c := by
    dsimp only [c]
    positivity
  have hlim : Tendsto (fun δ : ℝ ↦ C + (-c) * (δ + ε)) atTop atBot := by
    have h1 : Tendsto (fun δ : ℝ ↦ δ + ε) atTop atTop :=
      tendsto_atTop_add_const_right atTop ε tendsto_id
    have h2 : Tendsto (fun δ : ℝ ↦ (-c) * (δ + ε)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc_pos) h1
    exact tendsto_atBot_add_const_left atTop C h2
  refine tendsto_atBot_mono' atTop ?_ hlim
  filter_upwards [eventually_ge_atTop (-ε)] with δ hδ
  rw [peerPunishWelfare_eq]
  set p := stationaryDist (by omega) (by omega : 1 ≤ N) hμ0 hμ1 β
    (pairwiseFitness (peerPunishmentMatrix R S T P δ ε))
  have hB := (abs_le.mp (socialWelfare_pdThree_bound R S T P hN
    (stationaryDist_isProbDist (by omega) (by omega : 1 ≤ N) hμ0 hμ1 β
      (pairwiseFitness (peerPunishmentMatrix R S T P δ ε))))).2
  have hS := sum_defect_punish_stationaryDist_ge hN hμ0 hμ1 β
    (pairwiseFitness (peerPunishmentMatrix R S T P δ ε))
  have hde : 0 ≤ δ + ε := by linarith
  have hmul :
      c * (δ + ε) ≤
        ((δ + ε) / ((N : ℝ) * ((N : ℝ) - 1))) *
          ∑ n : PopulationState 3 N, ((n.1 1 : ℕ) : ℝ) * ((n.1 2 : ℕ) : ℝ) * p n := by
    calc c * (δ + ε) =
          ((δ + ε) / ((N : ℝ) * ((N : ℝ) - 1))) * ((μ / (2 * (N : ℝ))) ^ 2 / 3) := by
            dsimp only [c]
            ring
      _ ≤ ((δ + ε) / ((N : ℝ) * ((N : ℝ) - 1))) *
            ∑ n : PopulationState 3 N, ((n.1 1 : ℕ) : ℝ) * ((n.1 2 : ℕ) : ℝ) * p n :=
          mul_le_mul_of_nonneg_left hS (div_nonneg hde (by positivity))
  linarith

/-- **Universal asymptotic social welfare growth under peer reward**: for ALL population sizes
$N \ge 2$, mutation rates $\mu \in (0, 1]$, selection intensities $\beta \in \mathbb{R}$,
PD payoffs $(R, S, T, P)$, and cost $\varepsilon \in \mathbb{R}$,
$\lim_{\delta \to +\infty} SW_{PR}(\delta) = +\infty$. -/
theorem tendsto_peerRewardWelfare_atTop {N : ℕ} (hN : 2 ≤ N) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (β R S T P ε : ℝ) :
    Tendsto (fun δ ↦ peerRewardWelfare (by omega : 1 ≤ N) hμ0 hμ1 β R S T P δ ε)
      atTop atTop := by
  let C := (((N : ℝ) * (((N : ℝ) + 1) * |R| + (N : ℝ) * |S|) +
    (N : ℝ) * ((N : ℝ) * |T| + ((N : ℝ) + 1) * |P|)) / ((N : ℝ) - 1)) / (N : ℝ)
  let c := (2 * ((μ / (2 * (N : ℝ))) ^ 2 / 3)) / ((N : ℝ) * ((N : ℝ) - 1))
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hc_pos : 0 < c := by
    dsimp only [c]
    positivity
  have hlim : Tendsto (fun δ : ℝ ↦ (-C) + c * (δ - ε)) atTop atTop := by
    have h1 : Tendsto (fun δ : ℝ ↦ δ - ε) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-ε) tendsto_id
    have h2 : Tendsto (fun δ : ℝ ↦ c * (δ - ε)) atTop atTop :=
      Tendsto.const_mul_atTop hc_pos h1
    exact tendsto_atTop_add_const_left atTop (-C) h2
  refine tendsto_atTop_mono' atTop ?_ hlim
  filter_upwards [eventually_ge_atTop ε] with δ hδ
  rw [peerRewardWelfare_eq]
  set p := stationaryDist (by omega) (by omega : 1 ≤ N) hμ0 hμ1 β
    (pairwiseFitness (peerRewardMatrix R S T P δ ε))
  have hB := (abs_le.mp (socialWelfare_pdThree_bound R S T P hN
    (stationaryDist_isProbDist (by omega) (by omega : 1 ≤ N) hμ0 hμ1 β
      (pairwiseFitness (peerRewardMatrix R S T P δ ε))))).1
  have hS := sum_reward_coop_stationaryDist_ge hN hμ0 hμ1 β
    (pairwiseFitness (peerRewardMatrix R S T P δ ε))
  have hde : 0 ≤ δ - ε := by linarith
  have hmul :
      c * (δ - ε) ≤
        ((δ - ε) / ((N : ℝ) * ((N : ℝ) - 1))) *
          ∑ n : PopulationState 3 N,
            ((n.1 2 : ℕ) : ℝ) * (((n.1 0 : ℕ) : ℝ) + ((n.1 2 : ℕ) : ℝ) - 1) * p n := by
    calc c * (δ - ε) =
          ((δ - ε) / ((N : ℝ) * ((N : ℝ) - 1))) * (2 * ((μ / (2 * (N : ℝ))) ^ 2 / 3)) := by
            dsimp only [c]
            ring
      _ ≤ ((δ - ε) / ((N : ℝ) * ((N : ℝ) - 1))) *
            ∑ n : PopulationState 3 N,
              ((n.1 2 : ℕ) : ℝ) * (((n.1 0 : ℕ) : ℝ) + ((n.1 2 : ℕ) : ℝ) - 1) * p n :=
          mul_le_mul_of_nonneg_left hS (div_nonneg hde (by positivity))
  linarith

end AsymptoticWelfareDivergence

section BenchmarkRationalWitnesses

private def popState32 (a b c : ℕ) (h : a + b + c = 2) : PopulationState 3 2 :=
  Subtype.mk ![⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, by omega⟩] (by simpa [Fin.sum_univ_three] using h)

private abbrev st200 : PopulationState 3 2 := popState32 2 0 0 rfl
private abbrev st020 : PopulationState 3 2 := popState32 0 2 0 rfl
private abbrev st002 : PopulationState 3 2 := popState32 0 0 2 rfl
private abbrev st110 : PopulationState 3 2 := popState32 1 1 0 rfl
private abbrev st101 : PopulationState 3 2 := popState32 1 0 1 rfl
private abbrev st011 : PopulationState 3 2 := popState32 0 1 1 rfl

private lemma popState32_cases (n : PopulationState 3 2) :
    n = st200 ∨ n = st020 ∨ n = st002 ∨ n = st110 ∨ n = st101 ∨ n = st011 := by
  have h0 := (n.1 0).isLt
  have h1 := (n.1 1).isLt
  have h2 := (n.1 2).isLt
  have hs := n.2
  rw [Fin.sum_univ_three] at hs
  interval_cases h0v : (n.1 0 : ℕ) <;>
    interval_cases h1v : (n.1 1 : ℕ) <;>
    interval_cases h2v : (n.1 2 : ℕ) <;>
    try omega
  · right; right; left
    apply Subtype.ext; ext i; fin_cases i <;> simp [st002, popState32, h0v, h1v, h2v]
  · right; right; right; right; right
    apply Subtype.ext; ext i; fin_cases i <;> simp [st011, popState32, h0v, h1v, h2v]
  · right; left; apply Subtype.ext; ext i; fin_cases i <;> simp [st020, popState32, h0v, h1v, h2v]
  · right; right; right; right; left
    apply Subtype.ext; ext i; fin_cases i <;> simp [st101, popState32, h0v, h1v, h2v]
  · right; right; right; left
    apply Subtype.ext; ext i; fin_cases i <;> simp [st110, popState32, h0v, h1v, h2v]
  · left; apply Subtype.ext; ext i; fin_cases i <;> simp [st200, popState32, h0v, h1v, h2v]

private lemma sum_popState32 (g : PopulationState 3 2 → ℝ) :
    ∑ n : PopulationState 3 2, g n =
      g st200 + g st020 + g st002 + g st110 + g st101 + g st011 := by
  have huniv :
      (Finset.univ : Finset (PopulationState 3 2)) =
        {st200, st020, st002, st110, st101, st011} := by
    ext n
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact popState32_cases n
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma fermiProb_log_two_rpow (fA fB : ℝ) :
    fermiProb (Real.log 2) fA fB = (1 + (2 : ℝ) ^ (fA - fB))⁻¹ := by
  rw [fermiProb_def, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]

@[simp]
private lemma popState32_apply_zero (a b c : ℕ) (h : a + b + c = 2) :
    ((popState32 a b c h).1 0 : ℕ) = a := rfl

@[simp]
private lemma popState32_apply_one (a b c : ℕ) (h : a + b + c = 2) :
    ((popState32 a b c h).1 1 : ℕ) = b := rfl

@[simp]
private lemma popState32_apply_two (a b c : ℕ) (h : a + b + c = 2) :
    ((popState32 a b c h).1 2 : ℕ) = c := rfl

@[simp]
private lemma pairwiseFitness_popState32_zero (A : Matrix (Fin 3) (Fin 3) ℝ) (a b c : ℕ)
    (h : a + b + c = 2) :
    pairwiseFitness A (popState32 a b c h) 0 =
      (((a - 1 : ℕ) : ℝ) * A 0 0 + ((b : ℝ) * A 0 1 + (c : ℝ) * A 0 2)) := by
  have he0 : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
  simp [pairwiseFitness_def, popState32, he0, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
  norm_num

@[simp]
private lemma pairwiseFitness_popState32_one (A : Matrix (Fin 3) (Fin 3) ℝ) (a b c : ℕ)
    (h : a + b + c = 2) :
    pairwiseFitness A (popState32 a b c h) 1 =
      (((b - 1 : ℕ) : ℝ) * A 1 1 + ((a : ℝ) * A 1 0 + (c : ℝ) * A 1 2)) := by
  have he1 : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
  simp [pairwiseFitness_def, popState32, he1, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
  norm_num

@[simp]
private lemma pairwiseFitness_popState32_two (A : Matrix (Fin 3) (Fin 3) ℝ) (a b c : ℕ)
    (h : a + b + c = 2) :
    pairwiseFitness A (popState32 a b c h) 2 =
      (((c - 1 : ℕ) : ℝ) * A 2 2 + ((a : ℝ) * A 2 0 + (b : ℝ) * A 2 1)) := by
  have he2 : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
  simp [pairwiseFitness_def, popState32, he2, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
  norm_num

private noncomputable def distPopState32 (v200 v020 v002 v110 v101 v011 : ℝ)
    (n : PopulationState 3 2) : ℝ :=
  if n = st200 then v200
  else if n = st020 then v020
  else if n = st002 then v002
  else if n = st110 then v110
  else if n = st101 then v101
  else v011

@[simp]
private lemma distPopState32_st200 (v200 v020 v002 v110 v101 v011 : ℝ) :
    distPopState32 v200 v020 v002 v110 v101 v011 st200 = v200 := rfl

@[simp]
private lemma distPopState32_st020 (v200 v020 v002 v110 v101 v011 : ℝ) :
    distPopState32 v200 v020 v002 v110 v101 v011 st020 = v020 := by
  simp [distPopState32, (by decide : st020 ≠ st200)]

@[simp]
private lemma distPopState32_st002 (v200 v020 v002 v110 v101 v011 : ℝ) :
    distPopState32 v200 v020 v002 v110 v101 v011 st002 = v002 := by
  simp [distPopState32, (by decide : st002 ≠ st200), (by decide : st002 ≠ st020)]

@[simp]
private lemma distPopState32_st110 (v200 v020 v002 v110 v101 v011 : ℝ) :
    distPopState32 v200 v020 v002 v110 v101 v011 st110 = v110 := by
  simp [distPopState32, (by decide : st110 ≠ st200), (by decide : st110 ≠ st020),
    (by decide : st110 ≠ st002)]

@[simp]
private lemma distPopState32_st101 (v200 v020 v002 v110 v101 v011 : ℝ) :
    distPopState32 v200 v020 v002 v110 v101 v011 st101 = v101 := by
  simp [distPopState32, (by decide : st101 ≠ st200), (by decide : st101 ≠ st020),
    (by decide : st101 ≠ st002), (by decide : st101 ≠ st110)]

@[simp]
private lemma distPopState32_st011 (v200 v020 v002 v110 v101 v011 : ℝ) :
    distPopState32 v200 v020 v002 v110 v101 v011 st011 = v011 := by
  simp [distPopState32, (by decide : st011 ≠ st200), (by decide : st011 ≠ st020),
    (by decide : st011 ≠ st002), (by decide : st011 ≠ st110), (by decide : st011 ≠ st101)]

private lemma isProbDist_distPopState32 {v200 v020 v002 v110 v101 v011 : ℝ}
    (h0 : 0 ≤ v200) (h1 : 0 ≤ v020) (h2 : 0 ≤ v002) (h3 : 0 ≤ v110) (h4 : 0 ≤ v101)
    (h5 : 0 ≤ v011) (hsum : v200 + v020 + v002 + v110 + v101 + v011 = 1) :
    IsProbDist (distPopState32 v200 v020 v002 v110 v101 v011) := by
  refine ⟨fun n ↦ ?_, ?_⟩
  · rcases popState32_cases n with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [*]
  · rw [sum_popState32]
    simp only [distPopState32_st200, distPopState32_st020, distPopState32_st002,
      distPopState32_st110, distPopState32_st101, distPopState32_st011]
    exact hsum

private lemma stationaryDist_popState32_eq {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (f : PopulationState 3 2 → Fin 3 → ℝ)
    {v200 v020 v002 v110 v101 v011 : ℝ}
    (hp_prob : IsProbDist (distPopState32 v200 v020 v002 v110 v101 v011))
    (w200_110 w200_101 w020_110 w020_011 w002_101 w002_011 : ℝ)
    (w110_200 w110_020 w110_101 w110_011 : ℝ)
    (w101_200 w101_002 w101_110 w101_011 : ℝ)
    (w011_020 w011_002 w011_110 w011_101 : ℝ)
    (h200_110 : stepTransitionProb μ (Real.log 2) f st200 0 1 = w200_110)
    (h200_101 : stepTransitionProb μ (Real.log 2) f st200 0 2 = w200_101)
    (h020_110 : stepTransitionProb μ (Real.log 2) f st020 1 0 = w020_110)
    (h020_011 : stepTransitionProb μ (Real.log 2) f st020 1 2 = w020_011)
    (h002_101 : stepTransitionProb μ (Real.log 2) f st002 2 0 = w002_101)
    (h002_011 : stepTransitionProb μ (Real.log 2) f st002 2 1 = w002_011)
    (h110_200 : stepTransitionProb μ (Real.log 2) f st110 1 0 = w110_200)
    (h110_020 : stepTransitionProb μ (Real.log 2) f st110 0 1 = w110_020)
    (h110_101 : stepTransitionProb μ (Real.log 2) f st110 1 2 = w110_101)
    (h110_011 : stepTransitionProb μ (Real.log 2) f st110 0 2 = w110_011)
    (h101_200 : stepTransitionProb μ (Real.log 2) f st101 2 0 = w101_200)
    (h101_002 : stepTransitionProb μ (Real.log 2) f st101 0 2 = w101_002)
    (h101_110 : stepTransitionProb μ (Real.log 2) f st101 2 1 = w101_110)
    (h101_011 : stepTransitionProb μ (Real.log 2) f st101 0 1 = w101_011)
    (h011_020 : stepTransitionProb μ (Real.log 2) f st011 2 1 = w011_020)
    (h011_002 : stepTransitionProb μ (Real.log 2) f st011 1 2 = w011_002)
    (h011_110 : stepTransitionProb μ (Real.log 2) f st011 2 0 = w011_110)
    (h011_101 : stepTransitionProb μ (Real.log 2) f st011 1 0 = w011_101)
    (hb0 : v200 * (1 - (w200_110 + w200_101)) + v110 * w110_200 + v101 * w101_200 = v200)
    (hb1 : v020 * (1 - (w020_110 + w020_011)) + v110 * w110_020 + v011 * w011_020 = v020)
    (hb2 : v002 * (1 - (w002_101 + w002_011)) + v101 * w101_002 + v011 * w011_002 = v002)
    (hb3 : v200 * w200_110 + v020 * w020_110 +
      v110 * (1 - (w110_200 + w110_020 + w110_101 + w110_011)) +
      v101 * w101_110 + v011 * w011_110 = v110)
    (hb4 : v200 * w200_101 + v002 * w002_101 + v110 * w110_101 +
      v101 * (1 - (w101_200 + w101_002 + w101_110 + w101_011)) +
      v011 * w011_101 = v101) :
    stationaryDist (by omega) (by omega : 1 ≤ 2) hμ0 hμ1 (Real.log 2) f =
      distPopState32 v200 v020 v002 v110 v101 v011 := by
  let M := evolTransitionMatrix 3 2 μ (Real.log 2) f
  have hstep_eq {a b : PopulationState 3 2} {i j : Fin 3} (hij : i ≠ j) (hi : 1 ≤ (a.1 i : ℕ))
      (hb : b = popStep a i j hij hi) :
      M a b = stepTransitionProb μ (Real.log 2) f a i j := by
    subst hb
    exact evolTransitionMatrix_popStep 3 2 μ (Real.log 2) f a i j hij hi
  have hno_step {a b : PopulationState 3 2} (hne : a ≠ b)
      (hfar : ∃ k : Fin 3, (a.1 k : ℕ) + 2 ≤ (b.1 k : ℕ) ∨ (b.1 k : ℕ) + 2 ≤ (a.1 k : ℕ)) :
      M a b = 0 := by
    apply evolTransitionMatrix_eq_zero_of_not_step 3 2 μ (Real.log 2) f hne
    intro i j hij hi heq
    subst heq
    obtain ⟨k, hk⟩ := hfar
    by_cases hki : k = i
    · subst hki; simp at hk; omega
    · by_cases hkj : k = j
      · subst hkj; simp at hk; omega
      · simp [hki, hkj] at hk
  have h200_020 : M st200 st020 = 0 := hno_step (by decide) ⟨0, Or.inr (by decide)⟩
  have h200_002 : M st200 st002 = 0 := hno_step (by decide) ⟨0, Or.inr (by decide)⟩
  have h200_011 : M st200 st011 = 0 := hno_step (by decide) ⟨0, Or.inr (by decide)⟩
  have h020_200 : M st020 st200 = 0 := hno_step (by decide) ⟨1, Or.inr (by decide)⟩
  have h020_002 : M st020 st002 = 0 := hno_step (by decide) ⟨1, Or.inr (by decide)⟩
  have h020_101 : M st020 st101 = 0 := hno_step (by decide) ⟨1, Or.inr (by decide)⟩
  have h002_200 : M st002 st200 = 0 := hno_step (by decide) ⟨2, Or.inr (by decide)⟩
  have h002_020 : M st002 st020 = 0 := hno_step (by decide) ⟨2, Or.inr (by decide)⟩
  have h002_110 : M st002 st110 = 0 := hno_step (by decide) ⟨2, Or.inr (by decide)⟩
  have h110_002 : M st110 st002 = 0 := hno_step (by decide) ⟨2, Or.inl (by decide)⟩
  have h101_020 : M st101 st020 = 0 := hno_step (by decide) ⟨1, Or.inl (by decide)⟩
  have h011_200 : M st011 st200 = 0 := hno_step (by decide) ⟨0, Or.inl (by decide)⟩
  have hs200_110 : M st200 st110 = w200_110 :=
    (hstep_eq (by decide) (by decide) (by decide)).trans h200_110
  have hs200_101 : M st200 st101 = w200_101 :=
    (hstep_eq (by decide) (by decide) (by decide)).trans h200_101
  have hs020_110 : M st020 st110 = w020_110 :=
    (hstep_eq (by decide) (by decide) (by decide)).trans h020_110
  have hs020_011 : M st020 st011 = w020_011 :=
    (hstep_eq (by decide) (by decide) (by decide)).trans h020_011
  have hs002_101 : M st002 st101 = w002_101 :=
    (hstep_eq (by decide) (by decide) (by decide)).trans h002_101
  have hs002_011 : M st002 st011 = w002_011 :=
    (hstep_eq (by decide) (by decide) (by decide)).trans h002_011
  have hs110_200 : M st110 st200 = w110_200 :=
    (hstep_eq (by decide) (by decide) (by decide)).trans h110_200
  have hs110_020 : M st110 st020 = w110_020 :=
    (hstep_eq (by decide) (by decide) (by decide)).trans h110_020
  have hs110_101 : M st110 st101 = w110_101 :=
    (hstep_eq (by decide) (by decide) (by decide)).trans h110_101
  have hs110_011 : M st110 st011 = w110_011 :=
    (hstep_eq (by decide) (by decide) (by decide)).trans h110_011
  have hs101_200 : M st101 st200 = w101_200 :=
    (hstep_eq (by decide) (by decide) (by decide)).trans h101_200
  have hs101_002 : M st101 st002 = w101_002 :=
    (hstep_eq (by decide) (by decide) (by decide)).trans h101_002
  have hs101_110 : M st101 st110 = w101_110 :=
    (hstep_eq (by decide) (by decide) (by decide)).trans h101_110
  have hs101_011 : M st101 st011 = w101_011 :=
    (hstep_eq (by decide) (by decide) (by decide)).trans h101_011
  have hs011_020 : M st011 st020 = w011_020 :=
    (hstep_eq (by decide) (by decide) (by decide)).trans h011_020
  have hs011_002 : M st011 st002 = w011_002 :=
    (hstep_eq (by decide) (by decide) (by decide)).trans h011_002
  have hs011_110 : M st011 st110 = w011_110 :=
    (hstep_eq (by decide) (by decide) (by decide)).trans h011_110
  have hs011_101 : M st011 st101 = w011_101 :=
    (hstep_eq (by decide) (by decide) (by decide)).trans h011_101
  have hStoch := isStochasticMatrix_evolTransitionMatrix (by omega : 2 ≤ 3)
    (by omega : 1 ≤ 2) hμ0.le hμ1 (Real.log 2) f
  have hrow (a : PopulationState 3 2) :
      M a a =
        1 - (M a st200 + M a st020 + M a st002 + M a st110 + M a st101 + M a st011 - M a a) := by
    have hr := hStoch.row_sum a
    rw [sum_popState32] at hr
    linarith
  have hd200 : M st200 st200 = 1 - (w200_110 + w200_101) := by
    have h := hrow st200; linarith
  have hd020 : M st020 st020 = 1 - (w020_110 + w020_011) := by
    have h := hrow st020; linarith
  have hd002 : M st002 st002 = 1 - (w002_101 + w002_011) := by
    have h := hrow st002; linarith
  have hd110 : M st110 st110 = 1 - (w110_200 + w110_020 + w110_101 + w110_011) := by
    have h := hrow st110; linarith
  have hd101 : M st101 st101 = 1 - (w101_200 + w101_002 + w101_110 + w101_011) := by
    have h := hrow st101; linarith
  have hd011 : M st011 st011 = 1 - (w011_020 + w011_002 + w011_110 + w011_101) := by
    have h := hrow st011; linarith
  refine (stationaryDist_eq_of_isStationary (by omega) (by omega : 1 ≤ 2) hμ0 hμ1 (Real.log 2) f
    hp_prob ?_).symm
  ext b
  simp only [Matrix.vecMul, dotProduct]
  rw [sum_popState32]
  simp only [distPopState32_st200, distPopState32_st020, distPopState32_st002,
    distPopState32_st110, distPopState32_st101, distPopState32_st011]
  change v200 * M st200 b + v020 * M st020 b + v002 * M st002 b +
    v110 * M st110 b + v101 * M st101 b + v011 * M st011 b =
    distPopState32 v200 v020 v002 v110 v101 v011 b
  rcases popState32_cases b with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [distPopState32_st200]
    rw [hd200, h020_200, h002_200, hs110_200, hs101_200, h011_200]; linarith
  · simp only [distPopState32_st020]
    rw [h200_020, hd020, h002_020, hs110_020, h101_020, hs011_020]; linarith
  · simp only [distPopState32_st002]
    rw [h200_002, h020_002, hd002, h110_002, hs101_002, hs011_002]; linarith
  · simp only [distPopState32_st110]
    rw [hs200_110, hs020_110, h002_110, hd110, hs101_110, hs011_110]; linarith
  · simp only [distPopState32_st101]
    rw [hs200_101, h020_101, hs002_101, hs110_101, hd101, hs011_101]; linarith
  · simp only [distPopState32_st011]
    rw [h200_011, hs020_011, hs002_011, hs110_011, hs101_011, hd011]; linarith

private lemma peerCoopFreq_distPopState32 (v200 v020 v002 v110 v101 v011 : ℝ) :
    peerCoopFreq (distPopState32 v200 v020 v002 v110 v101 v011) =
      v200 + v002 + v110 / 2 + v101 + v011 / 2 := by
  rw [peerCoopFreq_def, strategyFreq_def, strategyFreq_def, sum_popState32, sum_popState32]
  simp only [distPopState32_st200, distPopState32_st020, distPopState32_st002,
    distPopState32_st110, distPopState32_st101, distPopState32_st011]
  simp only [st200, st020, st002, st110, st101, st011, popState32,
    Matrix.cons_val_zero, Matrix.cons_val_two]
  norm_num
  ring

private lemma socialWelfare_distPopState32 (sw : PopulationState 3 2 → ℝ)
    (v200 v020 v002 v110 v101 v011 : ℝ) :
    socialWelfare sw (distPopState32 v200 v020 v002 v110 v101 v011) =
      (sw st200 * v200 + sw st020 * v020 + sw st002 * v002 +
        sw st110 * v110 + sw st101 * v101 + sw st011 * v011) / 2 := by
  rw [socialWelfare_def, sum_popState32]
  simp only [distPopState32_st200, distPopState32_st020, distPopState32_st002,
    distPopState32_st110, distPopState32_st101, distPopState32_st011]
  norm_num
  ring

private lemma benchmark_three_strategy_exact (M : Matrix (Fin 3) (Fin 3) ℝ)
    {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (v200 v020 v002 v110 v101 v011 : ℝ)
    (hv200 : 0 ≤ v200) (hv020 : 0 ≤ v020) (hv002 : 0 ≤ v002)
    (hv110 : 0 ≤ v110) (hv101 : 0 ≤ v101) (hv011 : 0 ≤ v011)
    (hvsum : v200 + v020 + v002 + v110 + v101 + v011 = 1)
    (m200 m020 m002 : ℝ)
    (t110_200 t110_020 t110_101 t110_011 : ℝ)
    (t101_200 t101_002 t101_110 t101_011 : ℝ)
    (t011_020 t011_002 t011_110 t011_101 : ℝ)
    (c_val w_val : ℝ)
    (hc : v200 + v002 + v110 / 2 + v101 + v011 / 2 = c_val)
    (hw : (matrixStateTotalPayoff M st200 * v200 + matrixStateTotalPayoff M st020 * v020 +
      matrixStateTotalPayoff M st002 * v002 + matrixStateTotalPayoff M st110 * v110 +
      matrixStateTotalPayoff M st101 * v101 + matrixStateTotalPayoff M st011 * v011) / 2 = w_val)
    (hstep :
      let f := pairwiseFitness M
      stepTransitionProb μ (Real.log 2) f st200 0 1 = m200 ∧
      stepTransitionProb μ (Real.log 2) f st200 0 2 = m200 ∧
      stepTransitionProb μ (Real.log 2) f st020 1 0 = m020 ∧
      stepTransitionProb μ (Real.log 2) f st020 1 2 = m020 ∧
      stepTransitionProb μ (Real.log 2) f st002 2 0 = m002 ∧
      stepTransitionProb μ (Real.log 2) f st002 2 1 = m002 ∧
      stepTransitionProb μ (Real.log 2) f st110 1 0 = t110_200 ∧
      stepTransitionProb μ (Real.log 2) f st110 0 1 = t110_020 ∧
      stepTransitionProb μ (Real.log 2) f st110 1 2 = t110_101 ∧
      stepTransitionProb μ (Real.log 2) f st110 0 2 = t110_011 ∧
      stepTransitionProb μ (Real.log 2) f st101 2 0 = t101_200 ∧
      stepTransitionProb μ (Real.log 2) f st101 0 2 = t101_002 ∧
      stepTransitionProb μ (Real.log 2) f st101 2 1 = t101_110 ∧
      stepTransitionProb μ (Real.log 2) f st101 0 1 = t101_011 ∧
      stepTransitionProb μ (Real.log 2) f st011 2 1 = t011_020 ∧
      stepTransitionProb μ (Real.log 2) f st011 1 2 = t011_002 ∧
      stepTransitionProb μ (Real.log 2) f st011 2 0 = t011_110 ∧
      stepTransitionProb μ (Real.log 2) f st011 1 0 = t011_101 ∧
      v200 * (1 - (m200 + m200)) + v110 * t110_200 + v101 * t101_200 = v200 ∧
      v020 * (1 - (m020 + m020)) + v110 * t110_020 + v011 * t011_020 = v020 ∧
      v002 * (1 - (m002 + m002)) + v101 * t101_002 + v011 * t011_002 = v002 ∧
      v200 * m200 + v020 * m020 +
        v110 * (1 - (t110_200 + t110_020 + t110_101 + t110_011)) +
        v101 * t101_110 + v011 * t011_110 = v110 ∧
      v200 * m200 + v002 * m002 + v110 * t110_101 +
        v101 * (1 - (t101_200 + t101_002 + t101_110 + t101_011)) +
        v011 * t011_101 = v101) :
    let f := pairwiseFitness M
    let p := stationaryDist (by omega) (by omega : 1 ≤ 2) hμ0 hμ1 (Real.log 2) f
    peerCoopFreq p = c_val ∧ socialWelfare (matrixStateTotalPayoff M) p = w_val := by
  intro f p
  rcases hstep with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23⟩
  have hp_eq : p = distPopState32 v200 v020 v002 v110 v101 v011 :=
    stationaryDist_popState32_eq hμ0 hμ1 f
      (isProbDist_distPopState32 hv200 hv020 hv002 hv110 hv101 hv011 hvsum)
      m200 m200 m020 m020 m002 m002
      t110_200 t110_020 t110_101 t110_011
      t101_200 t101_002 t101_110 t101_011
      t011_020 t011_002 t011_110 t011_101
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23
  refine ⟨?_, ?_⟩
  · rw [hp_eq, peerCoopFreq_distPopState32]; exact hc
  · rw [hp_eq, socialWelfare_distPopState32]; exact hw

private lemma peerPunish_welfare_comb (δ v200 v020 v002 v110 v101 v011 w : ℝ)
    (hw : (2 * v200 + 2 * v002 + v110 + 2 * v101 - δ * v011) / 2 = w) :
    (matrixStateTotalPayoff (peerPunishmentMatrix 1 (-1) 2 0 δ 1) st200 * v200 +
      matrixStateTotalPayoff (peerPunishmentMatrix 1 (-1) 2 0 δ 1) st020 * v020 +
      matrixStateTotalPayoff (peerPunishmentMatrix 1 (-1) 2 0 δ 1) st002 * v002 +
      matrixStateTotalPayoff (peerPunishmentMatrix 1 (-1) 2 0 δ 1) st110 * v110 +
      matrixStateTotalPayoff (peerPunishmentMatrix 1 (-1) 2 0 δ 1) st101 * v101 +
      matrixStateTotalPayoff (peerPunishmentMatrix 1 (-1) 2 0 δ 1) st011 * v011) / 2 = w := by
  simp only [matrixStateTotalPayoff_three_expand, peerPunishmentMatrix_apply,
    st200, st020, st002, st110, st101, st011, popState32]
  norm_num; linarith

private lemma benchmark_punish_two_exact :
    let f := pairwiseFitness (peerPunishmentMatrix 1 (-1) 2 0 2 1)
    let p := stationaryDist (by omega) (by omega : 1 ≤ 2) (by norm_num : (0 : ℝ) < 1 / 100)
      (by norm_num : (1 / 100 : ℝ) ≤ 1) (Real.log 2) f
    peerCoopFreq p = 844 / 2817 ∧
      peerPunishWelfare (by omega : 1 ≤ 2) (by norm_num : (0 : ℝ) < 1 / 100)
        (by norm_num : (1 / 100 : ℝ) ≤ 1) (Real.log 2) 1 (-1) 2 0 2 1 = 86 / 313 := by
  simpa only [peerPunishWelfare_def] using
    benchmark_three_strategy_exact (peerPunishmentMatrix 1 (-1) 2 0 2 1)
      (by norm_num : (0 : ℝ) < 1 / 100) (by norm_num : (1 / 100 : ℝ) ≤ 1)
      (35351 / 295785) (40475 / 59157) (1733 / 10955) (104 / 6573) (1688 / 295785) (140 / 8451)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
      (1 / 200) (1 / 200) (1 / 200)
      (3 / 100) (89 / 400) (1 / 400) (1 / 400)
      (101 / 800) (101 / 800) (1 / 400) (1 / 400)
      (401 / 2000) (13 / 250) (1 / 400) (1 / 400)
      (844 / 2817) (86 / 313)
      (by norm_num)
      (peerPunish_welfare_comb 2 _ _ _ _ _ _ _ (by norm_num))
      (by dsimp only; simp only [stepTransitionProb_def, pairwiseFitness_popState32_zero,
        pairwiseFitness_popState32_one, pairwiseFitness_popState32_two, popState32_apply_zero,
        popState32_apply_one, popState32_apply_two, peerPunishmentMatrix_apply,
        fermiProb_log_two_rpow]; norm_num)

private lemma benchmark_reward_two_exact :
    let f := pairwiseFitness (peerRewardMatrix 1 (-1) 2 0 2 1)
    let p := stationaryDist (by omega) (by omega : 1 ≤ 2) (by norm_num : (0 : ℝ) < 1 / 100)
      (by norm_num : (1 / 100 : ℝ) ≤ 1) (Real.log 2) f
    peerCoopFreq p = 4 / 17 ∧
      peerRewardWelfare (by omega : 1 ≤ 2) (by norm_num : (0 : ℝ) < 1 / 100)
        (by norm_num : (1 / 100 : ℝ) ≤ 1) (Real.log 2) 1 (-1) 2 0 2 1 = 3733 / 12495 := by
  simpa only [peerRewardWelfare_def] using
    benchmark_three_strategy_exact (peerRewardMatrix 1 (-1) 2 0 2 1)
      (by norm_num : (0 : ℝ) < 1 / 100) (by norm_num : (1 / 100 : ℝ) ≤ 1)
      (1909 / 12495) (89 / 119) (3 / 49) (13 / 735) (8 / 1785) (199 / 12495)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
      (1 / 200) (1 / 200) (1 / 200)
      (3 / 100) (89 / 400) (1 / 400) (1 / 400)
      (89 / 400) (3 / 100) (1 / 400) (1 / 400)
      (89 / 400) (3 / 100) (1 / 400) (1 / 400)
      (4 / 17) (3733 / 12495)
      (by norm_num)
      (by simp only [matrixStateTotalPayoff_three_expand, peerRewardMatrix_apply,
        st200, st020, st002, st110, st101, st011, popState32]; norm_num)
      (by dsimp only; simp only [stepTransitionProb_def, pairwiseFitness_popState32_zero,
        pairwiseFitness_popState32_one, pairwiseFitness_popState32_two, popState32_apply_zero,
        popState32_apply_one, popState32_apply_two, peerRewardMatrix_apply,
        fermiProb_log_two_rpow]; norm_num)

/-- **Strict cooperation-welfare misalignment between peer punishment and peer reward**: on the
benchmark Donation game $(R, S, T, P) = (1, -1, 2, 0)$ with $N = 2$, $\mu = 1 / 100$,
$\delta = 2$, $\varepsilon = 1$, and $\beta = \log 2$, peer punishment achieves strictly higher
total cooperation frequency ($844 / 2817 > 4 / 17$) while peer reward achieves strictly higher
per-capita social welfare ($3733 / 12495 > 86 / 313$). -/
theorem peerPunish_vs_peerReward_misalignment_benchmark :
    let hN : 1 ≤ 2 := by omega
    let hμ0 : (0 : ℝ) < 1 / 100 := by norm_num
    let hμ1 : (1 / 100 : ℝ) ≤ 1 := by norm_num
    let pPP := stationaryDist (by omega) hN hμ0 hμ1 (Real.log 2)
      (pairwiseFitness (peerPunishmentMatrix 1 (-1) 2 0 2 1))
    let pPR := stationaryDist (by omega) hN hμ0 hμ1 (Real.log 2)
      (pairwiseFitness (peerRewardMatrix 1 (-1) 2 0 2 1))
    peerCoopFreq pPP = 844 / 2817 ∧
    peerCoopFreq pPR = 4 / 17 ∧
    peerCoopFreq pPR < peerCoopFreq pPP ∧
    peerPunishWelfare hN hμ0 hμ1 (Real.log 2) 1 (-1) 2 0 2 1 = 86 / 313 ∧
    peerRewardWelfare hN hμ0 hμ1 (Real.log 2) 1 (-1) 2 0 2 1 = 3733 / 12495 ∧
    peerPunishWelfare hN hμ0 hμ1 (Real.log 2) 1 (-1) 2 0 2 1 <
      peerRewardWelfare hN hμ0 hμ1 (Real.log 2) 1 (-1) 2 0 2 1 := by
  obtain ⟨hcPP, hwPP⟩ := benchmark_punish_two_exact
  obtain ⟨hcPR, hwPR⟩ := benchmark_reward_two_exact
  refine ⟨hcPP, hcPR, ?_, hwPP, hwPR, ?_⟩ <;> linarith

private lemma benchmark_punish_half_mu_delta_one_exact :
    let f := pairwiseFitness (peerPunishmentMatrix 1 (-1) 2 0 1 1)
    let p := stationaryDist (by omega) (by omega : 1 ≤ 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) (Real.log 2) f
    peerCoopFreq p = 8 / 13 ∧
      peerPunishWelfare (by omega : 1 ≤ 2) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) (Real.log 2) 1 (-1) 2 0 1 1 = 38 / 91 := by
  simpa only [peerPunishWelfare_def] using
    benchmark_three_strategy_exact (peerPunishmentMatrix 1 (-1) 2 0 1 1)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (11 / 91) (17 / 91) (11 / 91) (18 / 91) (16 / 91) (18 / 91)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
      (1 / 4) (1 / 4) (1 / 4)
      (10 / 72) (17 / 72) (9 / 72) (9 / 72)
      (3 / 16) (3 / 16) (2 / 16) (2 / 16)
      (17 / 72) (10 / 72) (9 / 72) (9 / 72)
      (8 / 13) (38 / 91)
      (by norm_num)
      (peerPunish_welfare_comb 1 _ _ _ _ _ _ _ (by norm_num))
      (by dsimp only; simp only [stepTransitionProb_def, pairwiseFitness_popState32_zero,
        pairwiseFitness_popState32_one, pairwiseFitness_popState32_two, popState32_apply_zero,
        popState32_apply_one, popState32_apply_two, peerPunishmentMatrix_apply,
        fermiProb_log_two_rpow]; norm_num)

private lemma benchmark_punish_half_mu_delta_two_exact :
    let f := pairwiseFitness (peerPunishmentMatrix 1 (-1) 2 0 2 1)
    let p := stationaryDist (by omega) (by omega : 1 ≤ 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) (Real.log 2) f
    peerCoopFreq p = 110 / 177 ∧
      peerPunishWelfare (by omega : 1 ≤ 2) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) (Real.log 2) 1 (-1) 2 0 2 1 = 115 / 354 := by
  simpa only [peerPunishWelfare_def] using
    benchmark_three_strategy_exact (peerPunishmentMatrix 1 (-1) 2 0 2 1)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (50 / 413) (75 / 413) (52 / 413) (81 / 413) (220 / 1239) (35 / 177)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
      (1 / 4) (1 / 4) (1 / 4)
      (10 / 72) (17 / 72) (9 / 72) (9 / 72)
      (3 / 16) (3 / 16) (2 / 16) (2 / 16)
      (9 / 40) (3 / 20) (1 / 8) (1 / 8)
      (110 / 177) (115 / 354)
      (by norm_num)
      (peerPunish_welfare_comb 2 _ _ _ _ _ _ _ (by norm_num))
      (by dsimp only; simp only [stepTransitionProb_def, pairwiseFitness_popState32_zero,
        pairwiseFitness_popState32_one, pairwiseFitness_popState32_two, popState32_apply_zero,
        popState32_apply_one, popState32_apply_two, peerPunishmentMatrix_apply,
        fermiProb_log_two_rpow]; norm_num)

/-- **Divergence of cooperation and welfare when strengthening peer punishment**: on the
benchmark Donation game $(R, S, T, P) = (1, -1, 2, 0)$ with $N = 2$, $\mu = 1 / 2$,
$\varepsilon = 1$, and $\beta = \log 2$, increasing the punishment impact from $\delta = 1$ to
$\delta = 2$ strictly increases total cooperation frequency ($8 / 13 < 110 / 177$) while
strictly reducing per-capita social welfare ($115 / 354 < 38 / 91$). -/
theorem peerPunish_delta_increase_misalignment_benchmark :
    let hN : 1 ≤ 2 := by omega
    let hμ0 : (0 : ℝ) < 1 / 2 := by norm_num
    let hμ1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
    let p1 := stationaryDist (by omega) hN hμ0 hμ1 (Real.log 2)
      (pairwiseFitness (peerPunishmentMatrix 1 (-1) 2 0 1 1))
    let p2 := stationaryDist (by omega) hN hμ0 hμ1 (Real.log 2)
      (pairwiseFitness (peerPunishmentMatrix 1 (-1) 2 0 2 1))
    peerCoopFreq p1 = 8 / 13 ∧
    peerCoopFreq p2 = 110 / 177 ∧
    peerCoopFreq p1 < peerCoopFreq p2 ∧
    peerPunishWelfare hN hμ0 hμ1 (Real.log 2) 1 (-1) 2 0 1 1 = 38 / 91 ∧
    peerPunishWelfare hN hμ0 hμ1 (Real.log 2) 1 (-1) 2 0 2 1 = 115 / 354 ∧
    peerPunishWelfare hN hμ0 hμ1 (Real.log 2) 1 (-1) 2 0 2 1 <
      peerPunishWelfare hN hμ0 hμ1 (Real.log 2) 1 (-1) 2 0 1 1 := by
  obtain ⟨hc1, hw1⟩ := benchmark_punish_half_mu_delta_one_exact
  obtain ⟨hc2, hw2⟩ := benchmark_punish_half_mu_delta_two_exact
  refine ⟨hc1, hc2, ?_, hw1, hw2, ?_⟩ <;> linarith

end BenchmarkRationalWitnesses

end Papers.arxiv_2408_05373

end
