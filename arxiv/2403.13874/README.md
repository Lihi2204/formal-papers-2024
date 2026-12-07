# Can a rudderless species survive? (`arXiv:2403.13874v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer to the compiled LaTeX source `main.tex` (`arXiv:2403.13874v1`).

### 1. Endpoint $\alpha = 1$ in the Extinction Regime ($\beta \le 1/2$)

- **Location**: `main.tex`, Section 2 (`Proof of Theorem 1`, line 104), compared with Section 1 (`Theorem 1`, line 57).
- **Source text**: Line 104 writes *"Since $\mu$ is an increasing function, $\mu(\alpha) \le 1$ for all $\alpha \le 1$. The process ${\bf Y}$ survives for no value of $\alpha$."*
- **Clarification**: In the branching Markov chain $\mathbf{Y}$ defined in Section 1, each individual faces a death probability $1 - \alpha$ before each step. At the right endpoint $\alpha = 1$, individuals never die ($1 - \alpha = 0$), so the initial individual at $O$ remains alive in $S$ at all times $t \ge 0$ (`bmcSurvivalProb κ O 1 = 1`), even though its total number of returns to $O$ (and hence the total progeny of the associated genealogical BGW tree $\mathbf{Z}$) is almost surely finite when $\beta \le 1/2$. Theorem 1 (line 57) states the exact hypothesis $\alpha \in (0, 1)$, which `theorem_one_subcritical_or_critical` formalizes directly.

### 2. Non-negativity vs. Strict Positivity in Lemma 2 (Port 1994, Proposition A 1.9)

- **Location**: `main.tex`, Section 2 (`Lemma 2`, line 83).
- **Source text**: Line 83 assumes *"$(b_n)$ is a sequence of positive real numbers"*.
- **Clarification**: The radial limit identity $\lim_{s \to 1^-} \sum_{n \ge 1} b_n s^n = \sum_{n \ge 1} b_n$ holds for any sequence $(b_n)$ of **non-negative** real numbers ($b_n \ge 0$). Weakening $b_n > 0$ to $b_n \ge 0$ is necessary when applying Lemma 2 to $b_n = p_n(O, O)$, because $n$-step return probabilities vanish at odd times for periodic chains (such as the nearest-neighbor random walk on $\mathbb{Z}$ in Section 1). Both `port_radial_limit_ennreal` and `port_radial_limit_of_summable` are formalized under `0 ≤ b (n + 1)`.

## Source & Attribution

- **Title**: *Can a rudderless species survive?*
- **Author(s)**: Rinaldo B. Schinazi
- **Copyright**: Copyright © 2024 Rinaldo B. Schinazi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.13874 (`arXiv:2403.13874v1`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of Rinaldo B. Schinazi's note *Can a rudderless species survive?* (`arXiv:2403.13874v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In the model, a discrete-time Markov chain $\mathbf{X}$ with transition kernel $\kappa$ on a countable state space $S$ starts with a single individual at a distinguished birth site $O \in S$. Before each jump, every individual survives with probability $\alpha \in (0, 1]$ and dies with probability $1 - \alpha$; whenever an individual returns to $O$ at a positive time, it gives birth at $O$ to an independent copy of itself. Letting $\beta \in [0, 1]$ denote the probability that $\mathbf{X}$ started at $O$ eventually returns to $O$:

- If $\beta \le 1/2$, the branching Markov chain $\mathbf{Y}$ dies out almost surely for every $\alpha \in (0, 1)$.
- If $\beta > 1/2$, there exists a critical survival parameter $\alpha_c \in (0, 1)$ such that $\mathbf{Y}$ survives with positive probability for all $\alpha \in (\alpha_c, 1]$ and dies out almost surely for all $\alpha \in (0, \alpha_c]$.

## Module Structure & Source Correspondence

| File | Source Section | Key Declarations (`Papers.arxiv_2403_13874.*`) |
|:--- |:--- |:--- |
| `Papers/arxiv-2403.13874.lean` | Root export | Re-exports all formalized modules below |
| `Papers/arxiv-2403.13874/BranchingMarkovChain.lean` | Section 1 (`The model`) | `killedKernel`, `killedKernel_pow_some_some`, `returnProb`, `bmcLaw`, `bmcBirthTime`, `bmcIndividualAliveAt`, `bmcSurvives`, `bmcDiesOut`, `bmcSurvivalProb`, `bmcExtinctionProb` |
| `Papers/arxiv-2403.13874/GenealogyCoupling.lean` | Section 2 (`Proof of Theorem 1`, genealogical BGW tree $\mathbf{Z}$) | `pathReturnCount`, `bmcOffspringConfig`, `offspringMeasure`, `bmcLaw_map_bmcOffspringConfig`, `bmcSurvives_iff_hasInfiniteUlamHarrisRay`, `bmcSurvivalProb_eq_gwSurvivalProb`, `bmcExtinctionProb_eq_gwExtinctionProb`, `bmcSurvivalProb_one` |
| `Papers/arxiv-2403.13874/MeanOffspring.lean` | Section 2 (`Proof of Theorem 1`, Eq. (1)–(2), Lemma 2, and $\mu(\alpha)$ analysis) | `port_radial_limit_ennreal`, `port_radial_limit_of_summable`, `offspringMean_eq_tsum_of_lt_one`, `returnProb_eq_one_iff_tsum_eq_top`, `tendsto_offspringMean_atTop_of_returnProb_eq_one`, `offspringMeasure_one_apply_singleton`, `offspringMean_one_of_lt_one`, `continuousOn_offspringMean_Ico`, `strictMonoOn_offspringMean_Ico`, `isSubcriticalOffspring_of_returnProb_le_half`, `exists_critical_alpha_of_half_lt_returnProb` |
| `Papers/arxiv-2403.13874/MainTheorem.lean` | Section 1 & Section 2 (Theorem 1, recurrent corollary, and $\mathbb{Z}$ walk) | `theorem_one_subcritical_or_critical`, `theorem_one_supercritical`, `theorem_one`, `recurrent_survives`, `recurrent_survives_of_isIrreducible`, `returnProb_integerWalk`, `half_lt_returnProb_integerWalk_iff`, `theorem_one_integerWalk` |

## Canonical Upstream Carriers

- **Markov kernels, path laws, recurrence, and return times**: `ProbabilityTheory.Kernel`, `ProbabilityTheory.Kernel.IsRecurrent`, `ProbabilityTheory.Kernel.IsTransient`, `TauCeti.Probability.markovChainLaw`, `TauCeti.Probability.hittingAfter`, `TauCeti.Probability.successiveVisit`, and `TauCeti.Probability.integerWalk`.
- **Bienaymé–Galton–Watson branching trees and extinction dichotomy**: `ProbabilityTheory.gwTreeMeasure`, `ProbabilityTheory.HasInfiniteUlamHarrisRay`, `ProbabilityTheory.gwExtinctionProb`, `ProbabilityTheory.gwSurvivalProb`, `ProbabilityTheory.offspringMean`, `ProbabilityTheory.IsSubcriticalOffspring`, `ProbabilityTheory.IsCriticalOffspring`, and `ProbabilityTheory.IsSupercriticalOffspring`.
