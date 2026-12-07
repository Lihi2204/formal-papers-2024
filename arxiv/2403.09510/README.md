# Trust AI Regulation? Discerning Users Are Vital to Build Trust and Effective AI Regulation (`arXiv:2403.09510v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Every discrepancy below concerns compiled statements in `main.tex` (`arXiv:2403.09510v1`) and is accompanied by a compiling formal counterexample and amended theorem under standard Lean axioms.

### 1. Regulator Expected-Payoff Weight in Eq. (3) (`main.tex:320`)

- **Compiled source**: Eq. (3) (line 320) writes the second term of the regulator expected payoff $f^R_{Z \in \{C,D\}}$ as $(1 - x) z P^R_{NCZ}$ instead of $(1 - x) y P^R_{NCZ}$.
- **Note**: In the derivation immediately below (line 342), the paper correctly uses $(1 - x) y (P^R_{NCC} - P^R_{NCD})$. Whenever $x \neq 1$, $y \neq z$, and $P^R_{NCZ} \neq 0$, the printed $(1 - x) z$ factor differs from the multilinear expectation.
- **Formalization & counterexample**: [`Games.multilinearPayoff_regulator_eq`](Papers/arxiv_2403_09510/Games.lean) uses the multilinear weight $(1 - x) y$, and [`Games.regulator_eq3_discrepancy`](Papers/arxiv_2403_09510/Games.lean) proves the printed $(1 - x) z$ expression differs whenever `x ≠ 1`, `y ≠ z`, and `u 2 (actionProfile 1 0 aR) ≠ 0`.

### 2. Degenerate `u = cP` Equilibrium Locus (`main.tex:464`)

- **Compiled source**: Section 3.1 (line 464) states that when $\varepsilon > 0$ and $u = c_P$, any $(x^*, y^*, z^*) \in \{0, 1\} \times [0, 1] \times \{0, 1\}$ is a stationary solution of the baseline replicator system.
- **Note**: In the creator equation $\dot{y} = y(1 - y)(-c_P + u x z)$, setting $u = c_P$ yields $-c_P + c_P x z$, which vanishes on $\{0, 1\}^2$ only when $x = z = 1$ (provided $c_P \neq 0$). At $(0, y, 0)$, $(0, y, 1)$, and $(1, y, 0)$ with $0 < y < 1$, $\dot{y} = -c_P y(1 - y) \neq 0$. The same applies to the $\varepsilon < 0, u = c_P$ boundary case (`main.tex:466`), where the full edge $\{1\} \times [0, 1] \times \{1\}$ consists of equilibria rather than only `baselineInteriorEquil`.
- **Formalization & counterexample**: [`BaselineReplicator.baseline_equilibria_pos_eps_eq_cp_iff`](Papers/arxiv_2403_09510/BaselineReplicator.lean) and [`BaselineReplicator.baseline_equilibria_neg_eps_eq_cp_iff`](Papers/arxiv_2403_09510/BaselineReplicator.lean) prove the sharp locus is `isVertex p ∨ (p 0 = 1 ∧ p 2 = 1)`, while [`BaselineReplicator.baseline_eq_pos_eps_eq_cp_discrepancy`](Papers/arxiv_2403_09510/BaselineReplicator.lean) and [`BaselineReplicator.baseline_eq_neg_eps_eq_cp_discrepancy`](Papers/arxiv_2403_09510/BaselineReplicator.lean) construct explicit counterexamples.

### 3. Baseline Jacobian Entry at $(1, 0, 0)$ (`main.tex:524`)

- **Compiled source**: In Section 3.1 (line 524), the $(3, 3)$ diagonal entry of $DF(1, 0, 0)$ is written as $-c_R$ rather than $-c_R - v$.
- **Note**: Evaluating $(1 - 2z)(-c_R - x(1 - y)v)$ from the general Jacobian (line 495) at $(1, 0, 0)$ gives $-c_R - v$, which agrees with line 508 and differs from $-c_R$ whenever $v \neq 0$. (The stability conclusion $(1, 0, 0)$ stable for $\varepsilon > 0$ still holds when $c_R > 0$ and $v \ge 0$.)
- **Formalization & counterexample**: [`BaselineReplicator.baselineJacobian_one_zero_zero`](Papers/arxiv_2403_09510/BaselineReplicator.lean) establishes the exact diagonal matrix, and [`BaselineReplicator.baselineJacobian_one_zero_zero_discrepancy`](Papers/arxiv_2403_09510/BaselineReplicator.lean) proves the discrepancy whenever `v ≠ 0`.

### 4. Extended Interior Equilibrium Formula and Sign Condition (`main.tex:568–570`)

- **Compiled source**: Eq. (12) (line 568) writes
  $$z^* = \frac{c_P (b_{fo} - v)}{u (1 - \varepsilon)},$$
  and line 570 adds `(in particular b_{fo} < v)`.
- **Note**: Solving $-c_P + u x^* z^* = 0$ with $x^* = \frac{c_R (1 - \varepsilon)}{b_{fo} - v}$ yields
  $$z^* = \frac{c_P (b_{fo} - v)}{u c_R (1 - \varepsilon)},$$
  so Eq. (12) omits the factor $c_R$ from the denominator. Moreover, for $\varepsilon < 0$ and $c_R > 0$, positivity $x^* > 0$ requires $b_{fo} > v$ (i.e. $v < b_{fo}$), the reverse of the printed inequality $b_{fo} < v$.
- **Formalization & counterexample**: [`ExtendedReplicator.extendedInteriorEquil`](Papers/arxiv_2403_09510/ExtendedReplicator.lean) incorporates the exact denominator `u * cR * (1 - ε)`, [`ExtendedReplicator.extendedField_interiorEquil_eq_zero`](Papers/arxiv_2403_09510/ExtendedReplicator.lean) proves vanishing of `extendedField`, [`ExtendedReplicator.unamended_interiorEquil_not_equilibrium`](Papers/arxiv_2403_09510/ExtendedReplicator.lean) and [`ExtendedReplicator.unamended_interiorEquil_witness_discrepancy`](Papers/arxiv_2403_09510/ExtendedReplicator.lean) refute the unamended formula on the Figure 1(f) parameters (giving nonzero creator velocity `-1 / 16`), and [`ExtendedReplicator.interiorEquil_first_coord_neg_of_bfo_lt_v`](Papers/arxiv_2403_09510/ExtendedReplicator.lean) shows $b_{fo} < v$ forces $x^* < 0$.

### 5. Extended-Model Vertex Stability for $(1, 1, 0)$ when $\varepsilon < 0$ (`main.tex:610`)

- **Compiled source**: Section 3.2 (line 610) examines $y^* = 1$ under $\varepsilon < 0$ and $v < b_{fo}$, writes $\lambda_2 = c_P - u z^*$, and concludes that if $c_P < u$ then $(1, 1, 0)$ is a stable equilibrium.
- **Note**: From the vertex Jacobian formula (line 589), $\lambda_2 = (1 - 2y^*)(-c_P + u x^* z^*)$, so at $y^* = 1$ and $z^* = 0$ one has $\lambda_2 = (-1)(-c_P + 0) = +c_P > 0$ (not $c_P - u z^*$), making $(1, 1, 0)$ linearly unstable for every $c_P > 0$. Meanwhile, at $(1, 1, 1)$, $\lambda_3 = (1 - 2)(-c_R) = +c_R > 0$. Thus $(0, 0, 0)$ is the unique linearly stable vertex equilibrium for $\varepsilon < 0$ in the extended regulator-reward model (consistent with Figure 1(e)-(f) and Section 4).
- **Formalization & counterexample**: [`ExtendedReplicator.extended_vertex_110_unstable`](Papers/arxiv_2403_09510/ExtendedReplicator.lean) proves `extendedJacobian ... ![1, 1, 0] 1 1 = cP`, [`ExtendedReplicator.extended_vertex_stable_neg_eps_iff`](Papers/arxiv_2403_09510/ExtendedReplicator.lean) proves `(0, 0, 0)` is the unique Hurwitz vertex when `ε < 0`, and [`ExtendedReplicator.line610_110_discrepancy`](Papers/arxiv_2403_09510/ExtendedReplicator.lean) verifies the counterexample on the Figure 1(f) parameters where `cP = 1/2 < 3/2 = u` yet `(1, 1, 0)` has eigenvalue `1/2 > 0`.

## Source & Attribution

- **Title**: *Trust AI Regulation? Discerning users are vital to build trust and effective AI regulation*
- **Author(s)**: Zainab Alalawi, Paolo Bova, Theodor Cimpeanu, Alessandro Di Stefano, Manh Hong Duong, Elias Fernandez Domingos, The Anh Han, Marcus Krellner, Bianca Ogbo, Simon T. Powers, Filippo Zimmaro
- **Copyright**: Copyright © 2024 Zainab Alalawi, Paolo Bova, Theodor Cimpeanu, Alessandro Di Stefano, Manh Hong Duong, Elias Fernandez Domingos, The Anh Han, Marcus Krellner, Bianca Ogbo, Simon T. Powers, Filippo Zimmaro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.09510 (`arXiv:2403.09510v1`); arXiv cs.AI (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This folder contains a Lean 4 formalization of the mathematical models, equilibrium analyses, Jacobian linear stability classifications, multi-population replicator ODE reductions, and finite-population fixation-dominance results of Zainab Alalawi et al., *Trust AI Regulation? Discerning users are vital to build trust and effective AI regulation* (`arXiv:2403.09510v1`), formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Because the source preprint (`arXiv:2403.09510v1`) focuses on evolutionary game-theoretic modeling and numerical simulations rather than numbered theorem environments, every formal mathematical definition, algebraic identity, equilibrium characterization, Jacobian stability theorem, boundary invariant/first-integral result, and finite-population edge fixation comparison is formalized faithfully, while numerical ODE integration trajectories and numerical stationary-distribution plots (Figures 4–8) are outside the scope of symbolic proof. Several minor algebraic/sign slips in `arXiv:2403.09510v1` were identified and repaired with formal counterexamples in `## Formalization Notes`.

## Module Map

| Module | Mathematical Scope |
|:--- |:--- |
| [`Papers.arxiv_2403_09510`](Papers/arxiv_2403_09510/Umbrella.lean) | Top-level umbrella export, local Lipschitz bound on Euclidean balls for `baselineField`, and joint benchmark realization theorem across Figure 1(f) / Figure 7(D) parameters. |
| [`Games`](Papers/arxiv_2403_09510/Games.lean) | Three-population payoff tensors (`baselinePayoff`, `rewardPayoff`, `conditionalTrustPayoff` from Tables 1–3) on `GameTheory.multilinearPayoff`, 4-term expected payoff expansions (Eqs. 1–3), all nine strategy fitness differences (Eqs. 4–9), and pure-strategy `GameTheory.IsNashEquilibrium` characterizations. |
| [`StochasticDynamics`](Papers/arxiv_2403_09510/StochasticDynamics.lean) | Pairwise Fermi imitation probability `fermiProb`, finite-population birth-death probabilities `birthProb` / `deathProb`, single-mutant fixation probability `fixationProb` (with exponential-sum formula and neutral limit `1 / Z`), monomorphic Markov chain transition matrix `monomorphicTransitionMatrix` (unit row sums and nonnegativity), and multi-population replicator reduction `twoStrategy_replicator_eq`. |
| [`BaselineReplicator`](Papers/arxiv_2403_09510/BaselineReplicator.lean) | Baseline replicator ODE vector field `baselineField` (Eq. 10), complete classification of equilibria in `[0, 1]³` (`ε > 0`, `u = cP` edge, and `ε < 0` with `baselineInteriorEquil`), Fréchet derivative `hasFDerivAt_baselineField`, diagonal vertex Jacobians and characteristic polynomials, uniqueness of the stable vertex `(1, 0, 0)` for `ε > 0` and `(0, 0, 0)` for `ε < 0`, and instability of `baselineInteriorEquil`. |
| [`ExtendedReplicator`](Papers/arxiv_2403_09510/ExtendedReplicator.lean) | Extended regulator-reward (`extendedField`) and conditional-trust (`conditionalTrustField`) replicator ODEs, corrected interior equilibrium `extendedInteriorEquil`, Fréchet derivatives, vertex linear stability classifications for `ε > 0` and `ε < 0`, the line of equilibria `(x, 0, 0)` under conditional trust, and stability of `(CT, C, C) = (1, 1, 1)` iff `bU > 0`, `cP < u`, and `cR < bR`. |
| [`CycleAndDominance`](Papers/arxiv_2403_09510/CycleAndDominance.lean) | Invariance of the `x = 1` boundary face in the extended model, four-edge cyclic velocity signs, exact conserved Hamiltonian `faceCycleHamiltonian` along `x = 1` interior orbits, and finite-population edge fixation-dominance and neutral-transition comparisons matching Figure 7. |
