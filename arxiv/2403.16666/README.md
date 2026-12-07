# Revisiting the Sleeping Beauty Problem (`arXiv:2403.16666v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Paulo S. Piva and Gabriel Ruffolo**, *Revisiting the Sleeping Beauty problem* (`arXiv:2403.16666v1`, 2024). All declarations in `Papers/arxiv_2403_16666/` reside inside `namespace Papers.arxiv_2403_16666` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external `megatheorem` assumptions.

## Formalization Notes

In `arXiv:2403.16666v1` (Paulo S. Piva and Gabriel Ruffolo, *Revisiting the Sleeping Beauty problem*), all mathematical arguments and numerical probability results in Sections 2–5 hold as stated once three localized typographical slips in displayed equations of Sections 4 and 5 are aligned with the experiment rules and immediately adjacent equations. Machine-checked counterexamples on the paper's finite probability spaces are formalized in `Papers/arxiv_2403_16666/ErrataCounterexamples.lean`.

### 1. Swapped outputs on `(T, Mo)` and `(H, Tu)` in Equation `\eqref{def:function_coin_day}`

- **Compiled location**: Section 4, `main.tex` lines 500–510, Equation `\eqref{def:function_coin_day}`.
- **Printed display**: The awakening map $a : \Omega_{C,D} \to \mathcal{A}$ is printed as
  $$a(H, \mathrm{Mo}) := A, \quad a(T, \mathrm{Mo}) := S, \quad a(H, \mathrm{Tu}) := A, \quad a(T, \mathrm{Tu}) := A.$$
- **Discrepancy and repair**: Under the Sleeping Beauty experiment rules (Section 1, `main.tex` line 96), Sleeping Beauty is awakened on Monday and Tuesday when the coin lands Tails, and awakened only on Monday (sleeping through Tuesday) when the coin lands Heads. Consistently, Equation `\eqref{eq:thirder_probs}` (`main.tex` lines 516–526) immediately computes $p(T, \mathrm{Mo} \mathbin{\&} A) = 1/4$, $p(T, \mathrm{Mo} \mathbin{\&} S) = 0$, $p(H, \mathrm{Tu} \mathbin{\&} A) = 0$, and $p(H, \mathrm{Tu} \mathbin{\&} S) = 1/4$, and Equation `\eqref{eq:correlations}` (`main.tex` lines 602–612) states $p(A \mid \mathrm{Mo}, T) = 1$ and $p(A \mid \mathrm{Tu}, H) = 0$. Evaluating `\eqref{def:joint_prob}` on the literal printed map (`Papers.arxiv_2403_16666.thirderMapPrinted`) instead yields $p(T, \mathrm{Mo} \mathbin{\&} A) = 0 \neq 1/4$ and $p(H, \mathrm{Tu} \mathbin{\&} A) = 1/4 \neq 0$ (`erratum_thirderMapPrinted_joint_tails_monday`, `erratum_thirderMapPrinted_joint_heads_tuesday`). In `Papers/arxiv_2403_16666/HalferThirder.lean`, `thirderMap` uses the intended assignment $a(T, \mathrm{Mo}) = A$ and $a(H, \mathrm{Tu}) = S$.

### 2. Duplicate row labels in Equation `\eqref{eq:joint_probs_thirder}`

- **Compiled location**: Subsection 4.1, `main.tex` lines 537–547, Equation `\eqref{eq:joint_probs_thirder}`.
- **Printed display**: The four-line display for the experimentalists' day-conditioned joint probabilities repeats the Monday Heads row twice (`p(H & A | Mo) = 1/2; p(H & S | Mo) = 0` on both lines 539 and 541, omitting `T | Mo`) and writes `T` instead of `H` on line 543 (`p(T & A | Tu) = 0; p(T & S | Tu) = 1/2`) alongside `p(T & A | Tu) = 1/2; p(T & A | Tu) = 0` on line 545.
- **Discrepancy and repair**: In the consistent Thirder space, $p(T \mathbin{\&} A \mid \mathrm{Tu}) = 1/2 \neq 0$ and $p(T \mathbin{\&} S \mid \mathrm{Tu}) = 0 \neq 1/2$ (`erratum_thirder_cond_tails_awake_tuesday`, `erratum_thirder_cond_tails_asleep_tuesday`). As explicitly noted in the sentence following `\eqref{eq:joint_probs_thirder}` (`main.tex` lines 549–550), the intended eight conditional probabilities are $p(c \mathbin{\&} a \mid d)$ for $c \in \{H, T\}$, $a \in \{A, S\}$, and $d \in \{\mathrm{Mo}, \mathrm{Tu}\}$, which agree entry-for-entry with the Halfer Monday and Tuesday joint probabilities `\eqref{eq:M_joint_probs}` and `\eqref{eq:T_joint_probs}`. All eight values and their agreement with the Halfer experimentalists are formalized by `thirderCondCoinAwakeGivenDay` and `thirder_experimentalist_eq_halfer` in `Papers/arxiv_2403_16666/HalferThirder.lean`.

### 3. Numerator label `p(T, H)` in Equation `\eqref{eq:credence_Grumpy}`

- **Compiled location**: Section 5, `main.tex` lines 657–663, second line of Equation `\eqref{eq:credence_Grumpy}`.
- **Printed display**: The conditional probability for Tails given awakening is printed as
  $$p(T \mid A) = \frac{p(T, H)}{p(A)} = \frac{1/2}{3/4} = 2/3.$$
- **Discrepancy and repair**: Because `Coin.tails` and `Coin.heads` are disjoint outcomes of a single coin toss, the joint event $\{T\} \cap \{H\}$ has probability $0 \neq 1/2$ under `grumpyJointPMF`, and $0 / (3/4) = 0 \neq 2/3$ (`erratum_grumpy_tails_heads_inter_zero`). The intended numerator from `\eqref{eq:marginals}` (`main.tex` line 646) is $p(A, T) = 1/2$, which gives `grumpyCredenceTailsGivenAwake = grumpyMarginalAwakeTails / grumpyMarginalAwake = 2 / 3` in `Papers/arxiv_2403_16666/GrumpyAndAmbiguity.lean`.

## Source & Attribution

- **Title**: *Revisiting the Sleeping Beauty problem*
- **Author(s)**: Paulo S. Piva, Gabriel Ruffolo
- **Copyright**: Copyright © 2024 Paulo S. Piva, Gabriel Ruffolo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.16666 (`arXiv:2403.16666v1`); arXiv math.HO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

This formalization covers all compiled mathematical definitions, probability calculations, credence tables, causal-network derivations, Aumann agreement arguments, and asymptotic limits in `arXiv:2403.16666v1` under standard Lean axioms:

1. **Finite-Space Aumann Agreement Prerequisite (`PaperLib.Probability.Decision.AumannAgreement`)**:
   - Information cells `ProbabilityTheory.infoCell`, self-evident events `ProbabilityTheory.IsSelfEvident`, common-knowledge events `ProbabilityTheory.IsCommonKnowledgeEvent`, finite event probabilities `ProbabilityTheory.finsetProb` on `PMF Ω`, and conditional information probabilities `ProbabilityTheory.condInfoProb`.
   - Proves the law of total probability on self-evident events (`ProbabilityTheory.finsetProb_inter_eq_of_isSelfEvident`), Aumann's agreement theorem (`ProbabilityTheory.aumann_agreement`), same-partition and common-cell specializations (`ProbabilityTheory.aumann_agreement_of_same_partition`, `ProbabilityTheory.aumann_agreement_of_common_cell`), trivial-partition reduction (`ProbabilityTheory.condInfoProb_top`), and a sharpness counterexample without common knowledge (`ProbabilityTheory.exists_counterexample_without_common_knowledge`).

2. **Section 2 — Non-Uniform Induced Probability Spaces (`Papers/arxiv_2403_16666/InducedProbability.lean`)**:
   - Formalizes uniform sample probabilities (`uniformSampleProb`), induced point and event probabilities (`inducedPointProb`, `inducedEventProb`), their identification with pushforwards of `ProbabilityTheory.uniformPMF` via `PMF.map` (`inducedPointProb_eq_pmf_map`), and joint/conditional probabilities across $\Omega \times \mathcal{O}$ (`inducedJointProb`, `inducedCondEventGivenSample`, `inducedCondSampleGivenEvent`).
   - Formalizes Examples 1–3 for the sum of two fair six-sided dice (`TwoDice`, `diceSum`, `atLeastOneDieOne`) and proves all 55 rational entries of the Alice and Bob credence tables (`tab:credences_1` and `tab:credences_2`), together with the discrepancy `bobUpdatedTwiceCredence_five_ne_adHoc` between Bayesian sample-space conditioning and ad hoc outcome-space renormalization.

3. **Sections 3 & 4 — Halfer and Thirder Perspectives (`Papers/arxiv_2403_16666/HalferThirder.lean`)**:
   - **Section 3 (Halfer model)**: Formalizes `Coin`, `AwakeningSchedule`, `halferMap`, the eight joint probabilities on $\Omega_C \times \mathcal{B}$, Monday/Tuesday projections (`projMonday`, `projTuesday`), experimentalist marginals and joint probabilities, the Principle of Indifference equality (`halfer_indifference_equality`), and Sleeping Beauty's conditional credences $p(H \mid W) = p(T \mid W) = 1/2$ (`halfer_sb_credence_heads`, `halfer_sb_credence_tails`).
   - **Section 4 (Thirder model)**: Formalizes `Day`, `AwakeningStatus`, `CoinDay`, `thirderMap`, the eight joint probabilities on $\Omega_{C,D} \times \mathcal{A}$, experimentalist day-conditioned credences (`thirderCondCoinAwakeGivenDay`) and their exact agreement with the Halfer experimentalist credences (`thirder_experimentalist_eq_halfer`), Sleeping Beauty's conditional credences $p(H \mid A) = 1/3$ and $p(T \mid A) = 2/3$ (`thirder_sb_credence_heads`, `thirder_sb_credence_tails`), Elga's indifference identity (`elga_indifference_equality`), and unconditional coin fairness (`thirder_marginal_coin_heads`, `thirder_marginal_coin_tails`).

4. **Section 5 — Grumpy Causal Network, Aumann Agreement & Groisman's Urn (`Papers/arxiv_2403_16666/GrumpyAndAmbiguity.lean`)**:
   - **Causal Bayesian network (Figure 1)**: Formalizes independent uniform priors `coinPrior` and `dayPrior`, deterministic conditional probability table `awakeningCPT`, causal joint law `grumpyJoint` and `grumpyJointPMF`, equivalence with the Thirder joint distribution (`grumpyJoint_eq_thirder_inducedJointProb`), marginals $p(A, H) = 1/4$, $p(A, T) = 1/2$, $p(A) = 3/4$, and Grumpy's conditional credences $p(H \mid A) = 1/3$ and $p(T \mid A) = 2/3$.
   - **Aumann agreement**: Models the shared observation partition `awakeningSetoid := Setoid.ker thirderMap` on `CoinDay` under `ProbabilityTheory.uniformPMF CoinDay` and applies `ProbabilityTheory.aumann_agreement_of_same_partition` and `ProbabilityTheory.aumann_agreement` (`grumpy_aumann_agreement_of_same_partition`, `sb_grumpy_aumann_agreement`) to deduce that Sleeping Beauty's posterior credence for Heads upon awakening agrees with Grumpy's credence $1/3$.
   - **Subsection 5.1 (Groisman's ambiguity argument)**: Formalizes $N$ independent fair coin tosses (`CoinSeq N`), the green/red ball-count map `groismanUrnMap`, single-toss Heads probability $1/2$ (`groisman_single_toss_heads_prob`), exact binomial formula for the expected green ball share (`groismanExpectedGreenShare_eq_binomial`), convergence `Filter.Tendsto groismanExpectedGreenShare Filter.atTop (nhds (1 / 3))` as $N \to \infty$ (`tendsto_groismanExpectedGreenShare`), and single-toss ($N = 1$) results (`groismanExpectedGreenShare_one`, `groisman_one_toss_cond_heads_given_ball`).

5. **Statement Discrepancies (`Papers/arxiv_2403_16666/ErrataCounterexamples.lean` & `## Formalization Notes`)**:
   - Documents three minor typographical discrepancies in displayed equations of Sections 4 and 5 of `arXiv:2403.16666v1` alongside machine-checked counterexamples showing how the literal printed symbols differ from the surrounding derivations.

## Module Structure

| File | Description |
|:--- |:--- |
| `Papers/arxiv_2403_16666.lean` | Top-level umbrella re-exporting all modules for `arXiv:2403.16666v1` |
| `Papers/arxiv_2403_16666/InducedProbability.lean` | Section 2 induced probability framework, two-dice examples, and Alice/Bob credence tables |
| `Papers/arxiv_2403_16666/HalferThirder.lean` | Sections 3 & 4 Halfer and Thirder induced-probability models |
| `Papers/arxiv_2403_16666/GrumpyAndAmbiguity.lean` | Section 5 Grumpy causal network, Aumann agreement, and Groisman's urn model |
| `Papers/arxiv_2403_16666/ErrataCounterexamples.lean` | Counterexamples for typographical discrepancies in Sections 4 and 5 |
| `## Formalization Notes` | Factual summary of typographical discrepancies in `arXiv:2403.16666v1` |
