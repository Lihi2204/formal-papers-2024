# Universal Batch Learning Under the Misspecification Setting (`arXiv:2405.07252v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Universal Batch Learning Under The Misspecification Setting*
- **Author(s)**: Shlomi Vituri, Meir Feder
- **Copyright**: Copyright © 2024 Shlomi Vituri, Meir Feder (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.07252 (`arXiv:2405.07252v2`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, lemmas, theorems, repaired corollary, algorithms, and exact algebraic identities of Shlomi Vituri and Meir Feder, *Universal Batch Learning Under The Misspecification Setting* (`arXiv:2405.07252v2`), inside `namespace Papers.arxiv_2405_07252`.

- **Source erratum repaired**: Corollary 1 in Section V-A-3 (`main.tex:769-788`) omits the $1/L$ normalization factor present in the definition of $R^*_{N,L}(\Theta, \Phi)$ (`main.tex:677`) and Theorem 4 (`main.tex:693`). The formalization proves the repaired $1/L$-normalized sandwich (`corCombinedArimotoBlahut_sandwich`) and includes a formal counterexample (`unscaledCombLowerBound_counterexample`) showing that the literal unscaled lower bound fails for $N = 1$, $L = 2$; see [Formalization Notes](#formalization-notes).
- **Empirical / heuristic illustrations & minor notation typos**:
  - Minor typographical issues in Algorithms 1 and 2 (`j' = 0` vs. $1$-based indexing; `Q_{\pi_0}` vs. `Q_{\pi_{i+1}}` in the `While` loop) and Section V-B (`main.tex:840,915`) are corrected in the Lean definitions and noted in [Formalization Notes](#formalization-notes).
  - Heuristic small-$\epsilon$ quadratic Taylor approximations for Bernoulli $\epsilon$-shells (`main.tex:467`), cited literature asymptotics for multinomial models (`main.tex:348,464,763`; the infinite-KL support reduction at `main.tex:348` is formalized as `regret_eq_condCapacity_of_setDiv_eq_top`), the numerical Arimoto–Blahut Table 1 and Figures 2–3 (`main.tex:564-669`), schematic Figure 1 (`Sets2.eps`, $\Theta \subset \Theta_\epsilon \subset \Phi$), and prose conclusions/open directions (`main.tex:943-954`) are non-theorem empirical or heuristic commentary.

## Module Map

| Module | Paper Section | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2405_07252.lean` | Overview | Public re-export of all 10 formalization modules |
| `Papers/arxiv_2405_07252/Defs.lean` | Section II-B (`main.tex:152-201`) | `condKLDiv`, `condKLDivModel`, `condSetDiv`, `batchRegret`, `minimaxBatchRegret`, `IsFinPriorOn`, `mixturePredictor`, `priorCondMutualInfo`, `condCapacity`, `regretObjective` |
| `Papers/arxiv_2405_07252/MinimaxRegret.lean` | Section III-A, Theorem 1 (`main.tex:208-341`) | `priorCondMutualInfo_eq_priorExpectation_condKLDiv`, `thmFirst_universal_predictor`, `thmFirst_minmax_regret`, `exists_nondegenerate_misspecified_batch` |
| `Papers/arxiv_2405_07252/RegretBounds.lean` | Sections III-A–III-B, Lemma 1 & Theorem 2 (`main.tex:348,358-457`) | `regret_eq_condCapacity_of_setDiv_eq_top`, `lemma1_regretObjective_mix`, `epsShell`, `thm2_regretBounds_finite`, `thm2_regretBounds`, `exists_nondegenerate_regretBounds_witness` |
| `Papers/arxiv_2405_07252/ArimotoBlahut.lean` | Section IV, Theorem 3, Alg. 1, Sec. IV-B-2 (`main.tex:486-557,637-651`) | `abLowerBound`, `abUpperBound`, `thmArimotoBlahut_sandwich`, `abUpdateStep`, `abIter`, `abStopping_regret_gap`, `abStopping_midpoint_error`, `addBetaPredictor_eq_iff_addBetaFactor`, `mixturePredictor_one_eq_iff_addBetaFactor`, `exists_nondegenerate_arimotoBlahut_witness` |
| `Papers/arxiv_2405_07252/CombinedDefs.lean` | Section V-A (`main.tex:671-685`) | `combCondKLDiv`, `combCondKLDivModel`, `combCondSetDiv`, `combRegret`, `minimaxCombRegret`, `combMixturePredictor`, `combPriorCondMutualInfo`, `combCondCapacity`, `combRegretObjective` |
| `Papers/arxiv_2405_07252/CombinedOnline.lean` | Section V-A-1, Theorem 4 (`main.tex:689-703`) | `thmCombinedSetting_universal_predictor`, `thmCombinedSetting_minmax_regret`, `minimaxCombRegret_one_eq_minimaxBatchRegret`, `exists_nondegenerate_combined_batch_online` |
| `Papers/arxiv_2405_07252/CombinedArimotoBlahut.lean` | Section V-A-3, Corollary 1 (repaired) & Alg. 2 (`main.tex:769-817`) | `combAbLowerBound`, `combAbUpperBound`, `corCombinedArimotoBlahut_sandwich`, `unscaledCombLowerBound_counterexample`, `combAbUpdateStep`, `combAbIter`, `combAbStopping_regret_gap`, `combAbStopping_midpoint_error` |
| `Papers/arxiv_2405_07252/CombinedOnlineBounds.lean` | Section V-A-2, Theorem 5 (`main.tex:707-743`) | `iidModel`, `iidModelClass`, `singleDiv`, `singleSetDiv`, `iidEpsShell`, `combSlice`, `thmCombinedSettingBounds_finite`, `thmCombinedSettingBounds` |
| `Papers/arxiv_2405_07252/CombinedStationaryBounds.lean` | Section V-A-2, Stationary Equivalence (`main.tex:714,745-764`) | `condKLDivModel_iidModel_eq_singleDiv`, `epsShell_iidModelClass_eq_of_fullSupport`, `epsShell_iidModelClass_eq_of_le_log`, `thmCombinedSettingBounds_stationary`, `thmCombinedSettingBounds_stationary_of_fixed_prior`, `exists_nondegenerate_combined_bounds_witness` |
| `Papers/arxiv_2405_07252/Supervised.lean` | Section V-B, Theorem 6 (`main.tex:819-942`) | `supJointModel`, `supCondKLDivChannel`, `supCondSetDiv`, `supRegret`, `minimaxSupRegret`, `supMixturePredictor`, `thmSupervised_universal_predictor`, `thmSupervised_minmax_regret`, `exists_nondegenerate_supervised_batch` |

## Canonical Shared Carriers Reused

- Probability distributions and mixtures: `PMF`, `PMF.pure`, `PMF.mix`, `PMF.map`, `PMF.bind`, `PMF.ofFintype`, `PMF.uniformFintype`
- Information-theoretic divergences, entropy, and mutual information: `InformationTheory.klDiv`, `InformationTheory.condMutualInfoRV`, `Real.binEntropy`, `pmfShannonEntropyReal`, `pmfCrossEntropy`
- Minimax duality and asymptotics: `Optimization.iSup_iInf_eq_iInf_iSup_of_convexOn_concaveOn`, `Filter.Tendsto`

## Formalization Notes

### Formalization Errata and Discrepancy Notes (`arXiv:2405.07252v2`)

All line numbers below refer to `main.tex` in `arXiv:2405.07252v2`.

### 1. Statement Discrepancy Repaired

### Corollary 1 (`main.tex:769-788`): Missing $1/L$ Normalization Factor

- **Compiled source text**: Section V-A (`main.tex:677`) defines the combined min-max regret with a $1/L$ factor:
  $$R^*_{N,L}(\Theta, \Phi) = \min_Q \max_{P_\phi \in \Phi} \max_{P_\theta \in \Theta} \frac{1}{L} \sum_{y^{N+L}} P_\phi(y^{N+L}) \log\frac{P_\theta(y^L \mid y^N)}{Q(y^L \mid y^N)},$$
  and Theorem 4 (`main.tex:693`) expresses it with the same $1/L$ factor:
  $$R^*_{N,L}(\Theta, \Phi) = \max_{\pi(\phi)} \frac{1}{L}\bigl(I(Y^L; \Phi \mid Y^N) - E_{\pi(\phi)}\{D_{c,N,L}(P_\phi \| \Theta)\}\bigr).$$
  However, Corollary 1 (`main.tex:773,779,785`) writes $R_L \le R^*_{N,L} \le R_U$ with
  $$R_L \equiv E_{\pi(\phi)}\{D_{c,N,L}(P_\phi \| Q_\pi) - D_{c,N,L}(P_\phi \| \Theta)\}, \qquad R_U \equiv \max_{P_\phi}\bigl(D_{c,N,L}(P_\phi \| Q_\pi) - D_{c,N,L}(P_\phi \| \Theta)\bigr),$$
  omitting the $1/L$ prefactor (which is likewise omitted from $R_L$ and $R_U$ in Algorithm 2 at `main.tex:801-802,810-811`).
- **Counterexample (under standard Lean axioms)**: `Papers.arxiv_2405_07252.unscaledCombLowerBound_counterexample` (`CombinedArimotoBlahut.lean`) exhibits a concrete binary witness with $N = 1$, $L = 2$, $Y = \mathrm{Bool}$, $\Theta = \Phi = \{P_0, P_1\}$ (where `P₀ = combBernModel (1 / 100)` and `P₁ = combBernModel (99 / 100)` have uniform $\mathrm{Ber}(1/2)$ prefix $y_0$ and i.i.d. $\mathrm{Ber}(1/100)$ vs. $\mathrm{Ber}(99/100)$ suffix $(y_1, y_2)$, with $P_0 \neq P_1$ and $P(y) \neq 0$ everywhere), and uniform prior $p = \frac{1}{2}\delta_{P_0} + \frac{1}{2}\delta_{P_1}$ on $\Phi$, for which
  $$\mathrm{minimaxCombRegret}\ 1\ (\cdot : 1 \le 2)\ \Phi\ \Phi < \mathrm{unscaledCombLowerBound}\ 1\ 2\ \Phi\ p.$$
- **Repair formalized**: `combAbLowerBound` and `combAbUpperBound` include the $1/L$ prefactor matching Theorem 4 and `combRegret`, and `corCombinedArimotoBlahut_sandwich` proves $R_L \le R^*_{N,L}(\Theta, \Phi) \le R_U$ for every $N \ge 0$, $L \ge 1$, nonempty $\Theta$, and finitely supported prior $\pi$ on $\Phi$.

### 2. Minor Typographical & Formalization Notes

- **Algorithms 1 and 2 (`main.tex:549,551` and `main.tex:809,811`)**:
  - In the normalization denominator (`main.tex:549,809`), the summation index is printed as $j' = 0$ rather than $j' = 1$ (since $\Phi = \{\phi_m\}_{m=1}^{M_\phi}$ is $1$-indexed).
  - Inside the `While` loop (`main.tex:551,811`), $R_U$ is printed with $Q_{\pi_0}$ instead of the updated $Q_{\pi_{i+1}}$, whereas the stopping guarantee evaluates both $R_L$ and $R_U$ at the current iterate. The Lean bounds (`abLowerBound`, `abUpperBound`, `abStopping_regret_gap`, `abStopping_midpoint_error`, and their $1/L$-normalized combined counterparts `combAbLowerBound`, `combAbUpperBound`, `combAbStopping_regret_gap`, `combAbStopping_midpoint_error`) evaluate both $R_L$ and $R_U$ at the current iterate `p`.
- **Section V-B (`main.tex:840` and `main.tex:915`)**:
  - The supervised conditional divergence definition (`main.tex:840`) prints $P_\phi(y_N)$ rather than $P_\phi(y_N \mid x_N)$ inside $D_c(P_\phi \| P_\theta)$; `supCondKLDivChannel` uses $P_\phi(y_N \mid x_N)$, matching `main.tex:832-834`.
  - Line `main.tex:915` prints $P_\phi(y^{N-1} \mid y^{N-1})$ in the denominator instead of $P_\phi(y^{N-1} \mid x^{N-1})$; the Theorem 6 statement (`main.tex:862`) and Lean definition `supMixturePredictor` use $P_\phi(y^{N-1} \mid x^{N-1})$.
- **Section III-B Markov complement (`main.tex:430`)**:
  - The proof text writes $\lambda = P(D_{c,N}(P_\phi \| \Theta) > \epsilon)$ whereas Theorem 2 (`main.tex:416`) defines $\Theta_\epsilon = \{P_\phi \in \Phi : D_{c,N}(P_\phi \| \Theta) < \epsilon\}$, whose complement is $\{P_\phi \in \Phi : D_{c,N}(P_\phi \| \Theta) \ge \epsilon\}$. Formalizing $\lambda$ via the complement of $\Theta_\epsilon$ (`D_{c,N}(P_\phi \| \Theta) \ge \epsilon`) preserves Markov's inequality $\lambda \le E_\pi[D_{c,N}(P_\phi \| \Theta)]/\epsilon$ identically (`RegretBounds.lean`).
- **Section V-A-2 i.i.d. $\epsilon$-shell definition (`main.tex:714`)**:
  - Theorem 5 writes $\Theta_\epsilon \equiv \{P_\phi \in \Phi : D_c(P_\phi \| \Theta) < \epsilon\}$ in terms of single-letter divergence $D_c$, while the proof applies Theorem 2 at lengths $N + t$, which uses the sequence shell `epsShell`. Under full support on $\Theta_1$ (`epsShell_iidModelClass_eq_of_fullSupport`) or when $M = 1$, $|Y| = 1$, or $\epsilon \le \log(|Y|/(|Y|-1))$ (`epsShell_iidModelClass_eq_of_le_log`), both shells coincide identically (`CombinedStationaryBounds.lean`).
