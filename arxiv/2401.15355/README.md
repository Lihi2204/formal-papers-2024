# Improved Bounds on the Interactive Capacity via Error Pattern Analysis

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mudit Aggarwal and Manuj Mukherjee, *"Improved bounds on the interactive capacity via error pattern analysis"* (`arXiv:2401.15355v2`).

## Formalization Notes

The notes below record minor typographic, indexing, and implicit-hypothesis discrepancies identified while formalizing Mudit Aggarwal and Manuj Mukherjee, *"Improved bounds on the interactive capacity via error pattern analysis"* (`arXiv:2401.15355v2`, `Output.tex`). None of these discrepancies affects the main theorems (`Theorem 1`, `Theorem 2`, `Theorem 3`, or `Theorem 5`).

1. **Table 1 vs. prose parity mismatch in Section 4.1 (`Output.tex` lines 256 and 265–272)**:
   - *Source statement*: Line 256 states that $p_A^{(i)} = 1$ iff $\lvert\tilde{m}_A^{(i)}\rvert \bmod 4 \in \{2, 3\}$ and $p_B^{(i)} = 1$ iff $\lvert\tilde{m}_B^{(i)}\rvert \bmod 4 \in \{1, 2\}$, immediately before Table 1 gives $p_A = 1 \iff s_A \in \{1, 2\}$ and $p_B = 1 \iff s_B \in \{0, 1\}$.
   - *Discrepancy / verification*: Under Algorithm 1 (initialized at $\lvert\tilde{m}_A^{(1)}\rvert = 0$, $p_A^{(1)} = 0$, $p_B^{(1)} = 1$), after round 1 without erasure $\lvert\tilde{m}_A^{(2)}\rvert = 1$ and $p_A^{(2)} = 1$, matching Table 1 ($\{1, 2\}$ for Alice, $\{0, 1\}$ for Bob) rather than line 256 (verified by `parityTableInvariant_roundState` in [`SimulationProtocol.lean`](Papers/arxiv_2401_15355/SimulationProtocol.lean)).

2. **Off-by-one upper summation limit in Lemma 6 (`Output.tex` line 442)**:
   - *Source statement*: For $n_1 < n_2$,
     $$\mathbb{E}\biggl[\sum_{i=n_1}^{n_2} R_i \;\middle|\; Z_{n_1} = s\biggr] = \mathbb{E}\biggl[\sum_{i=1}^{n_2 - n_1} R_i \;\middle|\; Z_1 = s\biggr].$$
   - *Counterexample / discrepancy*: The left-hand sum $\sum_{i=n_1}^{n_2} R_i$ contains $n_2 - n_1 + 1$ summands, whereas the right-hand sum $\sum_{i=1}^{n_2 - n_1} R_i$ contains $n_2 - n_1$ summands. At $s = s_1$, $n_1 = 1$, $n_2 = 2$, and $p \in [0, 1)$, the left-hand side equals $f(2) = (2 - p)^2 = 4 - 4p + p^2$, while the right-hand side equals $f(1) = 2 - p$, differing by $(2 - p)(1 - p) > 0$ (verified in [`ErrorPatternAnalysis.lean`](Papers/arxiv_2401_15355/ErrorPatternAnalysis.lean) by `expectedRewardS1_two`, `expectedRewardS1_one`, and `expectedRewardS1_two_sub_one`).
   - *Corrected statement*: Matching the number of steps gives $\sum_{i=n_1}^{n_2 - 1} R_i$ on the left (equivalently $\sum_{i=1}^{n_2 - n_1 + 1} R_i$ on the right), formalized in [`ErrorPatternAnalysis.lean`](Papers/arxiv_2401_15355/ErrorPatternAnalysis.lean) as `expectedEdgeReward_cond_eq_of_le`.

3. **Recurrence domain at $n = 0$ in Lemma 7 (`Output.tex` line 454)**:
   - *Source statement*: With $f(n) \triangleq \mathbb{E}[\sum_{i=1}^n R_i \mid Z_1 = s_1]$, $f(0) = 0$, and $f(1) = 2 - p$, the recurrence $f(n + 2) = (1 - p) f(n + 1) + p f(n) + 2(1 - p)$ is stated without restricting $n \ge 1$.
   - *Counterexample / discrepancy*: At $n = 0$ and $p \in (0, 1)$, the recurrence formula evaluates to $(1 - p)(2 - p) + p \cdot 0 + 2(1 - p) = (1 - p)(4 - p)$, whereas the actual two-step expected reward from $Z_1 = s_1$ is $f(2) = (1 - p)(2 + (2 - p)) + p(1 + 0) = (2 - p)^2 = (1 - p)(4 - p) + p$, exceeding the recurrence by $p > 0$ because visiting $Z_2 = s_2$ yields reward $R_2 = 1$ deterministically rather than $f(0) = 0$ (verified by `expectedRewardS1_two_sub_recurrence_zero` in [`ErrorPatternAnalysis.lean`](Papers/arxiv_2401_15355/ErrorPatternAnalysis.lean)).
   - *Corrected statement*: The recurrence holds for all $n \ge 1$ (`expectedRewardS1_succ_succ` in [`ErrorPatternAnalysis.lean`](Papers/arxiv_2401_15355/ErrorPatternAnalysis.lean)), which is the only regime used in the proof of Lemma 9 (since $g(n, 2) = g(n - 1, 3)$ in Eq. (3) requires $n \ge 2$).

4. **Omitted $n = 0$ boundary term in the closed-form formula of Lemma 9 (`Output.tex` line 504)**:
   - *Source statement*: For $n \ge 1$,
     $$\mathbb{E}\biggl[\sum_{i=1}^n R_i \;\middle|\; Z_1 = s_1\biggr] = \frac{2n(1 - p^2) + p(3 - p)(1 - (-p)^n)}{(1 + p)^2}.$$
   - *Counterexample / discrepancy*: In the generating-function derivation (`Output.tex` line 513), substituting $\sum_{n \ge 0} f(n + 2) x^n = (F(x) - f(1)x - f(0))/x^2$ uses the recurrence at $n = 0$ (which omits the $+p$ discrepancy noted in item 3 above). While at $n = 1$ the source expression agrees with $f(1) = 2 - p$ because the boundary correction $\frac{p(1 - (-p)^0)}{1 + p}$ vanishes, at $n = 2$ and $p \in (0, 1)$ the source expression evaluates to $\frac{4(1 - p^2) + p(3 - p)(1 - p^2)}{(1 + p)^2} = (1 - p)(4 - p) = (2 - p)^2 - p < (2 - p)^2 = f(2)$, differing by $p > 0$ (verified by `expectedRewardS1_two_sub_paper` in [`ErrorPatternAnalysis.lean`](Papers/arxiv_2401_15355/ErrorPatternAnalysis.lean)).
   - *Corrected statement*: For all $n \ge 1$,
     $$f(n) = \frac{2n(1 - p^2) + p(3 - p)(1 - (-p)^n)}{(1 + p)^2} + \frac{p(1 - (-p)^{n - 1})}{1 + p},$$
     proved in [`ErrorPatternAnalysis.lean`](Papers/arxiv_2401_15355/ErrorPatternAnalysis.lean) as `expectedRewardS1_eq` and `expectedRewardS1_eq_paper_add_correction`. Since the correction term $\frac{p(1 - (-p)^{n - 1})}{1 + p} \ge 0$ for all $p \in [0, 1]$ and $n \ge 1$, the lower bound $f(n) > 2n \frac{1 - p}{1 + p}$ used in the proof of Theorem 5 (`expectedRewardS1_gt`) holds identically.

5. **Implicit monotonicity/positivity hypotheses in deterministic Lemma 12 (`Output.tex` line 615)**:
   - *Source statement*: If $r$ is achievable for $\mathrm{BEC}(\varepsilon')$ ($0 < \varepsilon' < 1$), then for all $\varepsilon \in (\varepsilon', 1)$, $C_{\mathrm{int}}(\varepsilon) > \frac{r}{1 - \ln \varepsilon'} C_{\mathrm{Sh}}(\varepsilon)$.
   - *Discrepancy*: Under deterministic non-adaptive simulations (`Output.tex` line 171, where no receiver-side private randomization degrades $\mathrm{BEC}(\varepsilon^\rho)$ to $\mathrm{BEC}(\varepsilon')$), $\rho$-repetition induces $\mathrm{BEC}(\varepsilon^\rho)$ rather than $\mathrm{BEC}(\varepsilon')$ (verified at $\varepsilon' = 1/2$, $\varepsilon = 3/5$, $\rho = 2$ in [`RepetitionReduction.lean`](Papers/arxiv_2401_15355/RepetitionReduction.lean) by `repeatSim_deterministic_gap_counterexample`). When $\varepsilon^\rho < \varepsilon'$, a deterministic simulation achieving rate $r$ at $\varepsilon'$ can abort whenever the empirical erasure rate on padded blocks is too low, failing at $\varepsilon^\rho$; additionally, the strict inequality at $r = 0$ (`0 > 0`) does not follow from $C_{\mathrm{int}}(\varepsilon) \ge r / \rho$ alone without invoking Theorem 2.
   - *Corrected statement / proof of Theorem 1*: [`RepetitionReduction.lean`](Papers/arxiv_2401_15355/RepetitionReduction.lean) proves Lemma 12 unconditionally for rates achievable directly on $\mathrm{BEC}(\varepsilon^\rho)$ (`isAchievableInteractiveRate_div_of_repeat_pow` and `interactiveCapacity_gt_of_achievable_repeat_pow`, which is all Theorem 1 requires) and under `IsMonotoneAchievableInteractiveRate` at $\varepsilon'$ (`interactiveCapacity_gt_of_achievable_repeat`), while [`CapacityBounds.lean`](Papers/arxiv_2401_15355/CapacityBounds.lean) handles $r \ge 0$ including $r = 0$ via Theorem 2 (`interactiveCapacity_gt_of_achievable_repeat_of_nonneg`).

6. **Numerical rounding overshoot in the proof of Theorem 1 (`Output.tex` line 641)**:
   - *Source statement*: Evaluating Theorem 2 at $\varepsilon' = 0.073$ yields $C_{\mathrm{int}}(0.073) \ge 0.377$.
   - *Discrepancy*: At $\varepsilon' = 73 / 1000$, the lower bound of Theorem 2 evaluates to $\frac{(1 - 0.073)^2}{2(2 - (1 - 0.073)^2)} = \frac{859329}{2281342} \approx 0.376677 < 0.377$. [`CapacityBounds.lean`](Papers/arxiv_2401_15355/CapacityBounds.lean) replaces this intermediate threshold by the sound rational lower bound $r = 3765 / 10000 < \frac{(1 - 0.073)^2}{2(2 - (1 - 0.073)^2)}$, which satisfies $\frac{r}{1 - \ln(0.073)} > 0.104$ and proves Theorem 1 (`interactiveCapacity_ge_main`).

## Source & Attribution

- **Title**: *Improved bounds on the interactive capacity via error pattern analysis*
- **Author(s)**: Mudit Aggarwal, Manuj Mukherjee
- **Copyright**: Copyright © 2024 Mudit Aggarwal, Manuj Mukherjee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.15355 (`arXiv:2401.15355v2`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Status

All compiled definitions, lemmas, propositions, theorems, and corollaries in `arXiv:2401.15355v2` are formalized and proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms:

- **Interactive simulation protocol (Algorithm 1)**: Alternating $n_0$-round communication protocols, Alice and Bob's local parity-table state machines (Table 1), invariant lemmas (Lemma 1–Lemma 5, Corollary 4), and deterministic correctness whenever $T_{N+1} \ge 2 n_0$ (Theorem 3).
- **Three-state error-pattern Markov chain (Figure 1)**: Exact coupling of $2N$ uses of $\mathrm{BEC}(\varepsilon)$ to the three-state Markov chain $(Z_i, R_i)$ depicted in Figure 1 with edge rewards in $\{0, 1, 2\}$, irreducibility and finite transition hitting time (Lemma 10), time-homogeneity (Lemma 6), second-order linear recurrence (Lemma 7), binomial series (Lemma 8), closed-form expected reward (Lemma 9), and Moulos's edge-reward Hoeffding concentration inequality (Lemma 11).
- **Interactive capacity and repetition reduction**: Non-adaptive interactive channel simulations over $\mathrm{BEC}(\varepsilon)$, achievable interactive coding rates (Definition 1), interactive capacity $C_{\mathrm{int}}(\varepsilon)$, $\rho$-fold repetition channel reduction (Lemma 12, stated at effective channel $\varepsilon^\rho$ and under monotone achievability for $\varepsilon'$, plus $r \ge 0$ via Theorem 2), vanishing failure probability for $k > \frac{2}{(1 - \varepsilon)^2} - 1$ (Theorem 5), the strong capacity lower bound $C_{\mathrm{int}}(\varepsilon) \ge \frac{(1 - \varepsilon)^2}{2(2 - (1 - \varepsilon)^2)}$ (Theorem 2), and the universal capacity lower bound $C_{\mathrm{int}}(\varepsilon) \ge 0.104\, C_{\mathrm{Sh}}(\varepsilon)$ (Theorem 1, proved via Lemma 12 at $\varepsilon^\rho$ without assuming monotonicity).

Figure 1 in `Output.tex` is the TikZ state-transition diagram of the three-state error-pattern Markov chain $(Z_i, R_i)$, whose exact transition probabilities and edge rewards are formalized in `ErrorPatternChain.lean`.

## Module Map

### `Papers/arxiv_2401_15355/`

- [`Papers/arxiv_2401_15355.lean`](Papers/arxiv_2401_15355/): Top-level umbrella exporting all modules below.
- [`SimulationProtocol.lean`](Papers/arxiv_2401_15355/SimulationProtocol.lean): Alternating protocols, Algorithm 1, parity-table invariants (Table 1), and Lemma 1, Corollary 4, Lemma 2, Lemma 3, Lemma 4, Lemma 5, and Theorem 3.
- [`ErrorPatternChain.lean`](Papers/arxiv_2401_15355/ErrorPatternChain.lean): Three-state error-pattern Markov chain $(Z_i, R_i)$ from Figure 1, irreducibility and transition hitting time (Lemma 10), telescoping reward sum, and measure-preserving coupling from `becNoisePMF (2 * N) ε`.
- [`ErrorPatternAnalysis.lean`](Papers/arxiv_2401_15355/ErrorPatternAnalysis.lean): Conditional time-homogeneity (Lemma 6), recurrence (Lemma 7), generalized binomial series (Lemma 8), exact closed-form expectation (Lemma 9), edge-reward concentration (Lemma 11), and asymptotic error decay (Theorem 5).
- [`InteractiveCapacity.lean`](Papers/arxiv_2401_15355/InteractiveCapacity.lean): Non-adaptive simulations over $\mathrm{BEC}(\varepsilon)$, worst-case failure probability `simFailureProb`, embedding of Algorithm 1, achievable interactive rates (Definition 1), interactive capacity $C_{\mathrm{int}}(\varepsilon) \le 1$, and Shannon capacity $C_{\mathrm{Sh}}(\varepsilon) = 1 - \varepsilon$.
- [`RepetitionReduction.lean`](Papers/arxiv_2401_15355/RepetitionReduction.lean): $\rho$-block repetition coding reduction (Lemma 12) over $\mathrm{BEC}(\varepsilon)$.
- [`CapacityBounds.lean`](Papers/arxiv_2401_15355/CapacityBounds.lean): Vanishing failure probability for Algorithm 1 (Theorem 5), strong interactive capacity lower bound (Theorem 2), main interactive capacity lower bound (Theorem 1), Lemma 12 extended to $r \ge 0$ (`interactiveCapacity_gt_of_achievable_repeat_of_nonneg`), and non-vacuity checks.

### Reusable `PaperLib/` Modules

- [`PaperLib/InformationTheory/ChannelCapacity/BinaryErasure.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/ChannelCapacity/BinaryErasure.lean): Discrete memoryless binary erasure channel $\mathrm{BEC}(\varepsilon)$, i.i.d. noise measure `becNoisePMF`, and closed-form Shannon capacity $C_{\mathrm{Sh}}(\varepsilon) = 1 - \varepsilon$.
- [`PaperLib/Probability/MarkovChain/EdgeHoeffding.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/MarkovChain/EdgeHoeffding.lean): Transition-pair Markov chain on supported edges and Hoeffding-type concentration inequality for bounded edge-reward sums in terms of the transition hitting time $\mathrm{Hit}_{\mathrm{tr}}$ (Moulos 2020).

## Result Correspondence

| Paper Result (`arXiv:2401.15355v2`) | Lean Declaration (`Papers.arxiv_2401_15355`) |
|:--- |:--- |
| Theorem 1 | `interactiveCapacity_ge_main` |
| Definition 1 | `IsAchievableInteractiveRate`, `interactiveCapacity` |
| Theorem 2 | `interactiveCapacity_ge_strong` |
| Algorithm 1 | `SimState`, `initState`, `stepState`, `runRounds`, `roundState`, `algSimSimulation` |
| Theorem 3 | `sim_correct_of_sum_length_ge` |
| Table 1 | `ParityTableInvariant`, `parityTableInvariant_roundState` |
| Lemma 1 | `tm_length_gap_le_one` |
| Corollary 4 | `tm_length_odd_even_of_ne` |
| Lemma 2 | `tm_length_parity_of_eq` |
| Lemma 3 | `roundState_succ_of_eq_noErase`, `roundState_succ_of_eq_odd_erase`, `roundState_succ_of_eq_even_erase`, `roundState_succ_of_eq` |
| Lemma 4 | `roundState_succ_of_tmA_eq_tmB_add_one_odd`, `roundState_succ_of_tmA_eq_tmB_add_one_even`, `roundState_succ_of_tmB_eq_tmA_add_one_even`, `roundState_succ_of_tmB_eq_tmA_add_one_odd` |
| Lemma 5 | `tm_isPrefix_paddedTranscript` |
| Theorem 5 | `tendsto_simFailureProb_algSimSimulation_zero`, `tendsto_sSup_becNoisePMF_real_error_zero` |
| Figure 1 | `ProtocolState`, `StateClass`, `errorPatternMatrix`, `errorPatternKernel`, `edgeReward` |
| Lemma 6 | `expectedEdgeReward_cond_eq_of_le` |
| Lemma 7 | `expectedRewardS1_zero`, `expectedRewardS1_one`, `expectedRewardS1_succ_succ` |
| Lemma 8 | `hasSum_real_binomialSeries`, `real_binomialSeries_eq` |
| Lemma 9 | `expectedRewardS1_eq`, `expectedRewardS1_eq_paper_add_correction` |
| Lemma 10 | `two_le_errorPatternHittingTime` |
| Lemma 11 | `errorPattern_edgeReward_concentration`, `errorPattern_edgeReward_sum_concentration` |
| Lemma 12 | `isAchievableInteractiveRate_div_of_repeat_pow`, `isAchievableInteractiveRate_div_of_repeat`, `interactiveCapacity_gt_of_achievable_repeat_of_nonneg` |
