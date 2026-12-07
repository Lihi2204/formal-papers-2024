# Localized Distributional Robustness in Submodular Multi-Task Subset Selection

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Ege C. Kaya and Abolfazl Hashemi, *"Localized Distributional Robustness in Submodular Multi-Task Subset Selection"* (`arXiv:2404.03759v3`, DOI `10.1109/TSP.2024.3492165`, *IEEE Transactions on Signal Processing*, vol. 72, pp. 5338–5352, 2024).

## Formalization Notes

The notes below record statement and typographical discrepancies identified during the formalization of Ege C. Kaya and Abolfazl Hashemi, *"Localized Distributional Robustness in Submodular Multi-Task Subset Selection"* (`arXiv:2404.03759v3`, DOI `10.1109/TSP.2024.3492165`, `main.tex`). Every unedited claim below is accompanied by a compiling Lean 4 counterexample satisfying all standing assumptions of the paper, together with the repaired Lean 4 formulation.

---

### 1. $L^\infty$ and $L^1$ Inner DRO Equivalence (`\eqref{eq:equivalence}`, Section 3, lines 189–195 and 205)

* **Source claim (`arXiv:2404.03759v3`, Section 3, `\eqref{eq:equivalence}`, lines 189–195 and line 205)**:
  The paper states
  $$\min_{P \in \Delta_n} \sum_{i=1}^n P_i f_i(S) + \lambda \lVert P - Q \rVert_\infty = \min_{i \in [n]} \bigl(f_i(S) - \lambda Q_i\bigr),$$
  and further states at line 205 that replacing $\lVert P - Q \rVert_\infty$ with $\lVert P - Q \rVert_1$ yields the same reduction `\eqref{eq:saturate-w-pref}`.
* **Note**:
  Under the standing assumptions ($f_i(S) \ge 0$, $\lambda \ge 0$, $P \in \Delta_n$), both inner objectives $\sum_{i=1}^n P_i f_i(S) + \lambda \lVert P - Q \rVert_\infty$ (`linfDroInnerObj`) and $\sum_{i=1}^n P_i f_i(S) + \lambda \lVert P - Q \rVert_1$ (`l1DroInnerObj`) are everywhere nonnegative (`linfDroInnerObj_nonneg`, `l1DroInnerObj_nonneg`), whereas $\min_{i \in [n]} (f_i(S) - \lambda Q_i)$ can be strictly negative. Moreover, the $L^\infty$ and $L^1$ inner infima do not coincide in general; the exact $L^1$-regularized inner minimum is
  $$\min_{P \in \Delta_n} \left(\sum_{i=1}^n P_i f_i(S) + \lambda \lVert P - Q \rVert_1\right) = \sum_{i=1}^n Q_i \min\bigl(f_i(S),\; \min_{j \in [n]} f_j(S) + 2\lambda\bigr).$$
* **Formalized counterexamples and exact $L^1$ closed form (`Papers/arxiv_2404_03759/LpDroErrata.lean`)**:
  * On `Fin 2` with the normalized monotone submodular tasks $f_i(S) = \sum_{e \in S} \mathbf{1}_{e = i}$, $Q = [1/2, 1/2]$, $\lambda = 1$, $K = 1$, and $S = \{0\}$, both the $L^\infty$ and $L^1$ inner minima equal $1/2 > 0$, whereas $\min_i (f_i(S) - Q_i) = -1/2 < 0$ (`exists_linf_dro_equivalence_counterexample`, `exists_l1_dro_equivalence_counterexample`).
  * Exact $L^1$ dual closed form for arbitrary finite $n$, $Q \in \Delta_n$, and $\lambda \ge 0$: `l1DroInnerObj_ge_sum_min`, `isLeast_l1DroInnerObj`, and `sInf_l1DroInnerObj_eq`.

---

### 2. Missing Regularization Factor $\lambda$ in Theorem 3 (Section 4, lines 505 and 529)

* **Source claim (`arXiv:2404.03759v3`, Section 4, Theorem 3, lines 502–531)**:
  Theorem 3 states
  $$\mathbb{E}[G(S)] \ge G(S^\ast) - (1/e + \varepsilon)\frac{h(S^\ast)}{1 - h(S^\ast)}.$$
* **Note**:
  In the proof (lines 519–526), $g(x) = -\lambda \log(1 - x)$ has Lipschitz constant $\lambda / (1 - h(S^\ast))$ on $[0, h(S^\ast)]$. Combining `(1/e + ε) h(S*)` with this Lipschitz constant gives `(1/e + ε) * (λ h(S*) / (1 - h(S*)))`; the factor $\lambda$ is dropped in lines 505 and 529.
* **Formalized counterexample and repair**:
  * `exists_unscaled_theorem3_counterexample` (`Papers/arxiv_2404_03759/ErrataAndCounterexamples.lean`): on `E = Fin 3`, `ι = Fin 2`, $D = \{0, 1, 2\}$, $K = 1$, $r = 1$, $\varepsilon = 4/5$, $\lambda = 10$, $Q = [1/2, 1/2]$, and normalized monotone submodular tasks $f_i(S) = 10 \cdot \mathbf{1}_{0 \in S}$, the sampling threshold $(|D|/K) \log(1/\varepsilon) = 3 \log(5/4) \le 1$ and optimality of $S^\ast = \{0\}$ hold, yet for every step-scoring rule `score`,
    $$\mathbb{E}[G(S)] = \frac{10}{3} < 10 - \left(\frac{1}{e} + \frac{4}{5}\right)(e - 1) = G(S^\ast) - \left(\frac{1}{e} + \varepsilon\right)\frac{h(S^\ast)}{1 - h(S^\ast)},$$
    whereas the $\lambda$-scaled inequality holds.
  * Amended Theorem 3: `stochasticGreedy_robustObj_approx` and `stochasticGreedy_robustObj_approx_via_atomSum` (`Papers/arxiv_2404_03759/DecompositionAndApprox.lean`).

---

### 3. Unnormalized Online Reference Weights $\Gamma$ (Section 5, line 643 vs. line 631)

* **Source claim (`arXiv:2404.03759v3`, Section 5, line 643)**:
  The reference distribution for `\eqref{eq:tr}` is written as
  $$\Gamma = \bigl((1-\gamma)\gamma^{t_w - 1}, \dots, (1-\gamma)\gamma, 1 - \gamma\bigr).$$
* **Note**:
  Line 631 writes the weighted objective as $\gamma^{t_w} f_1(S) + (1 - \gamma)\sum_{t=1}^{t_w} \gamma^{t_w - t} f_t(S)$, where $f_1$ receives total weight $\gamma^{t_w} + (1 - \gamma)\gamma^{t_w - 1} = \gamma^{t_w - 1}$. Dropping the $\gamma^{t_w}$ contribution on $f_1$ in line 643 leaves $\sum_{t=1}^{t_w} \Gamma_t = 1 - \gamma^{t_w} \ne 1$ whenever $\gamma > 0$, so $\Gamma \notin \Delta_{t_w}$ (and in particular at $\gamma = 1$, $\Gamma = 0$).
* **Formalized counterexample and repair**:
  * `sum_onlinePaperWeights`, `not_isProbDist_onlinePaperWeights`, and `onlinePaperWeights_counterexample_fin_two` (`Papers/arxiv_2404_03759/ErrataAndCounterexamples.lean`) prove $\sum_{t=0}^{t_w - 1} \Gamma_t = 1 - \gamma^{t_w}$ and verify $\sum \Gamma_t = 3/4 \ne 1$ at $t_w = 2$, $\gamma = 1/2$.
  * Repair matching line 631: `onlineGeomWeights` (`Defs.lean`), assigning $\gamma^{t_w - 1}$ at $t = 0$ and $(1 - \gamma)\gamma^{t_w - (t + 1)}$ for $t \ge 1$, satisfies `sum_onlineGeomWeights`, `isProbDist_onlineGeomWeights`, `sum_onlineGeomWeights_mul_eq_onlineObjSum`, `onlineObjSum_one`, `onlineObjSum_zero`, and `stochasticGreedy_onlineRobust_approx` (`Papers/arxiv_2404_03759/OnlineAndWitness.lean`).

---

### 4. Algorithm 1 Binary-Search Midpoint Formula (Algorithm 1, Line 5, line 216)

* **Source claim (`arXiv:2404.03759v3`, Section 3, Algorithm 1 `\label{alg:ssa-w-pref}`, line 216)**:
  Line 5 of Algorithm 1 updates the threshold as $k \leftarrow (k_M - k_m)/2$.
* **Note**:
  Binary search over $[k_m, k_M]$ requires the arithmetic midpoint $(k_M + k_m)/2$. Whenever $k_M \le 3 k_m$, the printed formula $(k_M - k_m)/2 \le k_m$ either stagnates at $k_m$ or drops strictly below $k_m$.
* **Formalized counterexample and repair**:
  * `saturateWrongMidpoint_le_left` and `saturateWrongMidpoint_counterexample` (`Papers/arxiv_2404_03759/ErrataAndCounterexamples.lean`) prove `(3 - 1) / 2 = 1` (stagnation on `[1, 3]`) and `(3 - 2) / 2 = 1/2 < 2` (exiting `[2, 3]`).
  * Repair: `saturateMidpoint km kM = (km + kM) / 2` satisfies `saturateMidpoint_mem_Ioo`, `saturateMidpoint_halves_width`, and the full loop invariants `saturateWithPref_invariant` and `saturateWithPref_active_width` (`Papers/arxiv_2404_03759/WeakSubmodularityAndAlgorithms.lean`).

---

### 5. Reference Distributions with Zero Entries ($Q_i = 0$, Section 4, lines 398 and 403)

* **Source claims (`arXiv:2404.03759v3`, Section 4, lines 398 and 403)**:
  1. Line 398 states that for finite $\lambda > 0$, $P^\ast = Q$ implies $f_i(S) = f_j(S)$ for all $i, j \in [n]$.
  2. Line 403 states that $\lim_{\lambda \to 0^+} \frac{\sum_{i=1}^n Q_i \exp(-f_i(S)/\lambda) f_i(S)}{\sum_{i=1}^n Q_i \exp(-f_i(S)/\lambda)} = \min_{i \in [n]} f_i(S)$ (and hence `\eqref{eq:recovered-2}`).
* **Note**:
  Because `\eqref{eq:optmalPi}` multiplies by $Q_i$, any task with $Q_i = 0$ identically satisfies $P_i^\ast(\lambda) = 0 = Q_i$ for every $\lambda > 0$ and contributes zero to the partition sum. Consequently, $P^\ast = Q$ only characterizes equality of $f_i(S)$ across the positive support $\{i \mid 0 < Q_i\}$, and the $\lambda \to 0^+$ limit of both $G(S; \lambda)$ and $\sum_i P_i^\ast(\lambda) f_i(S)$ equals $\min_{i : Q_i > 0} f_i(S)$ rather than the unrestricted $\min_{i \in [n]} f_i(S)$.
* **Formalized counterexamples and repairs**:
  * `exists_gibbsDist_eq_ref_distinct_tasks` and `exists_robustObj_limit_ne_global_min` (`Papers/arxiv_2404_03759/ErrataAndCounterexamples.lean`): for $Q = [1, 0]$ on `Fin 2` with $f_i(S) = \sum_{e \in S} \mathbf{1}_{e = i}$ and $S = \{0\}$, we have $f_0(S) = 1 \ne 0 = f_1(S)$ and $\min_i f_i(S) = 0$, yet `gibbsDist f Q λ S = Q` for all $\lambda > 0$ and both `robustObj f Q λ S` and $\sum_i P_i^\ast(\lambda) f_i(S)$ equal $1$ identically for all $\lambda > 0$, converging to $1 \ne 0$ as $\lambda \to 0^+$.
  * Repaired support-restricted theorems (`gibbsDist_eq_ref_iff`, `tendsto_robustObj_nhdsGT_zero`, `tendsto_gibbsDist_expect_nhdsGT_zero`) and full-support specializations under $\forall i,\, 0 < Q_i$ (`gibbsDist_eq_ref_iff_of_pos`, `tendsto_robustObj_nhdsGT_zero_of_pos`) are proved in `Papers/arxiv_2404_03759/KLAsymptotics.lean`.

---

### 6. Proof Remarks on Zero Marginals (line 564) and Large-Radius KKT Solvability (`\eqref{eq:therelation}`, lines 601–613)

* **Zero-marginal step in the Weak-Submodularity Lemma (Section 4, lines 561–567)**:
  * *Source remark*: In arguing by contradiction that $\Delta_{f_{j_0}}(e \mid S) \ne 0$, line 564 writes $w_{f_{j_0}} = \dots = \Delta_{f_{j_0}}(e \mid T)/0 = \infty$ regardless of $T$.
  * *Clarification*: A normalized monotone submodular (hence weak submodular with $w_f \le 1 < \infty$) function can satisfy $\Delta_f(e \mid S) = 0$ on dummy elements whose marginal gain $\Delta_f(e \mid T)$ vanishes across all $T \supseteq S$, yielding $0/0$ rather than a positive numerator over $0$ (`exists_weakSubmodular_zero_marginal_witness` in `Papers/arxiv_2404_03759/ErrataAndCounterexamples.lean`). The lemma's conclusion ($G$ is weak submodular when every $f_i$ is weak submodular) nevertheless holds: finite WSC on every $f_i$ forces $\Delta_{f_i}(e \mid S) = 0 \implies \Delta_{f_i}(e \mid T) = 0$ for all $T \supseteq S$, hence $\Delta_G(e \mid S) = 0 \implies \Delta_G(e \mid T) = 0$ (`marginalReturn_robustObj_eq_zero_imp`, `isWeakSubmodular_robustObj` in `Papers/arxiv_2404_03759/WeakSubmodularityAndAlgorithms.lean`).
* **Domain of the KKT radius-multiplier correspondence (`\eqref{eq:therelation}`, lines 601–613)**:
  * *Source remark*: Line 613 describes $\lambda^\ast(R)$ solving `\eqref{eq:therelation}` as approaching $0$ as $R \to \infty$.
  * *Clarification*: When $f_\cdot(S)$ is non-constant on $\{i \mid 0 < Q_i\}$, $\lambda \mapsto D_{\mathrm{KL}}(P^\ast(\lambda) \mathbin{\Vert} Q)$ maps $(0, \infty)$ strictly decreasingly onto the bounded interval $(0, -\log Q_{\min}(S))$, where $Q_{\min}(S) = \sum_{j : f_j(S) = m} Q_j$ is the reference probability mass of support minimizers (`existsUnique_lam_finKlDiv_eq`, `finKlDiv_gibbsDist_lt_neg_log_qMinMass` in `Papers/arxiv_2404_03759/KLStrongDuality.lean`). When $R \ge -\log Q_{\min}(S)$, `\eqref{eq:therelation}` admits no finite positive root $\lambda^\ast$ (`exists_no_finite_lam_for_large_radius` in `Papers/arxiv_2404_03759/ErrataAndCounterexamples.lean`), and the dual supremum equals the right-hand limit at $\lambda \to 0^+$ (`hardKlInnerInf_eq_sSup_hardKlDualObj`).

## Source & Attribution

- **Title**: *Localized Distributional Robustness in Submodular Multi-Task Subset Selection*
- **Author(s)**: Ege C. Kaya, Abolfazl Hashemi
- **Copyright**: Copyright © 2026 Ege C. Kaya, Abolfazl Hashemi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.03759 (`arXiv:2404.03759v3`); DOI: https://doi.org/10.1109/TSP.2024.3492165; in IEEE Transactions on Signal Processing, vol. 72, pp. 5338-5352, 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: All mathematical definitions, constructions, algorithms, lemmas, propositions, and theorems from Sections 1–5 of `arXiv:2404.03759v3` are formalized inside `Papers/arxiv_2404_03759/` (`namespace Papers.arxiv_2404_03759`), together with the general Stochastic Greedy background theorem in `PaperLib/Optimization/Combinatorial/StochasticGreedy.lean`.
- **Empirical section omitted**: Section 6 (`Experimental Results` — numerical simulations for low Earth orbit satellite constellations and neural image summarization) consists solely of experimental benchmarks and plots rather than mathematical theorems and is omitted.
- **Discrepancies & repairs**: Several statement and typographical discrepancies in `arXiv:2404.03759v3` are documented with compiling genuine-carrier counterexamples and amended theorems in `## Formalization Notes`.

## Module Map

### Shared Prerequisite Module (`PaperLib`)

* `PaperLib.Optimization.Combinatorial.StochasticGreedy` ([`StochasticGreedy.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Combinatorial/StochasticGreedy.lean)):
  Formalization of Mirzasoleiman–Badanidiyuru–Karbasi–Vondrák–Krause (2015) Stochastic Greedy (`Optimization.uniformFinsetPMF`, `Optimization.stochasticGreedyStepPMF`, `Optimization.stochasticGreedyPMF`, `Optimization.stochasticGreedyExpected`), combinatorial hitting-probability and expected step-gain lemmas (`Optimization.card_powersetCard_sdiff_div_le`, `Optimization.hit_prob_ge_one_sub_eps`, `Optimization.expected_stochasticGreedyStep_gain`), the expected $(1 - 1/e - \varepsilon)$ approximation guarantee (`Optimization.stochasticGreedy_approx_raw`, `Optimization.stochasticGreedy_approx`), and explicit finite witnesses (`Optimization.exists_stochasticGreedy_witness_fin_three`, `Optimization.exists_stochasticGreedy_zero_sample_fails_fin_two`).

### Paper Modules (`Papers.arxiv_2404_03759`)

* [`Papers/arxiv_2404_03759.lean`](Papers/arxiv_2404_03759/):
  Umbrella entrypoint re-exporting all ten paper modules.
* [`Defs.lean`](Papers/arxiv_2404_03759/Defs.lean):
  Set-function normalization, weak-submodularity constant `wsc` (`IsWeakSubmodular`) over `Optimization.weakSubmodularTriples`, KL-DRO inner objective and Lagrangian (`klInnerObj`, `klInnerLagrangian`), Gibbs worst-case distribution `gibbsDist`, outer objectives `robustObj`, `robustAtomSum`, and `outerLogFn`, hard-constrained KL dual definitions (`hardKlLagrangian`, `hardKlDualObj`, `hardKlDualDeriv`, `hardKlInnerInf`), $L^\infty$ (`dist`) and $L^1$ (`StarCone.l1Dist`) inner objectives (`linfDroInnerObj`, `l1DroInnerObj`), Algorithm 1 (`saturateTruncObj`, `saturateMidpoint`, `saturateStep`, `saturateWithPref` via `Optimization.greedyCoverSet`), and online time-window geometric weights (`onlineObjSum`, `onlineGeomWeights`).
* [`KLDuality.lean`](Papers/arxiv_2404_03759/KLDuality.lean):
  Well-posedness of `gibbsDist`, exact finite Bregman–KL variational duality (`klInnerObj_sub_robustObj_eq_lam_mul_finKlDiv`, `isLeast_klInnerObj`, `existsUnique_gibbsDist_minimizer`), bridges to upstream `entropicRisk` and `gibbsPosterior` (`robustObj_eq_neg_entropicRisk`, `gibbsDist_toPMF_toMeasure_eq_gibbsPosterior`), and inner Lagrangian KKT stationarity (`hasDerivAt_klInnerLagrangian_update_gibbsDist`, `klInnerLagrangian_eq_robustObj_iff`).
* [`KLAsymptotics.lean`](Papers/arxiv_2404_03759/KLAsymptotics.lean):
  Extreme-$\lambda$ asymptotics for $\lambda \to \infty$ (`tendsto_gibbsDist_atTop`, `tendsto_robustObj_atTop`) and $\lambda \to 0^+$ (`tendsto_robustObj_nhdsGT_zero`, `tendsto_gibbsDist_expect_nhdsGT_zero`), together with support-restricted fixed-point characterizations for $P^\ast = Q$ (`gibbsDist_eq_ref_iff`, `gibbsDist_eq_ref_iff_of_pos`, `finKlDiv_gibbsDist_eq_zero_iff`).
* [`KLHardSoftConcavity.lean`](Papers/arxiv_2404_03759/KLHardSoftConcavity.lean):
  Weak duality for hard-constrained KL ambiguity sets (`hardKlDualObj_le_hardKlInnerInf`), $\lambda$-derivative identities (`hasDerivAt_robustObj`, `hasDerivAt_hardKlDualObj`, `hardKlDualDeriv_eq_sub_finKlDiv`), strict monotonicity of $\lambda \mapsto G(S; \lambda)$ and strict antimonotonicity of $\lambda \mapsto D_{\mathrm{KL}}(P^\ast(\lambda) \mathbin{\Vert} Q)$, and concavity of $\tilde{G}(S, \lambda)$ (`concaveOn_robustObj_lam`, `concaveOn_hardKlDualObj`).
* [`KLStrongDuality.lean`](Papers/arxiv_2404_03759/KLStrongDuality.lean):
  Hard- vs. soft-constrained strong KL duality (`hardKlInnerInf_eq_of_finKlDiv_eq`, `hardKlInnerInf_eq_sSup_hardKlDualObj`), unique KKT multiplier existence on $(0, -\log Q_{\min})$ (`existsUnique_lam_finKlDiv_eq`), and simplex interpolation inequalities corresponding to Figure 1 (`inf'_le_hardKlInnerInf_le_ref_expect`, `inf'_le_robustObj_le_ref_expect`).
* [`DecompositionAndApprox.lean`](Papers/arxiv_2404_03759/DecompositionAndApprox.lean):
  Theorem 2 (`\label{prop:main}` (i)–(vi)) decomposition $G(S) = g(h(S))$ (`isPolymatroidFn_robustAtomSum`, `strictMonoOn_outerLogFn`, `strictConvexOn_outerLogFn`, `lipschitzOnWith_outerLogFn`) and amended Theorem 3 for Stochastic Greedy (`stochasticGreedy_robustObj_approx`, `stochasticGreedy_robustObj_approx_via_atomSum`).
* [`WeakSubmodularityAndAlgorithms.lean`](Papers/arxiv_2404_03759/WeakSubmodularityAndAlgorithms.lean):
  Canonical bridges for subset marginal returns (`contractSetFn_eq_union_sub`, `contractSetFn_singleton`) and weak submodularity (`wsc_univ_le_one_iff_isSubmodular`, `isWeakSubmodular_univ_iff_isWeaklySubmodular`, `wsc_eq_ofReal_weakSubmodularityConstant`), weak-submodularity preservation for $G$ (`marginalReturn_robustObj_eq_zero_imp`, `isWeakSubmodular_robustObj`), and Algorithm 1 (`Saturate with Preference`) truncation/cover bridges (`saturateTruncObj_add_eq_sumTruncateSetFn`, `isPolymatroidFn_sumTruncateSetFn_saturate`, `greedyCoverSet_saturateTruncObj_spec`, `greedyCoverSet_saturateTruncObj_card_le`, `saturateStep_accepts_of_wolsey`, `saturateWithPref_invariant`, `saturateWithPref_active_width`, `exists_saturateWithPref_witness_fin_two`).
* [`OnlineAndWitness.lean`](Papers/arxiv_2404_03759/OnlineAndWitness.lean):
  Normalized online Time-Robust geometric weights (`sum_onlineGeomWeights`, `isProbDist_onlineGeomWeights`, `sum_onlineGeomWeights_mul_eq_onlineObjSum`, `onlineObjSum_one`, `onlineObjSum_zero`, `stochasticGreedy_onlineRobust_approx`) and a nontrivial joint `Fin 3` `saturatedCoverage` instantiation (`exists_nontrivial_saturatedCoverage_robust_witness`).
* [`LpDroErrata.lean`](Papers/arxiv_2404_03759/LpDroErrata.lean):
  General nonnegativity of the $L^\infty$ and $L^1$ inner DRO problems, exact closed form of the $L^1$ inner minimum (`isLeast_l1DroInnerObj`, `sInf_l1DroInnerObj_eq`), and counterexamples refuting `\eqref{eq:equivalence}` (`exists_linf_dro_equivalence_counterexample`, `exists_l1_dro_equivalence_counterexample`).
* [`ErrataAndCounterexamples.lean`](Papers/arxiv_2404_03759/ErrataAndCounterexamples.lean):
  Compiling genuine-carrier counterexamples for unscaled Theorem 3 (`exists_unscaled_theorem3_counterexample`), unnormalized online weights $\Gamma$ (`not_isProbDist_onlinePaperWeights`), Algorithm 1's `(k_M - k_m)/2` midpoint (`saturateWrongMidpoint_counterexample`), zero-support reference boundaries (`exists_gibbsDist_eq_ref_distinct_tasks`, `exists_robustObj_limit_ne_global_min`), zero-marginal WSC remark (`exists_weakSubmodular_zero_marginal_witness`), and large-radius KKT solvability (`exists_no_finite_lam_for_large_radius`).

## Paper-to-Lean Correspondence

| Paper Location (`arXiv:2404.03759v3`) | Mathematical Content | Lean Declaration(s) |
|---|---|---|
| Section 1, `\eqref{robust-first}`–`\eqref{novel-final}`, Fig. 1 | Worst-case, average, reference-weighted, hard & soft DRO, simplex interpolation | `hardKlInnerInf`, `klInnerObj`, `robustObj`, `inf'_le_hardKlInnerInf_le_ref_expect`, `inf'_le_robustObj_le_ref_expect` |
| Section 2, Definitions 1–6 | Marginal return, submodularity, normalized, monotone, WSC, weak submodularity | `marginalReturn`, `Optimization.contractSetFn`, `contractSetFn_eq_union_sub`, `TauCeti.IsSubmodular`, `IsNormalizedSetFn`, `Optimization.weakSubmodularTriples`, `wsc`, `IsWeakSubmodular`, `wsc_univ_le_one_iff_isSubmodular`, `isWeakSubmodular_univ_iff_isWeaklySubmodular`, `wsc_eq_ofReal_weakSubmodularityConstant` |
| Section 2, Theorem 1 | Stochastic Greedy $(1 - 1/e - \varepsilon)$ expected guarantee | `Optimization.stochasticGreedyPMF`, `Optimization.stochasticGreedy_approx` |
| Section 3, `\eqref{eq:infty-norm}`–`\eqref{eq:saturate-w-pref}` | $L^\infty$ (`dist`) and $L^1$ (`StarCone.l1Dist`) inner DRO & refutation of `\eqref{eq:equivalence}`; exact $L^1$ closed form | `linfDroInnerObj`, `l1DroInnerObj`, `isLeast_l1DroInnerObj`, `exists_linf_dro_equivalence_counterexample`, `exists_l1_dro_equivalence_counterexample` |
| Section 3, Algorithm 1 | `Saturate with Preference` (`Optimization.greedyCoverSet`, repaired midpoint, Wolsey cardinality bound & invariants) | `saturateTruncObj`, `saturateTruncObj_add_eq_sumTruncateSetFn`, `saturateMidpoint`, `saturateWithPref`, `greedyCoverSet_saturateTruncObj_card_le`, `saturateStep_accepts_of_wolsey`, `saturateWithPref_invariant`, `exists_saturateWithPref_witness_fin_two` |
| Section 4, `\eqref{eq:novel-objective}`–`\eqref{eq:novel-clean}` | KL inner duality, Lagrangian stationarity, $P^\ast$, dual objective $G$ | `isLeast_klInnerObj`, `existsUnique_gibbsDist_minimizer`, `hasDerivAt_klInnerLagrangian_update_gibbsDist`, `robustObj_eq_neg_entropicRisk` |
| Section 4, `\eqref{eq:recovered-1}`, `\eqref{eq:optmalPi}`, `\eqref{eq:recovered-2}` | $\lambda \to \infty$, finite-$\lambda$ criterion $P^\ast = Q$, and $\lambda \to 0^+$ limit | `tendsto_robustObj_atTop`, `gibbsDist_eq_ref_iff`, `tendsto_robustObj_nhdsGT_zero`, `tendsto_gibbsDist_expect_nhdsGT_zero` |
| Section 4, Theorem 2 (`\label{prop:main}` (i)–(vi)) | $G = g \circ h$ with normalized monotone submodular $h$ and increasing convex Lipschitz $g$ | `robustObj_eq_outerLogFn`, `isPolymatroidFn_robustAtomSum`, `strictMonoOn_outerLogFn_Icc`, `strictConvexOn_outerLogFn`, `lipschitzOnWith_outerLogFn` |
| Section 4, Theorem 3 (`main.tex` lines 502–531) | Stochastic Greedy guarantee for $G$ (repaired with $\lambda$ factor) | `stochasticGreedy_robustObj_approx_via_atomSum`, `stochasticGreedy_robustObj_approx` |
| Section 4, Lemma (`main.tex` lines 535–568) | Weak submodularity of $G$ when each $f_i$ is weak submodular | `marginalReturn_robustObj_eq_zero_imp`, `isWeakSubmodular_robustObj` |
| Section 4, `\eqref{eq:trueLagrange}`–`\eqref{eq:therelation}` | Hard- vs. soft-constrained weak/strong duality, concavity, $\lambda^\ast$–$R$ bijection on $(0, -\log Q_{\min})$ | `hardKlDualObj_le_hardKlInnerInf`, `hasDerivAt_hardKlDualObj`, `concaveOn_hardKlDualObj`, `existsUnique_lam_finKlDiv_eq`, `hardKlInnerInf_eq_sSup_hardKlDualObj` |
| Section 5, `\eqref{eq:tr}` (`main.tex` lines 628–643) | Time-Robust online geometric weights and Stochastic Greedy bound | `onlineGeomWeights`, `isProbDist_onlineGeomWeights`, `sum_onlineGeomWeights_mul_eq_onlineObjSum`, `stochasticGreedy_onlineRobust_approx` |

## Canonical Shared Carriers

The formalization reuses upstream carriers across `Mathlib`, `TauCeti`, and `PaperLib`:
- Submodular set functions, marginal returns, polymatroids, weak submodularity, submodular set cover, and greedy/stochastic-greedy schemes: `TauCeti.IsSubmodular`, `Optimization.marginalReturn`, `Optimization.contractSetFn`, `Optimization.IsPolymatroidFn`, `Optimization.weakSubmodularTriples`, `Optimization.IsWeaklySubmodular`, `Optimization.weakSubmodularityConstant`, `Optimization.truncateSetFn`, `Optimization.sumTruncateSetFn`, `Optimization.greedyCoverSet`, `Optimization.wolsey_greedy_cover_cost_le`, `Optimization.saturatedCoverage`, `Optimization.greedyPoolStep`, `Optimization.stochasticGreedyPMF`, `Optimization.stochasticGreedy_approx`.
- Finite probability distributions, $L^p$ metrics, KL divergence, ambiguity sets, and Gibbs variational duality: `ProbabilityTheory.IsProbDist`, `ProbabilityTheory.binaryPrior`, `dist` (`Pi.normedAddCommGroup`), `StarCone.l1Dist`, `ProbabilityTheory.finKlDiv`, `ProbabilityTheory.finKlAmbiguitySet`, `ProbabilityTheory.entropicRisk`, `ProbabilityTheory.gibbsPosterior`, `InformationTheory.klDiv`.
