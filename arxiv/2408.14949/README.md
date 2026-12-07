# The Asymptotic Cost of Complexity (`arXiv:2408.14949v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Martin W. Cripps, *"The Asymptotic Cost of Complexity"* (`arXiv:2408.14949v1`).

## Formalization Notes

All citations below refer to compiled lines 1–1546 (up to `\end{document}`) of Martin W. Cripps, *"The Asymptotic Cost of Complexity"* (`PreciseInformation.tex`, `arXiv:2408.14949v1`). Compiling Lean counterexamples on `[M⁻¹, M]`-bounded densities and finite-state experiments live in [WitnessesAndErrata.lean](Papers/arxiv_2408_14949/WitnessesAndErrata.lean).

1. **Section 3, Proposition 1 (line 337) & Appendix A.1 (lines 935–939): diagonal terms and `exp(-λ t)` denominator**
   - *Source statements*: Line 337 sets $\lambda^* := \max_{i,j} \lambda_{ij}$ without excluding $i = j$ or requiring $n \ge 2$ and pairwise distinct densities, and states $e^{\lambda^* t + o(t)} \le C_t$ and learning efficiency $e^{\lambda t}$ for $\lambda \in (\lambda^*, 0)$. Appendix lines 935 and 939 divide $C_t$ by $e^{-\lambda t}$ and state learning efficiency $e^{-\lambda t}$.
   - *Discrepancy*: On the two-state experiment `![uniformZeroOne, linearZeroOne]` ($n = 2$, pairwise statistically distinct), including diagonal terms $i = j$ gives $\lambda_{00} = 0$, forcing $\lambda^* = 0$ and $(\lambda^*, 0) = \emptyset$; because $C_t$ decays exponentially, no sublinear $o(t)$ ($o(t)/t \to 0$) satisfies $e^{\lambda^* t + o(t)} \le C_t$ (`erratum_prop1_diagonal_counterexample`). In Appendix lines 935–939, since $\lambda < 0$, $e^{-\lambda t} \to \infty$ (violating Definition 1's $r_t \to 0$) and $C_t / e^{-\lambda t} \to 0$ rather than lying in $[e^{t(\lambda^* - \lambda + o(t)/t)}, n^2 e^{t(\lambda^* - \lambda + o(t)/t)}]$ (`erratum_prop1_proof_neg_exp_counterexample`).
   - *Amended formulation*: Restrict to $n \ge 2$ pairwise statistically distinct densities ($h^2(p_i, p_j) > 0$ for $i \ne j$) and define $\lambda^* := \max_{i \ne j} \lambda_{ij} < 0$; then $C_t$ has learning efficiency $e^{\lambda t}$ for every $\lambda \in (\lambda^*, 0)$ and satisfies $e^{\lambda^* t + o(t)} \le C_t \le n^2 e^{\lambda^* t + o(t)}$ (`proposition_1_param`, `proposition_1_set` in [FiniteStateRates.lean](Papers/arxiv_2408_14949/FiniteStateRates.lean)).

2. **Section 4.1 (line 403): argument order of `d_K` in `B^K_ε(p_θ)`**
   - *Source statement*: Line 403 defines $B^K_\varepsilon(p_\theta) = \{q \in \mathcal{P}_\Theta : d_K(p_\theta, q) \le \varepsilon\}$, whereas the proofs of Lemma 1 (line 957) and Proposition 3 (line 1126) require $\min_{\theta_j \in G} K(p_\theta \Vert p_{\theta_j}) \le \varepsilon^2$, i.e., $d_K(p_\theta, p_{\theta_j}) \le \varepsilon$ with the cover center in the second argument.
   - *Discrepancy*: KL divergence and $d_K$ are asymmetric (`erratum_klDiv_asymmetry_witness` exhibits two `[1/4, 4]`-bounded densities on $[0, 1]$ with `klDivDensity p q ≠ klDivDensity q p` and `klDistDensity p q ≠ klDistDensity q p`), so placing the center in the first vs. second slot is not equivalent.
   - *Amended formulation*: `klCoveringNumber` in [KLDivergence.lean](Papers/arxiv_2408_14949/KLDivergence.lean) uses `klDistDensity p c ≤ ε` (center `c` in the second argument, matching $K(p_\theta \Vert p_{\theta_j}) \le \varepsilon^2$ in lines 957 and 1126).

3. **Section 4.1, Lemma 1 (line 452): linear vs. quadratic `ε` term**
   - *Source statement*: Line 452 writes $K(p_\theta(X^t) \Vert q(X^t)) \le \log N_K(\varepsilon) + t \varepsilon$.
   - *Discrepancy*: An $\varepsilon$-cover in $d_K = \sqrt{K}$ gives $K(p_\theta \Vert p_{\theta_j}) \le \varepsilon^2$, not $\le \varepsilon$. For the two-step densities $p = (\frac{1}{4}, \frac{7}{4})$ and $q = (\frac{7}{4}, \frac{1}{4})$ on $[0, 1]$, $\varepsilon := d_K(p, q) = \sqrt{\frac{3}{4} \log 7} > 1$, so covering $P = \{p, q\}$ by $\{q\}$ gives $N_K(\varepsilon) = 1$, $\log N_K(\varepsilon) + t\varepsilon = t\varepsilon < t\varepsilon^2 = K(p^t \Vert q^t)$ for all $t \ge 1$ (`erratum_lemma1_linear_eps_counterexample`). Appendix line 955 derives $\log N_K(\varepsilon) + t K(p_\theta \Vert p_{\theta_j})$, and lines 1000 and 1129 apply Lemma 1 with $+ t \varepsilon^2$.
   - *Amended formulation*: `lemma_1_mixture_kl_bound` and `lemma_1_covering_kl_bound` in [KLDivergence.lean](Papers/arxiv_2408_14949/KLDivergence.lean) prove the bound $\log N_K(\varepsilon) + t \varepsilon^2$.

4. **Section 5.1, Proposition 5 (line 692): missing upper bound `β < 1`**
   - *Source statement*: Line 692 states the double inequality for $\beta \ge \frac{1}{3}$ without $\beta < 1$.
   - *Discrepancy*: At $\beta = 1$, $\frac{C}{1 - \beta}$ and the $(1 - \beta)^{-1}$ power divide by zero. For $\beta > 1$ (e.g., $\beta = 2 \ge \frac{1}{3}$), Cauchy–Schwarz gives $(\int e^{1-\beta} f^\beta d\nu)^{1/(1-\beta)} = (\int e^{-1} f^2 d\nu)^{-1} \le 1$, so $1 - \sup_{e_t}\inf_f E_f[\text{payoff}] \ge 0$, whereas $\frac{C}{1 - \beta} t^{-2r/(1+2r)} < 0$ for all $C > 0$ (`erratum_prop5_beta_ge_one_counterexample`). Appendix line 1384 and Section 5.1 line 655 ($\sigma > 1$, $\beta = 1/\sigma$) rely on $\beta \in [\frac{1}{3}, 1)$.
   - *Amended formulation*: `proposition_5` and `proposition_5_lower` require `1 / 3 ≤ β` and `β < 1` (`proposition_5_upper` holds for all `0 < β < 1`) in [TaskAllocation.lean](Papers/arxiv_2408_14949/TaskAllocation.lean).

5. **Section 5.2 (line 732) & Appendix A.7 (lines 1434, 1436): missing `d⁻¹` normalization and `n > 1` typo**
   - *Source statements*: Line 732 writes the DM's objective as $\sup_{D_t}\inf_{p_\theta} E_\theta(\int \mathbbm{1}_{D_t(X^t)} p_\theta \, d\nu)$ without $d^{-1}$, and lines 1434–1436 state the Lipschitz reduction ($L^1$–$L^\infty$ interpolation with $\alpha = 1$) for "$n > 1$".
   - *Discrepancy*: Lines 228, 727, and 738–761 normalize by $d^{-1}$; without $d^{-1}$, at `uniformZeroOne` with $d = 1/2$, the unnormalized integral is $1/2 \ne 1 = M_\theta$ (`erratum_sec5_exploration_missing_d_inv`). In lines 1434–1436, the first derivative of $f \in \mathcal{P}_\Theta^{\alpha, n, \lambda}$ is bounded by $\lambda$ for all $n \ge 1$ (`n > 0`), matching lines 760, 1445, 1461, and 1476 (`isHolderDensityFn_lipschitz_of_one_le`).
   - *Amended formulation*: `explorationPayoff` and `proposition_6` normalize by $d^{-1}$ and apply to all `0 < n` (`n > 0`) in [ExplorationAndDemand.lean](Papers/arxiv_2408_14949/ExplorationAndDemand.lean).

6. **Section 6 (line 792): information-demand first-order condition exponent**
   - *Source statement*: For $\max_t 1 - K t^{-\frac{2r}{1+2r}} - \pi t$ (line 789), line 792 writes
     $$t = \left(\frac{2rK}{1+2r}\frac{1}{\pi}\right)^{\frac{1}{2}\frac{1+2r}{1+3r}}.$$
   - *Discrepancy*: Setting $\frac{d}{dt}[1 - K t^{-\frac{2r}{1+2r}} - \pi t] = \frac{2rK}{1+2r} t^{-\frac{1+4r}{1+2r}} - \pi = 0$ yields the exact exponent $\frac{1+2r}{1+4r}$, which equals $\frac{1}{2}\frac{1+2r}{1+3r}$ only when $r = \frac{1}{2}$. For $K = 1, r = 1, \pi = 1/100$, the exponent in line 792 gives $(200/3)^{3/8}$, which has nonzero derivative and strictly lower payoff than $(200/3)^{3/5}$ (`erratum_sec6_foc_exponent_counterexample`).
   - *Amended formulation*: `optimalInfoDemand` and `infoDemandValue_le_optimal` in [ExplorationAndDemand.lean](Papers/arxiv_2408_14949/ExplorationAndDemand.lean) use the exact maximizer $((2 r K / (1 + 2 r)) \pi^{-1})^{(1+2r)/(1+4r)}$.

7. **Section 4.4 & Section 5, Propositions 4–6 (lines 574–580, 609–620, 692, 750–762): non-degeneracy hypotheses `1 < M` and `0 < lam`**
   - *Source statements*: Definition 4 (line 574) allows $\lambda \ge 0$ and the model (line 262) allows $p_\theta(x) \in [M^{-1}, M]$ with $M \ge 1$.
   - *Discrepancy*: When $M \le 1$ or $\lambda \le 0$, every function in $\mathcal{P}_\Theta^{\alpha, n, \lambda}$ collapses to the uniform density on $[0, 1]$ (`eq_uniform_of_isHolderDensityFn_of_M_le_one` and `eq_uniform_of_isHolderDensityFn_of_lam_le_zero` in [HolderClass.lean](Papers/arxiv_2408_14949/HolderClass.lean)), so the minimax risk and regret vanish identically and the positive-constant lower bounds in Propositions 4–5 (as well as the positive-constant $L^1$–$L^\infty$ interpolation in Proposition 6) cannot hold.
   - *Amended formulation*: The upper-bound and learning-efficiency statements `proposition_4_upper` and `proposition_4_learning_efficiency` require only `1 ≤ M` and `0 ≤ lam`, whereas the lower bounds and full minimax statements (`proposition_4_lower`, `proposition_4`, `proposition_5_lower`, `proposition_5`, and `proposition_6`) explicitly assume `1 < M` and `0 < lam`.

## Source & Attribution

- **Title**: *The Asymptotic Cost of Complexity*
- **Author(s)**: Martin W Cripps
- **Copyright**: Copyright © 2024 Martin W Cripps (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.14949 (`arXiv:2408.14949v1`); arXiv econ.TH (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, and economic applications in the compiled source `PreciseInformation.tex` (lines 1–1546 up to `\end{document}`, excluding uncompiled trailing notes after `\end{document}`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms or `sorry`.

All results are proved on canonical `Mathlib`, `TauCeti`, and `PaperLib` information-theoretic and measure-theoretic carriers (`MeasureTheory.Measure`, `InformationTheory.klDiv`, `InformationTheory.renyiDiv`, `InformationTheory.hellingerSq`, `InformationTheory.mutualInfo`, `InformationTheory.condEntropyRVReal`, `InformationTheory.uniformMixture`, `ProbabilityTheory.two_hypotheses_bretagnolleHuber_lower_bound`).

## Module Map & Source Correspondence

| Module | Paper Section / Result | Main Declarations |
|:--- |:--- |:--- |
| [Model.lean](Papers/arxiv_2408_14949/Model.lean) | §3 ("The Model"), minimax risk Eq. (1), Def. 1 | `intervalLebesgue`, `BoundedDensity`, `BoundedDensity.toMeasure`, `BoundedDensity.iidMeasure`, `hellingerSqDensity`, `hellingerDistDensity`, `l2DistDensity`, `expectedHellingerRisk`, `minimaxRiskSet`, `minimaxRiskParam`, `HasLearningEfficiency`, `tendsto_zero_of_hasLearningEfficiency`, `minimaxRiskSet_pos_of_two_distinct` |
| [FiniteStateRates.lean](Papers/arxiv_2408_14949/FiniteStateRates.lean) | §3, §A.1, Prop. 1 | `hellingerIntegralDensity`, `chernoffInfo`, `chernoffExponent`, `maxChernoffExponent`, `proposition_1_param`, `proposition_1_set` |
| [KLDivergence.lean](Papers/arxiv_2408_14949/KLDivergence.lean) | §4.1, §A.2, Footnote 9, Defs. 2–3, Lemma 1 | `klDivDensity`, `klDistDensity`, `klCoveringNumber`, `klPackingNumber`, `klCoveringEntropy`, `klPackingEntropy`, `hellingerCoveringNumber`, `hellingerPackingNumber`, `hellingerCoveringEntropy`, `hellingerPackingEntropy`, `hellingerCoveringNumber_le_hellingerPackingNumber`, `hellingerPackingNumber_le_hellingerCoveringNumber_of_two_mul_lt`, `footnote_9_kl_hellinger_bounds`, `lemma_1_mixture_kl_bound`, `lemma_1_covering_kl_bound` |
| [MetricEntropy.lean](Papers/arxiv_2408_14949/MetricEntropy.lean) | §4.2–4.3, §A.3–A.4, Prop. 2, Prop. 3 | `proposition_2_finite_cover`, `proposition_2`, `proposition_3_finite_packing`, `proposition_3_packing_entropy`, `proposition_3` |
| [HolderClass.lean](Papers/arxiv_2408_14949/HolderClass.lean) | §4.4, Def. 4, 1D Lorentz/Kolmogorov–Tikhomirov $L^2([0,1])$ Upper Bound | `IsHolderSmoothOn`, `IsHolderDensityFn`, `holderDensityFnSet`, `l2IntervalDist`, `l2CoveringNumber`, `l2PackingNumber`, `l2CoveringEntropy`, `l2PackingEntropy`, `isHolderSmoothOn_taylor_remainder`, `l2CoveringNumber_holder_upper` |
| [HolderLowerBound.lean](Papers/arxiv_2408_14949/HolderLowerBound.lean) | §4.4, 1D Wavelet / Varshamov–Gilbert $L^2([0,1])$ Lower Bound | `bumpPhi`, `bumpPsi`, `l2CoveringNumber_holder_lower` |
| [HolderRates.lean](Papers/arxiv_2408_14949/HolderRates.lean) | §4.4, §A.5, $L^2$–$d_K$ covering inequalities, Prop. 4 | `densityExt`, `holderFnToDensity`, `holderDensitySet`, `holderDensitySet_nonempty`, `holderDensitySet_convex`, `l2DistDensity_div_two_sqrt_le_klDistDensity`, `klDistDensity_le_sqrt_mul_l2DistDensity`, `klCoveringNumber_holder_upper`, `klCoveringNumber_holder_lower`, `proposition_4`, `proposition_4_learning_efficiency` |
| [TaskAllocation.lean](Papers/arxiv_2408_14949/TaskAllocation.lean) | §2.1, §5.1, §A.6, Rényi divergence footnote, Prop. 5 | `cesOutput`, `cesCapacityConst`, `productivityToDensity`, `cesPayoff`, `expectedCesPayoff`, `minimaxCesPayoff`, `cesOutput_eq_cesCapacityConst_mul_cesPayoff`, `proposition_5_upper`, `proposition_5_lower`, `proposition_5` |
| [ExplorationAndDemand.lean](Papers/arxiv_2408_14949/ExplorationAndDemand.lean) | §2.2, §5.2, §A.7, Hölder $L^1$–$L^\infty$ interpolation, Prop. 6, §6 FOC | `explorationPayoff`, `optimalExplorationPayoff`, `tvDensity_le_two_mul_hellinger`, `l1NormDiff_ge_holder_lInf`, `exists_optimal_exploration_set`, `proposition_6`, `infoDemandValue`, `optimalInfoDemand`, `infoDemandValue_le_optimal` |
| [WitnessesAndErrata.lean](Papers/arxiv_2408_14949/WitnessesAndErrata.lean) | Joint Non-Vacuity & Compiled Formalization notes Disproofs | `tiltedLinearDensity`, `tiltedLinearDensity_mem_holderDensitySet`, `holderDensitySet_minimaxRisk_pos`, `twoStateFiniteExample_witness`, `erratum_*` |
