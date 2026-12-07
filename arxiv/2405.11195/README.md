# Trustworthy Actionable Perturbations (`arXiv:2405.11195v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Trustworthy Actionable Perturbations* (`arXiv:2405.11195v1`) by Jesse Friedbaum, Sudarshan Adiga, and Ravi Tandon.

## Formalization Notes

All formalizations are verified against `main.tex` (`arXiv:2405.11195v1`). Two mathematical discrepancies in the Appendix A.2 verifier empirical risk normalization and generalization bound require formal counterexamples and amended formulations; both repairs preserve the paper's full verifier generalization framework and are proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Normalization of the Same-Class Empirical Verifier Risk (`Eq. (32)`, `main.tex:1016–1021`)

- **Source statement (`main.tex:1016–1021`, `arXiv:2405.11195v1`)**: Given $k$ class-conditional i.i.d. samples $\mathcal{S}^{(i)}$ ($1 \le i \le k$) of size $m = n/k$, Equation (32) defines the same-class empirical risk over ordered distinct pairs $(q, r)$ with $1 \le q, r \le n/k$, $q \neq r$ as
  $$\hat{R}_{\mathcal{S}}^{(\mathrm{same})}(V) = \frac{1}{k} \sum_{i=1}^k \frac{1}{(n/k)^2 - n} \sum_{q=1}^{n/k} \sum_{r=1,\, r \neq q}^{n/k} \ell(1, V(\mathbf{x}_q^{(i)}, \mathbf{x}_r^{(i)})),$$
  and claims at lines 1020–1021 that $\mathbb{E}[\hat{R}_{\mathcal{S}}(V)] = R(V)$. (Line 1054 similarly writes $|\mathcal{S}^{(i)} \times \mathcal{S}^{(i)}| = (n/k)^2 - n$, and Eq. (38) at line 1062, uses $(k/n)^2$.)
- **Note**: Each set $\mathcal{S}^{(i)}$ contains $m = n/k$ elements, so the number of ordered distinct pairs $(q, r)$ in $\mathcal{S}^{(i)}$ with $q \neq r$ is $m(m - 1) = (n/k)^2 - n/k$, rather than $(n/k)^2 - n = m^2 - k m$. Whenever $k \ge 2$ and $m > k$, the denominator $(n/k)^2 - n$ is strictly positive and strictly smaller than $m(m - 1)$, inflating the expectation of the literal estimator strictly above $R(V)$.
- **Formal counterexample**: `Papers.arxiv_2405_11195.literalEmpVerifierRisk_biased_counterexample` (`Papers/arxiv_2405_11195/VerifierRisk.lean`) instantiates the literal estimator `Papers.arxiv_2405_11195.literalEmpVerifierRisk` with $k = 2$, $m = 3$ ($n = 6 > 4 = k^2$ and $m^2 - km = 3 > 0$), $D_i = \delta_0$ on `EuclideanSpace ℝ (Fin 1)`, constant unit loss $\ell \equiv 1$, and constant verifier $V \equiv 1/2$, proving `trueVerifierRisk D ell V = 2` while `∫ S, literalEmpVerifierRisk ell S V ∂stratifiedSampleMeasure D m = 3 ≠ 2`.
- **Formalization**: `Papers.arxiv_2405_11195.empSameRisk` and `Papers.arxiv_2405_11195.empVerifierRisk` normalize each class-$i$ sum over ordered distinct pairs by `((m : ℝ) * ((m : ℝ) - 1))⁻¹`. Exact unbiasedness for every $m \ge 2$ and bounded measurable $\ell \circ V$ is proved in `Papers.arxiv_2405_11195.integral_empSameRisk_eq_trueSameRisk` and `Papers.arxiv_2405_11195.integral_empVerifierRisk_eq_trueVerifierRisk`.

### 2. Confidence Term and Dimensional Rates in the Verifier PAC Bound (`Theorem 2.3` / `Eq. (6)`, `main.tex:307–329`; `Eq. (39)` and `Eqs. (41)–(43)`, `main.tex:1066–1090`)

- **Source statement (`main.tex:307–329, 1066–1090`, `arXiv:2405.11195v1`)**: Treating the $(n/k)^2$ and $(n/k)^2 - n$ pairs inside $\mathcal{S}^{(i)} \times \mathcal{S}^{(j)}$ as i.i.d. draws from $\mathcal{D}_i \times \mathcal{D}_j$, Equation (39) and Equations (41)–(43) (`\label{eq: final-PAC-bound}` on Eq. (43)) report a $\delta$-dependent confidence term
  $$\frac{12 k B_\ell}{\sqrt{n^2 - k^2 n}} \sqrt{\frac{\log(2/\delta)}{2}} = \Theta\!\left(\frac{k}{n} \sqrt{\log(2/\delta)}\right),$$
  suppress this term in Eq. (6) as dominated by $(k / \sqrt{n^2 - k^2 n})^{1/d}$ when $d > 1$, and state Eq. (6) / Eq. (43) without separating $d = 1, 2$ (which yields $O(k/n)$ at $d = 1$ in Eq. (6)).
- **Note**: The $(n/k)^2$ pairs in $\mathcal{S}^{(i)} \times \mathcal{S}^{(j)}$ depend on only $m = n/k$ independent samples per class ($n = km$ independent samples total). Even for a singleton Lipschitz verifier class $\mathcal{V} = \{V_0\}$ whose empirical Rademacher complexity is identically zero, fluctuations of the univariate class means incur an irreducible $\Omega(m^{-1/2}) = \Omega(\sqrt{k/n})$ tail deviation with constant probability, giving a counterexample to both the $\Theta(k/n)$ confidence scaling and an $O(k/n)$ rate in $d = 1$. In addition, Dudley chaining for bounded Lipschitz classes yields $O((k/n)^{1/d})$ for $d \ge 3$, $O(\sqrt{k/n})$ for $d = 1$, and $O(\sqrt{k/n}\log(n/k + 2))$ for $d = 2$.
- **Formal counterexamples**: `Papers.arxiv_2405_11195.erratum2_verifierGenGap_lower_bound` and `Papers.arxiv_2405_11195.literal_eq43_confidence_and_dim1_refutation` (`Papers/arxiv_2405_11195/VerifierPAC.lean`) construct a concrete $d = 1$, $k = 2$ instance on `Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1` with quadratic loss $l(u) = u^2$ ($|l(u)| \le 1$, $2$-Lipschitz on $[0, 1]$), singleton $1/4$-Lipschitz verifier class $\{V_0\}$ (`V₀ x y = 3 / 4 + (x₀ + y₀) / 8`, taking values in $[0, 1]$ with empirical Rademacher complexity identically $0$), and distributions $D_0 = \frac{1}{2}(\delta_{-e_0} + \delta_{e_0})$, $D_1 = \delta_0$. Using second- and fourth-moment Rademacher estimates, Paley–Zygmund, and sign symmetry, they prove that for every $m \ge 2$,
  $$\Pr_{\mathcal{S}}\!\left[\mathrm{verifierGenGap}(\mathcal{S}) \ge \frac{3}{64\sqrt{m}}\right] \ge \frac{3}{32},$$
  exceeding $C \cdot (k / n) = C / m$ for any $C > 0$ once $m$ is sufficiently large (with $n = 2m > k^2 = 4$).
- **Formalization**: `VerifierConcentration.lean`, `VerifierTelescoping.lean`, and `VerifierPAC.lean` establish the repaired finite-sample bounds by applying McDiarmid's bounded-differences inequality directly over the $k \cdot m = n$ independent draws (giving confidence term $4 B_\ell \sqrt{2 \log(1/\delta) / (km)} = O(\sqrt{\log(1/\delta)/n})$) and telescoping the product-measure discrepancies into four univariate Lipschitz classes bounded across $d \ge 3$, $d = 1$, and $d = 2$ (`verifierGenGap_pac_bound_dim_ge_three`, `verifierGenGap_pac_bound_of_total_samples`, `verifierGenGap_pac_bound_dim_one`, and `verifierGenGap_pac_bound_dim_two`).

## Source & Attribution

- **Title**: *Trustworthy Actionable Perturbations*
- **Author(s)**: Jesse Friedbaum, Sudarshan Adiga, Ravi Tandon
- **Copyright**: Copyright © 2024 Jesse Friedbaum, Sudarshan Adiga, Ravi Tandon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.11195 (`arXiv:2405.11195v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Formalizes every mathematical definition, theorem, lemma, corollary, remark, and algorithmic component in `main.tex` (`arXiv:2405.11195v1`):
  - $(\epsilon, \delta)$-trustworthy actionable perturbations (Definition 2.1), Csiszár $f$-divergence target sets and distance on `Convexity.StdSimplex ℝ ι`, and verifier discrepancy $\Delta(x, \tilde{x})$ (`Eq. (5)`).
  - Theorem 2.2 (Part 1 & Part 2) and Appendix A.1: four-region partition of the probability simplex, KKT optimality and attainment of `closedFormDist`, single-class and KL specializations, boundary agreement, continuity, coordinate partial derivatives, and $C^1$ regularity (`ContDiff ℝ 1` globally for $C^1$ generators and `ContDiffOn ℝ 1` on the positive-mass open simplex including KL divergence).
  - Appendix A.1 Lemma A.1 and Corollary A.2: secant-line binary monotonicity without differentiability, partial derivative sign bounds, coordinate monotonicity, and simplex mass monotonicity.
  - Theorem 2.3, Remark 2.4, and Appendix A.2: class-stratified sampling, repaired unbiased $U$-statistic empirical risk, $k \cdot m$-coordinate McDiarmid concentration, product-measure telescoping into four univariate Rademacher classes, and explicit dimensional PAC generalization bounds for $d \ge 3$, $d = 1$, and $d = 2$. Empirical evaluation plots, dataset accuracy/calibration tables, and non-mathematical prose (`sec:results`, `APP:models`, `APP:results`, Impact Statement, Acknowledgements) carry no formal theorem statements.
  - Section 3, Algorithm 1, and Appendix A.3: box actionable sets, gradient masking and `Optimization.adamRollout` immutability invariants, actionability and coherence penalties, categorical transition costs, surrogate objective differentiability, coherence conditioning `roundCoherent`, quantile threshold calibration, and end-to-end acceptance soundness.
- **Discrepancies & repairs**: See `## Formalization Notes` for formal counterexamples (`literalEmpVerifierRisk_biased_counterexample`, `erratum2_verifierGenGap_lower_bound`, `literal_eq43_confidence_and_dim1_refutation`) and the repaired unbiased empirical risk and PAC bounds.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2405_11195.lean` | Root entry module exporting all paper modules |
| `Papers/arxiv_2405_11195/Defs.lean` | Simplex–`PMF` bridge, target sets, $f$-divergence distance, Definition 2.1, four regions, closed-form expression, verifier discrepancy |
| `Papers/arxiv_2405_11195/ClosedForm.lean` | Four-region partition disjointness/exhaustiveness, Appendix A.1 KKT analysis, proportional allocations, closed-form attainment |
| `Papers/arxiv_2405_11195/TargetDifferentiability.lean` | Single-class targets, KL specialization, Boundaries 1–4 continuity, explicit partials, global and positive-simplex $C^1$ regularity |
| `Papers/arxiv_2405_11195/TargetMonotonicity.lean` | Appendix A.1 Lemma A.1 binary secant-line monotonicity, Corollary A.2 partial signs and simplex monotonicity, `Fin 3` witnesses |
| `Papers/arxiv_2405_11195/VerifierRisk.lean` | Symmetric verifier loss, class-conditional true risks, stratified sample measure, literal Eq. (32) bias counterexample, unbiased $U$-statistic |
| `Papers/arxiv_2405_11195/VerifierConcentration.lean` | Worst-case generalization gap, triangle decomposition, countable reduction, $k \cdot m$-coordinate McDiarmid concentration |
| `Papers/arxiv_2405_11195/VerifierTelescoping.lean` | Product-measure telescoping reduction to four univariate Rademacher complexity terms |
| `Papers/arxiv_2405_11195/VerifierPAC.lean` | Euclidean Lipschitz covering bridges, repaired PAC bounds ($d \ge 3, 1, 2$), Note 2 refutation, Remark 2.4 scaling, `Fin 3` witness |
| `Papers/arxiv_2405_11195/Algorithm.lean` | Box actionability, penalties, categorical transition costs, masked Adam invariants, `roundCoherent`, quantile calibration, Algorithm 1 soundness |
| `PaperLib/Probability/EmpiricalProcess/LipschitzCoveringExt.lean` | Reusable coordinate/Euclidean Lipschitz $L^\infty$ covering numbers, Dudley/GKK Rademacher rates ($d \ge 3, 1, 2$), Khintchine sharpness witness |

## Verification

```bash
lake build PaperLib.Probability.EmpiricalProcess.LipschitzCoveringExt
lake exe runLinter --no-build PaperLib.Probability.EmpiricalProcess.LipschitzCoveringExt
lake exe module-system 'Papers.arxiv_2405_11195' PaperLib.Probability.EmpiricalProcess.LipschitzCoveringExt
lake exe axioms --module 'Papers.arxiv_2405_11195'
lake exe axioms --module PaperLib.Probability.EmpiricalProcess.LipschitzCoveringExt
```
