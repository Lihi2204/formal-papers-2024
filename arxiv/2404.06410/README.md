# The Maximum Degree of the $r$th Power of a Sparse Random Graph

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Alan Frieze and Aditya Raut**, *"The maximum degree of the $r$th power of a sparse random graph"*, `arXiv:2404.06410v1` (2024).

## Formalization Notes

Source inspected: Alan Frieze and Aditya Raut, *"The maximum degree of the $r$th power of a sparse random graph"*, `arXiv:2404.06410v1` (submitted April 9, 2024; `main.tex`).

The paper's main result — **Theorem 1** (`main.tex`, lines 234–236), establishing that $\Delta(G_{n,p}^r) \sim \frac{\log n}{\log_{(r+1)} n}$ with high probability for $p = c / n$ ($c > 0$, fixed integer $r \ge 2$) — as well as **Lemma 2** (`main.tex`, lines 285–321), **Lemma 3** (`main.tex`, lines 329–346), and **Corollary 4** (`main.tex`, lines 347–353) hold as stated. Below we document two quantitative constant-scaling discrepancies in the intermediate proof subsections (Sections 2.1 and 2.2), together with standing-assumption Lean counterexamples and repaired quantitative statements.

---

### 1. Unscaled Upper-Tail Perturbation Rate $\varepsilon = 1 / \log_{(r+1)} n$ for Large $c > 0$

- **Source location**: `arXiv:2404.06410v1`, Section 2.1 ("Upper bound on $\Delta(G^r)$", `main.tex` line 328 and lines 357–363).
- **Source statement**: With $d_* = \frac{\log n}{\log_{(r+1)} n}$, line 328 states that $\Delta(G^r) \le d_*(1 + \varepsilon)$ holds with high probability where $\varepsilon = \frac{1}{\log_{(r+1)} n}$ (with unit numerator $1$ independent of $c$ and $r$), arguing on lines 357–363 that
  $$\log u_{\ell_1, \dots, \ell_r} \le -d_*(1 + \varepsilon)\log_{(r)} d_* + \mathcal{O}(d_*) \le -\left(1 + \frac{\varepsilon}{2}\right)\log n.$$
- **Mathematical explanation**: Because $\varepsilon \log n = \frac{\log n}{\log_{(r+1)} n} = d_*$, the extra decay $-(\varepsilon / 2)\log n = -d_* / 2$ has the same asymptotic order $\Theta(d_*)$ as the linear term $d \log c - c(1 + d - \ell_r) + \mathcal{O}_r(d)$ from equation (2) (`main.tex` line 282) that is absorbed into $\mathcal{O}(d_*)$. When $c > 0$ is sufficiently large relative to $e^{4r}$, the positive drift $d \log c$ outweighs $-d_*$, so $\Delta(G_{n,p}^r)$ exceeds $d_*(1 + 1 / \log_{(r+1)} n)$ with probability tending to $1$.
- **Compiling Lean counterexample (under all standing assumptions)**:
  - `Papers.arxiv_2404_06410.tendsto_sparseRandom_powerMaxDegree_le_unscaled_add_zero` (and complementary `tendsto_sparseRandom_powerMaxDegree_gt_unscaled_add_one`) in `Papers/arxiv-2404.06410/LowerBound.lean`: for every fixed integer $r \ge 2$, at $c = 4 e^{4r + 4} > 0$ under the canonical sparse schedule $p_n = \min(c / n, 1)$ (`sparseProb`),
    $$\lim_{n \to \infty} \mathbb{P}_{G \sim G(n, p_n)}\!\left(\Delta(G^r) \le d_*\!\left(1 + \frac{1}{\log_{(r+1)} n}\right)\right) = 0.$$
- **Amended Lean statement**:
  - `Papers.arxiv_2404_06410.tendsto_binomialRandom_powerMaxDegree_le_quantitative` (and `tendsto_sparseRandom_powerMaxDegree_le_quantitative`) in `Papers/arxiv-2404.06410/UpperBound.lean`: replacing the numerator $1$ by the explicit $c$-dependent constant `upperRateConst c = |log c| + 6` yields
    $$\lim_{n \to \infty} \mathbb{P}_{G \sim G(n, p_n)}\!\left(\Delta(G^r) \le d_*\!\left(1 + \frac{|\log c| + 6}{\log_{(r+1)} n}\right)\right) = 1$$
    for every $c > 0$ and $r \ge 2$, which implies the fixed-$\varepsilon$ upper bound of Theorem 1 (`tendsto_binomialRandom_powerMaxDegree_le`).

---

### 2. Unscaled Lower-Tail Perturbation Rate $\varepsilon = 1 / \log_{(r+1)} n$ for Small $c > 0$ (and Second-Moment Ball Radius)

- **Source location**: `arXiv:2404.06410v1`, Section 2.2 (`main.tex` lines 372–378, with second-moment pair split on lines 387–394).
- **Source statement**: Line 372 states that $\Delta(G^r) \ge d_*(1 - \varepsilon)$ holds with high probability for the same unscaled $\varepsilon = \frac{1}{\log_{(r+1)} n}$, writing on lines 375–378 that
  $$\mathbb{P}[X_i = 1] \ge u_{\ell_*} = \exp(-d_*(1 - \varepsilon)\log_{(r)}(d_*(1 - \varepsilon)) + \mathcal{O}(d_*)) \ge \frac{1}{n^{1 - \varepsilon / 2}}.$$
- **Mathematical explanation**: Symmetrically to Section 2.1, $(1 - \varepsilon)\log n = \log n - d_*$ shifts the exponent by $+d_*$, whereas equation (2) (`main.tex` line 282) contributes $d \log c$ inside $\mathcal{O}(d_*)$. When $c \in (0, 1)$ is small — concretely $c = e^{-6}$ — the negative linear drift $d \log c = -6d$ dominates $+d_*$, causing $\mathbb{P}[X_i = 1]$ to decay faster than $1 / n$ and forcing $\mathbb{E}[X_*] \to 0$. (In addition, in the second-moment variance bound on lines 387–394, the indicators $X_u, X_v$ depend on the $r$-balls around $u$ and $v$, which are disjoint when $d_G(u, v) > 2r$ rather than $d_G(u, v) > r$; since $\mathbb{E}[|B_G(v_1, 2r)|] = O((\log n)^{2r+1})$ remains sub-exponential in $d_*$, splitting at radius $2r$ preserves the second-moment limit.)
- **Compiling Lean counterexample (under all standing assumptions)**:
  - `Papers.arxiv_2404_06410.tendsto_sparseRandom_powerMaxDegree_ge_unscaled_sub_zero` (and complementary `tendsto_sparseRandom_powerMaxDegree_lt_unscaled_sub_one`) in `Papers/arxiv-2404.06410/UpperBound.lean`: for every fixed integer $r \ge 2$, at $c = e^{-6} > 0$ under $p_n = \min(c / n, 1)$ (`sparseProb`),
    $$\lim_{n \to \infty} \mathbb{P}_{G \sim G(n, p_n)}\!\left(\Delta(G^r) \ge d_*\!\left(1 - \frac{1}{\log_{(r+1)} n}\right)\right) = 0.$$
- **Amended Lean statement**:
  - `Papers.arxiv_2404_06410.tendsto_binomialRandom_powerMaxDegree_gt_quantitative` (and `tendsto_sparseRandom_powerMaxDegree_gt_quantitative`) in `Papers/arxiv-2404.06410/LowerBound.lean`, built on the $2r$-disjointness bound `binomialRandom_real_highPowerDeg_inter_edist_gt_le` (`SphereExploration.lean`) and `tendsto_binomialRandom_powerMaxDegree_gt_of_marginal_ge` (`LowerBound.lean`): replacing the numerator $1$ by `lowerRateConst c r = |log (c / 4)| + 2c + 4r + 4` yields
    $$\lim_{n \to \infty} \mathbb{P}_{G \sim G(n, p_n)}\!\left(\Delta(G^r) > d_*\!\left(1 - \frac{|\log(c / 4)| + 2c + 4r + 4}{\log_{(r+1)} n}\right)\right) = 1$$
    for every $c > 0$ and $r \ge 2$, which implies the fixed-$\varepsilon$ lower bound of Theorem 1 (`tendsto_binomialRandom_powerMaxDegree_ge`) and hence Theorem 1 (`tendsto_binomialRandom_maxDegree_graphPower_asymptotic`) without any additional hypothesis.

## Source & Attribution

- **Title**: *The maximum degree of the $r$th power of a sparse random graph*
- **Author(s)**: Alan Frieze, Aditya Raut
- **Copyright**: Copyright © 2024 Alan Frieze, Aditya Raut (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.06410 (`arXiv:2404.06410v1`, submitted April 9, 2024); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Let $G \sim G(n, p_n)$ be the Erdős–Rényi binomial random graph (`SimpleGraph.binomialRandom (Fin n) (p n)`) with sparse edge probability $p_n = c / n$ for a constant $c > 0$, and let $G^r$ (`G.graphPower r`) denote its $r$th distance power, obtained by connecting all pairs of distinct vertices at graph distance at most $r$. Writing $\log_{(k)}$ for the $k$-fold iterated natural logarithm (`Real.iteratedLog k`), the paper proves that for every fixed integer $r \ge 2$, the maximum degree $\Delta(G^r)$ satisfies
$$\Delta(G_{n,p}^r) \sim \frac{\log n}{\log_{(r+1)} n}$$
with probability tending to $1$ as $n \to \infty$.

Every definition, intermediate analytic and probabilistic lemma, and main theorem in `arXiv:2404.06410v1` is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without external `megatheorem` axioms or open-conjecture hypotheses. All paper-specific declarations reside inside `namespace Papers.arxiv_2404_06410`.

## Main Formalized Results

- **Main Theorem (Theorem 1, `main.tex` lines 234–236)**:
  - `tendsto_binomialRandom_maxDegree_graphPower_asymptotic` and `tendsto_sparseRandom_maxDegree_graphPower_asymptotic` (`MainTheorem.lean`): for any $c > 0$, integer $r \ge 2$, $\varepsilon > 0$, and schedule $p : \mathbb{N} \to [0, 1]$ with $p_n = c / n$ eventually (or canonically `sparseProb c hc.le n = min (c / n) 1`),
    $$\lim_{n \to \infty} \mathbb{P}_{G \sim G(n, p_n)}\!\left(\left|\frac{\Delta(G^r)}{(\log n) / \log_{(r+1)} n} - 1\right| \le \varepsilon\right) = 1,$$
    stated directly on `SimpleGraph.maxDegree`, `SimpleGraph.graphPower`, `Real.log`, and `Real.iteratedLog`.
  - `tendsto_binomialRandom_powerMaxDegree_sandwich` and `tendsto_sparseRandom_powerMaxDegree_sandwich` (`MainTheorem.lean`): equivalent two-sided $(1 \pm \varepsilon) d_*$ sandwich formulation.
  - `tendsto_binomialRandom_powerMaxDegree_quantitative` and `tendsto_sparseRandom_abs_div_targetDegree_sub_one_le_quantitative` (`MainTheorem.lean`): explicit quantitative concentration rate $\left|\Delta(G^r) / d_* - 1\right| \le K(c, r) / \log_{(r+1)} n$ with high probability, where `rateConst c r = max (upperRateConst c) (lowerRateConst c r)`.
- **Relative-Entropy Variational Bound (Lemma 2, `main.tex` lines 285–321)**:
  - `layerEntropy_ge_mul_iteratedLog_sub` and `layerEntropyEReal_ge_mul_iteratedLog_sub` (`IteratedLogEstimates.lean`): for every valid sphere-size profile $(\ell_1, \dots, \ell_r) \in \mathbb{N}^r$ with $\ell_0 = 1$ and $\sum_{i=1}^r \ell_i = d$ (and unrestricted over `EReal` with conventions $0 \log(0/0) = 0$ and $\ell \log(\ell/0) = +\infty$ for $\ell > 0$),
    $$\sum_{i=1}^r \ell_i \log\frac{\ell_i}{\ell_{i-1}} \ge d \log_{(r)} d - 2d.$$
  - `witnessProfile` and `layerEntropy_witnessProfile_le` (`IteratedLogEstimates.lean`): constructive integer profile $(\ell_1^*, \dots, \ell_r^*)$ matching the lower bound up to $+4rd$.
- **Iterated-Logarithm Perturbation Bounds (Lemma 3 and Corollary 4, `main.tex` lines 329–353)**:
  - `iteratedLog_sub_ge` and `iteratedLog_div_ge` (`IteratedLogEstimates.lean`): quantitative lower bounds on $\log_{(s)}(a - b)$ and $\log_{(s)}(a / b)$.
- **Exact Finite-$n$ Breadth-First Sphere Law and Tail Estimates (`main.tex` lines 241–283, 355–399)**:
  - `binomialRandom_real_forall_sphereSize_eq` (`SphereExploration.lean`): exact finite-$n$ multinomial/binomial formula for $\mathbb{P}(|N_t(v)| = \ell_t \ \forall t \in \{1, \dots, r\})$.
  - `binomialRandom_real_ncard_neighborSet_graphPower_eq_le_exp_iteratedLog` and `binomialRandom_real_powerMaxDegree_ge_le_sum` (`UpperBound.lean`): finite-$n$ single-vertex and union-bound upper tail estimates.
  - `binomialRandom_real_highPowerDeg_inter_edist_gt_le` (`SphereExploration.lean`) and `tendsto_binomialRandom_powerMaxDegree_gt_of_marginal_ge` (`LowerBound.lean`): exploration-ball independence for $d_G(u, v) > 2r$ and Paley–Zygmund second-moment engine truncated on $\Delta(G_{n,p})$ concentration.

## Section-to-Module Mapping

| Preprint section (`main.tex`) | Lean module | Principal declarations |
|:--- |:--- |:--- |
| Section 1, Theorem 1 (lines 226–240) | `Papers/arxiv-2404.06410/MainTheorem.lean` | `tendsto_binomialRandom_maxDegree_graphPower_asymptotic`, `tendsto_sparseRandom_maxDegree_graphPower_asymptotic`, `tendsto_sparseRandom_powerMaxDegree_sandwich`, `sparseRandom_intended_domain_witness`, `powerMaxDegree_pathGraph4_two` |
| Section 2 preamble, Equations (1)–(2) (lines 241–284) | `Papers/arxiv-2404.06410/SphereExploration.lean`, `Papers/arxiv-2404.06410/IteratedLogEstimates.lean` | `sparseProb`, `powerMaxDegree`, `sphereSize`, `binomialRandom_real_forall_sphereSize_eq`, `layerTerm`, `abs_log_layerTerm_sub_le` |
| Section 2, Lemma 2 (lines 285–326) | `Papers/arxiv-2404.06410/IteratedLogEstimates.lean` | `targetDegree`, `layerEntropy_ge_mul_iteratedLog_sub`, `layerEntropyEReal_ge_mul_iteratedLog_sub`, `witnessProfile`, `layerEntropy_witnessProfile_le` |
| Section 2.1, Lemma 3, Corollary 4, upper bound (lines 327–370) | `Papers/arxiv-2404.06410/IteratedLogEstimates.lean`, `Papers/arxiv-2404.06410/UpperBound.lean` | `iteratedLog_sub_ge`, `iteratedLog_div_ge`, `upperRateConst`, `tendsto_binomialRandom_powerMaxDegree_le_quantitative`, `tendsto_binomialRandom_powerMaxDegree_le` |
| Section 2.2, second-moment lower bound (lines 371–399) | `Papers/arxiv-2404.06410/SphereExploration.lean`, `Papers/arxiv-2404.06410/LowerBound.lean` | `binomialRandom_real_highPowerDeg_inter_edist_gt_le`, `tendsto_binomialRandom_powerMaxDegree_gt_of_marginal_ge`, `lowerRateConst`, `tendsto_binomialRandom_powerMaxDegree_gt_quantitative`, `tendsto_binomialRandom_powerMaxDegree_ge` |
