# Adversarially-Robust Inference on Trees via Belief Propagation (`arXiv:2404.00768v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Samuel B. Hopkins and Anqi Li, *"Adversarially-Robust Inference on Trees via Belief Propagation"*, [`arXiv:2404.00768v1`](https://arxiv.org/abs/2404.00768).

All results in this formalization are verified with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external `megatheorem` axioms. Three mathematical discrepancies in the compiled source (`\label{lem:var-majority}`, and `\label{thm:semi-random-info}`) are accompanied by formal counterexamples and verified repairs in [Formalization Notes](#formalization-notes).

## Formalization Notes

This note documents mathematical discrepancies observed in the compiled source `main.tex` (`arXiv:2404.00768v1`) during Lean 4 formalization, together with machine-checked counterexamples and verified repairs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Conditional variance of the descendant spin sum (`\label{lem:var-majority}`, `main.tex:967-970`, `arXiv:2404.00768v1`)**
   - **Compiled statement:** States
     $$\mathrm{Var}\!\left[\sum_{i=1}^{d^r} \sigma_{u_i} \,\middle|\, \sigma_u = +1\right] = (1 - \varepsilon)^2 d^r \frac{(\varepsilon^2 d)^r - 1}{\varepsilon^2 d - 1}.$$
   - **Counterexample (`Papers.arxiv_2404_00768.errata_lem_var_majority`):** At $d = 8$, $\varepsilon = 1/2$, $r = 1$ (satisfying $\varepsilon^2 d = 2 > 1$), the actual variance of the sum of $8$ i.i.d. $\{\pm 1\}$-valued spins with conditional mean $\varepsilon = 1/2$ is $8 \cdot (1 - \varepsilon^2) = 6$, whereas the compiled formula $(1 - \varepsilon)^2 d^r \frac{(\varepsilon^2 d)^r - 1}{\varepsilon^2 d - 1}$ evaluates to $(1/2)^2 \cdot 8 \cdot 1 = 2 \neq 6$.
   - **Repair (`Papers.arxiv_2404_00768.var_leafSpinSum_cond_true`, `Papers.arxiv_2404_00768.var_subtree_leafSpinSum_cond_true`, and `ProbabilityTheory.variance_leafSpinSum_cond_true`):** The exact conditional variance for $\varepsilon \in [-1, 1]$ and $\varepsilon^2 d \neq 1$ is $(1 - \varepsilon^2) d^r \frac{(\varepsilon^2 d)^r - 1}{\varepsilon^2 d - 1}$.

2. **Information-theoretic threshold for $\rho$-semirandom adversaries (`\label{thm:semi-random-info}`, `main.tex:1940-1943`, proof `main.tex:1944-1948`, `arXiv:2404.00768v1`)**
   - **Compiled statement:** Claims that for every $d$ and $\varepsilon$ (under the standing regime $\varepsilon \in (0, 1)$ of Section 1), a $\left(\frac{4\varepsilon}{1 + 2\varepsilon}\right)$-semirandom adversary drives the root-$+1$ vs. corrupted root-$-1$ total variation distance below $\exp(-\Omega(t))$.
   - **Counterexample (`Papers.arxiv_2404_00768.errata_semiRandom_threshold_exceeds_one`):** Section 1 (`main.tex:278`) defines the binary symmetric channel with agreement probability $\frac{1+\varepsilon}{2}$ and flip probability $\frac{1-\varepsilon}{2}$, whereas the Section 5 proof (`main.tex:1897, 1915, 1930`) uses $\frac{1}{2} \pm \varepsilon$. Consequently, for any $\varepsilon \in (1/2, 1)$ (for instance $\varepsilon = 3/4$), $\frac{4\varepsilon}{1+2\varepsilon} = \frac{6}{5} > 1$, which is not a valid coin-flip probability (so `coinFlipBitPMF` clamps to `1`, making every leaf coin heads).
   - **Repair (`Papers.arxiv_2404_00768.thm_semi_random_info_exact` and `Papers.arxiv_2404_00768.thm_semi_random_info`):** Under the Section 1 channel $\frac{1 \pm \varepsilon}{2}$, the exact top-down tree marking coupling parameter is $\frac{2\varepsilon}{1+\varepsilon} \in (0, 1)$ for all $\varepsilon \in (0, 1)$ (`thm_semi_random_info_exact`). For $\varepsilon \in (0, 1/2]$, independent coin subsampling from $\frac{4\varepsilon}{1+2\varepsilon} \in (0, 1]$ down to $\frac{2\varepsilon}{1+\varepsilon}$ yields the compiled threshold (`thm_semi_random_info`).

3. **Truncated upper-envelope hypothesis in large-$\varepsilon$ contraction (`\label{lem:contract-unif-large}`, `main.tex:1406-1409, 1433-1438`, proof `main.tex:1461-1465`, `arXiv:2404.00768v1`)**
   - **Compiled statement:** Defines truncated extremal variables $Y_{ui,r} = \max\{-1, X_{ui,r} - |X_{ui,r} - Z_{ui,r}|\}$ (`truncLow`) and $Y'_{ui,r} = \min\{1, X_{ui,r} + |X_{ui,r} - Z_{ui,r}|\}$ (`truncHigh`), states for $r \ge 0$ and $\xi := \mathbb{E}[\max_{\mathsf{adversary}} |Y_{ui,r} - X_{ui,r}| \mid \sigma_{ui} = +1] \le \frac{(1-\varepsilon)\nu(\varepsilon,\varepsilon^*)}{d}$ that the $\sqrt{(1-\varepsilon x)/(1+\varepsilon x)}$ product deviation is at most $\xi / 100$, and asserts *"Furthermore, the above holds with $Y'_{ui,r}$ replacing $Y_{ui,r}$."*
   - **Counterexample (`Papers.arxiv_2404_00768.errata_lem_contract_unif_large_truncHigh`):** For every $\varepsilon^* \in (0, 1)$, $C > 0$, $\varepsilon \in (\varepsilon^*, 1)$, $d$ with $\varepsilon^2 d > C$ (so $d \ge 1$), and $\rho \in (0, 1]$ (in particular $\rho = \varepsilon/4$), at $r = 0$ we have $X_{ui,0} = +1$ a.s. given $\sigma_{ui} = +1$, so $Y'_{ui,0} = \min\{1, 1 + |1 - Z_{ui,0}|\} = 1 = X_{ui,0}$ a.s. and $\xi' = 0 \le \frac{(1-\varepsilon)\nu(\varepsilon,\varepsilon^*)}{d}$. Under $\sigma_u = +1$, however, the event $\{\forall i,\, \sigma_{ui} = -1 \wedge x_{ui} = 1\}$ has strictly positive probability $\bigl(\frac{1-\varepsilon}{2}\rho\bigr)^d > 0$ on which flipping all children gives $Y'_{ui,0} = +1 \neq -1 = X_{ui,0}$ and product deviation $\bigl(\frac{1+\varepsilon}{1-\varepsilon}\bigr)^{d/2} - \bigl(\frac{1-\varepsilon}{1+\varepsilon}\bigr)^{d/2} > 0$, contradicting $\text{LHS} \le \xi'/100 = 0$. (Truncation at $\pm 1$ breaks the spin-flip symmetry assumed in `main.tex:1463-1465`.)
   - **Repair (`Papers.arxiv_2404_00768.lem_contract_unif_large` and `Papers.arxiv_2404_00768.lem_contract_unif_large_subtree`):** Replacing the truncated deviation in $\xi$ by the spin-flip-invariant untruncated child error $\xi := \mathbb{E}[\max_{\mathsf{adversary}} |X_{ui,r} - Z_{ui,r}| \mid \sigma_{ui} = +1] = \mathbb{E}[\max_{\mathsf{adversary}} |X_{ui,r} - Z_{ui,r}|]$ yields both the $Y_{ui,r}$ (`truncLow`) and $Y'_{ui,r}$ (`truncHigh`) contraction bounds with factor $1/100$ for all $r \ge 0$ and drives `lem_contract_large` and `thm_const_corrupt`.

## Source & Attribution

- **Title**: *Adversarially-Robust Inference on Trees via Belief Propagation*
- **Author(s)**: Samuel B. Hopkins, Anqi Li
- **Copyright**: Copyright © 2024 Samuel B. Hopkins, Anqi Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.00768 (`arXiv:2404.00768v1`); arXiv cs.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- **Shared Tree-Broadcasting Foundation (`PaperLib/Probability/GraphicalModel/TreeBroadcasting.lean`)**:
  - Clean and noisy Ising broadcast processes on regular trees (`ProbabilityTheory.treeBroadcastPMF`, `treeBroadcastMeasure`, `rootLeafBroadcastMeasure`, `noisyRootLeafBroadcastMeasure`, `jointCleanNoisyBroadcastMeasure`), subtree Markov projections (`subtreeLeaves`, `childLeafSlice`), exact belief propagation (`bpStep`, `bpFromLeaves`, `bpBelief`, `noisyBpBelief`), Bayes posterior exactness, Nishimori identity, Bayes-MAP sign optimality, and exact conditional leaf-spin-sum mean & variance.
- **Root Umbrella (`Papers/arxiv_2404_00768.lean`)**:
  - Exports all modules below in `namespace Papers.arxiv_2404_00768`.
- **`Papers/arxiv_2404_00768/AnalyticBounds.lean`**:
  - Elementary calculus, Taylor, and finite-product bounds (`\label{claim:small-1}`, and the deterministic core of `\label{lem:term-der}`).
- **`Papers/arxiv_2404_00768/Defs.lean`**:
  - Broadcast tree leaf vectors `LeafVec d t`, i.i.d. coin-flip laws, joint tree-coin measures, all adversary and misspecification definitions (`IsSemirandomAdversary`, `IsDetSemirandomAdversary`, `expectedAdvMax`, `SolvesMisspecifiedInference`, `IsSpreadAdversary`, `IsCFlipAdversary`, `IsFractionAdversary`), and subtree BP variables (`subtreeBelief`, `truncLow`, `truncHigh`, `untruncLow`, `untruncHigh`).
- **`Papers/arxiv_2404_00768/SmallEps.lean`**:
  - Section 3.1 small-$\varepsilon$ analysis: conditional majority variance (`var_leafSpinSum_cond_true`, `errata_lem_var_majority`), MNS lower bound, height-1 base case, inductive contraction engine, and `\label{lem:small-eps}`.
- **`Papers/arxiv_2404_00768/NoisyBP.lean`**:
  - Noisy belief propagation estimator `noisyBpAlg`, expected bias `expectedNoisyBpBelief`, Bayes likelihood-ratio stability under $c$ leaf flips, conditional second-moment lower bounds, and small-$\varepsilon$ noisy-BP $L^2$ telescoping contraction.
- **`Papers/arxiv_2404_00768/CFlip.lean`**:
  - Large-$\varepsilon$ clean concentration, noisy-BP $L^1$ contraction, and `\label{thm:c-flip}` (`exists_noisyBp_cFlip_expected_error_le`, `thm_c_flip`).
- **`Papers/arxiv_2404_00768/LargeEps.lean`**:
  - Section 3.2 large-$\varepsilon$ analysis: `\label{lem:term-der}` (`lem_term_der_sharp`, `lem_term_der`), child-independent large-$\varepsilon$ contraction (`bpSqrtRatio_prod_contract_large_of_child_bound`), `\label{lem:contract-unif-large}` (`lem_contract_unif_large`, `lem_contract_unif_large_subtree`, `errata_lem_contract_unif_large_truncHigh`), all-$\varepsilon$ contraction (`expectedAdvMax_bpBelief_le_of_log_div`), and the main theorem `\label{thm:const-corrupt}` (`thm_const_corrupt`).
- **`Papers/arxiv_2404_00768/Misspecification.lean`**:
  - Subset-mask TV convexity (`solvesMisspecifiedInference_of_maskAdvTvError_le`), Bernoulli Markov + point-mass cardinality lower bound, and `\label{cor:intro-misspecification}` (`cor_intro_misspecification`, `cor_intro_misspecification_of_semirandom`).
- **`Papers/arxiv_2404_00768/SpreadAdversary.lean`**:
  - Section 4 hybrid noisy-BP + BP algorithm (`spreadBpBelief`, `spreadBpAlg`; Figure 1 `tree.png`), and `\label{thm:well-spread}`.
- **`Papers/arxiv_2404_00768/LowerBounds.lean`**:
  - Section 5 information-theoretic lower bounds: top-down marking coupling, `\label{thm:semi-random-info}` (repaired `thm_semi_random_info_exact` across $\varepsilon \in (0, 1)$, subsampled `thm_semi_random_info` on $\varepsilon \in (0, 1/2]$, and `errata_semiRandom_threshold_exceeds_one`).
- **`Papers/arxiv_2404_00768/Witnesses.lean`**:
  - Concrete non-identity adversary witnesses, `SolvesMisspecifiedInference` instantiation, and joint-hypothesis non-vacuity checks across all main theorems.

## Source Correspondence

| Source Item (`main.tex`) | Lean 4 Declaration(s) (`Papers.arxiv_2404_00768.*`) |
| --- | --- |
| Broadcast tree model (`275-280`) | `ProbabilityTheory.treeBroadcastPMF`, `rootLeafBroadcastMeasure`, `LeafVec` |
| `\label{thm:lower-bound-intro}` (`310-316`) | `thm_lower_bound_intro` |
| $\rho$-semirandom adversary (`337-341`) | `SemirandomAdmissible`, `IsSemirandomAdversary`, `IsDetSemirandomAdversary` |
| `\label{thm:const-corrupt}` (`354-361`) | `thm_const_corrupt` |
| `\label{def:intro-S-robust}` (`395-401`) | `SolvesMisspecifiedInference` |
| `\label{cor:intro-misspecification}` (`417-420`, `1957-1988`) | `cor_intro_misspecification`, `cor_intro_misspecification_of_semirandom` |
| $\mathbb{E}\max_{\mathsf{adversary}}$ (`643-649`) | `advMax`, `expectedAdvMax` |
| `\label{lem:small-eps}` (`667-673`) | `lem_small_eps`, `lem_small_eps_explicit`, `lem_small_eps_of_log_div`, `lem_small_eps_of_lt_two` |
| Subtree restriction $x_u$ (`678-680`) | `subtreeLeaves`, `childLeafSlice`, `subtreeBelief` |
| `\label{lem:contract-small}` (`738-741`) | `lem_contract_small`, `lem_contract_small_subtree` |
| `\label{claim:small-1}` (`755-758`, `2008-2012`) | `abs_inv_one_add_sub_le_rpow`, `abs_two_div_one_add_sub_le_sqrt` |
| `\label{lem:contract-induct}` (`793-797`) | `lem_contract_induct`, `lem_contract_induct_subtree`, `bpSqrtRatio_prod_contract_small_of_child_bound` |
| `\label{claim:small-3}` (`956-958`, `2020-2028`) | `exists_bpSqrtRatio_quadratic_upper`, `bpSqrtRatio_one_le_quadratic` |
| `\label{claim:small-4}` (`960-963`, `2030-2034`) | `exists_deriv_bpSqrtRatio_shift_le`, `abs_bpSqrtRatio_sub_le_small` |
| `\label{lem:var-majority}` (`967-970`) | `var_leafSpinSum_cond_true`, `var_subtree_leafSpinSum_cond_true`, `errata_lem_var_majority` (see `## Formalization Notes`) |
| `\label{lem:36}` (`974-995`) | `integral_bpBelief_cond_true_ge_sharp`, `integral_bpBelief_cond_true_ge_seven_eighths` |
| `\label{lem:contract-large}` (`1388-1392`) | `lem_contract_large` |
| `\label{lem:term-der}` (`1398-1402`, `2110-2144`) | `lem_term_der_sharp`, `lem_term_der`, `bpSqrtRatio_large_eps_term_le` |
| `\label{lem:contract-unif-large}` (`1433-1438`) | `lem_contract_unif_large`, `lem_contract_unif_large_subtree`, `bpSqrtRatio_prod_contract_large_of_child_bound`, `errata_lem_contract_unif_large_truncHigh` (see `## Formalization Notes`) |
| $(c,k)$-spread adversary (`1692-1694`) | `SpreadAdmissible`, `IsSpreadAdversary` |
| `\label{thm:well-spread}` (`1696-1700`, `1850-1857`) | `thm_well_spread`, `spreadBpBelief`, `spreadBpAlg` |
| $c$-flip adversary (`1705-1707`) | `IsCFlipAdversary` |
| `\label{thm:c-flip}` (`1709-1712`, `1746-1822`) | `thm_c_flip`, `exists_noisyBp_cFlip_expected_error_le` |
| `\label{lem:contract-small-spread}` (`1845-1848`) | `lem_contract_small_spread`, `lem_contract_small_spread_nu`, `lem_contract_small_spread_subtree` |
| $\rho$-fraction adversary (`1868-1870`) | `IsFractionAdversary` |
| `\label{thm:non-spread}` (`1872-1881`) | `thm_non_spread` |
| `\label{thm:semi-random-info}` (`1940-1948`) | `thm_semi_random_info_exact`, `thm_semi_random_info`, `errata_semiRandom_threshold_exceeds_one` (see `## Formalization Notes`) |

### Parameter Dependencies and Proof Notes

- **Depth threshold $t_0$ in `\label{lem:small-eps}` and `\label{lem:contract-large}`**: Under factor-$1/2$ contraction per level, `t_0` satisfies `(t_0 : ℝ) ≤ max 0 (2 * Real.log (1 / δ) + 4)` (or `2 * Real.log (1 / δ) + 4` when `δ < 2`), which also covers `δ ≥ e^2` where `\label{eq:parameter-bounds}` omits a zero floor.
- **Subtree height $k$ in `\label{lem:contract-small-spread}` and `\label{thm:well-spread}`**: The noisy-BP primitive `\label{thm:c-flip}` requires subtree depth $k \ge \log(K(c)\,\delta'^{-1})$ with $\delta' = \min(\varepsilon/10, (1-\varepsilon)\nu/(10d))$, so `k` depends on $(c, d, \varepsilon)$ rather than $c$ alone as abbreviated in `\label{eq:parameter-bounds-1}`.
- **Intermediate exponent in `\label{lem:term-der}` (`main.tex:2129-2135`)**: The formal proof establishes the sharp deterministic bound `bpSqrtRatio_large_eps_term_le` using $\eta^{1/8}$ and $\lambda_* = 1 - 5\varepsilon_*^2 / 24 < 1$, yielding the stated contraction factor `1 / 100` in `bpSqrtRatio_prod_contract_large_of_child_bound`.
- **Source-discrepancy repairs**: See [Formalization Notes](#formalization-notes) for `\label{lem:var-majority}` (`(1-\varepsilon^2)` vs. `(1-\varepsilon)^2`), `\label{lem:contract-unif-large}` (untruncated $|X_{ui,r} - Z_{ui,r}|$ vs. truncated $|Y'_{ui,r} - X_{ui,r}|$ in $\xi$), and `\label{thm:semi-random-info}` ($\frac{2\varepsilon}{1+\varepsilon}$ across $\varepsilon \in (0, 1)$ vs. $\frac{4\varepsilon}{1+2\varepsilon}$ on $\varepsilon \in (0, 1/2]$).
