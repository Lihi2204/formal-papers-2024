# Privacy-Utility Tradeoff Based on $\alpha$-lift (`arXiv:2406.06990v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the discrete privacy-utility tradeoff framework for $\alpha$-lift and mutual information from Mohammad Amin Zarrabian and Parastoo Sadeghi, *Privacy-Utility Tradeoff Based on $\alpha$-lift* (`arXiv:2406.06990v2`, compiled source `V2.tex`).

## Formalization Notes

All line numbers refer to the compiled source `V2.tex` (`arXiv:2406.06990v2`).

### 1. Equality Claim for Optimal Posteriors (`V2.tex`, Section 3, line 318)

- **Source location**: `V2.tex`, line 318 (Section 3, following Equations (19)–(20)):
  *"Thus, the optimal solution for (19) occurs when $\ell_{\alpha}(\mathbf{P}_{S|Y=y}\|\mathbf{P}_S)=\mathrm{e}^{\varepsilon}$."*
- **Note**: Without additional hypotheses, an optimal $(\varepsilon, \alpha)$-lift private mechanism need not satisfy $\ell_\alpha(P_{S|Y=y} \Vert P_S) = e^\varepsilon$ for all active outputs $y$, in two distinct regimes:
  1. **Intermediate budget regime ($0 < \varepsilon < \varepsilon_\alpha^{\max}$)**: Even when $\varepsilon < \varepsilon_\alpha^{\max}$, an asymmetric prior can have an input symbol $x \in \mathcal{X}$ with $\ell_\alpha(P_{S|X=x} \Vert P_S) < e^\varepsilon$, making the simplex vertex $\delta_x$ an extreme point of $\mathcal{F}_\alpha^\varepsilon$ that does not lie on the boundary $\ell_\alpha(P_{S|X}\mathbf{V} \Vert P_S) = e^\varepsilon$. When $P_X$ cannot be expressed as a convex combination of posteriors all satisfying $\ell_\alpha = e^\varepsilon$, **every** feasible mechanism (including optimal mechanisms) has at least one active output with $\ell_\alpha(P_{S|Y=y} \Vert P_S) < e^\varepsilon$.
  2. **Large budget regime ($\varepsilon > \varepsilon_\alpha^{\max}$)**: By Proposition 2 (`V2.tex`, line 241), every mechanism satisfies $\ell_\alpha(P_{S|Y=y} \Vert P_S) \le e^{\varepsilon_\alpha^{\max}} < e^\varepsilon$ for all active $y$, while the noiseless channel is optimal.
- **Verified Lean counterexamples**:
  - `Papers.arxiv_2406_06990.erratum_V2_318_counterexample` (`ExamplesAndErrata.lean`): exhibits an explicit asymmetric correlated full-support distribution `exPSX : PMF (Fin 2 × Fin 2)` with matrix $[[1/4, 1/4], [1/8, 3/8]]$, $P_{SX} \ne P_S P_X^T$, $\alpha = 2$, and privacy budget $\varepsilon = \log(103/100)$ satisfying $0 < \varepsilon < \varepsilon_2^{\max} = \log\sqrt{10/9}$, proves existence of an optimal finite $(\varepsilon, 2)$-lift private mechanism, and proves that **every** $(\varepsilon, 2)$-lift private mechanism has an active output $y$ with $\ell_2(P_{S|Y=y} \Vert P_S) < e^\varepsilon$.
  - `Papers.arxiv_2406_06990.erratum_V2_318_large_eps` (`ExamplesAndErrata.lean`): proves strict inequality `< Real.exp ε` for every mechanism and active output whenever $\varepsilon > \varepsilon_\alpha^{\max}$.
- **Formalization**:
  - `Papers.arxiv_2406_06990.extremePoints_alphaLiftFeasibleSet_subset` (`Optimization.lean`) and `Papers.arxiv_2406_06990.erratum_V2_318_sharp_repair` (`ExamplesAndErrata.lean`): every extreme point $\mathbf{V} \in \mathrm{ext}(\mathcal{F}_\alpha^\varepsilon)$ satisfies the sharp dichotomy $\ell_\alpha(P_{S|X}\mathbf{V} \Vert P_S) = e^\varepsilon$ ($\mathbf{V} \in \mathcal{E}_\alpha^\varepsilon$) or $\mathbf{V} = \delta_x$ for some $x \in \mathcal{X}$, and there always exists an optimal finite mechanism with at most $|\mathcal{X}| + 1$ outputs whose active posteriors lie in $\mathrm{ext}(\mathcal{F}_\alpha^\varepsilon)$.
  - `Papers.arxiv_2406_06990.extremePoints_alphaLiftFeasibleSet_eq_extremal` (`Optimization.lean`): under the sufficient hypothesis $\forall x \in \mathcal{X},\; e^\varepsilon < \ell_\alpha(P_{S|X=x} \Vert P_S)$, every extreme point of $\mathcal{F}_\alpha^\varepsilon$ satisfies $\ell_\alpha(P_{S|X}\mathbf{V} \Vert P_S) = e^\varepsilon$, giving $\mathrm{ext}(\mathcal{F}_\alpha^\varepsilon) = \mathcal{E}_\alpha^\varepsilon$.

### 2. Equality Step in Proposition 2's Proof (`V2.tex`, Section 2, line 251)

- **Source location**: `V2.tex`, lines 244–255 (proof of Proposition 2, specifically Equation (8) at line 251).
- **Formalization note**: Line 244 begins *"For all privacy mechanisms, we have"* and chains Equations (6)–(8) with an equality `=` at line 251:
  $$\max_{y \in \mathcal{Y}} \left(\sum_{x \in \mathcal{X}} P_{X|Y=y}(x) \sum_{s \in \mathcal{S}} P_S(s) l^\alpha(s, x)\right)^{1/\alpha} = \max_{x \in \mathcal{X}} \left(\sum_{s \in \mathcal{S}} P_S(s) l^\alpha(s, x)\right)^{1/\alpha}.$$
  For an arbitrary privacy mechanism, the convex average over $x$ distributed as $P_{X|Y=y}$ is bounded above by (`≤`), rather than equal to (`=`), the maximum over $x \in \mathcal{X}$. The equality holds when the mechanism puts unit conditional mass on a maximizing $x$ (e.g. the noiseless identity channel `PMF.pure`), not for general mechanisms. Note that the proposition statement itself (`V2.tex`, line 241) remains valid as stated.
- **Verified Lean counterexample**:
  - `Papers.arxiv_2406_06990.erratum_V2_251_counterexample` (`ExamplesAndErrata.lean`): for the constant zero-leakage mechanism `exMConst : Fin 2 → PMF Unit` on the full-support correlated source `exPSX` at $\alpha = 2$, both $\ell_2(P_{S|Y=()} \Vert P_S) = 1$ and the left-hand side of Equation (8) equal $\sqrt{16/15} < \sqrt{10/9} = e^{\varepsilon_2^{\max}}$.
- **Formalization**:
  - `Papers.arxiv_2406_06990.alphaLift_condSGivenY_le_exp_epsMax`, `Papers.arxiv_2406_06990.exists_condSGivenY_pure_eq_exp_epsMax` (`ConvexityAndBound.lean`), and `Papers.arxiv_2406_06990.erratum_V2_251_sharp_repair` (`ExamplesAndErrata.lean`): replacing `=` with `≤` at line 251 establishes the universal upper bound for every mechanism, while the noiseless channel `PMF.pure` attains equality at a maximizing input symbol.

## Source & Attribution

- **Title**: *Privacy-Utility Tradeoff Based on $\alpha$-lift*
- **Author(s)**: Mohammad Amin Zarrabian, Parastoo Sadeghi
- **Copyright**: Copyright © 2024 Mohammad Amin Zarrabian, Parastoo Sadeghi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.06990 (`arXiv:2406.06990v2`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2406_06990` and are verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero extra axioms and zero `sorry`.

- **Formalized results (`V2.tex`, compiled lines 1–420)**:
  - **System model (`V2.tex`, Sections 1.1 & 2, lines 172–190)**: finite alphabets, joint distribution $P_{SX}$, marginals $P_S$ and $P_X$, conditional channel $P_{S|X}$, Markov chain $P_{SXY}(s, x, y) = P_{SX}(s, x) M(y \mid x)$, conditional independence $S \perp Y \mid X$, vanishing conditional mutual information $I(S; Y \mid X) = 0$, and $P_{S|Y=y} = P_{S|X} P_{X|Y=y}$.
  - **Lift and $\alpha$-lift (`V2.tex`, Section 2, lines 191–215)**: information density $i(s, y)$, lift ratio $l(s, y)$, $\alpha$-lift $\ell_\alpha(q \Vert p_S)$ for $\alpha \in (1, \infty]$ (Definition 1), Rényi divergence relation $D_\alpha(q \Vert p_S) = \frac{\alpha}{\alpha - 1} \log \ell_\alpha(q \Vert p_S)$ and monotonicity / $\alpha \to \infty$ convergence (Remark 1), and max-lift / LIP / $S = X$ PML specializations at $\alpha = \infty$ (Remark 2).
  - **Convexity, privacy definition, and worst-case bound (`V2.tex`, Section 2, lines 216–255, & Section 3, line 317)**: Minkowski $L^\alpha(P_S)$-norm convexity w.r.t. lift vectors and posterior vectors $P_{X|Y=y}$ (Proposition 1), $(\varepsilon, \alpha)$-lift privacy (Definition 2), and the universal upper bound $\varepsilon_\alpha^{\max} = \log \max_x \ell_\alpha(P_{S|X=x} \Vert P_S)$ with noiseless attainment (Proposition 2).
  - **Forward–backward correspondence and $\alpha = \infty$ optimization (`V2.tex`, Section 2, Equations (9)–(18), lines 257–302)**: forward/backward mechanism inversion, natural-log mutual information conditional-entropy formula, max-lift polytope $\Pi_\varepsilon$ vertex representation, Pool LP optimality via Dantzig–Wolfe duality, mechanism reconstruction (Steps 1–3), and global $\alpha = \infty$ PUT optimality.
  - **General $\alpha \in (1, \infty]$ optimization (`V2.tex`, Section 3, Equations (19)–(21), lines 306–330)**: compactness and convexity of $\mathcal{F}_\alpha^\varepsilon$, Equation (21) ordering, sharp extreme-point dichotomy ($\mathbf{V} \in \mathcal{E}_\alpha^\varepsilon$ or $\mathbf{V} = \delta_x$), finite-support optimal mechanism attainment (`0 < k ≤ |\mathcal{X}| + 1`), monotonicity in $\alpha$ decreasing and $\varepsilon$ increasing, and the $\varepsilon \ge \varepsilon_\alpha^{\max}$ noiseless collapse to $I(X; Y) = H(X)$ (`V2.tex`, line 410).
  - **Algorithm 1 (`V2.tex`, Section 3.1, lines 332–389)**: interpolated grids $\mathcal{B}'_k$, extreme-point filtering in $[(1 - \delta)e^{\varepsilon_j}, e^{\varepsilon_j}]$, dynamic-programming pool recursion, $(\varepsilon_j, \alpha_i)$-lift privacy, dominance over the global $\alpha = \infty$ PUT optimum at $\varepsilon_j$, and tradeoff monotonicity in $(\alpha_i, \varepsilon_j)$.
  - **Concrete non-degenerate witness & verified source discrepancies**: an explicit asymmetric correlated $2 \times 2$ full-support source (`exPSX`) executing Algorithm 1 and disproving two unguarded equality statements (`V2.tex` lines 251 and 318), paired with their adjusted formulations.
- **Outside formalized scope**: The empirical Monte Carlo experiments in Section 4 averaging over 100 randomly sampled $(|\mathcal{S}| = 6, |\mathcal{X}| = 10)$ distributions (`V2.tex`, lines 393–415 and empirical plots `figure1.tex`–`figure4.tex`), the unincluded draft `cover.tex`, and the remark in footnote 1 mentioning general sub-convex utility functions other than mutual information.

## Module Map

- [Papers/arxiv_2406_06990.lean](Papers/arxiv_2406_06990/): Top-level module re-exporting the formalization.
- [SystemModel.lean](Papers/arxiv_2406_06990/SystemModel.lean): Marginals, $P_{S|X}$, Markov joint law $P_{SXY}$, conditional independence, and $P_{S|Y=y} = P_{S|X} P_{X|Y=y}$.
- [Defs.lean](Papers/arxiv_2406_06990/Defs.lean): Information density, lift, $\alpha$-lift (Definition 1), Rényi divergence bridge and monotonicity (Remark 1), and max-lift/PML (Remark 2).
- [ConvexityAndBound.lean](Papers/arxiv_2406_06990/ConvexityAndBound.lean): $L^\alpha(P_S)$ convexity (Proposition 1), $(\varepsilon, \alpha)$-lift privacy (Definition 2), and $\varepsilon_\alpha^{\max}$ (Proposition 2).
- [ChannelBijection.lean](Papers/arxiv_2406_06990/ChannelBijection.lean): Forward/backward channel bijection, conditional-entropy representation of `InformationTheory.channelMutualInfoNat`, and vector entropy concavity.
- [MaxLiftLP.lean](Papers/arxiv_2406_06990/MaxLiftLP.lean): Max-lift polytope $\Pi_\varepsilon$, Pool LP, Steps 1–3 synthesis, and global $\alpha = \infty$ optimality.
- [Optimization.lean](Papers/arxiv_2406_06990/Optimization.lean): $\alpha \in (1, \infty]$ optimization geometry, extreme-point dichotomy, Minkowski–Carathéodory optimal attainment, and tradeoff monotonicity.
- [Algorithm.lean](Papers/arxiv_2406_06990/Algorithm.lean): Algorithm 1 multi-grid DP construction, privacy invariant, $\alpha = \infty$ dominance, and tradeoff monotonicity.
- [ExamplesAndErrata.lean](Papers/arxiv_2406_06990/ExamplesAndErrata.lean): Correlated $2 \times 2$ full-support witness, finite Algorithm 1 execution, and counterexamples/repairs for `V2.tex` lines 318 and 251.
- `## Formalization Notes`: Verified source statement discrepancies and adjusted formulations.
