# `Papers/arxiv-2410.01863`: Convergence of Distributions on Paths

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Samy Abbes, *Convergence of distributions on paths* (`arXiv:2410.01863`),
from `2024-FCT-arxiv.tex`.

## Source & Attribution

- **Title**: *Convergence of distributions on paths*
- **Author(s)**: Samy Abbes
- **Copyright**: Copyright © 2024 Samy Abbes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.01863 (`arXiv:2410.01863v1`); DOI: https://doi.org/10.1007/978-3-031-43587-4_1; In: Fernau, H., Jansen, K. (eds) Fundamentals of Computation Theory. FCT 2023. Lecture Notes in Computer Science, vol 14292. Springer
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Formalizes every mathematical definition, construction, lemma, proposition,
  theorem, corollary, fact, and remark in Sections 2–5 and the Appendix of
  `2024-FCT-arxiv.tex`, together with explicit joint non-vacuity witnesses and counterexamples +
  sharp repairs for four source statement discrepancies (see [Formalization Notes](#formalization-notes)). Example 3.2
  (`2024-FCT-arxiv.tex:403–405`) is a motivating literature remark on braid monoids and Garside
  elements rather than an internal construction.

## Formalization Notes

Four statement discrepancies in `2024-FCT-arxiv.tex` are formally disproved by explicit finite
counterexamples in [`Errata.lean`](Papers/arxiv_2410_01863/Errata.lean) and paired with verified sharp repairs in
[`BlockGrowth.lean`](Papers/arxiv_2410_01863/BlockGrowth.lean), [`ResidualComputation.lean`](Papers/arxiv_2410_01863/ResidualComputation.lean),
and [`DistributionConvergence.lean`](Papers/arxiv_2410_01863/DistributionConvergence.lean) (full details in
[Formalization Notes](#formalization-notes)):

1. **Corollary 4.5 (`cor:3`, line 555)**: Disproved for `dim` of the generalized eigenspace by
   `Papers.arxiv_2410_01863.cor3_counterexample` ($F = I_2$); repaired via minimal-polynomial
   root multiplicity / generalized eigenspace index in
   `Papers.arxiv_2410_01863.WeightedDigraph.minpoly_rootMultiplicity_spectralRadius_eq_height`
   and `Papers.arxiv_2410_01863.WeightedDigraph.genEigenspaceIndexRho_eq_height`.
2. **Theorem 5.7 (`thr:10`, line 759)**: Both directions of the unnormalized $\beta_{x,i}$ criterion
   disproved by `Papers.arxiv_2410_01863.thr10_counterexample_strongly_connected` and
   `Papers.arxiv_2410_01863.thr10_counterexample_converse`; repaired using the normalized
   path-ratio condition $\beta_{\kappa(u),(i-\ell(u))\bmod d}/\beta_{x,i \bmod d}$ in
   `Papers.arxiv_2410_01863.WeightedDigraph.tendsto_uniformMeasure_iff_of_isUmbrella` and
   `Papers.arxiv_2410_01863.WeightedDigraph.tendsto_uniformMeasure_of_mem_basicClass`.
3. **Remark 5.4 (`rem:3`, line 728)**: Mismatch between the true Boltzmann/uniform limit kernel from
   $\Theta$ and the residual matrix $\widetilde{\Theta}$ of $\mathsf{U}(x_0)$ disproved by
   `Papers.arxiv_2410_01863.rem3_counterexample`.
4. **Section 4.2, eq. `(16)` (line 614)**: Height violation and pole divergence of $\widetilde{T}$
   disproved by `Papers.arxiv_2410_01863.eq16_counterexample`; repaired with the final reachable
   tail `WeightedDigraph.reachableFromInCompl` in
   `Papers.arxiv_2410_01863.WeightedDigraph.recursive_residual_case_eq`.

Formalization notes for Samy Abbes, *Convergence of distributions on paths*, `arXiv:2410.01863`
(`2024-FCT-arxiv.tex`). All counterexample theorems and sharp
repairs below are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
in [`Papers/arxiv_2410_01863/Errata.lean`](Papers/arxiv_2410_01863/Errata.lean) and downstream modules.

---

### 1. Corollary 4.5 (`cor:3`, `2024-FCT-arxiv.tex:555–558`, proof `1071–1100`)

**Compiled statement (`cor:3`)**:
> Let $F$ be the adjacency [matrix] of a weighted digraph of spectral radius $\rho$ and of height
> $h$. Then the dimension of the generalized eigenspace of $F$ associated to $\rho$ is $h$.

In the proof (`2024-FCT-arxiv.tex:1079`), the multiplicities $m_1, \dots, m_q$ of the distinct
eigenvalues in the minimal polynomial $\varphi(X)$ are conflated with the dimensions of the
corresponding generalized eigenspaces.

- **Counterexample** (`Papers.arxiv_2410_01863.erratumCor3Graph`,
  `Papers.arxiv_2410_01863.cor3_counterexample` in `Errata.lean`):
  Let $W$ be the $2$-vertex digraph with adjacency matrix $F = I_2$. Then $\rho(W) = 1 > 0$ and
  the height is $h = 1$, yet the generalized eigenspace at $\rho = 1$ is $\mathbb{C}^2$, which
  has complex dimension $2 \neq 1$.
- **Sharp repair** (`Papers.arxiv_2410_01863.WeightedDigraph.minpoly_rootMultiplicity_spectralRadius_eq_height`
  and `Papers.arxiv_2410_01863.WeightedDigraph.genEigenspaceIndexRho_eq_height` in
  `ResidualComputation.lean`):
  For every finite weighted digraph with $\rho(W) > 0$, the multiplicity of $\rho(W)$ as a root
  of the minimal polynomial of $F$ (equivalently, the generalized eigenspace index / ascent
  `genEigenspaceIndexRho`) equals the height $h$. (At $\rho = 0$, the zero matrix $F = 0$ has
  height $0$ and minimal-polynomial root multiplicity $1$, so $\rho > 0$ is required, matching
  Proposition 2.2 and Theorem 4.4.)

---

### 2. Theorem 5.7 (`thr:10`, `2024-FCT-arxiv.tex:759–764`, proof `1102–1105`)

**Compiled statement (`thr:10`)**:
For an umbrella weighted digraph $W$ of spectral radius $\rho$ with common multiple $d$ of the
basic-class periods and $\beta_{x,i} = \rho^{-i}[\Pi_d F^i \mathbf{1}]_x$ ($0 \le i < d$),
Theorem 5.7 asserts that $(\mu_{x,k})_{k\ge 0}$ has a weak limit if and only if $\beta_{x,i}$
is independent of $i$, and that this condition is automatically satisfied for vertices $x$ in the
basic classes of $W$.

From `2024-FCT-arxiv.tex:737–741` (eq. `(26)`), along the subsequence $k = md + i$ the cylinder
measure of a finite path $u \in O_x$ converges to
$$\rho^{-\ell(u)} \mathsf{w}(u) \frac{\beta_{\kappa(u),\, (i - \ell(u)) \bmod d}}{\beta_{x, i}}.$$
Thus weak convergence of $(\mu_{x,k})$ is governed by the constancy in $i$ of these ratios for
all $u \in O_x$, rather than by constancy of the denominator $\beta_{x,i}$ alone. Both
directions of the unnormalized condition fail:

- **Forward direction and basic-class counterexample** (`Papers.arxiv_2410_01863.erratumThr10FwdGraph`,
  `Papers.arxiv_2410_01863.thr10_counterexample_strongly_connected` in `Errata.lean`):
  The strongly connected period-$2$ digraph with $F = \begin{pmatrix} 0 & 2 \\ 1 & 0 \end{pmatrix}$
  is an umbrella digraph with $\rho = \sqrt{2}$ and vertex $0$ inside the unique basic class. By
  Theorem 5.6 (`thr:9`), $(\mu_{0,k})_{k\ge 0}$ converges weakly, yet $\beta_{0,0} = 1 \neq \sqrt{2} = \beta_{0,1}$.
- **Converse counterexample** (`Papers.arxiv_2410_01863.erratumThr10ConvGraph`,
  `Papers.arxiv_2410_01863.thr10_counterexample_converse` in `Errata.lean`):
  The $3$-vertex period-$2$ umbrella digraph with
  $F = \begin{pmatrix} 0 & 1 & 2 \\ 0 & 0 & 2 \\ 0 & 1/2 & 0 \end{pmatrix}$ has $\rho = 1$ and
  constant $\beta_{0, i \bmod 2} = 3$ for all $i$, yet $(\mu_{0,k})_{k\ge 0}$ does not converge
  weakly: on the length-$1$ cylinder $(0,1)$, the even subsequence converges to $2/3$ while the
  odd subsequence converges to $1/3$.
- **Sharp repair** (`Papers.arxiv_2410_01863.WeightedDigraph.tendsto_uniformMeasure_iff_of_isUmbrella`,
  `Papers.arxiv_2410_01863.WeightedDigraph.tendsto_uniformMeasure_infPath_iff_of_isUmbrella`,
  and `Papers.arxiv_2410_01863.WeightedDigraph.tendsto_uniformMeasure_of_mem_basicClass` in
  `DistributionConvergence.lean`):
  $(\mu_{x,k})_{k\ge 0}$ converges weakly if and only if for every $u \in O_x$, the ratio
  $\beta_{\kappa(u),\, (i - \ell(u)) \bmod d} / \beta_{x, i \bmod d}$ is independent of $i \in \mathbb{N}$;
  this normalized ratio condition holds automatically whenever $x$ belongs to a basic class of $W$.

---

### 3. Remark 5.4 (`rem:3`, `2024-FCT-arxiv.tex:728–731`)

**Compiled statement (`rem:3`)**:
States that the limit distributions $(\theta_x)$ from Theorem 5.2 (`thr:7`) also equal the
Boltzmann limits of the spanned umbrella sub-digraph $\mathsf{U}(x_0)$ itself, so the limit
cocycle kernel $q(x,y)$ in eq. `(25)` would coincide with the kernel derived from the residual
matrix $\widetilde{\Theta}$ of $\mathsf{U}(x_0)$ via $\widetilde{\Gamma}(x,y) = [\widetilde{\Theta}\cdot\mathbf{1}]_y / [\widetilde{\Theta}\cdot\mathbf{1}]_y$
(note also the typographic denominator $y$ in place of $x$ at `2024-FCT-arxiv.tex:730`).

- **Counterexample** (`Papers.arxiv_2410_01863.erratumRem3Graph`,
  `Papers.arxiv_2410_01863.rem3_counterexample` in `Errata.lean`):
  Let $W$ be the $5$-vertex height-$2$ aperiodic digraph with unit weights on $(0,1)$, $(0,2)$,
  $(1,1)$, $(2,2)$, $(3,3)$, $(4,4)$, $(1,3)$, $(1,4)$, $(2,4)$. All vertices are accessible from
  $0$, $\rho(W) = 1$, and $\mathsf{U}(0)$ has vertex set $\{0,1,2\}$. On $\mathsf{U}(0)$, the
  residual matrix $\widetilde{\Theta}$ assigns exit weight $1$ to both $1$ and $2$, giving
  transition probability $q_{\widetilde{\Theta}}(0,1) = 1/2$ (and $1$ under the literal printed
  ratio $[\widetilde{\Theta}\mathbf{1}]_1 / [\widetilde{\Theta}\mathbf{1}]_1$), whereas the true
  Boltzmann and uniform limit kernel from $\Theta$ of $W$ in eq. `(25)` gives
  $q_{\Theta}(0,1) = 2/3 \neq 1/2$ because vertex $1$ accesses two height-$2$ dominant chains
  ($\{1\} \Rightarrow \{3\}$ and $\{1\} \Rightarrow \{4\}$) while vertex $2$ accesses only one
  ($\{2\} \Rightarrow \{4\}$). Theorem 5.2 (`thr:7`) and Theorem 5.5 (`thr:8`) use $\Theta$ of $W$
  directly and hold verbatim.

---

### 4. Section 4.2, Equation `(16)` (`2024-FCT-arxiv.tex:612–644`)

**Compiled statement (Case 1b, `2024-FCT-arxiv.tex:612–640`)**:
When $h_i = h_{i-1}$ and $\rho(D_i) = \rho$, eq. `(16)` defines
$$\widetilde{T} = \{y \in V_{i-1} : \exists x \in V_{i-1},\; (y \Rightarrow x) \land (D_i \Rightarrow x)\}$$
(which is initial in $V_{i-1}$), places $0$ in the $(D_i, \overline{T})$ block of
$\mathsf{H}_{V_i}(z)$ and $\mathsf{A}(z) = z\,\mathsf{H}_{D_i}(z)\cdot A \cdot \mathsf{H}_{\widetilde{T}}(z)$,
and uses that $(1 - \rho s)^{h_i - 1}\mathsf{H}_{\widetilde{T}}(s)$ has finite limit $\widetilde{\mathsf{Y}}$
when the height of $\widetilde{T}$ is $h_i - 1$ (and $0$ when $< h_i - 1$).

- **Counterexample** (`Papers.arxiv_2410_01863.erratumEq16Graph`,
  `Papers.arxiv_2410_01863.eq16_counterexample` in `Errata.lean`):
  Let $W$ be the $4$-vertex digraph with unit weights on the diagonal self-loops $(k,k)$ for
  $k \in \{0,1,2,3\}$ and on $(0,3)$, $(1,3)$, $(2,3)$, and $D = \{0\}$. Then $\rho(W) = 1$,
  $h(W) = h(W|_{D^c}) = 2$, and $\rho(D) = 1$. Formula `(16)` gives $\widetilde{T} = \{1,2,3\} = D^c$
  (via $x = 3$), which has height $2 = h_i$ rather than $\le h_i - 1 = 1$, and
  $(1 - s)^{2 - 1} [\mathsf{H}_{D^c}(s)]_{1,3} = s/(1 - s) \to +\infty$ as $s \to 1^-$.
- **Sharp repair** (`Papers.arxiv_2410_01863.WeightedDigraph.reachableFromInCompl`,
  `Papers.arxiv_2410_01863.WeightedDigraph.height_subdigraph_reachableFrom_in_compl_lt`, and
  `Papers.arxiv_2410_01863.WeightedDigraph.recursive_residual_case_eq` in `BlockGrowth.lean` and
  `ResidualComputation.lean`):
  Replacing $\widetilde{T}$ with the final reachable subset
  $T^* = \{x \in V_{i-1} : D_i \Rightarrow x\}$ (`W.reachableFromInCompl D`) restores both the
  zero $(D_i, V_{i-1} \setminus T^*)$ block of $\mathsf{H}_{V_i}(z)$ and the strict height drop
  $h(T^*) \le h_i - 1$ whenever $\rho(T^*) = \rho$, yielding the exact Case 1b recursive formula
  for $\Theta_i$.

## Module Map

| Module | Contents & Source Labels |
| :--- | :--- |
| [`../arxiv-2410.01863.lean`](Papers/arxiv_2410_01863/) | Umbrella module re-exporting the formalization |
| [`Defs.lean`](Papers/arxiv_2410_01863/Defs.lean) | Weighted digraphs, access classes, spectral radius, growth/residual matrices (`def:1`, `def:2`, `def:5`, `def:6`, `def:7`, `eq:6`, `eq:7`, `eq:9`, `eq:11`) |
| [`Paths.lean`](Papers/arxiv_2410_01863/Paths.lean) | Finite/infinite paths, compact `PathSpace`, cylinders, path weight sums, Boltzmann/uniform & cocycle measures (`def:3`, `def:4`, `eq:10`) |
| [`PathTopology.lean`](Papers/arxiv_2410_01863/PathTopology.lean) | Compactness, clopen cylinders, Ionescu-Tulcea extension on `InfPathFrom` |
| [`PathWeakConvergence.lean`](Papers/arxiv_2410_01863/PathWeakConvergence.lean) | Weak convergence criteria (`lem:1`), Boltzmann/uniform cylinder laws (`eq:22`, `eq:23`, `eq:26`), cocycle kernel ↔ Markov chain (`eq:11`) |
| [`SpectralResolvent.lean`](Papers/arxiv_2410_01863/SpectralResolvent.lean) | Access-class spectrum, generalized eigenspace resolvent limit, Proposition 2.2 (`prop:1`), aperiodic matrix-power asymptotic |
| [`UmbrellaDecomposition.lean`](Papers/arxiv_2410_01863/UmbrellaDecomposition.lean) | Strongly connected `W` and power digraphs `W^(d)` (`exm:1`, `thr:3` item 1) |
| [`UmbrellaDigraphs/Basic.lean`](Papers/arxiv_2410_01863/UmbrellaDigraphs/Basic.lean) | Canonical biorthogonal basic-class eigenvectors `rightBasicEigenvector`, `leftBasicEigenvector` |
| [`UmbrellaDigraphs/KernelSpan.lean`](Papers/arxiv_2410_01863/UmbrellaDigraphs/KernelSpan.lean) | Full `ρ`-eigenspace bases and umbrella positivity characterization |
| [`UmbrellaDigraphs.lean`](Papers/arxiv_2410_01863/UmbrellaDigraphs.lean) | Theorems 3.4 (`thr:2`) and 3.6 (`thr:3`), Remark 3.5, Corollary 3.7 (`cor:2`) |
| [`BlockGrowth.lean`](Papers/arxiv_2410_01863/BlockGrowth.lean) | Lemma 4.1 (`lem:2`, `eq:4`), Fact 1 (`eq:13`), Remark 4.3 (`rem:1`), Fact 2, reachable tail `T*` (`reachableFromInCompl`) |
| [`ResidualComputation.lean`](Papers/arxiv_2410_01863/ResidualComputation.lean) | Theorem 4.4 (`thr:1`), §4.2 recursive steps (repaired Case 1b), repaired Corollary 4.5 (`cor:3`) |
| [`CocycleMeasures.lean`](Papers/arxiv_2410_01863/CocycleMeasures.lean) | Theorem 3.8 (`thr:6`, open simplex equivalence `completeCocycleSimplexEquiv`), Corollary 3.9 (`cor:1`) |
| [`BoltzmannConvergence.lean`](Papers/arxiv_2410_01863/BoltzmannConvergence.lean) | Spanned umbrella `U(x)`, Theorem 5.2 (`thr:7`, `eq:25`), Remark 5.3 (`rem:2`) |
| [`DistributionConvergence.lean`](Papers/arxiv_2410_01863/DistributionConvergence.lean) | Theorems 5.5 (`thr:8`), 5.6 (`thr:9`), repaired 5.7 (`thr:10`) |
| [`Errata.lean`](Papers/arxiv_2410_01863/Errata.lean) | Counterexamples for `cor:3`, `thr:10`, `rem:3`, and eq. `(16)` |
| [`NonVacuity.lean`](Papers/arxiv_2410_01863/NonVacuity.lean) | Joint non-vacuity witnesses (`nonvacuity_heightTwo_aperiodic`, `nonvacuity_umbrella_two_basicClasses`, `nonvacuity_strongly_connected_periodic`) |
| [Formalization Notes](#formalization-notes) | Detailed mathematical notes on source statement discrepancies and repairs |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2410_01863'
lake exe axioms --module 'Papers.arxiv_2410_01863'
```
