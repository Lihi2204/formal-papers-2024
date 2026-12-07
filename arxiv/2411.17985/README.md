# $d$-Degree Erdős–Ko–Rado Theorem for Finite Vector Spaces (`arXiv:2411.17985v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer to the compiled LaTeX source `main.tex` of Yunjing Shan and Junling Zhou, *"$d$-Degree Erd\H{o}s-Ko-Rado theorem for finite vector spaces"* (`arXiv:2411.17985v1`, 2024-11-26). Every discrepancy listed below is accompanied by a compiling counterexample satisfying the stated assumptions and a proved adjusted formulation inside `namespace Papers.arxiv_2411_17985`.

### 1. Empty-family case at `k = 1` in Theorem `\ref{1}` (`main.tex:77–83`)

- **Source statement**: Theorem `\ref{1}` (recalling Huang–Zhao, *J. Combin. Theory Ser. A* 150 (2017), Theorem 1.1) states for all positive integers $k, n$ with $n \ge 2k + 1$ and any intersecting family $\mathcal{F} \subseteq \binom{X}{k}$ that $\delta_1(\mathcal{F}) \le \binom{n-2}{k-2}$, with equality if and only if $\mathcal{F} = \{F \in \binom{X}{k} : x \in F\}$ for some $x \in X$.
- **Note**: At $k = 1$ (with $n \ge 3$), the upper bound is $\binom{n-2}{-1} = 0$. The empty family $\mathcal{F} = \emptyset \subseteq \binom{X}{1}$ is vacuously intersecting and has $\delta_1(\emptyset) = 0$, attaining equality, whereas every $1$-star family $\{F \in \binom{X}{1} : x \in F\} = \{\{x\}\}$ is nonempty of cardinality $1$.
- **Counterexample**: `Papers.arxiv_2411_17985.huangZhao_set_deg_one_counterexample_k_one` (`Papers/arxiv_2411_17985/SetDegreeOne.lean`) exhibits `ℱ = ∅` on `Fin 3` (`n = 3, k = 1`), proving all hypotheses hold, `ℱ.minDegreeAt 1 = 0`, and `ℱ` is not a star family.
- **Formalization**: `Papers.arxiv_2411_17985.huangZhao_set_deg_one_eq_iff` proves the sharp equivalence (`(k = 1 ∧ ℱ = ∅) ∨ ∃ x, ℱ = Finset.starFamily x k`), and `huangZhao_set_deg_one_eq_iff_of_two_le` isolates the star-only characterization for `2 ≤ k`.

### 2. Empty-family case at `k = 1` in Theorem `\ref{3}` (`main.tex:122–128`)

- **Source statement**: Theorem `\ref{3}` (recalling Frankl–Tokushige, *Discrete Math.* 340(5) (2017), Theorem 2) states for all positive integers $k, n$ with $n \ge 2k + 1$ and any intersecting family $\mathcal{F} \subseteq \left[V \atop k\right]$ that $\delta_1(\mathcal{F}) \le \left[n-2 \atop k-2\right]$, with equality if and only if $\mathcal{F} = \{F \in \left[V \atop k\right] : E \le F\}$ for some $E \in \left[V \atop 1\right]$.
- **Note**: At $k = 1$ (with $n \ge 3$), using the convention $\left[m \atop -1\right]_q = 0$ (`main.tex:104`), the upper bound is $\left[n-2 \atop -1\right]_q = 0$. The empty family $\mathcal{F} = \emptyset$ is vacuously $1$-uniform and intersecting with $\delta_1(\emptyset) = 0$, attaining equality while not being a point star $\{E\}$.
- **Counterexample**: `Papers.arxiv_2411_17985.franklTokushige_subspace_deg_one_counterexample_k_one` (`Papers/arxiv_2411_17985/SubspaceBackground.lean`) exhibits `ℱ = ∅` over `Fin 3 → ZMod 2` (`n = 3, q = 2, k = 1`), checking `minDegreeAt (ZMod 2) ∅ 1 = 0 = qBinomReal 2 (3 - 2) (1 - 2)` and showing `ℱ` is not a point star.
- **Formalization**: `Papers.arxiv_2411_17985.franklTokushige_subspace_deg_one_eq_iff` and `franklTokushige_subspace_deg_one_qBinomReal_eq_iff` state the sharp equivalence `(k = 1 ∧ ℱ = ∅) ∨ ∃ E, Module.finrank F E = 1 ∧ ℱ = ...`, and `franklTokushige_subspace_deg_one_eq_iff_of_two_le` isolates the point-star characterization for `2 ≤ k`.

### 3. Non-strict equality in Lemma `\ref{l1}` (`main.tex:402–407`)

- **Source statement**: Lemma `\ref{l1}` asserts for $k > d \ge 1$, $n \ge 2k + 1$, and any intersecting family $\mathcal{F} \subseteq \left[V \atop k\right]$ the strict inequality
  $$0 > -\frac{q^k - q^d}{q^n - q^k} \left[n-k \atop k\right] |\mathcal{F}| + \sum_{i=0}^d \left(\frac{q^k - q^d}{q^n - q^k}\left[n-k \atop k\right] + (-1)^i q^{\binom{i}{2}-ki}\left[n-k-i \atop k-i\right]\right)\|\vec{h}_i\|^2.$$
- **Note**: The right-hand side equals $-\sum_{i=d+1}^k a_i \|\vec{h}_i\|^2$ with $a_i > 0$ for all $d+1 \le i \le k$ by Lemma `\ref{l200}`. Whenever $\vec{h}_i = 0$ for every $d+1 \le i \le k$, the right-hand side is identically $0$. In particular, this happens not only for $\mathcal{F} = \emptyset$, but also for every nonempty point star $\mathcal{F} = \{A \in \left[V \atop k\right] : E \le A\}$ ($\dim_F E = 1$), whose indicator vector lies in $\mathrm{rowsp}(W_{1,k}) = U_0 \oplus U_1$ so $\vec{h}_i = 0$ for all $i \ge 2$. In the proof of Theorem `\ref{4}`, `\eqref{e12}` only requires the non-strict bound $0 \ge \dots$ because `\eqref{e13}` from Lemma `\ref{l2}` supplies the strict inequality.
- **Counterexample**: `Papers.arxiv_2411_17985.hoffman_subspace_pointStar_eq_zero` proves exact equality `0 = 0` for arbitrary point stars, and `Papers.arxiv_2411_17985.hoffman_subspace_counterexample_pointStar` (`Papers/arxiv_2411_17985/MainTheorem.lean`) exhibits a nonempty point star in `Fin 7 → ZMod 2` (`n = 7, k = 3, d = 2`) satisfying all stated hypotheses of `\ref{l1}` with equality `0 = 0`.
- **Formalization**: `Papers.arxiv_2411_17985.hoffman_subspace_le` and `hoffman_subspace_explicit_le` prove the non-strict inequality `≤ 0`, while `hoffman_subspace_lt_iff` characterizes strict inequality as `∃ i ∈ Ico (d + 1) (k + 1), Grassmann.harmonicProj k i h ≠ 0`.

### 4. Index typo and omitted ambient-dimension hypothesis in Lemma `\ref{l2}` (`main.tex:436–444`)

- **Source statement**: Lemma `\ref{l2}` states only that if $\mathcal{F} \subseteq \left[V \atop k\right]$ satisfies $\delta_d(\mathcal{F}) > \left[n-d-1 \atop k-d-1\right]$, then
  $$0 < \sum_{i=0}^d (-1)^i q^{ki + (d-i)^2 - \binom{i+1}{2}} \left[k-i \atop d-i\right] \left[n-d-i \atop d-i\right] \left[n-d-i \atop k-d\right] \|\vec{h}_r\|^2 - 2 q^{d^2}\left[k \atop d\right]\left[n-d \atop d\right]\left[n-d-1 \atop k-d-1\right]|\mathcal{F}| + q^{d^2}\left[n \atop d\right]\left[n-d \atop d\right]\left[n-d-1 \atop k-d-1\right]^2.$$
- **Note**:
  1. **Index typo**: the summand writes $\|\vec{h}_r\|^2$ with unbound index $r$ instead of $\|\vec{h}_i\|^2$ (which matches `\eqref{e10}` of Lemma `\ref{l8}` and `\eqref{e13}` of Section 3).
  2. **Omitted dimension/parameter hypotheses**: the statement omits the ambient-dimension bound ($2k \le n$, or at minimum $2d \le n$ needed so disjoint pairs $(S, T)$ of $d$-subspaces exist in `main.tex:482–486`) together with $1 \le d < k$. When $n < 2d$, there are no disjoint pairs of $d$-subspaces and $\left[n-d \atop d\right] = 0$, causing every term on the right-hand side to vanish.
- **Counterexample**: `Papers.arxiv_2411_17985.deg_sq_subspace_counterexample_fin_five` (`Papers/arxiv_2411_17985/MainTheorem.lean`) takes `V = Fin 5 → ZMod 2` (`n = 5, k = 4, d = 3`, so `1 ≤ d < k` and `n < 2d`) and the full `4`-slice $\mathcal{F} = \left[V \atop 4\right]$. Then $\mathcal{F}$ is intersecting, $\delta_3(\mathcal{F}) = 3 > 1 = \left[5-3-1 \atop 4-3-1\right]_2$, and the right-hand side of `\ref{l2}` evaluates to `0`, contradicting `0 < rhs`.
- **Formalization**: `Papers.arxiv_2411_17985.deg_sq_subspace_gt` and `deg_sq_subspace_explicit_gt` add the hypotheses `1 ≤ d`, `d < k`, and `2 * k ≤ Module.finrank F V`, and correct the summand index to `‖Grassmann.harmonicProj k i h‖ ^ 2`.

## Source & Attribution

- **Title**: *$d$-Degree Erd\H{o}s-Ko-Rado theorem for finite vector spaces*
- **Author(s)**: Yunjing Shan, Junling Zhou
- **Copyright**: Copyright © 2024 Yunjing Shan, Junling Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.17985 (`arXiv:2411.17985v1`, version formalized: `arXiv:2411.17985v1`, 2024-11-26); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This project provides a complete formalization of the mathematical definitions, lemmas, propositions, and theorems in `main.tex` (`arXiv:2411.17985v1`), proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) using no external axioms or custom hypotheses.

Four statement discrepancies in `arXiv:2411.17985v1` — empty families at `k = 1` in the `d = 1` set and subspace equality characterizations, non-strict equality for point stars in the Hoffman-type spectral inequality, and a summation index typo plus omitted ambient-dimension hypotheses in the degree-squared disjointness lemma — are documented with explicit counterexamples and sharp amended statements in `## Formalization Notes`.

## Module Map

### Shared Library Extensions (`PaperLib`)

- `PaperLib.Combinatorics.SetFamily.GrassmannIncidence`: minimum $d$-degree (`Submodule.subspaceDeg`, `Submodule.minDegreeAt`) and double counting, orthogonal harmonic projections (`Grassmann.harmonicProj`) and kernel characterization, $q$-Möbius inversion on Grassmannians, exact eigenvalues of `Grassmann.inclOp ∘ Grassmann.inclOpAdj`, and point-star equality rigidity for Hsieh's vector-space Erdős–Ko–Rado theorem.

### Paper Formalization (`Papers/arxiv_2411_17985/`, `namespace Papers.arxiv_2411_17985`)

- `Papers/arxiv_2411_17985.lean`: umbrella entry point re-exporting all seven modules below.
- `Papers/arxiv_2411_17985/SetDegreeOne.lean`: Huang–Zhao `d = 1` set degree Erdős–Ko–Rado bound, `k = 1` empty-family counterexample, and amended equality characterization (`\ref{1}`).
- `Papers/arxiv_2411_17985/SetDegreeEstimates.lean`: falling-factorial, Johnson quadratic expansion, spectral contraction, and elimination estimates supporting `\ref{dd2}`.
- `Papers/arxiv_2411_17985/SetDegreeHigher.lean`: Huang–Zhang `d ≥ 2` set degree Erdős–Ko–Rado theorem (`\ref{dd2}`).
- `Papers/arxiv_2411_17985/QBinomialIdentities.lean`: generalized real Gaussian binomials (`qBinomReal`), Cauchy finite and formal power-series identities (`\ref{l10}`), alternating $q$-Vandermonde convolution (`\eqref{e11}`), eigenvalue comparison chain (`\ref{l200}`), and elimination identities/inequalities (`\ref{c1}`–`\ref{c4}`).
- `Papers/arxiv_2411_17985/SubspaceBackground.lean`: intersecting subspace bridge, disjoint subspace enumeration (`\ref{l21}`), Hsieh's vector-space Erdős–Ko–Rado theorem (`\ref{BBC}`), and the Frankl–Tokushige `d = 1` subspace degree Erdős–Ko–Rado theorem (`\ref{3}`) with its `k = 1` counterexample and amended equality characterization.
- `Papers/arxiv_2411_17985/MatrixIdentities.lean`: normalized $q$-Kneser operator (`\eqref{e2}`), harmonic decomposition (`\eqref{e1}`), concrete incidence and disjointness matrices `incMatrix` and `disjMatrix` (`W_{i,j}`, `\overline{W}_{i,j}`), $q$-Möbius and $q$-Vandermonde identities (`\ref{l3}`, `\ref{l6}` / `\eqref{e7}`), Gram inclusion eigenvalues (`\ref{l4}` / `\eqref{e9}`), and the degree-$d$ disjointness quadratic form (`\ref{l8}` / `\eqref{e10}`).
- `Papers/arxiv_2411_17985/MainTheorem.lean`: repaired Hoffman-type spectral inequality (`\ref{l1}`) and point-star counterexample to strict `<`, repaired degree-squared disjointness inequality (`\ref{l2}`) and `Fin 5 → ZMod 2` counterexample, main $d$-degree vector-space Erdős–Ko–Rado theorem (`\ref{4}`), point-star sharpness, and a concrete `Fin 7 → ZMod 2` witness (`|ℱ| = 651`, `\delta_2(ℱ) = 1`).
