# Characteristics of Distance Matrices, A Second Look (`arXiv:2411.12082v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bryan E. Cain, *Characteristics of Distance Matrices, A Second Look* (`arXiv:2411.12082v1`), carried out inside `namespace Papers.arxiv_2411_12082` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

During the Lean 4 formalization of Bryan E. Cain, *Characteristics of Distance Matrices, A Second Look* (`arXiv:2411.12082v1`, `main.tex`), eight localized typographical or mathematical discrepancies were identified in the compiled preprint. Each discrepancy is backed by a compiling counterexample and an adjusted formulation in `Papers/arxiv-2411.12082/NearestNeighborsAndRobustness.lean`, `Papers/arxiv-2411.12082/WorkedExamples.lean`, `Papers/arxiv-2411.12082/RobustnessExamples.lean`, `Papers/arxiv-2411.12082/ConcordanceAndCorrelation.lean`, and `Papers/arxiv-2411.12082/CorrelationExamples.lean`.

### 1. Row 5 Coordinates in Example `Ex5` (`main.tex`, lines 125–129)

- **Source statement**: Example `Ex5` displays the $5 \times 2$ matrix
  $$X = \begin{bmatrix} 0 & 0 \\ 1 & 1 \\ -1 & 1 \\ -1 & -1 \\ -1 & 1 \end{bmatrix}$$
  whose rows are described in the accompanying prose as the origin together with the four vertices of an origin-centered square of side length $2$ and sides parallel to the coordinate axes, and displays $D(N_2, X)$ with $D(N_2, X)_{3,5} = D(N_2, X)_{5,3} = 2\sqrt{2}$ (and $D(N_2, X)_{2,5} = 2$).
- **Note**: In the displayed matrix, row 5 is printed as $[-1, 1]$, duplicating row 3 instead of giving the fourth vertex $[1, -1]$. For the literally printed matrix $X$, the Euclidean distance between rows 3 and 5 is $0 \ne 2\sqrt{2}$.
- **Formalization & repair**: `ex5Literal_counterexample` (`WorkedExamples.lean`) verifies that literal row 5 equals row 3 and yields Euclidean distance $0 \ne 2\sqrt{2}$ at $(3, 5)$, while `ex5Repaired_distanceMatrix_apply` verifies that replacing row 5 with $[1, -1]$ yields the exact displayed distance matrix $D(N_2, X)$.

### 2. Value of $\mathrm{ROB}^-(N_p, Z)$ for $1 \le p < \infty$ in Example `Ex7` (`main.tex`, lines 261–271)

- **Source statement**: For the $3 \times 2$ matrix
  $$Z = \begin{bmatrix} 1 & 0 \\ 0 & 0 \\ 0 & 1 \end{bmatrix}$$
  Example `Ex7` claims that $\mathrm{ROB}^-(N_p, Z) = 0$ for every finite $1 \le p < \infty$ (while $\mathrm{ROB}^-(N_\infty, Z) = 1/3$).
- **Note**: For finite $1 \le p < \infty$, the off-diagonal distances in $D(N_p, Z)$ between $(1, 2)$ and $(2, 3)$ equal $1$ while $(1, 3)$ has distance $2^{1/p} > 1$ (1-based indexing), so the nearest-neighbor sets are $\mathrm{NEAR}(N_p, Z, 1) = \{2\}$, $\mathrm{NEAR}(N_p, Z, 2) = \{1, 3\}$, and $\mathrm{NEAR}(N_p, Z, 3) = \{2\}$. Removing column 1 ($[0, 0, 1]^T$) keeps row 1's nearest-neighbor set equal to $\{2\}$ ($n_1 = 2 \ne 3$), and removing column 2 ($[1, 0, 0]^T$) keeps row 3's nearest-neighbor set equal to $\{2\}$ ($n_2 = 2 \ne 3$). Consequently, $\mathrm{ROB}^-(N_p, Z) = 1 - (2 + 2)/(3 \cdot 2) = 1/3 \ne 0$ for all finite $1 \le p < \infty$ as well as for $p = \infty$.
- **Formalization & repair**: `ex7_robMinus_counterexample` (`RobustnessExamples.lean`) proves `robMinusRowChanges (lpRowNorm p) ex7Z 0 = 2`, `robMinusRowChanges (lpRowNorm p) ex7Z 1 = 2`, and `robMinus (lpRowNorm p) ex7Z = 1 / 3` for all finite $1 \le p < \infty$, while `ex7_robMinus_top` verifies `1 / 3` for $p = \infty$. To retain a genuine existence witness for $\mathrm{ROB}^-(N_p, W) = 0$ across all $p \in [1, \infty]$, `ex7ZeroRobMinusMatrix` ($4 \times 2$) and `ex7ZeroRobMinusMatrix_robMinus_eq_zero` construct an explicit $4 \times 2$ matrix with $\mathrm{ROB}^-(N_p, W) = 0$ for every $p \in [1, \infty]$.

### 3. Value of $\mathrm{ROB}^-(N_2, Z)$ in the Exercise Example (`main.tex`, line 275)

- **Source statement**: For the $3 \times 2$ matrix $Z = \begin{bmatrix} 2 & 0 \\ -1 & \sqrt{3} \\ -1 & -\sqrt{3} \end{bmatrix}$ obtained by removing the zero first row of `Ex4`, the text states that $\mathrm{ROB}^-(N_p, Z) = 2/3$ for $p = 1, 2, \infty$, asserting that in rows 2 and 3 of $D(N_p, Z)$ the smallest off-diagonal entry is in column 1 when $p = 2$ and $\infty$.
- **Note**: While $\mathrm{ROB}^-(N_1, Z) = 2/3$ and $\mathrm{ROB}^-(N_\infty, Z) = 2/3$, for $p = 2$ all off-diagonal entries of $D(N_2, Z)$ equal $2\sqrt{3}$ (as also computed in `Ex9`, line 514). Consequently, in $D(N_2, Z)$ rows 2 and 3 each have two tied nearest neighbors ($\{1, 3\}$ and $\{1, 2\}$ in 1-based indexing), so removing either column changes both rows 2 and 3 ($n_1 = n_2 = 2$), yielding $\mathrm{ROB}^-(N_2, Z) = 1 - (2 + 2)/6 = 1/3 \ne 2/3$.
- **Formalization & repair**: `exercise_robMinus_two_counterexample` (`RobustnessExamples.lean`) proves `robMinus (lpRowNorm 2) ex4SubMatrix = 1 / 3`, while `exercise_robMinus_one` and `exercise_robMinus_top` confirm `2 / 3` for $p = 1$ and $p = \infty$.

### 4. Dyadic Difference Formula $u(i, j) = 2j - 2i$ (`main.tex`, lines 287–296, 305)

- **Source statement**: Prior to proving $\mathrm{ROB}^+(N_p, X, X') \le n / \mathrm{NEAR}(N_p, X)$, the text sets $u(i, j) = 2j - 2i > 0$ for $(i, j) \in T = \{(i, j) \in \{1, \dots, n\}^2 : i < j\}$ (and $y(i) = 2i - 1$ on line 305) and claims in the Lemma and Proof that $u$ is injective on $T$ because the largest power $2^t$ dividing $u(i, j)$ satisfies $t = i$.
- **Note**: For $n \ge 4$, the linear expression $2j - 2i$ is not injective on $T$: for instance, $(1, 3) \ne (2, 4)$ in $T$ both give $u(1, 3) = 4 = u(2, 4)$ (and $y(i) = 2i - 1$ gives $|y(j) - y(i)| = 2j - 2i$, failing to break ties in $D(N_\infty, X')$ for $n \ge 4$).
- **Formalization & repair**: As indicated by the paper's $2$-adic valuation proof, the intended expression is the dyadic difference $u(i, j) = 2^j - 2^i$ (with $y(i) = 2^i - 1$). `dyadic_linear_collision` (`RobustnessExamples.lean`) records the collision for $2j - 2i$, while `dyadicDiff_injOn_lt` and `exists_oneColExt_robPlus_le` (`NearestNeighborsAndRobustness.lean`) formalize the repaired proof with $2^j - 2^i$.

### 5. Missing Nonnegativity Hypothesis in Strict $p$-Norm Monotonicity (`main.tex`, lines 312–316)

- **Source statement**: In the proof of the main robustness theorem, the text asserts that for finite $p \in [1, \infty)$, $N_p(v) > N_p(w)$ whenever $v, w \in M(1 \times k)$ satisfy $v(1) \ge w(1), \dots, v(k) \ge w(k)$ with at least one strict inequality.
- **Note**: Without coordinatewise nonnegativity (or comparing $|v(l)| \ge |w(l)|$), the inequality fails on negative entries: for example, $w = [-2]$ and $v = [-1]$ satisfy $w(1) < v(1)$ while $N_p(v) = 1 < 2 = N_p(w)$ for every finite $1 \le p < \infty$. (In the paper's subsequent application, the coordinates are absolute differences $|x_{jl} - x_{il}| \ge 0$.)
- **Formalization & repair**: `lpRowNorm_strict_mono_counterexample` (`NearestNeighborsAndRobustness.lean`) disproves the unguarded inequality for every finite $1 \le p < \infty$, and `lpRowNorm_lt_lpRowNorm_of_nonneg` proves the repaired sharp lemma assuming `∀ l, 0 ≤ w l`.

### 6. Correlation Well-Definedness on Constant Nonzero Columns in `Ex2` (`main.tex`, line 433)

- **Source statement**: For $k = 1$, `Ex2` states that if $X = [x_{11}, \dots, x_{n1}]^T \ne 0(n \times 1)$ and $M, N$ satisfy (v), then $\rho(M, N, X) = 1$.
- **Note**: Assuming only $X \ne 0(n \times 1)$ allows $X$ to be a nonzero constant column (such as $X = [1, 1]^T$), for which $D(M, X) = D(N, X) = 0$, $\mathrm{var}(D(M, X)) = \mathrm{var}(D(N, X)) = 0$, and the correlation $\rho(M, N, X)$ is undefined.
- **Formalization & repair**: `ex2_corr_const_nonzero_counterexample` (`WorkedExamples.lean`) witnesses $X = [1, 1]^T \ne 0$ with `distMatrixVar = 0` and `¬ IsCorrDefined M N X`, and `ex2_corr` proves `IsCorrDefined M N X ∧ distMatrixCorr M N X = 1` under the sharp non-constancy hypothesis `∃ i j : Fin n, X i 0 ≠ X j 0`.

### 7. Correlation Well-Definedness for Constant $a$ in `Ex3'` (`main.tex`, line 435)

- **Source statement**: For $X = a w$, `Ex3'` states that if $w \ne 0(1 \times k)$, then $D(M, X)$ is a nonzero scalar multiple of $D(N, X)$, so $\rho(M, N, X) = 1$.
- **Note**: Even when $w \ne 0$, if $a$ is a constant vector (for example $a = [1, 1]^T$, $w = [1]$), then $D(M, X) = D(N, X) = 0$, both variances vanish, and $\rho(M, N, X)$ is undefined.
- **Formalization & repair**: `ex3'_corr_const_a_counterexample` (`WorkedExamples.lean`) witnesses `a = ![1, 1]`, `w = ![1]` with `w ≠ 0`, `distMatrixVar = 0`, and `¬ IsCorrDefined M N (rankOneMatrix a w)`, while `ex3'_corr` proves `IsCorrDefined` and `distMatrixCorr = 1` under `w ≠ 0` together with `∃ i j : Fin n, a i ≠ a j`.

### 8. Sign of the Probability Density Function in the Appendix (`main.tex`, lines 554–558)

- **Source statement**: In the Appendix, the text differentiates the survival function $\exp(-\lambda V_0 r^k)$ to write
  $$f(r) = \frac{d}{dr}(\exp[-\lambda V_0 r^k]) = -k\lambda V_0 r^{k-1}\exp[-\lambda V_0 r^k]$$
  and writes
  $$\mathbb{E}(r) = \int_0^\infty r f(r)\,dr = -\lambda V_0 \int_0^\infty k r^k \exp[-\lambda V_0 r^k]\,dr = \frac{\Gamma(1 + 1/k)}{(\lambda V_0)^{1/k}}.$$
- **Note**: Because $\exp(-\lambda V_0 r^k)$ is the complementary cumulative distribution function $1 - F(r)$ (decreasing from $1$ to $0$ as $r$ increases from $0$ to $\infty$), its derivative has a minus sign and is strictly negative on $(0, \infty)$; for $k \ge 1$, $\lambda > 0$, and $V_0 > 0$, the printed integral $-\lambda V_0 \int_0^\infty k r^k \exp(-\lambda V_0 r^k)\,dr$ evaluates to $-\Gamma(1 + 1/k) / (\lambda V_0)^{1/k} < 0$.
- **Formalization & repair**: `appendix_printed_integral_neg` (`CorrelationExamples.lean`) proves that the printed negative-sign integral is strictly negative, while `hasDerivAt_one_sub_exp_neg_mul_rpow`, `integral_appendix_pdf_eq_one`, and `integral_appendix_expected_radius` (`ConcordanceAndCorrelation.lean`) establish that differentiating the cumulative distribution function $1 - \exp(-\lambda V_0 r^k)$ produces the positive density $f(r) = k\lambda V_0 r^{k-1}\exp(-\lambda V_0 r^k)$ with total mass $1$ and first moment $+\Gamma(1 + 1/k) / (\lambda V_0)^{1/k}$.

## Source & Attribution

- **Title**: *Characteristics of Distance Matrices, A Second Look*
- **Author(s)**: Bryan E. Cain
- **Copyright**: Copyright © 2024 Bryan E. Cain (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.12082 (`arXiv:2411.12082v1`); arXiv `math.FA` (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original author or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, propositions, lemmas, theorems, worked examples (`Ex0`–`Ex9` and the exercise example), and appendix integral calculations from the compiled preprint `main.tex` (`arXiv:2411.12082v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Row Norms, Distance Matrices & Column Asymptotics** (`Defs.lean`, `DistanceMatrixLimits.lean`):
   - Real functionals across finite row vectors $M(1)$, norm axioms (i)–(iii), zero-removal invariance (iv), unit normalization (v), $\ell_p$ norms $N_p$ ($p \in [1, \infty]$) with monotonicity $N_p \le N_q$ for $1 \le q \le p \le \infty$, and squared Euclidean functional $L(v) = (N_2(v))^2$.
   - Pairwise row-distance matrices $D(F, X)$, open $N$-balls, constant-column addition and appending invariance, origin-fixing $N$-isometry invariance via Mazur–Ulam, row removal, and row-permutation equivariance $D(F, PX) = P D(F, X) P^T$.
   - Both column-asymptotic limit theorems for $H(X_1, \dots, X_m) = h(D(N_1, X_1), \dots, D(N_m, X_m))$: $H$ has a limit as column counts tend to $\infty$ iff $H$ is constant, and the set of limits along strictly increasing column-count sequences in $M(n)^{m=}$ equals the topological closure of the range of $H$.

2. **Nearest Neighbors & Robustness** (`NearestNeighborsAndRobustness.lean`):
   - Off-diagonal nearest-neighbor sets $\mathrm{NEAR}(F, X, i)$ and total count $\mathrm{NEAR}(N, X)$, sharp bounds $n \le \mathrm{NEAR}(N, X) \le n(n - 1)$ for $n > 1$, characterization of equality at $n(n - 1)$, symmetry obstruction $\mathrm{NEAR}(N, X) \ne n(n - 1) - 1$, and the empty-interior (thin-set) theorem showing $\{X \in M(n \times k) : \mathrm{NEAR}(N, X) > n\}$ contains no open $N$-ball of positive radius.
   - Column-addition robustness $\mathrm{ROB}^+(N, X, X')$ and column-removal robustness $\mathrm{ROB}^-(N, X)$: $[0, 1]$ bounds, constant-column and equal-rows invariance, rational grid discretization, dyadic difference injectivity, and the main upper bound $\mathrm{ROB}^+(N_p, X, X') \le n / \mathrm{NEAR}(N_p, X)$.

3. **Concordance, Correlation & Appendix Volume Integrals** (`ConcordanceAndCorrelation.lean`):
   - Concordance $\mathrm{CORD}(M, N, X)$: symmetry, rational grid $\{0/n, \dots, n/n\}$, eventual constancy of converging sequences, and impossibility of realizing or approximating an irrational constant $\delta$ at fixed $n$.
   - Exact 1D uniform expected nearest-neighbor distance $\frac{1}{(2L)^n} \int_{[-L, L]^n} \min_i |x_i|\,dx = \frac{L}{n + 1}$ (including $n = 1, 2, 3$ and the first-octant iterated integral $L / 96$) and divergence as $L \to \infty$.
   - Uniform and upper-triangular distance-matrix expectations, Hadamard covariance/variance identities, Pearson correlation $\rho(M, N, X)$, symmetry, Cauchy–Schwarz bound $|\rho| \le 1$, and constant-column invariance.
   - Appendix $k$-dimensional Lebesgue volume scaling $\mathrm{vol}(r B) = r^k \mathrm{vol}(B)$, Gamma-function expected radius $\Gamma(1 + 1/k) / (\lambda V_0)^{1/k}$, and $V_0$-independent scaled volume $(\Gamma(1 + 1/k))^k / \lambda$.

4. **Worked Examples & Formalization notes** (`WorkedExamples.lean`, `RobustnessExamples.lean`, `CorrelationExamples.lean`):
   - Formal verification of `Ex0`–`Ex9` and the exercise example, non-norm proof for $L(v) = (N_2(v))^2$, constant-column augmentation invariance remarks, and formal counterexamples and repairs for eight localized typographical or mathematical discrepancies in `arXiv:2411.12082v1` (detailed in `## Formalization Notes`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2411.12082.lean` | Root export module re-exporting all formalization components. |
| `Papers/arxiv-2411.12082/Defs.lean` | Row functionals, norm axioms (i)–(v), $N_p$, $L$, distance matrices, column ops, `NEAR`, `ROB⁺`, `ROB⁻`, `CORD`, and `ρ`. |
| `Papers/arxiv-2411.12082/DistanceMatrixLimits.lean` | Open $N$-balls, Mazur–Ulam isometry invariance, row removal/permutation, $p$-norm monotonicity, and column-asymptotic limit theorems. |
| `Papers/arxiv-2411.12082/NearestNeighborsAndRobustness.lean` | Nearest-neighbor bounds, symmetry obstruction, thin-set theorem, $\mathrm{ROB}^+$/$\mathrm{ROB}^-$ bounds, strict $p$-norm counterexample, dyadic injectivity, and $\mathrm{ROB}^+ \le n / \mathrm{NEAR}$. |
| `Papers/arxiv-2411.12082/ConcordanceAndCorrelation.lean` | Concordance grid/irrationality, uniform cube NN expectation $L/(n+1)$, correlation bounds, and appendix volume/Gamma integrals. |
| `Papers/arxiv-2411.12082/WorkedExamples.lean` | Worked examples `Ex0`–`Ex6`, `Ex2`/`Ex3'` constant-column counterexamples, and the `Ex5` row-5 counterexample, repair, and nearest neighbors. |
| `Papers/arxiv-2411.12082/RobustnessExamples.lean` | Worked example `Ex7` ($\mathrm{ROB}^-(N_p, Z) = 1/3$ plus a $4 \times 2$ $\mathrm{ROB}^- = 0$ witness), the Exercise example, and the `2j - 2i` collision. |
| `Papers/arxiv-2411.12082/CorrelationExamples.lean` | Worked examples `Ex8`–`Ex9`, non-norm proof for $L$, constant-column augmentation invariance remarks, and Appendix negative-sign integral check. |
