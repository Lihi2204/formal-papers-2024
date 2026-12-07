# Equilibria in a Hypercube Spatial Voting Model

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the preprint:

> A. Nicholas Day and J. Robert Johnson, *Equilibria in a Hypercube Spatial Voting Model*, `arXiv:2406.18466v1` (2024-06-26).

All compiled definitions, propositions, theorems, examples, and statement-boundary repairs in `main.tex` (`arXiv:2406.18466v1`) are proved inside `namespace Papers.arxiv_2406_18466` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero imported megatheorems, and zero open-conjecture hypotheses.

## Formalization Notes

The notes below record statement boundary conditions and calculation notes encountered when formalizing A. Nicholas Day and J. Robert Johnson, *Equilibria in a Hypercube Spatial Voting Model*, `arXiv:2406.18466v1` (2024-06-26, `main.tex`).

Every item below cites its exact compiled location in `main.tex` (`arXiv:2406.18466v1`) and is accompanied by a compiling counterexample on canonical hypercube probability distributions satisfying all standing and local assumptions, together with the amended theorem proved in Lean under standard Lean axioms.

---

### 1. Section 3, Proof of Theorem 2 (`main.tex`, lines 190 and 201): Even-$k$ Strictness and Even-$d$ Closing Bound

#### Compiled source text (`arXiv:2406.18466v1`)

Theorem 2 (`main.tex`, lines 150–159) states the sharp sufficient condition $w_i^0 \ge \frac{3}{4} - \frac{1}{4(d-1)}$ when $d$ is even. In the proof of Theorem 2, line 190 writes $\le \frac{3k - 2}{4}$ before deducing the strict even-$k$ average bound $w_i^0 < \frac{3}{4} - \frac{1}{2k}$ (displayed Eq. (2), line 196), and the concluding sentence on line 201 writes "$w_i^0 \geqslant \frac{3}{4} - \frac{1}{2d}$ when $d$ is even (in the later case the $k = d - 1$ bound is stronger than the $k = d$ bound)".

#### Note

Since $x_1 + \frac{x_2}{2} = P_1(\mathbf{0}, X) < \frac{1}{2}$ and $\frac{k + 2}{2} > 0$, line 190 is a strict inequality $< \frac{3k - 2}{4}$. In line 201, the $k = d - 1$ bound referenced in the parenthetical is $\frac{3}{4} - \frac{1}{4(d-1)}$ (matching the theorem statement on line 155), whereas the weaker quantity $\frac{3}{4} - \frac{1}{2d}$ written on line 201 does not guarantee an equilibrium for even $d \ge 4$: at $d = 4$, $\frac{3}{4} - \frac{1}{2 \cdot 4} = \frac{5}{8} < \frac{2}{3} = \frac{3}{4} - \frac{1}{4(4-1)}$.

#### Counterexample and amended statements

- **Counterexample (`Papers/arxiv_2406_18466/Sharpness.lean`)**: `Papers.arxiv_2406_18466.counterexample_even_two_mul_dim_bound` exhibits a probability distribution on $Q_4$ with $w_i^0 = \frac{5}{8} = \frac{3}{4} - \frac{1}{2 \cdot 4} > \frac{1}{2}$ for every coordinate $i \in \mathrm{Fin}\ 4$ that has no pure equilibrium.
- **Amended statements (`Papers/arxiv_2406_18466/EquilibriumBounds.lean`)**: `Papers.arxiv_2406_18466.exists_marginalZeroWeight_lt_even` proves the strict even-$k$ inequality (Eq. (2)), and `Papers.arxiv_2406_18466.isCubeEquilibrium_zero_of_ge_bound` and `Papers.arxiv_2406_18466.isCubeEquilibrium_majorityPoint_of_ge_bound` prove Theorem 2 verbatim with $\frac{3}{4} - \frac{1}{4(d-1)}$ for even $d$.

---

### 2. Section 3, Theorem 4 (`main.tex`, lines 226–232) and the Following $Q_3$ Example (`main.tex`, line 238): Strict Inequality $2m < t$ for Even $k$

#### Compiled source statement (`arXiv:2406.18466v1`)

Theorem 4 (`main.tex`, lines 226–232) states:

> Suppose that $0 \leqslant m \leqslant t/2$, $t \leqslant k \leqslant d$ and $\mu$ is a weighting on $Q_d$ with
> $$w_I^m \geqslant \frac{1}{2}\left(1 + \frac{\sum_{i=0}^m \binom{\lfloor\frac{k-1}{2}\rfloor}{t-i}\binom{\lceil\frac{k+1}{2}\rceil}{i}}{\binom{k}{t}}\right)$$
> for all $I \subseteq [d]$ with $|I| = t$, then there is no $X \in Q_d$ with $|X| = k$ and $P_1(X, \mathbf{0}) > \frac{1}{2}$.

Immediately afterward (`main.tex`, line 238), for the $Q_3$ distribution $\mu(0,0,1) = \mu(0,1,0) = \mu(1,0,0) = 0.3$, $\mu(1,1,1) = 0.1$, the text writes that at $t = 2, m = 1$, $w_I^1 = 0.9$ while the right-hand side of Eq. (3) is $\frac{1}{2}$ when $k = 2$ and $\frac{1}{2}$ when $k = 3$.

#### Note

In the proof of Theorem 4 (`main.tex`, line 263), the authors write: *"The condition $m < \frac{t}{2}$ means that the coefficient of $x_2$ is less than $\frac{1}{2}\binom{k}{t}$"*. When $k$ is even and $t = 2m$ ($m \ge 1$, $t \le k \le d$), the tie set $T(X, \mathbf{0})$ is nonempty and its contribution coefficient is

$$\sum_{i=0}^m \binom{k/2}{2m - i}\binom{k/2}{i} = \frac{1}{2}\left(\binom{k}{2m} + \binom{k/2}{m}^2\right) > \frac{1}{2}\binom{k}{2m}.$$

Concentrating voter weight on layer $k/2$ allows $P_1(X, \mathbf{0}) > \frac{1}{2}$ even when $w_i^0 > \frac{1}{2}$ for all $i$ and $w_I^m$ strictly exceeds the stated threshold for every $t$-element subset $I$. In addition, in the $Q_3$ example at $k = 3, t = 2, m = 1$, the right-hand side of Eq. (3) evaluates to $\frac{1}{2}\left(1 + \frac{\binom{1}{2}\binom{2}{0} + \binom{1}{1}\binom{2}{1}}{\binom{3}{2}}\right) = \frac{5}{6}$ rather than $\frac{1}{2}$ (still satisfied by $w_I^1 = \frac{9}{10} \ge \frac{5}{6}$).

#### Counterexample and amended statements

- **Counterexample (`Papers/arxiv_2406_18466/Sharpness.lean` and `EquilibriumBounds.lean`)**:
  - `Papers.arxiv_2406_18466.counterexample_subcubeWeight_boundary_even` sets $d = 4, k = 4, t = 2, m = 1$ ($0 \le m \le t/2$ and $t \le k \le d$) and proves that `evenSubcubeCounterexampleDist` is a probability distribution on $Q_4$ satisfying $w_i^0 = \frac{41}{80} > \frac{1}{2}$ for all $i \in \mathrm{Fin}\ 4$ and $w_I^1 = \frac{4}{5} \ge \frac{3}{4} = \mathrm{subcubeThreshold}\ 4\ 2\ 1$ for every $2$-element subset $I$, yet $|\mathbf{1}| = 4$ and $P_1(\mathbf{1}, \mathbf{0}) = \frac{21}{40} > \frac{1}{2}$ (so no equilibrium exists).
  - `Papers.arxiv_2406_18466.subcubeThreshold_three_two_one` proves `subcubeThreshold 3 2 1 = 5 / 6`.
- **Amended statements (`Papers/arxiv_2406_18466/EquilibriumBounds.lean` and `Sharpness.lean`)**:
  - `Papers.arxiv_2406_18466.not_cubePayoff₁_gt_half_of_subcubeWeight_ge` proves Theorem 4 for all $k$ under strict inequality `2 * m < t` (matching line 263 of the proof).
  - `Papers.arxiv_2406_18466.not_cubePayoff₁_gt_half_of_subcubeWeight_ge_odd` proves Theorem 4 for `2 * m ≤ t` (`1 ≤ t ≤ k`) whenever `k` is odd (where $T(X, \mathbf{0}) = \emptyset$), which applies at $k = 3, t = 2, m = 1$ to establish `Papers.arxiv_2406_18466.isCubeEquilibrium_subcubeBenchmarkDist_zero`.

---

### 3. Section 3, Theorem 5 (`main.tex`, lines 276–312): Majority Lower Bound $c > \frac{1}{2}$ and Even-$d$ Final-Coordinate Marginal

#### Compiled source statement (`arXiv:2406.18466v1`)

Theorem 5 (`main.tex`, lines 276–281) states that for any odd $d$ and $c < \frac{3}{4} - \frac{1}{4d}$ (respectively even $d$ and $c < \frac{3}{4} - \frac{1}{4(d-1)}$), there is a distribution on $Q_d$ with $w_i^0 = c$ for all $i$ which has no equilibrium. For even $d$, the proof (`main.tex`, lines 303–309) defines $\mu(X) = \frac{1}{2} - \epsilon$ at $X = \mathbf{0}$, $(\frac{1}{2} + \epsilon)\binom{d-1}{d/2}^{-1}$ when $X_d = 0$ and $|X| = \frac{d}{2}$, and $0$ otherwise.

#### Note

1. **Lower bound on $c$ and low dimensions**: Under Section 3's convention $w_i^0 > \frac{1}{2}$ (`main.tex`, line 130), $c$ must satisfy $\frac{1}{2} < c$ (which also requires $d \ge 3$ for odd $d$ and $d \ge 4$ for even $d$, since the upper bound equals $\frac{1}{2}$ for $d \in \{1, 2\}$). Without $\frac{1}{2} < c$, every probability distribution on $Q_d$ has an equilibrium whenever $d \le 2$, whenever $c \le \frac{1}{4} + \frac{1}{4d}$ (odd $d$) or $c \le \frac{1}{4} + \frac{1}{4(d-1)}$ (even $d$), and at $(d, c) = (3, \frac{1}{2})$.
2. **Even-$d$ construction marginals**: Because the displayed formula on lines 303–309 is supported entirely on $\{X \in Q_d : X_d = 0\}$, its final marginal zero weight is $w_d^0 = 1$ rather than $c$. Taking the product of the $(d-1)$-dimensional odd construction with an independent $\mathrm{Bernoulli}(1 - c)$ coordinate on bit $d$ restores $w_i^0 = c$ for all $i \in [d]$ while preserving $P_1([d-1], \mathbf{0}) > \frac{1}{2}$.

#### Counterexamples and amended statements

- **Counterexamples (`Papers/arxiv_2406_18466/Sharpness.lean`)**:
  - `Papers.arxiv_2406_18466.exists_isCubeEquilibrium_dim_le_two`, `exists_isCubeEquilibrium_of_le_quarter_add_odd`, `exists_isCubeEquilibrium_of_le_quarter_add_even`, and `exists_isCubeEquilibrium_dim_three_balanced` prove that equilibria always exist in those regimes.
  - `Papers.arxiv_2406_18466.counterexample_literal_evenNonEquilib_marginals` proves on $Q_4$ that for every $\epsilon \in (0, \frac{1}{2})$, the literal $X_4 = 0$ formula (`literalEvenNonEquilibDist ε`) is a probability distribution with $w_4^0 = 1 \ne \frac{2}{3} - \frac{2}{3}\epsilon = w_1^0$.
- **Amended statements (`Papers/arxiv_2406_18466/Sharpness.lean`)**:
  - `Papers.arxiv_2406_18466.exists_not_isCubeEquilibrium_odd` and `exists_not_isCubeEquilibrium_even` prove Theorem 5 for all $\frac{1}{2} < c < \frac{3}{4} - \frac{1}{4d}$ (odd $d$) and $\frac{1}{2} < c < \frac{3}{4} - \frac{1}{4(d-1)}$ (even $d > 0$) via `oddNonEquilibDist` and the Bernoulli-product construction `evenNonEquilibDist`, alongside the symmetric lower-tail theorems `exists_not_isCubeEquilibrium_odd_low` and `exists_not_isCubeEquilibrium_even_low`.

---

### 4. Section 4, Example 2 (`main.tex`, lines 328–337): Normalization Factor $2^{-(d-1)}$ and Parity Reversal Modulo $4$

#### Compiled source text (`arXiv:2406.18466v1`)

For odd $d$, Example 2 defines $\mu(X) = 2^{-d-1}$ for $|X|$ even and $0$ for $|X|$ odd, and states (`main.tex`, line 336): *"If $|A|$ is even (so $|A^c|$ is odd) then $P_1(A^c, A) > \frac{1}{2}$. It follows that the pair $(A, B)$ is an equilibrium if and only both $A$ and $B$ are odd parity vertices."*

#### Note

1. **Normalization**: For $d \ge 1$, $Q_d$ has $2^{d-1}$ even-weight vertices, so $2^{d-1} \cdot 2^{-d-1} = \frac{1}{4} \ne 1$; the normalized probability weight is $2^{-(d-1)}$ (`parityEvenDist`), which satisfies $w_i^0 = \frac{1}{2}$ for all $d \ge 2$ (whereas for $d = 1$, $w_0^0 = 1$).
2. **Dependence on $d \bmod 4$**: Writing $d = 2m + 1$, exact summation over the antipodal Voronoi cell gives
   $$P_1(B^c, B) = \frac{1}{2} + 2^{-(2m+1)} (-1)^{|B| + m + 1} \binom{2m}{m}.$$
   When $d \equiv 3 \pmod 4$ ($m$ odd), $(-1)^{|B| + m + 1} = (-1)^{|B|}$, so $P_1(B^c, B) > \frac{1}{2} \iff |B|$ is even, and $(A, B)$ is an equilibrium iff both $|A|$ and $|B|$ are odd. When $d \equiv 1 \pmod 4$ ($m$ even, e.g. $d = 5$), the sign reverses: $(-1)^{|B| + m + 1} = -(-1)^{|B|}$, so $P_1(B^c, B) > \frac{1}{2} \iff |B|$ is odd, and $(A, B)$ is an equilibrium iff both $|A|$ and $|B|$ are **even**.

#### Counterexamples and amended statements

- **Counterexamples (`Papers/arxiv_2406_18466/Sharpness.lean`)**:
  - `Papers.arxiv_2406_18466.sum_literalParityEvenWeight_eq_one_fourth` proves that the literal $2^{-(d+1)}$ weight sums to $\frac{1}{4}$ for every $d \ge 1$.
  - `Papers.arxiv_2406_18466.counterexample_parityEvenDist_dim_five` proves on $Q_5$ ($d = 5$ odd, balanced $w_i^0 = \frac{1}{2}$) that $(\mathbf{0}, \mathbf{0})$ (even parity) is an equilibrium of `parityEvenDist 5`, whereas $(![1,0,0,0,0], ![1,0,0,0,0])$ (odd parity) is not.
- **Amended statements (`Papers/arxiv_2406_18466/BalancedCase.lean`)**:
  - `Papers.arxiv_2406_18466.cubePayoff₁_parityEvenDist_compl`, `isCubeEquilibrium_parityEvenDist_iff_mod_four_eq_three`, `isCubeEquilibrium_parityEvenDist_iff_mod_four_eq_one`, and `isCubeEquilibrium_parityEvenDist_one_iff` give the exact payoff formula and equilibrium characterization for every odd $d$.

---

### 5. Section 4, Example 3 (`main.tex`, lines 358 and 360): Exact Payoff Expressions on $Q_5$

#### Compiled source text (`arXiv:2406.18466v1`)

In Example 3 on $Q_5$ (`balancedNoEquilibDist ε`), line 358 writes "$P_1(X, 11111) = w(0) + 6w(2) = \frac{7}{16} - \frac{1}{16}\epsilon < \frac{1}{2}$" for $|X| = 2$, and line 360 writes "$P_1(X, 11100) = 3w(4) + 5w(2) = \frac{1}{2} - \frac{1}{8} < \frac{1}{2}$ (the remaining cases with $|X| = 2$ follow by symmetry)" for $X = 01111$.

#### Note

For $|X| = 2$, the weight-$2$ vertices strictly closer to $X$ than to $11111$ consist of $X$ itself (distance $0 < 3$) together with the $2 \cdot 3 = 6$ weight-$2$ vertices overlapping $X$ in one coordinate (distance $2 < 3$), giving $7$ weight-$2$ vertices rather than $6$: $w(0) + 7w(2) = \frac{1}{2} - \frac{\epsilon}{8}$. On line 360 ($|X| = 4$), $3w(4) + 5w(2) = \frac{1}{2} - \frac{\epsilon}{8}$ (retaining the factor $\epsilon$). Both exact payoffs remain strictly less than $\frac{1}{2}$ for every $\epsilon > 0$, so Example 3's conclusion ($0 < \epsilon < \frac{3}{5}$ yields no equilibrium) holds unchanged.

#### Counterexamples and amended statements

- **Exact evaluations and main theorem (`Papers/arxiv_2406_18466/BalancedCase.lean`)**:
  - `Papers.arxiv_2406_18466.cubePayoff₁_balancedNoEquilibDist_norm_two` proves $P_1(X, \mathbf{1}) = \frac{1}{2} - \frac{\epsilon}{8}$ for all $|X| = 2$ (differing from $\frac{7}{16} - \frac{\epsilon}{16}$ for $\epsilon \ne 1$, e.g. at $\epsilon = \frac{1}{4}$ inside $(0, \frac{3}{5})$ where $\frac{1}{2} - \frac{\epsilon}{8} = \frac{15}{32} \ne \frac{27}{64} = \frac{7}{16} - \frac{\epsilon}{16}$).
  - `Papers.arxiv_2406_18466.cubePayoff₁_balancedNoEquilibDist_four_canonical` proves $P_1(01111, 11100) = \frac{1}{2} - \frac{\epsilon}{8}$ (differing from $\frac{3}{8}$ for $\epsilon \ne 1$).
  - `Papers.arxiv_2406_18466.not_exists_isCubeEquilibrium_balancedNoEquilibDist` proves that `balancedNoEquilibDist ε` has no pure equilibrium for all $0 < \epsilon < \frac{3}{5}$.

---

### 6. Section 5, Near-$\frac{3}{4}$ Mixed Product Example (`main.tex`, line 400): Choice of $p_1$

#### Compiled source text (`arXiv:2406.18466v1`)

Following Theorem 6, line 400 states:

> Notice that by choosing $\alpha = \frac{1}{2} + \epsilon$, $p_1 = \frac{1}{2} - \epsilon$, $p_2 = \frac{1}{2} + \epsilon$ and $d$ large we get an example with no equilibrium in which $w_i^0 = (1 - \alpha)(1 - p_1) + \alpha(1 - p_2)$ can be made arbitrarily close to $\frac{3}{4}$, asymptotically matching the bound in Theorem 2.

#### Note

Substituting $\alpha = \frac{1}{2} + \epsilon$, $p_1 = \frac{1}{2} - \epsilon$, and $p_2 = \frac{1}{2} + \epsilon$ ($0 < \epsilon < \frac{1}{2}$) yields

$$w_i^0 = \left(\frac{1}{2} - \epsilon\right)\left(\frac{1}{2} + \epsilon\right) + \left(\frac{1}{2} + \epsilon\right)\left(\frac{1}{2} - \epsilon\right) = \frac{1}{2} - 2\epsilon^2 < \frac{1}{2},$$

so the majority point is $\mathbf{1}$ rather than $\mathbf{0}$, and because $p_1(1 - p_1) = p_2(1 - p_2) = \frac{1}{4} - \epsilon^2$ with $\alpha > \frac{1}{2}$, $(\mathbf{1}, \mathbf{1})$ is in fact a pure equilibrium for **every** dimension $d \in \mathbb{N}$. Setting $p_1 = \epsilon$ instead of $\frac{1}{2} - \epsilon$ (with $0 < \epsilon < \frac{1}{6}$, $\alpha = \frac{1}{2} + \epsilon$, $p_2 = \frac{1}{2} + \epsilon$) gives $w_i^0 = \frac{3}{4} - \frac{3}{2}\epsilon > \frac{1}{2}$, which approaches $\frac{3}{4}$ as $\epsilon \to 0^+$ while $\alpha > \frac{1}{2}$ ensures no equilibrium exists for all sufficiently large $d$.

#### Counterexample and amended statements

- **Counterexample (`Papers/arxiv_2406_18466/ProductMixtures.lean`)**: `Papers.arxiv_2406_18466.example_mixProd_literal_source_parameters` proves that for every $0 < \epsilon < \frac{1}{2}$, `mixProdDist d (1 / 2 + ε) (1 / 2 - ε) (1 / 2 + ε)` has marginal zero weight $\frac{1}{2} - 2\epsilon^2$ and admits `(cubeOne d, cubeOne d)` as a pure equilibrium for all $d \in \mathbb{N}$.
- **Amended statements (`Papers/arxiv_2406_18466/ProductMixtures.lean`)**: `Papers.arxiv_2406_18466.example_mixProd_near_three_quarters` and `Papers.arxiv_2406_18466.exists_mixProd_near_three_quarters_no_equilibrium` prove that `mixProdDist d (1 / 2 + ε) ε (1 / 2 + ε)` ($0 < \epsilon < \frac{1}{6}$) has $w_i^0 = \frac{3}{4} - \frac{3}{2}\epsilon > \frac{1}{2}$ and no equilibrium for all sufficiently large $d$.

## Source & Attribution

- **Title**: *Equilibria in a Hypercube Spatial Voting Model*
- **Author(s)**: A. Nicholas Day, J. Robert Johnson
- **Copyright**: Copyright © 2024 A. Nicholas Day, J. Robert Johnson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.18466 (`arXiv:2406.18466v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2406_18466.lean` and `Papers/arxiv_2406_18466/*.lean`) and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Overview

Two candidates choose positions $A, B$ in a metric space $\mathcal{X}$ equipped with a voter probability distribution $\mu$. Voters strictly closer to one candidate vote for that candidate (`voronoiCell`), while equidistant voters split their vote equally (`voronoiTie`). The paper studies the discrete binary hypercube $Q_d = \{0, 1\}^d$ (`Fin d → Fin 2`) equipped with the Hamming metric (`hammingDist`), representing voter preferences across $d$ binary issues.

This formalization covers all mathematical sections (Sections 1–5; Section 6 discusses open directions for future work) of `arXiv:2406.18466v1` under standard Lean axioms:

1. **General metric Voronoi game, hypercube specialization, symmetries, and uniform measure** (`VoronoiGame.lean`): defines `voronoiCell`, `voronoiTie`, `voronoiPayoff₁`, `voronoiPayoff₂`, `IsVoronoiBestResponse`, `IsVoronoiEquilibrium`, and `IsLocalVoronoiEquilibrium` on an arbitrary metric/measurable space, bridges them to `GameTheory.IsBestResponse`, `GameTheory.IsNashEquilibrium`, and `GameTheory.IsNashEquilibriumOn`, and proves exact equivalence with the discrete hypercube game (`cubePayoff₁`, `IsCubeEquilibrium`, `IsLocalCubeEquilibrium`) on `Hamming (fun _ : Fin d ↦ Fin 2)` under `(hμ.toPMF.map Hamming.toHamming).toMeasure`. Formalizes coordinate marginal zero weights $w_i^0$ (`marginalZeroWeight`), the majority point $M$ (`majorityPoint`), coordinate-flip and coordinate-permutation symmetries (`cubeFlipEquiv`, `cubePermEquiv`), and the uniform-measure theorem (`isCubeEquilibrium_uniformCubeDist`).
2. **Equilibrium uniqueness, marginal bounds, and co-dimension $t$ subcube conditions** (`EquilibriumBounds.lean`): proves Proposition 1 (`eq_zero_of_isCubeEquilibrium` and `eq_majorityPoint_of_isCubeEquilibrium`) showing that when $w_i^0 \ne 1/2$ for all $i$, any pure equilibrium must co-locate at the majority point; proves the odd/even layer double-counting bounds (`exists_marginalZeroWeight_lt_odd`, `exists_marginalZeroWeight_lt_even`, corresponding to Eqs. (1) and (2)), Theorem 2, the global Hypercube Median Voter Theorem (`isCubeEquilibrium_zero_of_ge_bound`, `isCubeEquilibrium_majorityPoint_of_ge_bound`), and Theorem 3, the $k$-local equilibrium condition (`isLocalCubeEquilibrium_zero_of_ge_bound`); and proves Theorem 4, the generalized co-dimension $t$ subcube bound (`not_cubePayoff₁_gt_half_of_subcubeWeight_ge` for $2m < t \le k$ and `not_cubePayoff₁_gt_half_of_subcubeWeight_ge_odd` for odd $k$ with $2m \le t$).
3. **Sharpness constructions, low-dimensional equilibria, benchmarks, and counterexamples** (`Sharpness.lean`): constructs `oddNonEquilibDist` and `evenNonEquilibDist` proving Theorem 5 (`exists_not_isCubeEquilibrium_odd` and `exists_not_isCubeEquilibrium_even`) for $c \in (1/2, 3/4 - 1/(4d))$ (odd $d$) and $c \in (1/2, 3/4 - 1/(4(d-1)))$ (even $d > 0$), together with the symmetric lower-tail theorems, universal equilibrium existence for $d \le 2$ (`exists_isCubeEquilibrium_dim_le_two`) and balanced $d = 3$ (`exists_isCubeEquilibrium_dim_three_balanced`), the Section 1 five-voter $Q_3$ example (`fiveVoterDist`), the Section 3 $Q_3$ subcube example (`subcubeBenchmarkDist`), and concrete counterexamples witnessing the boundary conditions documented in `## Formalization Notes`.
4. **The balanced $w_i^0 = 1/2$ case** (`BalancedCase.lean`): defines `majoritySubcube`, proves that every equilibrium pair lies inside `majoritySubcube μ` (`mem_majoritySubcube_of_isCubeEquilibrium`), and formalizes Examples 1–3 of Section 4: all pairs in equilibrium under `uniformCubeDist` (`balanced_and_isCubeEquilibrium_uniformCubeDist`), exact antipodal payoffs and parity characterizations mod $4$ under `parityEvenDist` (`cubePayoff₁_parityEvenDist_compl`, `isCubeEquilibrium_parityEvenDist_iff_mod_four_eq_three`, `isCubeEquilibrium_parityEvenDist_iff_mod_four_eq_one`), and the balanced $5$-dimensional distribution `balancedNoEquilibDist ε` having no equilibria for $0 < \varepsilon < 3/5$ (`not_exists_isCubeEquilibrium_balancedNoEquilibDist`, `exists_balanced_no_isCubeEquilibrium`).
5. **Monotone distributions, product measures, and subcube restrictions** (`SubcubeRestriction.lean`): constructs inclusion-preserving matchings between complementary layers of a subcube via Hall's marriage theorem (`exists_layer_subset_bij`), proves equilibrium existence for antitone/monotone distributions (`isCubeEquilibrium_zero_of_antitone`, `isCubeEquilibrium_one_of_monotone`) and heterogeneous/homogeneous product distributions (`isCubeEquilibrium_productCubeDist`), and proves Proposition 7 (`cubePayoff₁_eq_subcubeRestriction`, `cubePayoff₁_zero_eq_subcubeRestriction`).
6. **Mixtures of two product measures** (`ProductMixtures.lean`): defines `mixProdDist`, `binomTailHalf` ($x_d(p)$), and `mixProdPayoffSeq` ($a_d$), establishes the odd/even step identities, strict monotonicity in $p \in (0, 1)$, and Chebyshev limits $x_d(p) \to 1$ ($p > 1/2$) and $x_d(p) \to 0$ ($p < 1/2$), and proves Theorem 6 (`mix_prod_dichotomy` and `mix_prod_asymptotic_iff`) showing that under $w_i^0 > 1/2$, either $(\mathbf{0}, \mathbf{0})$ is an equilibrium or $\mathbf{1}$ is a best response to $\mathbf{0}$, with the second alternative holding for all sufficiently large $d$ if and only if $\alpha > 1/2$.

See `## Formalization Notes` for a summary of statement boundary conditions and example calculations together with their formalized counterexamples and amended theorems.

## Section-to-Module Mapping

| Paper section (`arXiv:2406.18466v1`) | Source items | Lean module | Key declarations |
|:--- |:--- |:--- |:--- |
| Section 1 (Introduction) | 5-voter $Q_3$ example, uniform-measure observation, $2$-local equilibrium | `VoronoiGame.lean`, `Sharpness.lean` | `uniformCubeDist`, `isCubeEquilibrium_uniformCubeDist`, `fiveVoterDist`, `cubePayoff₁_fiveVoterDist_cubeOne_zero`, `cubePayoff₁_fiveVoterDist_gt_zero_cubeOne`, `not_exists_isCubeEquilibrium_fiveVoterDist`, `isLocalCubeEquilibrium_fiveVoterDist_two` |
| Section 2 (Set-up and Notation) | Metric Voronoi game, hypercube game, metric & Nash bridges | `VoronoiGame.lean` | `voronoiCell`, `voronoiTie`, `voronoiPayoff₁`, `IsVoronoiEquilibrium`, `cubeVoronoiCell`, `cubePayoff₁`, `IsCubeEquilibrium`, `isCubeEquilibrium_iff_isVoronoiEquilibrium`, `isCubeEquilibrium_iff_isNashEquilibrium` |
| Section 3 (Conditions for Equilibria) | Marginal weights, majority point, Proposition 1, Theorem 2, Theorem 3, Theorem 4 | `VoronoiGame.lean`, `EquilibriumBounds.lean` | `marginalZeroWeight`, `majorityPoint`, `eq_zero_of_isCubeEquilibrium`, `isCubeEquilibrium_zero_of_ge_bound`, `isLocalCubeEquilibrium_zero_of_ge_bound`, `subcubeWeight`, `subcubeThreshold`, `not_cubePayoff₁_gt_half_of_subcubeWeight_ge`, `not_cubePayoff₁_gt_half_of_subcubeWeight_ge_odd` |
| Section 3 (Sharpness & $Q_3$ example) | $Q_3$ subcube example, Theorem 5, boundary counterexamples | `Sharpness.lean` | `subcubeBenchmarkDist`, `isCubeEquilibrium_subcubeBenchmarkDist_zero`, `oddNonEquilibDist`, `evenNonEquilibDist`, `exists_not_isCubeEquilibrium_odd`, `exists_not_isCubeEquilibrium_even`, `counterexample_subcubeWeight_boundary_even` |
| Section 4 (The Balanced $w_i^0 = 1/2$ case) | Majority subcube, Examples 1, 2, and 3 | `BalancedCase.lean`, `Sharpness.lean` | `majoritySubcube`, `mem_majoritySubcube_of_isCubeEquilibrium`, `balanced_and_isCubeEquilibrium_uniformCubeDist`, `parityEvenDist`, `isCubeEquilibrium_parityEvenDist_iff_mod_four_eq_three`, `isCubeEquilibrium_parityEvenDist_iff_mod_four_eq_one`, `balancedNoEquilibDist`, `not_exists_isCubeEquilibrium_balancedNoEquilibDist` |
| Section 5 (Mix of Product Measures) | Monotone & product distributions, Proposition 7, Theorem 6 | `SubcubeRestriction.lean`, `ProductMixtures.lean` | `exists_layer_subset_bij`, `isCubeEquilibrium_zero_of_antitone`, `isCubeEquilibrium_productCubeDist`, `subcubeRestriction`, `cubePayoff₁_zero_eq_subcubeRestriction`, `mixProdDist`, `binomTailHalf`, `mix_prod_dichotomy`, `mix_prod_asymptotic_iff`, `example_mixProd_two_thirds`, `example_mixProd_near_three_quarters` |

## Verification

From the repository root, build and check the umbrella module and its axioms with:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2406_18466
```
