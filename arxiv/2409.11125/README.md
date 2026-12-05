# Formalization of `arxiv-2409.11125`

## Source & Attribution

- **Title**: *Arbitrarily Finely Divisible Matrices*
- **Author(s)**: Priyanka Joshi, Helena Šmigoc
- **Copyright**: Copyright © 2024 Priyanka Joshi, Helena Šmigoc (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.11125 (`arXiv:2409.11125v1`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of Priyanka Joshi and Helena Šmigoc, *Arbitrarily Finely Divisible Matrices* (`arXiv:2409.11125v1`, `AFDmatrices.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- **Root export**: [`Papers/arxiv_2409_11125.lean`](Papers/arxiv_2409_11125/) (`Papers.arxiv_2409_11125`)
- **Section 2 — Notation, Root Exponents, and Root Limits**:
  - [`Basic.lean`](Papers/arxiv_2409_11125/Basic.lean): arithmetic progressions $a\mathbb{N}+b$, coprime sets $\mathcal{CP}(n)$, row-stochastic matrices $\mathcal{S}_n^+$, directed cycles $C_n$, permutation similarity $\stackrel{P}{\sim}$, nonzero spectrum $\sigma_*(A)$, algebraic multiplicity $\mathrm{mult}(\lambda, A)$, left/right generalized eigenspaces, root exponents $\mathcal{P}_{\mathcal{S}}(A)$, matrix roots $\mathcal{R}_{\mathcal{S}}(A)$, root limit sets $\mathcal{L}_{\mathcal{S}}(A)$ (Definition 2.1), infinite divisibility, arbitrary fine divisibility (Definition 4.3), stationary distributions, and multiplicity rearrangement matrices $M(A, L)$ (Definition 3.3).
- **Section 3 — Complex Matrix Roots and Multiplicity Rearrangement**:
  - [`JordanCanonicalForm.lean`](Papers/arxiv_2409_11125/JordanCanonicalForm.lean): direct-sum and sigma-indexed block-diagonal matrix API, Jordan block characteristic polynomials, Jordan block size multisets via kernel dimensions of $(A - \lambda I)^k$, similarity invariance, and Jordan canonical form existence (`exists_jcf_sigmaBlockDiagEquiv`, `exists_jcf_nonzero_nilpotent`).
  - [`JordanRoots.lean`](Papers/arxiv_2409_11125/JordanRoots.lean): Jordan block $p$-th root construction (`jordanBlockRoot`), polynomial membership in $\mathbb{C}[J_k(\lambda)]$, uniqueness of Jordan block $p$-th roots, and Higham–Lin root characterizations for nonsingular and singular complex matrices (Theorems 3.1 and 3.2).
  - [`ComplexLimits.lean`](Papers/arxiv_2409_11125/ComplexLimits.lean): vanishing nilpotent part and $\{0\} \cup S^1$ spectral dichotomy for $L \in \mathcal{L}_{\mathbb{C}}(A)$ (Proposition 3.1) and complex multiplicity rearrangement theorem (Theorem 3.4).
  - [`MultRearrangementCases.lean`](Papers/arxiv_2409_11125/MultRearrangementCases.lean): simultaneous diagonalizability for simple eigenvalues (Corollary 3.5), real conjugate and parity constraints (Proposition 3.2), irreducible stochastic $(1, 1)$-entry isolation (Proposition 3.3), and left generalized eigenspace counterparts (Remark 3.6).
- **Section 4 — $\mathcal{P}_+(A)$ and $\mathcal{L}_+(A)$ for Irreducible Stochastic Matrices**:
  - [`StochasticLimits.lean`](Papers/arxiv_2409_11125/StochasticLimits.lean): diagonal similarity reduction to row-stochastic matrices, divisibility and coprime-to-index constraints on $\mathcal{P}_+(A)$ (Lemma 4.1), directed-cycle classification of unimodular irreducible stochastic matrices (Lemma 4.2), nonemptiness, stationary-distribution invariance, and irreducible block-diagonal structure of $L \in \mathcal{L}_+(A)$ (Proposition 4.1), direct-sum cycle structure in the nonsingular case (Theorem 4.4), block-cycle order characterization (Proposition 4.2), and commuting infinitely divisible lifting (Theorem 4.5, repaired under commuting generators/roots).
- **Section 5 — Stochastic Roots of $2 \times 2$ Stochastic Matrices**:
  - [`TwoByTwo.lean`](Papers/arxiv_2409_11125/TwoByTwo.lean): spectral diagonalization, parametric roots $B(\mu)$, complete classification of $\mathcal{P}_+(A)$ (Proposition 5.1, repaired at $i = 0$), singular idempotent boundary remark (Remark 5.1), and complete classification of $\mathcal{L}_+(A)$ and finiteness of $\mathcal{P}_+(A)$ (Corollary 5.2).
- **Section 6 — $3 \times 3$ Circulant Stochastic Matrices**:
  - [`CirculantThree.lean`](Papers/arxiv_2409_11125/CirculantThree.lean): parametric family $\Gamma(s, t)$, multiplicative group law, Fourier diagonalization, permutation symmetries (Lemma 6.1), nonnegativity intervals for $\hat{\gamma}(s, t)$ and $\Gamma(s, t)$ (Lemma 6.2 repaired on $I_{-\pi/2}^-(s)$ and Proposition 6.1), explicit $c$-th roots $B(c, k)$, floor/ceiling convergent sequences, and sign-reflection reduction (Lemma 6.3).
  - [`CirculantThreeLimits.lean`](Papers/arxiv_2409_11125/CirculantThreeLimits.lean): local angle criterion around $0$ (Lemma 6.4 repaired at $(s, t) = (0, 0)$), Karpelevich eigenvalue-angle inequality, characterization $I_3 \in \mathcal{L}_+(\Gamma(s_0, t_0)) \iff \sqrt{3}|t_0| \le s_0$ (Proposition 6.2), two-sequence remark (Remark 6.5), $3q$-root identities (Lemma 6.6), infinitely divisible $3 \times 3$ circulants and transposition limits at $t_0 = 0$ (Theorem 6.7 repaired), $C_3 / C_3^2$ limit criteria (Corollary 6.8), and non-infinitely-divisible AFD example (Example 6.8.1).
- **Section 7 — Arbitrarily Finely Divisible Rank-Two Matrices**:
  - [`RankTwoSpectral.lean`](Papers/arxiv_2409_11125/RankTwoSpectral.lean): block-rank-two matrix algebra, irreducibility, characteristic polynomial, root exponents in the positive and negative eigenvalue regimes, and spectral-projector rank-two reduction lemmas.
  - [`RankTwo.lean`](Papers/arxiv_2409_11125/RankTwo.lean): complete classification of arbitrarily finely divisible rank-two irreducible stochastic matrices and their root exponent sets $\mathcal{P}_+(A)$ (Theorem 7.1).
  - [`RankTwoExample.lean`](Papers/arxiv_2409_11125/RankTwoExample.lean): explicit $4 \times 4$ rank-two family admitting infinitely many irreducible stochastic root limits $L_I(1/2, \gamma) \in \mathcal{L}_+(A)$ for $\gamma \in [0, 3/4]$ (Example 7.1.1).
- **Worked Examples**:
  - [`Examples.lean`](Papers/arxiv_2409_11125/Examples.lean): $6 \times 6$ non-commuting conjugation limit example with constant multiplicity rearrangement matrix (Example 3.5.1), $4 \times 4$ singular irreducible limit families (Example 4.3.1), $4 \times 4$ $C_2 \oplus C_2$ eigenspace inclusion analysis (Example 4.4.1), and $3 \times 3$ nonsingular $M$-matrix example with $\mathcal{P}_+(A) = 2\mathbb{N}+1$ and $\mathcal{L}_+(A) = \{L\}$ (Example 4.5.1).
- **Shared Library Modules**:
  - `PaperLib/LinearAlgebra/Matrix/StochasticBlocks.lean`: directed cycle matrices, permutation similarity, sigma-indexed block-diagonal matrices, AM-GM stochastic permutation criterion, and Berman–Plemmons positive-left-eigenvector block decomposition.
  - `PaperLib/LinearAlgebra/Matrix/StochasticDivisible.lean`: block-cycle order characterizations, Kingman Metzler zero-row-sum exponential semigroups, commuting-root lifting, and Higham–Lin $p$-th roots of nonsingular $M$-matrices.
  - `PaperLib/LinearAlgebra/Matrix/SpectralConvergence.lean`: characteristic-polynomial coefficient continuity, Cauchy root bounds and root clustering, power-root modulus dichotomy, and complex-conjugate generalized eigenspace symmetry for real matrices.

## Formalization Notes

This section documents five local statement discrepancies and unstated boundary cases identified while formalizing Priyanka Joshi and Helena Šmigoc, *Arbitrarily Finely Divisible Matrices* (`arXiv:2409.11125v1`, `AFDmatrices.tex`). Each item below is accompanied by a compiling Lean 4 counterexample on genuine canonical stochastic matrices and the sharp repaired statement proved in `Papers/arxiv_2409_11125/`.

---

### 1. Proposition 5.1(2): Domain boundary $i = 0$ ($1 \le b < 3$)

- **Source location**: `AFDmatrices.tex`, Section 5, Proposition 5.1(2) (lines 801–804).
- **Discrepancy**: In `arXiv:2409.11125v1`, Section 2 defines $\mathbb{N} = \{1, 2, 3, \ldots\}$ (and uses $\mathbb{N}_0 = \{0, 1, 2, \ldots\}$ when $0$ is included, as in Proposition 5.1(3) on line 805). Proposition 5.1(2) states:
  > $\mathcal{P}_+(A) = \{1, 3, \ldots, 2i+1\}$ for $i \in \mathbb{N}$ if and only if $-1 < s + t - 1 < 0$, $s \neq t$ and $i$ is the largest natural number such that $2i+1 \le b$, where $b := \frac{|\log|s+t-1||}{|\log(1-s) - \log(1-t)|}$.

  When $-1 < s + t - 1 < 0$, $s \neq t$, and $1 \le b < 3$, no $i \in \mathbb{N}$ ($i \ge 1$) satisfies $2i + 1 \le b$, whereas $c = 1$ always satisfies $A^1 = A \in \mathcal{S}_2^+$ so $\mathcal{P}_+(A) = \{1\}$ (corresponding to $i = 0 \in \mathbb{N}_0$).
- **Counterexample (`Papers/arxiv_2409_11125/TwoByTwo.lean`)**: `twoByTwoStochastic_zero_half_counterexample` constructs $A = \begin{pmatrix} 1/2 & 1/2 \\ 1 & 0 \end{pmatrix} \in \mathcal{S}_2^+$ ($s = 0$, $t = 1/2$), which satisfies $-1 < s + t - 1 = -1/2 < 0$, $s \neq t$, and $b = 1 \in [1, 3)$, and proves $\mathcal{P}_+(A) = \{1\}$.
- **Sharp repaired statement (`Papers/arxiv_2409_11125/TwoByTwo.lean`)**: `twoByTwoStochastic_prop_hegunn` quantifies over $i \in \mathbb{N}_0$ (`i : ℕ` in Lean) and proves $\mathcal{P}_+(A) = \{1, 3, \ldots, 2i+1\}$ if and only if $-1 < s + t - 1 < 0$, $s \neq t$, and $2i + 1 \le b < 2i + 3$.

---

### 2. Lemma 6.2(2): Interval center sign ($I_{\pi/2}^-(s)$ vs. $I_{-\pi/2}^-(s)$)

- **Source location**: `AFDmatrices.tex`, Section 6, Lemma 6.2(2) (lines 956–958).
- **Discrepancy**: For $\hat{\gamma}(s, t) := 1 + 2 e^{-s} \sin(t)$ and $s < \log 2$, Lemma 6.2(2) states that $\hat{\gamma}(s, t) < 0$ for $t \in I_{\pi/2}^-(s) = (\frac{\pi}{2} - \zeta(s), \frac{\pi}{2} + \zeta(s))$ with $\zeta(s) := \frac{\pi}{2} - \arcsin(\frac{1}{2}e^s)$. Because $\sin(\pi/2) = +1$ whereas $\sin(-\pi/2) = -1$, $\hat{\gamma}(s, t) > 0$ throughout $I_{\pi/2}^-(s)$ and $\hat{\gamma}(s, t) < 0$ on $I_{-\pi/2}^-(s) = (-\frac{\pi}{2} - \zeta(s), -\frac{\pi}{2} + \zeta(s))$.
- **Counterexample (`Papers/arxiv_2409_11125/CirculantThree.lean`)**: `hatGamma_zero_pi_div_two_pos` evaluates $s = 0 < \log 2$ and $t = \pi/2 \in I_{\pi/2}^-(0) = (\pi/6, 5\pi/6)$, showing $\hat{\gamma}(0, \pi/2) = 3 > 0$.
- **Sharp repaired statement (`Papers/arxiv_2409_11125/CirculantThree.lean`)**: `hatGamma_neg_of_mem_Ioo` proves $\hat{\gamma}(s, t) < 0$ for all $s < \log 2$ and $t \in I_{-\pi/2}^-(s) = (-\frac{\pi}{2} - \zeta(s), -\frac{\pi}{2} + \zeta(s))$.

---

### 3. Lemma 6.4: Boundary point $(s, t) = (0, 0)$

- **Source location**: `AFDmatrices.tex`, Section 6, Lemma 6.4 (lines 1037–1039).
- **Discrepancy**: Lemma 6.4 states that for $s \ge 0$ and $t \in [0, \pi]$, $g(z) := 1 - 2 e^{-sz} \sin(\frac{\pi}{6} + tz)$ satisfies $g(z) > 0$ for all sufficiently small $z > 0$ if and only if $s \ge \sqrt{3} t$. At $(s, t) = (0, 0)$, the inequality $0 \ge \sqrt{3} \cdot 0$ holds, yet $g(z) = 1 - 2 e^0 \sin(\pi/6) = 0$ identically for all $z \in \mathbb{R}$, so strict positivity $g(z) > 0$ fails.
- **Counterexample (`Papers/arxiv_2409_11125/CirculantThreeLimits.lean`)**: `circulantAuxG_zero_zero` proves `circulantAuxG 0 0 z = 0` for every $z \in \mathbb{R}$.
- **Sharp repaired statements (`Papers/arxiv_2409_11125/CirculantThreeLimits.lean`)**:
  - `circulantAuxG_eventually_nonneg_iff` proves that for all $s \ge 0$ and $t \in [0, \pi]$, $g(z) \ge 0$ for all sufficiently small $z > 0$ if and only if $\sqrt{3} t \le s$.
  - `circulantAuxG_eventually_pos_iff` proves that whenever $s > 0$ (i.e. $(s, t) \neq (0, 0)$ under $\sqrt{3} t \le s$ and $t \ge 0$), $g(z) > 0$ holds for all sufficiently small $z > 0$ if and only if $\sqrt{3} t \le s$.

---

### 4. Theorem 6.7: Additional transposition limits at $t_0 = 0$

- **Source location**: `AFDmatrices.tex`, Section 6, Theorem 6.7 (lines 1074–1076).
- **Discrepancy**: Theorem 6.7 states that whenever $t_0 \in I^+(s_0)$ and $s_0 \ge \sqrt{3}|t_0|$, $\mathcal{P}_+(\Gamma(s_0, t_0)) = \mathbb{N}$ and $\mathcal{L}_+(\Gamma(s_0, t_0)) = \{I_3, C_3, C_3^2\}$. When $t_0 = 0$ and $s_0 \ge 0$, $\Gamma(s_0, 0)$ commutes with the transposition $P_{23} = 1 \oplus C_2$ (by Lemma 6.1), so the stochastic roots $B_{2n} := P_{23} \Gamma(s_0 / (2n), 0) \in \mathcal{S}_3^+$ satisfy $B_{2n}^{2n} = \Gamma(s_0, 0)$ and converge to $P_{23}$ as $n \to \infty$. Thus $\mathcal{L}_+(\Gamma(s_0, 0)) = \{I_3, C_3, C_3^2, P_{23}, C_3 P_{23}, C_3^2 P_{23}\}$ strictly contains $\{I_3, C_3, C_3^2\}$.
- **Counterexample (`Papers/arxiv_2409_11125/CirculantThreeLimits.lean`)**: `P₂₃_mem_stochasticRootLimits_circulantThree_one_zero` proves $P_{23} \in \mathcal{L}_+(\Gamma(1, 0))$ and $P_{23} \notin \{I_3, C_3, C_3^2\}$ for $s_0 = 1 \ge 0$, $t_0 = 0 \in I^+(1)$.
- **Sharp repaired statements (`Papers/arxiv_2409_11125/CirculantThreeLimits.lean`)**:
  - `circulantThree_thm_inf_div` proves $\mathcal{P}_+(\Gamma(s_0, t_0)) = \mathbb{N}$ and $\{I_3, C_3, C_3^2\} \subseteq \mathcal{L}_+(\Gamma(s_0, t_0))$ for all $s_0 \ge 0$ and $t_0 \in I^+(s_0)$ with $\sqrt{3}|t_0| \le s_0$.
  - `circulantThree_thm_inf_div_of_ne_zero` proves equality $\mathcal{L}_+(\Gamma(s_0, t_0)) = \{I_3, C_3, C_3^2\}$ for all $s_0 \ge 0$ and $t_0 \in I^+(s_0) \setminus \{0\}$ with $\sqrt{3}|t_0| \le s_0$.

---

### 5. Theorem 4.5: Commuting generator vs. commuting matrix exponential

- **Source location**: `AFDmatrices.tex`, Section 4, Theorem 4.5 (lines 746–758).
- **Discrepancy**: Theorem 4.5 states that for $L = \bigoplus_{i=1}^t C_{n_i}$ with $\ell_0 = \mathrm{lcm}\{n_1, \ldots, n_t\}$ and any nonsingular infinitely divisible matrix $A_0 \in \mathcal{S}_n^+$ commuting with $L$, $A = L A_0 \in \mathcal{S}_n^+$ satisfies $L \in \mathcal{L}_+(A)$ and $\mathcal{CP}(\ell_0) \subseteq \mathcal{P}_+(A)$. Its proof (lines 751–752) invokes Kingman [1962, Proposition 7] (which establishes embeddability $A_0 = e^Q$ in dimension $n = 2$, whereas for $n \ge 3$ nonsingular infinitely divisible stochastic matrices need not admit a continuous-time generator) and deduces
  $$\left(L e^{\frac{Q}{k\ell_0+1}}\right)^{k\ell_0+1} = L^{k\ell_0+1} e^Q = L e^Q = A$$
  from $A_0 L = L A_0$ and $L^{\ell_0} = I_n$. That identity requires $Q L = L Q$, which does not follow from $e^Q L = L e^Q$ when $A_0$ admits multiple Metzler generators permuted by $L$.
- **Counterexample (`Papers/arxiv_2409_11125/StochasticLimits.lean`)**: `thm_LA_noncommuting_generator_counterexample` constructs $n = 3$, $L = 1 \oplus C_2$ (`finThreeBlockCycle`, $\ell_0 = 2$), and the Metzler zero-row-sum matrix $Q = \frac{4\pi}{\sqrt{3}}(C_3 - I_3)$, proving that $A_0 = \exp(Q) \in \mathcal{S}_3^+$ is nonsingular, infinitely divisible, and satisfies $A_0 L = L A_0$, yet $Q L \neq L Q$ and $(L \exp(Q/3))^3 \neq L A_0$ ($k = 1$, $k\ell_0 + 1 = 3$).
- **Sharp repaired statements (`Papers/arxiv_2409_11125/StochasticLimits.lean`)**:
  - `thm_LA_of_commuting_roots` proves $A = L A_0 \in \mathcal{S}_n^+$, $L \in \mathcal{L}_+(A)$, $\ell_0 \mathbb{N} + 1 \subseteq \mathcal{P}_+(A)$, and $\mathcal{CP}(\ell_0) \subseteq \mathcal{P}_+(A)$ whenever $A_0$ admits a family of stochastic $c$-th roots $R_c$ ($c \ge 1$) commuting with $L$ and converging to $I_n$.
  - `thm_LA` proves the same conclusions (together with nonsingularity of $A$) whenever $A_0 = \exp(Q)$ for a Metzler zero-row-sum generator $Q$ satisfying $Q L = L Q$.

## Verification

```bash
lake build PaperLib.LinearAlgebra.Matrix.StochasticBlocks PaperLib.LinearAlgebra.Matrix.StochasticDivisible PaperLib.LinearAlgebra.Matrix.SpectralConvergence
lake exe runLinter --no-build PaperLib.LinearAlgebra.Matrix.StochasticBlocks PaperLib.LinearAlgebra.Matrix.StochasticDivisible PaperLib.LinearAlgebra.Matrix.SpectralConvergence
lake env .lake/build/bin/module-system Papers.arxiv_2409_11125 PaperLib.LinearAlgebra.Matrix.StochasticBlocks PaperLib.LinearAlgebra.Matrix.StochasticDivisible PaperLib.LinearAlgebra.Matrix.SpectralConvergence
```
