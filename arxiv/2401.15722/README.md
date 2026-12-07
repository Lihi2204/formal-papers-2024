# Random Access Efficiency for DNA Storage (`arXiv:2401.15722`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A Combinatorial Perspective on Random Access Efficiency for DNA Storage* by Anina Gruica, Daniella Bar-Lev, Alberto Ravagnani, and Eitan Yaakobi (`arXiv:2401.15722`, IEEE Transactions on Information Theory, December 2025).

## Source & Attribution

- **Title**: *A Combinatorial Perspective on Random Access Efficiency for DNA Storage*
- **Author(s)**: Anina Gruica, Daniella Bar-Lev, Alberto Ravagnani, Eitan Yaakobi
- **Copyright**: Copyright © 2025 Anina Gruica, Daniella Bar-Lev, Alberto Ravagnani, Eitan Yaakobi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.15722 (`arXiv:2401.15722v3`); DOI: https://doi.org/10.1109/tit.2025.3623202; IEEE Transactions on Information Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Open conjecture**: Conjecture `\ref{conjecture}` (that a linear code is recovery balanced iff its dual is recovery balanced) is formalized as a `Prop` definition `RecoveryBalanceDualConjecture` in [`CodeOperations.lean`](Papers/arxiv_2401_15722/CodeOperations.lean), and the conditional intersection remark (`not_isRecoveryBalanced_inf_euclideanDual_of_sup`) assumes it explicitly as a hypothesis.
- **Source repairs**: Three discrepancies identified during formalization of the compiled source (`main.tex`) are resolved with repaired statements and compiling Lean counterexamples in [Formalization Notes](#formalization-notes) (`claim:dual`, `prop:betahamm`, and `thm:extsim`). All other formalizable compiled definitions, lemmas, propositions, theorems, corollaries, and examples are formalized faithfully as stated.
- **Shared library foundation**: Reuses canonical `TauCeti` linear code, generator/parity-check, Euclidean dual, automorphism, direct-sum, Reed–Solomon, MDS, projective Hamming/simplex, Reed–Muller, and binary Golay carriers together with `PaperLib` subspace-lattice Möbius inversion (`PaperLib.LinearAlgebra.FiniteDimensional.SubspaceMobiusExt`).

## Section-to-Module Map

| Source Section / Appendix | Formalized Content | Lean Module(s) |
| :--- | :--- | :--- |
| Section 2 (`\ref{sec:def}`) | I.i.d. uniform draw space, stopping times `τ`, `τ̃`, `τ_I`, recovery sets, `α`, `β`, `TMax`, `T_q(n,k)`, `T_q(k)`, `IsRecoveryBalanced` | [`Defs.lean`](Papers/arxiv_2401_15722/Defs.lean) |
| Section 3 (`\ref{sec:general}`) | `lem:fi`, subset remark, `ex:introE`, `cor:mds`, `lem:bsj`, harmonic/binomial identities | [`GeneralFormulas.lean`](Papers/arxiv_2401_15722/GeneralFormulas.lean) |
| Section 4 (`\ref{sec:average}`) | `claim:dual` (+ repaired minimal-set criterion), `claim_good`, `thm:sumra`, `\eqref{eq:rewrite}`, `ex:prof`, `cor:alwaysk` | [`AverageExpectation.lean`](Papers/arxiv_2401_15722/AverageExpectation.lean), [`CodeOperations.lean`](Papers/arxiv_2401_15722/CodeOperations.lean) (`claim:dual` counterexample) |
| Section 5.1 (`lem:auto`–`cor:paut`) | Permutation-automorphism invariance, transitive codes, `[4, 2, 3]_3` non-transitive MDS example, binary Hamming/simplex/Reed–Muller/Golay/punctured Golay families | [`RecoveryBalancedSymmetry.lean`](Papers/arxiv_2401_15722/RecoveryBalancedSymmetry.lean) |
| Section 5.2 (`lem:recba`, `prop:fimds`) | `α̃`/`β̃` constancy conditions, monomial transport, MDS recovery counts and balance | [`RecoveryBalancedFamilies.lean`](Papers/arxiv_2401_15722/RecoveryBalancedFamilies.lean) |
| Section 5.2 (`prop:betahamm`, `prop:simpfi`) | Hyperplane intersection Möbius inversion, repaired `q`-ary projective Hamming `β̃` & `n - k` depth, `q`-ary simplex `α̃` & balance | [`ProjectiveHyperplanes.lean`](Papers/arxiv_2401_15722/ProjectiveHyperplanes.lean), [`RecoveryBalancedHamming.lean`](Papers/arxiv_2401_15722/RecoveryBalancedHamming.lean), [`RecoveryBalancedSimplex.lean`](Papers/arxiv_2401_15722/RecoveryBalancedSimplex.lean) |
| Section 5.3 (`prop:dualll`, `conjecture`, `prop:cart`, `ex:summi`) | Dual transitivity, `RecoveryBalanceDualConjecture`, Cartesian product / direct sum rate invariance, `[9, 4]_13` sum counterexample | [`CodeOperations.lean`](Papers/arxiv_2401_15722/CodeOperations.lean) |
| Section 6 (`\ref{sec:break}`) | Systematic identity-block extension (`not:extmds`), perturbed MDS (`prop:extmds`), repaired perturbed simplex (`thm:extsim`) & `[3, 2]_2` counterexample | [`BreakingBalance.lean`](Papers/arxiv_2401_15722/BreakingBalance.lean) |
| Appendix (`\ref{sec:apen}`, `rem:avvg`) | Subspace basis counts (`lemm1`–`lemm3`), column-space counts (`phiSpanCount`), general & systematic average formulas (`cl:genav`) | [`SubspaceBasisCounts.lean`](Papers/arxiv_2401_15722/SubspaceBasisCounts.lean), [`GeneralAverage.lean`](Papers/arxiv_2401_15722/GeneralAverage.lean), [`AppendixAverages.lean`](Papers/arxiv_2401_15722/AppendixAverages.lean) |

## Verification

Verified on frozen `HEAD` under standard Lean axioms using:
- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2401_15722'`
- `lake exe axioms --module 'Papers.arxiv_2401_15722'`

## Formalization Notes

All discrepancies below refer strictly to the compiled source `main.tex` (`arXiv:2401.15722`, IEEE Transactions on Information Theory, December 2025).

### 1. Claim `\ref{claim:dual}` (`main.tex:506–509`)

- **Statement**: Claim `\ref{claim:dual}` states that for a systematic generator matrix $G$ of a code $\mathcal{C} \subseteq \mathbb{F}_q^n$, there exists a "(minimal) recovery set $R \subseteq [n]$ with $|R| \ge 2$ for the $i$-th encoded strand if and only if there is a codeword $x \in \mathcal{C}^\perp$ with $i \in \operatorname{supp}(x)$ and $R = \operatorname{supp}(x) \setminus \{i\}$."
- **Discrepancy**: For general recovery sets the equivalence holds, whereas the backward direction does not hold for *minimal* recovery sets because $\operatorname{supp}(x)$ need not be minimal among nonzero dual codewords.
- **Counterexample**: Consider the binary $[4, 2]_2$ systematic repetition code with generator matrix $G = (I_2 \mid I_2)$ (`claimDualCounterexampleGen` in [`CodeOperations.lean`](Papers/arxiv_2401_15722/CodeOperations.lean)). The all-ones vector $x = (1, 1, 1, 1)$ lies in $\mathcal{C}^\perp$ (`claimDualCounterexampleWord_mem_euclideanDual`) and satisfies $0 \in \operatorname{supp}(x)$ with $|\operatorname{supp}(x) \setminus \{0\}| = 3 \ge 2$ (`ncard_sdiff_support_claimDualCounterexampleWord`), yet $\{1, 2, 3\}$ is not a minimal recovery set for $e_0$ (`not_isMinimalRecoverySet_claimDualCounterexampleGen`) since $\{2\}$ already recovers $e_0$; indeed every minimal recovery set for $e_0$ has size $1$ (`card_eq_one_of_isMinimalRecoverySet_claimDualCounterexampleGen`).
- **Repaired statement**: Adding the minimality condition on $\operatorname{supp}(x)$ among nonzero codewords of $\mathcal{C}^\perp$ yields an exact characterization, proved in `isMinimalRecoverySet_col_iff_exists_minimal_support_mem_euclideanDual` and `isMinimalRecoverySet_stdBasisVec_iff_of_isSystematicOn` in [`AverageExpectation.lean`](Papers/arxiv_2401_15722/AverageExpectation.lean).

### 2. Proposition `\ref{prop:betahamm}` (`main.tex:1199–1214`)

- **Statement**: Proposition `\ref{prop:betahamm}` states a piecewise formula for $\widetilde{\beta}_i(s, j)$ of the $q$-ary Hamming code of redundancy $k$ and asserts $T_{\max}(G) = k$ for a systematic generator matrix $G$.
- **Discrepancies**:
  1. **Boundary case $s = 1$**: Setting $s = 1$ in the printed branch $j = (q^k - q^v)/(q - 1)$ evaluates the unguarded term $\gamma(0, v)$, which can be nonzero even though no non-singleton minimal recovery set covers $\{i\}$ at $s = 1$; at the same time the singleton minimal recovery set $\{i\}$ (contributing $1$ at $s = 1, j = 1$) is omitted. For the $[7, 4]_2$ binary Hamming code ($q = 2, k = 3$), `betaTilde_binaryHamming_seven_four_one_one` shows $\widetilde{\beta}_p(1, 1) = 1$, while `betaTilde_binaryHamming_seven_four_one_seven` shows $\widetilde{\beta}_p(1, 7) = 0 \ne \gamma(0, 0) = 3$.
  2. **Overlapping branches when $q = 2$**: For $q = 2$, $(2^k - 2^0)/(2 - 1) - 1 = 2^k - 2 = (2^k - 2^1)/(2 - 1)$, so both $v = 0$ in the first branch and $v = 1$ in the second branch produce $j = 2^k - 2$ and must be summed rather than placed in disjoint cases. At $[7, 4]_2$ with $s = 3, j = 6$, `betaTilde_binaryHamming_seven_four_three_six` verifies $\widetilde{\beta}_p(3, 6) = \gamma(3, 0) + \gamma(2, 1) = 4 + 6 = 10$ with both summands strictly positive.
  3. **Systematic depth $n - k$ vs. redundancy $k$**: The projective Hamming code of redundancy $k$ has length $n = (q^k - 1)/(q - 1)$ and dimension $n - k$, so a systematic generator matrix has depth $T_{\max}(G) = n - k$, not $k$. For $[7, 4]_2$ ($k = 3$), `TMax_binaryHamming_seven_four_eq_four` and `TMax_binaryHammingCode_three_of_isSystematic` verify $T_{\max}(G) = 4 \ne 3$.
- **Repaired statements**: Proved for all finite fields and $k \ge 2$ in `betaTilde_projectiveHammingCode`, `TMax_projectiveHammingCode_of_isSystematic`, and `TMax_reindex_projectiveHammingCode_of_isSystematic` in [`RecoveryBalancedHamming.lean`](Papers/arxiv_2401_15722/RecoveryBalancedHamming.lean).

### 3. Theorem `\ref{thm:extsim}` (`main.tex:1844–1860`)

- **Statement**: Theorem `\ref{thm:extsim}` writes $T_{\max}(G^x) = N H_N - \sum_{s=1}^{N-1} \sum_{z=0}^k \sum_{\omega=0}^k \binom{\frac{q^z-1}{q-1} + (x-1)\omega}{s} [\eta(z,\omega) v_i^2(z) + \eta_i(z,\omega)(v_i^1(z) - v_i^2(z))]$.
- **Discrepancy**: Each summand in the outer sum over $s = 1, \dots, N - 1$ corresponds to $\alpha_i(s)$ and is missing the normalization factor $1 / \binom{N - 1}{s}$ coming from Lemma `\ref{lem:fi}` (`main.tex:1867`).
- **Counterexample**: Taking $q = 2, k = 2, n = 3, x = 2$ ($N = 5$) with the systematic $[3, 2]_2$ simplex generator matrix `simplexTwoThreeGen` (`![![1, 0, 1], ![0, 1, 1]]`), `TMax_extendSystematicMatrix_simplexTwoThreeGen` proves $T_{\max}(G^2) = 23/12$, whereas the un-normalized printed formula evaluates to $-175/12 < 0$ (`simplexPerturbUnrep_two_two_two_five` and `TMax_extendSystematicMatrix_simplexTwoThreeGen_ne_unrep` in [`BreakingBalance.lean`](Papers/arxiv_2401_15722/BreakingBalance.lean)).
- **Repaired statements**: Restoring the factor $1 / \binom{N - 1}{s}$ inside the sum over $s \in [1, N - 1]$ yields an exact identity for all $q$, $k \ge 1$, and $x \ge 1$, proved in `expTau_extendIdentity_simplexCode_eq`, `TMax_extendIdentity_simplexCode_eq`, `TMax_extendIdentity_simplexCode_closed`, and `TMax_extendSystematicMatrix_simplexCode_eq` in [`BreakingBalance.lean`](Papers/arxiv_2401_15722/BreakingBalance.lean).
