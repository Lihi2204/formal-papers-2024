# Diagonal poset Ramsey numbers (`arXiv:2402.13423v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Maria Axenovich and Christian Winter, *Diagonal poset Ramsey numbers* (`arXiv:2402.13423v1`; *Discrete Mathematics*, 2026).

All declarations in `Papers/arxiv-2402.13423/` live strictly inside `namespace Papers.arxiv_2402_13423` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.

## Formalization Notes

All citations below refer to compiled text in `Ramsey_Qn_Qn-preprint.tex` (`arXiv:2402.13423v1`).

### 1. Theorem 3 (lines 240–243) and Fork Thresholds (lines 248–255) at $n = 1$

- **Source location**: Theorem 3 (lines 240–243), Section 4.1 (lines 602–637), and Section 1/4.2 fork definitions (lines 248–255, 657–688).
- **Note**: Theorem 3 asserts $R(D_n, D_n) \le \alpha(n) + \alpha(2n - 1)$ and $R(D_n, D_n) \le 2\alpha(n) + 2$ for every $n \in \mathbb{N}$. At $n = 1$, $D_1$ is a $3$-element chain with exact poset Ramsey number $R(D_1, D_1) = 4$, while $\alpha(1) = 0$ gives $\alpha(1) + \alpha(1) = 0 < 4$ and $2\alpha(1) + 2 = 2 < 4$ (and even under a positive-dimension Sperner convention $\alpha(1) = 1$, $\alpha(1) + \alpha(1) = 2 < 4$ remains below $4$). For the fork parameters in lines 248–255, the inequality $n > \binom{N}{0} = 1$ on line 251 requires $n \ge 2$: at $n = 1$, $\beta(N, 1) = 0$ for all $N$, so $\{N \ge \alpha(1) : N - \beta(N, 1) < \alpha(1)\} = \varnothing$, while $R(V_1, V_1) = 2$.
- **Counterexamples**:
  - `Papers.arxiv_2402_13423.posetRamsey2_diamondPoset_one` (`R(D_1, D_1) = 4`) and `Papers.arxiv_2402_13423.counterexample_thm_DnDn_one` in `DiamondsAndForks.lean`.
  - `Papers.arxiv_2402_13423.posetRamsey2_coFanPoset_one_eq_two` (`R(V_1, V_1) = 2`) and `Papers.arxiv_2402_13423.counterexample_fork_one` in `DiamondsAndForks.lean`.
- **Amended statements**: `two_mul_spernerNumber_le_posetRamsey2_diamondPoset` holds for all $n \in \mathbb{N}$; `posetRamsey2_diamondPoset_le_spernerNumber_add`, `posetRamsey2_diamondPoset_le_two_mul_add_two`, `forkThreshold_add_one_le_posetRamsey2_coFanPoset`, `posetRamsey2_coFanPoset_le_forkUpperThreshold`, and `posetRamsey2_coFanPoset_le_forkThreshold_add_three` are proved for all $n \ge 2$.

### 2. Section 2.1, Line 318 ($t$-Truncated Blob Definition)

- **Source location**: Section 2.1 (line 318) vs. lines 317, 326, 413, 560–561, Figure 1 (`QnQn_blob.pdf`), and Lemma 7(iii) (Truncated Blob Lemma, line 369).
- **Note**: Line 318 writes $\mathcal{B}(S; T; t) = \{Z \in \mathcal{B}(S; T) : |Z| \le t\}$, whereas line 326 characterizes $\mathcal{B}(S; \mathbf{X}; t)$ as the image of the $\mathbf{X}$-good embedding $\phi(X) = S \cup X$ on $\mathcal{Q}(\mathbf{X})^t$, line 413 uses this characterization in the proof of Lemma 7(iii), and lines 560–561 count at most $t_\eta$ new elements outside $S$. Under the literal $|Z| \le t$ reading with $S \neq \varnothing$, Lemma 7(iii) fails at positive parameters $N = 4, n = 2, m = 3, t = 2$ with $S = \{2, 3\}$ and $\mathbf{X} = \{0, 1\}$.
- **Counterexample**: `Papers.arxiv_2402_13423.exists_counterexample_literalTruncatedBlob_completion` in `BlobLemmas.lean` (against `literalTruncatedBlob`).
- **Formalized statement**: Using relative variable-set truncation $|Z \setminus S| \le t$ (`truncatedBlob`), Lemma 7(iii) holds cleanly in `hasMonoPosetCopy_of_red_truncatedBlob` and `hasMonoPosetCopy_of_red_truncatedBlob_add`.

### 3. Section 3.2–3.3, Lines 466–577 (Omitted Floor/Ceiling Rounding in General-$\varepsilon$ Volume Argument)

- **Source location**: Section 3 (lines 466–577), invoking the floor/ceiling omission convention from line 293.
- **Note**: The proof defines $t_\mu = (1 - \varepsilon)\log_2 m$ and $t_\eta = \frac{n}{m} t_\mu$ as integer truncation parameters in $\mathcal{Q}([N])$ with $N = n(m - (1 - \varepsilon)^2 \log_2 m)$. When $(1 - \varepsilon)\log_2 m$ is non-integral, there can fail to exist any integer truncation depths $(t_\mu, t_\eta)$ satisfying both the red-blob and blue-embedding volume inequalities at $N = \lfloor n(m - (1 - \varepsilon)^2 \log_2 m)\rfloor$ (at $m = 1024, n = 10240, \varepsilon = 0.2894$, the hypothesis of the second bound in Theorem 1 holds and $N = 10434052$, yet no integers $1 \le t_\mu \le m$, $1 \le t_\eta \le n$ satisfy both volume constraints). Note that this identifies a gap in the unrounded volume argument rather than a counterexample to the numerical inequality $R(Q_{1024}, Q_{10240}) \le 10434052$.
- **Counterexample**: `Papers.arxiv_2402_13423.exists_counterexample_unrounded_blob_params` in `OffDiagCubeUpperBound.lean`.
- **Verified statements**: `posetRamsey2_cube_le_of_exact_params` (exact bound when $t_\mu, t_\eta \in \mathbb{N}$), `posetRamsey2_cube_le_add_two_mul` (unconditional real-$\varepsilon$ bound for all $2 \le m \le n$ with $+2n$ slack), and verbatim proofs of Statement 1 (`posetRamsey2_cube_le_of_pow_25_le` for $2^{25} \le m \le n$), Corollary 2 (`posetRamsey2_diag_eventually_le`), and both Section 6 bounds (`posetRamsey2_cube_le_of_1024_le` and `posetRamsey2_cube_le_of_32_le_div_32`).

### 4. Appendix, Lines 982 and 999 (Reversed Entropy Inversion Directions)

- **Source location**: Appendix (lines 980–999).
- **Note**: Line 982 deduces $q \le (1 + o(1))c$ from $1 - q \le (1 + o(1)) H(q)$, and line 999 symmetrically deduces $q' \ge (1 + o(1))c$ from $1 - q' \ge (1 + o(1)) H(q')$. Because $H(x)$ is strictly increasing on $[0, 1/2]$ and $1 - x$ is strictly decreasing, $1 - x \le H(x)$ implies $x \ge c$ while $1 - x \ge H(x)$ implies $x \le c$. The target asymptotic $N^*(n) = (d + o(1))\log_2 n$ remains true.
- **Counterexample**: `Papers.arxiv_2402_13423.counterexample_appendix_reversed_entropy_implications` in `ForkAsymptotics.lean` (checking $q = 1/3$ and $q' = 1/8$).
- **Verified statements**: `eventually_q_le_forkEntropyConst_add`, `eventually_forkEntropyConst_sub_le_qprime`, `forkThreshold_isEquivalent`, and `posetRamsey2_coFanPoset_isEquivalent` in `ForkAsymptotics.lean`.

## Source & Attribution

- **Title**: *Diagonal poset Ramsey numbers*
- **Author(s)**: Maria Axenovich, Christian Winter
- **Copyright**: Copyright © 2026 Maria Axenovich, Christian Winter (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.13423 (`arXiv:2402.13423v1`); DOI: https://doi.org/10.1016/j.disc.2025.114858; *Discrete Mathematics* (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Source Clarifications

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, Section 6 specializations/conjecture implications, and the Appendix asymptotic of `arXiv:2402.13423v1` under standard Lean axioms:

- **Sharp boundary $n \ge 2$ in Section 4 (Theorem 3, Theorem 4)**: The upper bounds in Theorem 3 fail at $n = 1$ ($R(D_1, D_1) = 4$, whereas $\alpha(1) + \alpha(1) = 0$ and $2\alpha(1) + 2 = 2$), and the fork parameter inequality $n > \binom{N}{0} = 1$ leaves the defining set of $N^*(1)$ empty (while $R(V_1, V_1) = 2$). Both exact $n = 1$ evaluations are proved alongside the full Theorem 3 and Theorem 4 bounds for all $n \ge 2$.
- **Truncated blob convention (Section 2.1)**: `truncatedBlob S T t` uses relative variable-set truncation $|Z \setminus S| \le t$ matching the paper's characterization $\mathcal{B}(S; \mathbf{X}; t) = \phi(\mathcal{Q}(\mathbf{X})^t)$, Section 3, and Figure 1; Lemma 7(iii) is also refuted for the literal $|Z| \le t$ formula (`literalTruncatedBlob`) when $S \neq \varnothing$.
- **Rounding in Theorem 1 (Section 3)**: Statement 1 ($m \ge 2^{25}$), Corollary 2, and both Section 6 bounds ($1024 \le m \le n$ and $32 \le m \le n/32$) are proved verbatim. For general real $\varepsilon \in (0, 1)$, the formalization gives the exact-integer version (`posetRamsey2_cube_le_of_exact_params`), the unconditional real-$\varepsilon$ bound with $+2n$ rounding slack (`posetRamsey2_cube_le_add_two_mul`), and a counterexample showing that without integer rounding the proof's volume criterion fails at $\lfloor n(m - (1-\varepsilon)^2\log_2 m)\rfloor$.
- **Appendix entropy inversion (lines 982 and 999)**: The asymptotic $N^*(n) = (d + o(1))\log_2 n$ holds and is proved via `choose_forkBeta_succ_le_sixteen_mul` and strict monotonicity of $H$ on $[0, 1/2]$, noting the reversed inequality implications written in lines 982 and 999.

See `## Formalization Notes` for full details and compiling counterexamples.

## Shared Upstream Foundations

- `PaperLib.Combinatorics.Ramsey.PosetRamsey`: `Order.DiamondPoset`, `Order.HasMonoPosetCopy`, `Order.booleanIccOrderIso`, `Order.booleanIccOrderIsoFin`.
- `PaperLib.Combinatorics.Ramsey.BinaryPosetRamsey`: `Order.CoFanPoset`, `Order.IsPosetRamsey2`, `Order.posetRamsey2`, `Order.posetRamsey2_coFanPoset_one`.
- `PaperLib.Combinatorics.Ramsey.WeakPosetRamsey`: `Order.HasMonoWeakPosetCopy`, `Order.IsWeakPosetRamsey2`, `Order.weakPosetRamsey2`, `Order.weakPosetRamseyDiag`, `Order.LuThompsonCubeRamseyConjecture`, `Order.StrongOffDiagCubeRamseyConjecture`, `Order.FixedCubeRamseyConjecture`, `Order.WeakInducedCubeRamseyGapConjecture`.
- `PaperLib.Combinatorics.SetFamily.ForbiddenSubposet` & `PaperLib.Analysis.SpecialFunctions.StirlingBinet`: `Finset.two_pow_le_succ_mul_choose_half` and Robbins's remainder bounds `Real.robbinsRem`.

## Module & Theorem Mapping

| Source Location (`arXiv:2402.13423v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2.1 (Notation and definitions), Sec. 1 & 4.2 params | [`Defs.lean`](Papers/arxiv_2402_13423/Defs.lean) | `truncatedCube`, `sliceTruncatedCube`, `blob`, `truncatedBlob`, `literalTruncatedBlob`, `IsGoodEmbedding`, `setFamilyVolume`, `spernerNumber`, `forkBeta`, `forkThreshold`, `forkUpperThreshold` |
| Section 2.2 (Lemma 6: Blob Lemma, Lemma 7: Truncated Blob Lemma) | [`BlobLemmas.lean`](Papers/arxiv_2402_13423/BlobLemmas.lean) | `posetRamsey2_finset_fin_le_mul_add_add`, `hasMonoPosetCopy_of_red_goodEmbedding`, `hasMonoPosetCopy_of_blue_goodEmbedding`, `hasMonoPosetCopy_of_red_truncatedBlob`, `hasMonoPosetCopy_sliceTruncatedCube_of_eq`, `exists_counterexample_literalTruncatedBlob_completion` |
| Section 3 (Proposition 8, Theorem 1, Corollary 2), Sec. 6 (`1024 ≤ m ≤ n`, `32 ≤ m ≤ n/32`) | [`OffDiagCubeUpperBound.lean`](Papers/arxiv_2402_13423/OffDiagCubeUpperBound.lean) | `epsilon_ineq_of_pow_25_le`, `isPosetRamsey2_of_blob_params`, `posetRamsey2_cube_le_of_exact_params`, `posetRamsey2_cube_le_add_two_mul`, `posetRamsey2_cube_le_of_pow_25_le`, `posetRamsey2_diag_eventually_le`, `posetRamsey2_cube_le_of_1024_le`, `posetRamsey2_cube_le_of_32_le_div_32`, `exists_counterexample_unrounded_blob_params` |
| Section 4.1–4.2 (Theorem 3, Theorem 4 combinatorial) | [`DiamondsAndForks.lean`](Papers/arxiv_2402_13423/DiamondsAndForks.lean) | `posetRamsey2_diamondPoset_one`, `counterexample_thm_DnDn_one`, `two_mul_spernerNumber_le_posetRamsey2_diamondPoset`, `posetRamsey2_diamondPoset_le_spernerNumber_add`, `posetRamsey2_diamondPoset_le_two_mul_add_two`, `spernerNumber_isEquivalent`, `posetRamsey2_diamondPoset_isEquivalent`, `forkThreshold_add_one_le_posetRamsey2_coFanPoset`, `posetRamsey2_coFanPoset_le_forkUpperThreshold`, `posetRamsey2_coFanPoset_le_forkThreshold_add_three` |
| Section 5.1 (weak cube class $\mathcal{P}(n, s, t)$ & sausage chain) | [`SausageChain.lean`](Papers/arxiv_2402_13423/SausageChain.lean) | `IsSliceJoinedWeakCube`, `hasMonoWeakPosetCopy_of_isSliceJoinedWeakCube`, `sausageStepSize`, `lowerEndpoint`, `upperEndpoint`, `lowerSausage`, `upperSausage`, `middleSausage`, `sausageChain`, `middleSausageOrderIso`, `strictMono_card_lowerSausage_sausageStepSize`, `strictAnti_card_upperSausage_sausageStepSize` |
| Section 5.2–5.3 (Theorem 5: $\mathrm{R}^{\mathrm{w}}(Q_n, Q_n) \le 0.96n^2$) | [`WeakCubeUpperBound.lean`](Papers/arxiv_2402_13423/WeakCubeUpperBound.lean) | `isWeakPosetRamsey2_of_sausageChain`, `binEntropyBase2`, `weakCube_entropy_integral_const`, `logb_two_choose_le`, `weakPosetRamsey2_finset_fin_le_of_ge`, `weakPosetRamsey2_finset_fin_eventually_le` |
| Appendix & Theorem 4 asymptotic ($N^*(n), R(V_n, V_n) = (d + o(1))\log_2 n$) | [`ForkAsymptotics.lean`](Papers/arxiv_2402_13423/ForkAsymptotics.lean) | `existsUnique_binEntropyBase2_eq_one_sub`, `existsUnique_logb_rpow_eq_one_sub`, `forkEntropyConst`, `forkAsymptoticConst`, `abs_logb_two_choose_sub_mul_binEntropyBase2_le`, `forkThreshold_isEquivalent`, `posetRamsey2_coFanPoset_isEquivalent` |
| Section 6 open-conjecture relations | [`Defs.lean`](Papers/arxiv_2402_13423/Defs.lean) | `luThompson_of_strongOffDiag`, `weakInducedGap_iff_isBigO` |
