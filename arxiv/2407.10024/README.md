# Counting Pairs of Cycles Whose Product Is a Permutation with Restricted Cycle Lengths

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2407.10024v3` by Miklós Bóna and Boris Pittel.

## Formalization Notes

Three mathematical statement discrepancies were identified while formalizing Miklós Bóna and Boris Pittel, *"Counting pairs of cycles whose product is a permutation with restricted cycle lengths"*, `arXiv:2407.10024v3` (`2024-07-13`, https://arxiv.org/abs/2407.10024) — concerning a subscript typo `$p_1(A^c) := 0$` vs `$p_{-1}(A^c) := 0$` in Theorem 1.1(a), the parity restriction on $q_N(\mathcal{E})$ and factor of $2$ in $q_N(\mathcal{O}) \sim 2(\pi N / 2)^{-1/2}$ in Theorem 1.1, and the odd-$N$ parity requirement for the asymptotic bound derived via $q_{N+1}(\mathcal{E})$ in Theorem 3.2. Each item below cites the exact location in `main.tex` (`arXiv:2407.10024v3`) and pairs a compiling Lean 4 counterexample on the paper's canonical permutation and probability carriers with the corresponding sharp amended theorem.

---

### 1. Boundary Convention `$p_1(A^c) := 0$` vs `$p_{-1}(A^c) := 0$` in Theorem 1.1(a)

- **Compiled source location (`arXiv:2407.10024v3`)**: Section 1.2, Theorem 1.1(a) (Eq. (1.6)), `main.tex` lines 170–174, compared with Section 2(a) (Eq. (2.11)), `main.tex` lines 393–401.
- **Note**: After displaying
  $$q_N(A) = \frac{N}{N + 1} \sum_{\substack{k + \ell = N \\ 0 \le k, \ell \le N}} (-1)^\ell \binom{N}{\ell}^{-1} p_k(A) \bigl(p_\ell(A^c) - p_{\ell - 1}(A^c)\bigr),$$
  line 174 specifies the boundary values as `$p_0(A) = p_0(A^c) = 1$, $p_1(A^c) := 0$; for $k, \ell \ge 1$, $p_k(A),\, p_\ell(A^c)$ are given by Eq. (1.3)`. By contrast, the derivation in Section 2(a) (line 393) states `$p_0(A^c) := 1$ and $p_{-1}(A^c) := 0$` so that $[v^\ell] e^{-F_A(v)} = [v^\ell](1 - v)e^{F_{A^c}(v)} = p_\ell(A^c) - p_{\ell - 1}(A^c)$ for all $\ell \ge 0$. In line 174, `$p_1(A^c) := 0$` is a typographic omission of the minus sign in the subscript `$-1$`: whenever $1 \in A^c$, the unique permutation of $[1]$ has a single $1$-cycle so $p_1(A^c) = 1 \ne 0$, and overriding $p_1(A^c) = 0$ alters the $\ell = 1$ and $\ell = 2$ summands in Eq. (1.6). For $A = \mathcal{E}$ ($A^c = \mathcal{O}$), setting $p_1(A^c) = 0$ (with $p_{-1}(A^c) = 0$) makes the right-hand side of Eq. (1.6) equal to $1/2$ at $N = 1$ and $2/3$ at $N = 2$, whereas $q_1(\mathcal{E}) = q_2(\mathcal{E}) = 0$.
- **Lean counterexample**: `Papers.arxiv_2407_10024.cycleProdProb_ne_line174_boundary_convention` in `Papers/arxiv_2407_10024/CycleProductFormulas.lean`.
- **Amended Lean theorem**: `Papers.arxiv_2407_10024.cycleProdProb_eq_antidiagonal_sum` (and `Papers.arxiv_2407_10024.cycleProdProb_eq_alternating_sum`) in `Papers/arxiv_2407_10024/CycleProductFormulas.lean`, using `Papers.arxiv_2407_10024.permProbShift` ($p_{\ell - 1}(A^c) = 0$ at $\ell = 0$ and $p_m(A^c)$ at $\ell = m + 1$).

---

### 2. Parity Restriction for $q_N(\mathcal{E})$ and Factor of $2$ for $q_N(\mathcal{O})$ in Theorem 1.1

- **Compiled source location (`arXiv:2407.10024v3`)**: Section 1.2, Theorem 1.1, `main.tex` lines 186–187:
  > `In each of the above sums the dominant terms are those with the smallest admissible k. Consequently q_N(\mathcal E), q_N(\mathcal O) \sim (\pi N/2)^{-1/2}, as N \to \infty.`
- **Note**:
  1. **Even-degree restriction for $q_N(\mathcal{E})$**: Because the cycle lengths of any permutation of $[N]$ sum to $N$, no permutation of odd degree $N = 2m + 1$ can have only even cycle lengths; thus $q_{2m+1}(\mathcal{E}) = 0$ for every $m \in \mathbb{N}$ (`Papers.arxiv_2407_10024.cycleProdProb_evenPos_of_odd`), and $q_N(\mathcal{E}) \sim (\pi N / 2)^{-1/2}$ holds along **even** integers $N = 2m \to \infty$ (matching the `N even` condition in Eq. (1.7) on line 178) rather than along unrestricted $N \in \mathbb{N}$.
  2. **Factor of $2$ for $q_N(\mathcal{O})$**: In the formula for $q_N(\mathcal{E})$ (Eq. (1.7), line 178), the $k = 0$ term vanishes because $1 - \binom{N}{N}^{-1} = 0$, so only small positive $k$ contribute and $\sum_{k \ge 1} \frac{1}{k 4^{k-1}} \binom{2(k-1)}{k-1} = 2$ combines with the prefactor $\frac{2N}{(N + 1) 2^N}$ and $\binom{2\ell}{\ell} 4^{-\ell} \sim (\pi N / 2)^{-1/2}$ to yield $q_{2m}(\mathcal{E}) \sim (\pi (2m) / 2)^{-1/2}$. For $q_N(\mathcal{O})$ (Eq. (1.7), lines 179–182; see also Eqs. (2.15) and (2.16)), **both** symmetric boundary endpoints $k = 0$ and $\ell = 0$ are nonzero and contribute equally:
     - When $N = 2m$ is even, in the first sum of Eq. (1.7) ($2k + 2\ell = 2m$), both $(k, \ell) = (0, m)$ (with $\binom{2m}{2m}^{-1} = 1$) and $(k, \ell) = (m, 0)$ (with $\binom{2m}{0}^{-1} = 1$) contribute $\frac{2m}{2m + 1} 2^{-2m} \binom{2m}{m} \sim (\pi N / 2)^{-1/2}$, while all interior terms $1 \le k \le m - 1$ and the entire second sum are bounded by $2 / (N + 1) = O(N^{-1})$.
     - When $N = 2m + 1$ is odd, in Eq. (1.7) ($2\ell + 2k = 2m$), both $(\ell, k) = (0, m)$ (via $\binom{N}{0}^{-1} = 1$) and $(\ell, k) = (m, 0)$ (via $\binom{N}{N}^{-1} = 1$) contribute $\frac{N}{N + 1} 2^{-2m} \binom{2m}{m} \sim (\pi N / 2)^{-1/2}$, while interior terms are bounded by $2 / (N + 1) = O(N^{-1})$.
     Hence over all $N \to \infty$, $q_N(\mathcal{O}) \sim 2 (\pi N / 2)^{-1/2}$ rather than $(\pi N / 2)^{-1/2}$.
- **Lean counterexamples**:
  - `Papers.arxiv_2407_10024.not_isEquivalent_cycleProdProb_evenPos_atTop` and `Papers.arxiv_2407_10024.not_isEquivalent_cycleProdProb_evenPos_inv_sqrt_atTop` in `Papers/arxiv_2407_10024/Asymptotics.lean`.
  - `Papers.arxiv_2407_10024.not_isEquivalent_cycleProdProb_oddPos_one_atTop` and `Papers.arxiv_2407_10024.not_isEquivalent_cycleProdProb_oddPos_one_inv_sqrt_atTop` in `Papers/arxiv_2407_10024/Asymptotics.lean`.
- **Amended Lean theorems**:
  - `Papers.arxiv_2407_10024.isEquivalent_cycleProdProb_evenPos_two_mul`, `Papers.arxiv_2407_10024.isEquivalent_cycleProdProb_evenPos_two_mul_inv_sqrt`, and `Papers.arxiv_2407_10024.tendsto_cycleProdProb_evenPos_two_mul_mul_sqrt` in `Papers/arxiv_2407_10024/Asymptotics.lean`.
  - `Papers.arxiv_2407_10024.isEquivalent_cycleProdProb_oddPos_atTop`, `Papers.arxiv_2407_10024.isEquivalent_cycleProdProb_oddPos_atTop_inv_sqrt`, and `Papers.arxiv_2407_10024.tendsto_cycleProdProb_oddPos_mul_sqrt` in `Papers/arxiv_2407_10024/Asymptotics.lean`.

---

### 3. Odd-$N$ Parity Requirement for $q_{N+1}(\mathcal{E})$ in Theorem 3.2

- **Compiled source location (`arXiv:2407.10024v3`)**: Section 3, Theorem 3.2 and its proof, `main.tex` lines 620–629.
- **Note**: Theorem 3.2 states that the number of permutations in $\mathfrak{S}_N$ (written `length n` on lines 620 and 622) requiring at least $\lceil (N + 1) / 2 \rceil$ block transpositions to sort is at least $N! \, q_{N+1}(\mathcal{E})$, and concludes that the fraction of such permutations in $\mathfrak{S}_N$ is asymptotically at least $1 / \sqrt{\pi N / 2}$ because (lines 627–629) $q_{N+1}(\mathcal{E})$ is asymptotically equal to $(\pi N / 2)^{-1/2}$ by Theorem 1.1. While the exact counting inequality
  $$\#\bigl\{u \in \mathfrak{S}_N \;\big|\; \lceil (N + 1) / 2 \rceil \le \mathrm{btd}(u)\bigr\} \ge N! \, q_{N+1}(\mathcal{E})$$
  holds unconditionally for every $N \in \mathbb{N}$, the lower-bound quantity $q_{N+1}(\mathcal{E})$ is nonzero only when $N + 1$ is even, i.e., when $N$ is **odd**: for every even $N = 2m$, $N + 1 = 2m + 1$ is odd and therefore $q_{N+1}(\mathcal{E}) = 0$. Thus $q_{N+1}(\mathcal{E}) \sim (\pi N / 2)^{-1/2}$ does not hold over unrestricted $N \to \infty$ (failing along all even $N$), whereas along odd lengths $N = 2m + 1 \to \infty$ one has $q_{(2m+1)+1}(\mathcal{E}) \sim (\pi (2m + 1) / 2)^{-1/2}$ and consequently the sorting fraction `hardBtdFraction (2 * m + 1)` is asymptotically at least $1 / \sqrt{\pi (2m + 1) / 2}$.
- **Lean counterexamples**: `Papers.arxiv_2407_10024.cycleProdProb_succ_evenPos_of_even`, `Papers.arxiv_2407_10024.not_isEquivalent_cycleProdProb_succ_evenPos_atTop`, and `Papers.arxiv_2407_10024.not_isEquivalent_cycleProdProb_succ_evenPos_rpow_atTop` in `Papers/arxiv_2407_10024/Asymptotics.lean`.
- **Amended Lean theorems**:
  - Unconditional counting and fraction lower bounds (all $N \in \mathbb{N}$): `Papers.arxiv_2407_10024.card_hardBtdFinset_ge_factorial_mul_cycleProdProb` and `Papers.arxiv_2407_10024.cycleProdProb_succ_evenPos_le_hardBtdFraction` (plus the odd-$N$ central-binomial specialization `Papers.arxiv_2407_10024.card_hardBtdFinset_odd_ge_antidiagonal`) in `Papers/arxiv_2407_10024/Asymptotics.lean`.
  - Odd-$N$ ($N = 2m + 1$) asymptotic equivalence and sorting-fraction lower bounds: `Papers.arxiv_2407_10024.isEquivalent_cycleProdProb_succ_evenPos_odd`, `Papers.arxiv_2407_10024.isEquivalent_cycleProdProb_succ_evenPos_odd_rpow`, `Papers.arxiv_2407_10024.eventually_hardBtdFraction_odd_ge`, `Papers.arxiv_2407_10024.eventually_hardBtdFraction_odd_ge_rpow`, and `Papers.arxiv_2407_10024.one_le_liminf_hardBtdFraction_odd_mul_sqrt` (with concrete odd-$N$ witness `Papers.arxiv_2407_10024.hardBtdFinset_five_nonempty_witness` at $N = 5$) in `Papers/arxiv_2407_10024/Asymptotics.lean`.

## Source & Attribution

- **Title**: *Counting pairs of cycles whose product is a permutation with restricted cycle lengths*
- **Authors**: Miklós Bóna and Boris Pittel
- **Copyright**: Copyright © 2024 Miklós Bóna and Boris Pittel (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2407.10024 (`arXiv:2407.10024v3`, dated 2024-07-13)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/; full legal code at https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: `Papers/arxiv_2407_10024.lean`, `Papers/arxiv_2407_10024/*.lean`, and `README.md` constitute an AI-generated Lean 4 formalization adapted from `arXiv:2407.10024v3` by translating and proving its mathematical definitions, lemmas, theorems, and appendices in Lean 4 (together with formal counterexamples and repaired statements documented in `## Formalization Notes`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, numbered and unnumbered formulas, lemmas, theorems, remarks, and appendix derivations proved or developed across Sections 1–4 and Appendices 1–2 of `arXiv:2407.10024v3`, inside `namespace Papers.arxiv_2407_10024`:

- **Included cited prerequisites**: All three external results invoked as active proof steps in the paper — Frobenius / Pittel–Zagier conjugacy-class convolution with the Murnaghan–Nakayama rule on hook diagrams (Section 2), Bafna–Pevzner's odd-cycle lower bound Lemma 3.1 (Section 3), and Christie's block-interchange distance identity $\mathrm{bid}(u) = (N + 1 - \nu(C(u))) / 2$ (Section 4) — are proved in full from first principles on `Equiv.Perm (Fin N)`. Moreover, the algebraic identity equating the derangement double sum Eq. (1.11) and the inclusion-exclusion sum Eq. (1.12) (noted at the end of Section 1.2 as lacking a direct formal proof in the preprint) is proved both bijectively and purely algebraically (`derangement_double_sum_eq_inclusion_exclusion`).
- **Contextual survey remarks**: Passing literature-survey bounds mentioned only as background motivation in Section 3 (Eriksson et al.'s upper bound $\mathrm{td}(N) \le \lfloor 2N/3 \rfloor$ and general reversal value $\mathrm{btd}(N \cdots 2 1) = \lceil (N + 1)/2 \rceil$, Elias–Hartman's $N = 4k + 1 \ge 17$ example, Boccara / Bóna–Pittel's single-odd-cycle count $2N!/(N + 2)$, and Cranston et al.'s cut-and-paste bound) are narrative context rather than theorems of `arXiv:2407.10024v3` and are not formalized as standalone theorems (though the reversal benchmark at $N = 3$ and the single-odd-cycle lower bound $\mathrm{btd}(u) \ge \lfloor N/2 \rfloor$ are included).

## Module Overview & Source Mapping

| Source section & references (`arXiv:2407.10024v3`) | Module | Key Lean declarations (`namespace Papers.arxiv_2407_10024`) |
|:--- |:--- |:--- |
| Section 1.1 (Eqs. (1.1)–(1.5)), Section 1.2 (Eq. (1.8), $p_N(\mathcal{D})$, Eq. (1.10)), Section 2(a) complement series | `Papers/arxiv_2407_10024/RestrictedPermutations.lean` | `IsAPerm`, `permCount`, `permProb`, `permProbShift`, `cycleGenSeries`, `permCount_eq_factorial_mul_coeff_exp`, `permProb_eq_coeff_exp`, `permProb_eq_sum_boundedMultFinset`, `permProb_posCompl_eq_sum_exactMultFinset`, `hasSum_cycleGenSeries_evenPos_real`, `hasSum_cycleGenSeries_oddPos_real`, `hasSum_cycleGenSeries_divPos_real`, `permProb_evenPos_of_even`, `permProb_oddPos_of_even`, `permProb_oddPos_of_odd`, `permProb_divPos_of_dvd`, `permProb_derangementSet` |
| Section 2 (Eqs. (2.1)–(2.7), Lemma 2.1) | `Papers/arxiv_2407_10024/HookCharacters.lean` | `fullCycles`, `card_fullCycles`, `conjClassSpechtChar`, `classTupleProductProb`, `classTupleProductProb_eq_sum_specht`, `spechtDim_eq_factorial_div_prod_hookLength`, `spechtCharValue_indiscrete_eq_zero_of_ne_hook`, `spechtCharValue_hookPartition_indiscrete`, `finrank_spechtModule_hookPartition_arm`, `cycleTypePoly`, `spechtCharValue_hookPartition_eq_coeff`, `spechtChar_hookPartition_eq_coeff`, `twoCycleProductProb`, `twoCycleProductProb_eq_sum_arm` |
| Section 1.2 (Theorem 1.1(a)–(b), Eqs. (1.6), (1.7), (1.9)), Section 2 (Eqs. (2.8), (2.9), (2.11), (2.15), (2.16), Remark (1)), Appendix 1 (Eq. (4.1)) | `Papers/arxiv_2407_10024/CycleProductFormulas.lean` | `cycleProdProb`, `cycleProdProb_eq_fixed_first_cycle`, `cycleConvPoly`, `cycleProdProb_eq_sum_arm_cycleConvPoly`, `cycleProdProb_eq_neg_mul_integral`, `cycleProdProb_eq_antidiagonal_sum`, `cycleProdProb_ne_line174_boundary_convention`, `cycleProdProb_evenPos_of_even`, `cycleProdProb_oddPos_of_even`, `cycleProdProb_oddPos_of_odd`, `cycleProdProb_divPos_of_dvd`, `cycleProdProb_divPos_two_formula_eq_evenPos_formula` |
| Section 1.2 (Eqs. (1.11), (1.12)), Appendix 2 | `Papers/arxiv_2407_10024/ShiftAvoidingCycles.lean` | `factorial_pred_mul_cycleProdProb_derangementSet`, `derangement_double_sum_eq_inclusion_exclusion`, `shiftAvoidingCycles`, `shiftAvoidingCycleCount`, `shiftAvoidingCycleCount_eq_inclusion_exclusion`, `small_degree_cycleProdProb_benchmarks` |
| Section 3 (Lemma 3.1, Theorem 3.2 combinatorial bridge) & Section 4 metric setup | `Papers/arxiv_2407_10024/BlockTranspositionSorting.lean` | `blockTranspositionPerm`, `blockInterchangePerm`, `btdDist`, `btd`, `maxBtd`, `btdDist_mul_left`, `btdDist_eq_btd_inv_mul`, `bidDist`, `bid`, `bid_le_btd`, `christieCycleEquiv`, `christieMap`, `christieEquiv`, `totalCycleCount`, `oddCycleCount`, `bafna_pevzner_btd_lower_bound`, `half_le_btd_of_oddCycleCount_eq_one`, `card_fullCycles_evenPos_le_card_btd_ge_ceil` |
| Section 4 (Christie's block-interchange theorem & even-cycle separation) | `Papers/arxiv_2407_10024/BlockInterchangeSorting.lean` | `add_two_mul_bid_ge_succ`, `exists_isBlockInterchange_totalCycleCount_add_two`, `two_mul_bid_add_totalCycleCount_eq`, `bid_eq_half_sub_totalCycleCount`, `bid_lt_btd_of_exists_even_cycle`, `bid_ne_btd_of_exists_even_cycle`, `revPerm_three_sorting_benchmarks` |
| Section 1.2 (Theorem 1.1 asymptotics) & Section 3 (Theorem 3.2) | `Papers/arxiv_2407_10024/Asymptotics.lean` | `isEquivalent_centralBinomHalf_atTop`, `isEquivalent_cycleProdProb_evenPos_two_mul`, `not_isEquivalent_cycleProdProb_evenPos_atTop`, `isEquivalent_cycleProdProb_oddPos_atTop`, `not_isEquivalent_cycleProdProb_oddPos_one_atTop`, `hardBtdFinset`, `hardBtdFraction`, `card_hardBtdFinset_ge_factorial_mul_cycleProdProb`, `card_hardBtdFinset_odd_ge_antidiagonal`, `not_isEquivalent_cycleProdProb_succ_evenPos_atTop`, `isEquivalent_cycleProdProb_succ_evenPos_odd`, `eventually_hardBtdFraction_odd_ge`, `one_le_liminf_hardBtdFraction_odd_mul_sqrt` |
| Umbrella re-export | `Papers/arxiv_2407_10024.lean` | Re-exports all seven modules above |
