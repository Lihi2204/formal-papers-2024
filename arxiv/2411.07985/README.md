# Formalization of `arXiv:2411.07985` — *Largest component in Boolean sublattices*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Julian Galliano and Ross J. Kang**, *Largest component in Boolean sublattices*, `arXiv:2411.07985` (Author Accepted Manuscript dated 17 March 2025 for *Acta Mathematica Hungarica*, `condsperner.tex`, 1,175 compiled lines).

## Formalization Notes

- In `CaseTwoEven.lean`, the exact inequalities on component meeting-permutation counts (`condsperner.tex:777-876`) are established purely over `ℕ` without real derivatives (`four_mul_card_meetingPerms_ge_of_skipless`); intermediate display typos in `condsperner.tex:807` ($\frac{3}{4}n^2 - \frac{3}{2}n$ written for $\frac{3}{4}n^2 - \frac{n}{2}$) and `condsperner.tex:837` ($(k+1)!$ written for $(n - k - 1)!$) do not affect `condsperner.tex:866` or the proof.
- In `DisconnectedFamily.lean`, uniqueness of the Kruskal–Katona binomial expansion (`condsperner.tex:220`) holds under strictly decreasing cascade indices (`Nat.existsUnique_macaulayCascade`, `kruskalKatona_iterated`), and sharpness of Theorem 1.4 (`exists_isDisconnected_card_eq`) holds for all $n \ge 2$ (`two_le_of_isDisconnected` shows no disconnected family exists when $n \le 1$).
- In `AsymptoticMain.lean`, counting bad permutations per adjacent layer edge directly yields coefficient `16` instead of `40` in the `avgLubell` component upper bound (`(1 - 16 * xiStarLe n t / n)⁻¹`).

This document records statement discrepancies identified while formalizing Galliano and Kang, *Largest component in Boolean sublattices* (`arXiv:2411.07985`, AAM dated 17 March 2025, `condsperner.tex`), together with the verified counterexamples and repairs formalized under standard Lean axioms.

### 1. Unrestricted Partition Inequality (Lemma 2.4, `condsperner.tex:357-363`)

- **Compiled statement**: Given any partition $\mathcal{F}_1 \cup \dots \cup \mathcal{F}_k$ of $\mathcal{F} \subseteq 2^{[n]}$,
  $$\Lambda(n, \mathcal{F}) \le \overline{\Lambda}(n, \mathcal{F}) \le \max_{1 \le i \le k} \overline{\Lambda}(n, \mathcal{F}_i).$$
- **Note**: The second inequality does not hold for arbitrary partitions of $\mathcal{F}$ when sets from distinct parts are comparable (so their meeting-permutation sets $S(\mathcal{F}_i)$ overlap). In particular, for $n = 2$, $k = 2$, $\mathcal{F} = \{\{0\}, \{0, 1\}\}$, $\mathcal{F}_1 = \{\{0\}\}$, and $\mathcal{F}_2 = \{\{0, 1\}\}$, one has
  $$\overline{\Lambda}(2, \mathcal{F}) = \frac{3}{2} > 1 = \max\{\overline{\Lambda}(2, \mathcal{F}_1), \overline{\Lambda}(2, \mathcal{F}_2)\}.$$
  This also affects the singleton-partition citation at `condsperner.tex:382`, where $\overline{\Lambda}(n, \{F\}) = 1$ for every singleton $\{F\}$ whereas $\overline{\Lambda}(n, \mathcal{F})$ can exceed $1$ when comparable pairs exist inside $\mathcal{F}$.
- **Verified disproof & repair (standard Lean axioms only)**:
  - Disproof: `Papers.arxiv_2411_07985.not_partitioning_literal` and explicit counterexample `Papers.arxiv_2411_07985.exists_partition_avgLubell_lt` in [`LubellAndSkipless.lean`](Papers/arxiv_2411_07985/LubellAndSkipless.lean).
  - Repair: Requiring the sets $S(\mathcal{F}_i)$ (`meetingPerms (P i)`) to be pairwise disjoint (`Papers.arxiv_2411_07985.partitioning_finset`, `Papers.arxiv_2411_07985.partitioning`), which holds whenever no comparable pair joins distinct parts (`disjoint_meetingPerms_of_incomparable`) and in particular for the connected components of $G_{\mathcal{F}}$ (`disjoint_meetingPerms_compFinset`, `exists_component_avgLubell_ge_avgLubell`). Both the fixed-$t$ warmup and Lemma 2.5 apply the repaired component-level partition (`avgLubell_compFinset_le_of_isSkipless` in [`AsymptoticMain.lean`](Papers/arxiv_2411_07985/AsymptoticMain.lean)).

### 2. Non-Monotonicity and Domain of Exact-Order $\xi^\star_n$ (`condsperner.tex:427, 515, 519`)

- **Compiled statement**: $\xi^\star_n(m)$ is defined (`condsperner.tex:427`) for $m > 0$ as the maximum of $2\xi(\mathcal{A}, \mathcal{B}) / m$ over pairs $\mathcal{A} \subseteq \binom{[n]}{k}$, $\mathcal{B} \subseteq \binom{[n]}{k+1}$ with $|\mathcal{A}| + |\mathcal{B}| = m$ ($0 \le k < n$). In the proof of Lemma 2.5 (`condsperner.tex:515, 519`), the paper invokes $\xi^\star_n(|C_k| + |C_{k+1}|) \le \xi^\star_n(t)$ from $|C_k| + |C_{k+1}| \le t$.
- **Note**:
  1. Under the exact-order definition (`xiStar`), $\xi^\star_n(m)$ is not monotone in $m$ even on its inhabited domain $1 \le m \le \binom{n}{\lfloor n/2 \rfloor} + \binom{n}{\lfloor n/2 \rfloor + 1}$. Specifically, at $n = 5$, $m = 15$, and $t = 16 \le \binom{5}{2} + \binom{5}{3} = 20$, layers $k = 1$ ($\binom{[5]}{1}, \binom{[5]}{2}$, $20$ comparable pairs) give $\xi^\star_5(15) \ge 8/3$, whereas for $t = 16$ only $k = 2$ has $\binom{5}{k} + \binom{5}{k+1} \ge 16$ and $K_{2,2}$-freeness limits any $16$-vertex pair between layers $2$ and $3$ to at most $21$ edges, giving $\xi^\star_5(16) \le 21/8 < 8/3$.
  2. In addition, `condsperner.tex:427` omits the upper domain condition $m \le \max_{0 \le k < n} \left(\binom{n}{k} + \binom{n}{k+1}\right) = \binom{n}{\lfloor n/2 \rfloor} + \binom{n}{\lfloor n/2 \rfloor + 1}$ required for exact-order two-layer pairs of size $m$ to exist, whereas the proof step at `condsperner.tex:515, 519` compares $\xi^\star_n(|C_k| + |C_{k+1}|)$ against $\xi^\star_n(t)$.
- **Verified disproof & repair (standard Lean axioms only)**:
  - Disproof: `Papers.arxiv_2411_07985.not_xiStar_mono` in [`AsymptoticMain.lean`](Papers/arxiv_2411_07985/AsymptoticMain.lean).
  - Repair: Define the bounded-order extremal density `xiStarLe n t` maximizing $2\xi(\mathcal{A}, \mathcal{B}) / (|\mathcal{A}| + |\mathcal{B}|)$ over $1 \le |\mathcal{A}| + |\mathcal{B}| \le t$. `RainbowReduction.lean` transfers `xiStar_le_madStar` and Theorem 2.8 to `xiStarLe` (`xiStarLe_le_sup_madStar`, `exists_const_xiStarLe_le_logb`), and `AsymptoticMain.lean` proves Lemma 2.5 solely under standard Lean axioms assuming `xiStarLe n (t n) = o(n)` (`tendsto_la_div_choose_half_of_xiStarLe_isLittleO`).

### 3. Summation Upper Index in $\overline{\Lambda}(n, \mathcal{F})$ (`condsperner.tex:348, 352`)

- **Compiled statement**: `condsperner.tex:348, 352` indexes $S_i(\mathcal{F})$ over $i = 0, \dots, n$ and writes $s(\mathcal{F}) = s_1(\mathcal{F}) + \dots + s_n(\mathcal{F})$ and $\overline{\Lambda}(n, \mathcal{F}) = \frac{1}{s(\mathcal{F})} \sum_{i=1}^n i s_i(\mathcal{F})$.
- **Note**: Because the maximal chain of a permutation $\sigma \in S_n$ has $n + 1$ elements ($\emptyset$ through $[n]$), a permutation can meet $\mathcal{F}$ up to $n + 1$ times when both $\emptyset \in \mathcal{F}$ and $[n] \in \mathcal{F}$. For $n = 1$ and $\mathcal{F} = \{\emptyset, \{0\}\}$, the unique permutation meets $\mathcal{F}$ twice ($n + 1 = 2 > 1$), so truncating the sum at $n$ yields $0$ instead of $2$.
- **Verified disproof & repair (standard Lean axioms only)**:
  - Disproof: `Papers.arxiv_2411_07985.not_avgLubell_eq_sum_Icc_n` in [`LubellAndSkipless.lean`](Papers/arxiv_2411_07985/LubellAndSkipless.lean).
  - Exact identity: `Papers.arxiv_2411_07985.avgLubell_eq_sum_exactMeetingPerms` sums over `Finset.Icc 1 (n + 1)`, matching `Defs.avgLubell` directly.

## Source & Attribution

- **Title**: *Largest component in Boolean sublattices*
- **Author(s)**: Julian Galliano, Ross J. Kang
- **Copyright**: Copyright © 2025 Julian Galliano, Ross J. Kang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.07985 (`arXiv:2411.07985v2`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Conditional Hypotheses

All compiled definitions, conjectures, propositions, lemmas, theorems, claims, and facts in `condsperner.tex` are formalized inside `namespace Papers.arxiv_2411_07985`.

- **Conjectures & open problems**: Conjecture 1.1 (`MainConjecture`) and Question 2.6 (Question 5.1 of [ADGS15]; `maxTwoLayerPairs`) are formalized as `Prop`/`ℕ` definitions rather than axioms.
- **Amended source discrepancies (`## Formalization Notes`)**: Three minor local statement discrepancies in `condsperner.tex` (the unrestricted partitioning inequality in Lemma 2.4, non-monotonicity and omitted domain bound of exact-order `xiStar` in Lemma 2.5, and index upper bound `n` vs. `n + 1` in $\overline{\Lambda}(n, \mathcal{F})$) are formally disproved and repaired so that 100% of downstream results hold in full. See [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2411_07985.lean`](Papers/arxiv_2411_07985/) | Top-level re-export of all paper modules |
| [`Defs.lean`](Papers/arxiv_2411_07985/Defs.lean) | `compGraph` (`Order.comparabilityGraph`), `hasMaxComponentOrder`, `IsDisconnected`, `la`, `laMid`, `lubell`, `lubellStar`, `lubellStarMid`, `meetingPerms`, `exactMeetingPerms`, `avgLubell`, `IsSkipless`, `bipartiteEdges`, `xiStar`, `xiStarLe`, `madStar`, `diamondInterval`, `IsDiamond`, `MainConjecture`, `maxTwoLayerPairs`, `upClosure`, `downClosure`, `downLayer`, `fPlus`, `fMinus` |
| [`LubellAndSkipless.lean`](Papers/arxiv_2411_07985/LubellAndSkipless.lean) | Lubell identity, equivalence bounds, skipless optimal families, `avgLubell` formula & `n` vs. `n + 1` disproof, partitioning counterexample & component-disjoint repair |
| [`RainbowReduction.lean`](Papers/arxiv_2411_07985/RainbowReduction.lean) | Two-layer rainbow-cycle reduction (Lemma 2.7) and ABSZZ bounds (Theorem 2.8) on `madStar` and `xiStarLe` |
| [`AsymptoticMain.lean`](Papers/arxiv_2411_07985/AsymptoticMain.lean) | Inhabited-domain `xiStar` monotonicity counterexample, repaired Lemma 2.5, fixed-`t` warmup, and Theorem 1.3 |
| [`DiamondBLYM.lean`](Papers/arxiv_2411_07985/DiamondBLYM.lean) | Proposition 1.2, Theorem 1.6, Theorem 3.1, Theorem 3.2, and Katona–Tarján (`k = 1`, $\vee$-free case, Theorem 3.3) |
| [`CaseTwoEven.lean`](Papers/arxiv_2411_07985/CaseTwoEven.lean) | Exact bound for `k = 2` and even `n` (`case_two_even`, Theorem 3.4) via exact meeting-permutation counts and pure-`ℕ` middle-binomial inequalities |
| [`DisconnectedFamily.lean`](Papers/arxiv_2411_07985/DisconnectedFamily.lean) | Iterated Kruskal–Katona (Theorem 1.5), Section 4 boundary machinery (Facts 4.1–4.2, Lemmas 4.3, 4.5, 4.7–4.8, Claims 4.4, 4.6), and Theorem 1.4 (upper bound & sharpness) |

## Source-to-Lean Index

| Source item (`condsperner.tex`) | Lean declaration(s) in `Papers.arxiv_2411_07985` |
|:--- |:--- |
| Conjecture 1.1 (`116–122`) | `MainConjecture` |
| Proposition 1.2 (`137–149`) | `exists_family_components_card_eq_two_pow` |
| Theorem 1.3 (`159–162`, `651–657`) | `tendsto_la_div_choose_half_main`, `la_isLittleO_main`, `tendsto_la_div_choose_half_main_log` |
| Theorem 1.4 (`177–188`, `1120–1130`) | `card_le_of_isDisconnected`, `exists_isDisconnected_card_eq` |
| Theorem 1.5 (`215–224`) | `card_shadow_iterate_ge_macaulayCascade`, `kruskalKatona_iterated`, `card_filter_subset_ge_macaulayCascade` |
| Theorem 1.6 (`228–233`) | `blym_inequality` |
| Lemma 2.1 (`255–276`) | `lubell_eq_sum_inv_choose` |
| Lemma 2.2 & Equation (1) (`281–302`, `341–345`) | `card_le_lubell_mul_choose_half`, `la_le_lubellStar_mul_choose_half`, `laMid_le_lubellStarMid_mul_choose_half` |
| Lemma 2.3 & `laMid` analogue (`317–345`) | `exists_isSkipless_hasMaxComponentOrder_card_eq_la`, `exists_isSkipless_hasMaxComponentOrder_card_eq_laMid` |
| $\overline{\Lambda}$ formula & bound (`348–354`) | `avgLubell_eq_sum_exactMeetingPerms`, `not_avgLubell_eq_sum_Icc_n`, `lubell_le_avgLubell` |
| Lemma 2.4 (`357–367`) | `not_partitioning_literal`, `exists_partition_avgLubell_lt`, `partitioning_finset`, `partitioning`, `exists_component_avgLubell_ge_avgLubell` |
| Fixed-$t$ warmup (`373–415`) | `tendsto_la_div_choose_half_of_const` |
| Lemma 2.5 (`433–586`) | `not_xiStar_mono`, `tendsto_la_div_choose_half_of_xiStarLe_isLittleO`, `la_sub_choose_half_isLittleO_of_xiStarLe_isLittleO` |
| Question 2.6 (Question 5.1 of [ADGS15], `594–597`) | `maxTwoLayerPairs` |
| Lemma 2.7 (`619–631`) | `xiStar_le_madStar`, `xiStarLe_le_of_forall_madStar_le`, `xiStarLe_le_sup_madStar` |
| Theorem 2.8 (`641–644`) | `exists_const_madStar_le`, `exists_const_madStar_le_logb`, `madStar_isBigO`, `madStar_isBigO_logb`, `exists_const_xiStarLe_le`, `exists_const_xiStarLe_le_logb`, `xiStarLe_isBigO`, `xiStarLe_isBigO_logb`, `xiStarLe_comp_isBigO`, `xiStarLe_comp_isBigO_logb` |
| Theorem 3.1 / Equation (2) (`673–708`) | `diamond_blym`, `card_meetingPerms_diamondInterval` |
| Theorem 3.2 (`712–734`) | `card_le_two_pow_mul_choose_of_all_diamond`, `two_pow_mul_choose_le` |
| Theorem 3.3 (`744–753`) | `hasMaxComponentOrder_two_iff_no_vee`, `katona_tarjan_vee_graph`, `katona_tarjan_of_no_vee` |
| Theorem 3.4 (`k = 2`, even `n`, `757–881`) | `case_two_even`, `four_mul_card_meetingPerms_ge_of_skipless` |
| Fact 4.1 (`915–922`) | `upClosure_inter_downClosure_eq`, `upClosure_inter_downClosure_eq_right`, `disjoint_upClosure_downClosure`, `disjoint_downClosure_upClosure` |
| Fact 4.2 (`962–968`) | `notMem_of_mem_fPlus_subset`, `notMem_of_mem_fMinus_subset` |
| Lemma 4.3 (`972–982`) | `disjoint_upClosure_fPlus_downClosure_fMinus`, `card_upClosure_fPlus_add_card_downClosure_fMinus_add_card_le`, `card_le_sub_upClosure_fPlus_sub_downClosure_fMinus` |
| Claim 4.4 ($\mathcal{F}^+, \mathcal{F}^- \ne \emptyset$, `986–1000`) | `fPlus_nonempty_and_fMinus_nonempty` |
| Claim 4.6 (`1011–1018`) | `downLayer_inter_sdiff_nonempty_of_mem_fPlus` |
| Lemma 4.5 (`1004–1007`, `1020–1054`) | `card_sub_one_le_card_fMinus_filter_of_mem_fPlus`, `sub_card_sub_one_le_card_fPlus_filter_of_mem_fMinus` |
| Lemma 4.7 (`1058–1083`) | `two_pow_succ_sub_one_le_card_downClosure`, `two_pow_succ_sub_two_le_card_downClosure`, `two_pow_sub_succ_sub_one_le_card_upClosure`, `two_pow_sub_succ_sub_two_le_card_upClosure` |
| Lemma 4.8 (`1087–1116`) | `card_upClosure_fPlus_add_card_downClosure_fMinus_ge` |
