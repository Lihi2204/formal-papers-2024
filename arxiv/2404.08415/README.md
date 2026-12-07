# Asymptotics of Relaxed $k$-ary Trees

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Manosij Ghosh Dastidar and Michael Wallner, *Asymptotics of relaxed $k$-ary trees*.

## Source & Attribution

- **Title**: *Asymptotics of relaxed $k$-ary trees*
- **Author(s)**: Manosij Ghosh Dastidar, Michael Wallner
- **Copyright**: Manosij Ghosh Dastidar and Michael Wallner
- **Source**: https://arxiv.org/abs/2404.08415 (`arXiv:2404.08415v1`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every formalizable compiled definition, combinatorial bijection, bivariate recurrence, Dyck-like coordinate bridge, explicit Airy WKB/Taylor-5 residual estimate, and main asymptotic theorem in Sections 1–3 of `main.tex` (`arXiv:2404.08415v1`) is formalized and proved in Lean 4.
- All declarations are isolated inside `namespace Papers.arxiv_2404_08415` and re-exported through [Papers/arxiv_2404_08415.lean](Papers/arxiv_2404_08415/).
- Narrative commentary in Sections 1 and 4 contains no additional formal theorem statements beyond Theorem 1.1 and forward outlook; concrete numerical checks matching Figures 1–2 and Tables 1–3 are included in the corresponding modules.
- Seven statement and proof-step discrepancies identified in `arXiv:2404.08415v1` are documented with compiling Lean counterexamples and repaired theorems under [Formalization Notes](#formalization-notes) below.

## Shared Upstream Carriers

This formalization builds directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` interfaces:
- `TauCeti.RepresentationTheory.Quiver.Acyclic.Basic`: acyclic slot-indexed quiver foundation for `OrderedDAG` and `RelaxedTree`.
- `PaperLib.Analysis.SpecialFunctions.AiryAsymptotics`: Airy ODE, WKB/Riccati decay, positive zeros, and asymptotic tools underlying `airyLargestRoot` and the Taylor-5/Riccati estimates.
- `PaperLib.Computability.Automata.MyhillNerode`: Myhill–Nerode automaton minimization for `MinimalFiniteDFA`.
- `Mathlib.Analysis.SpecialFunctions.Stirling`, `Mathlib.Analysis.Asymptotics.Theta`, `Mathlib.Analysis.Calculus.Taylor`: Stirling equivalence, $\Theta$-asymptotics, and Taylor remainder bounds.

## Section-to-Module Map

| Source section / item (`main.tex`, `arXiv:2404.08415v1`) | Lean module(s) | Key declarations |
| :--- | :--- | :--- |
| §1, Theorem 1.1 | [MainAsymptotics.lean](Papers/arxiv_2404_08415/MainAsymptotics.lean), [AiryWKB.lean](Papers/arxiv_2404_08415/AiryWKB.lean) | `isTheta_card_relaxedTreeIsoClass`, `exists_bounds_card_relaxedTreeIsoClass`, `airyLargestRoot_isLargestRoot_and_ode_unique` |
| §2, Definitions 2.1–2.2 (`OrderedDAG`, `RelaxedTree`, spine, pointers, cherries), Figure 1 | [OrderedDAG.lean](Papers/arxiv_2404_08415/OrderedDAG.lean), [TreeBijections.lean](Papers/arxiv_2404_08415/TreeBijections.lean) | `OrderedDAG`, `RelaxedTree`, `RelaxedTreeIsoClass`, `RelaxedTree.postorder`, `RelaxedTree.IsInternalEdge`, `RelaxedTree.IsPointer`, `RelaxedTree.IsCherry`, `card_relaxedTreeIsoClass_three_two` |
| §2, Definition 2.3, Theorem 2.7 (compacted $k$-ary trees, cherry/children characterization) | [OrderedDAG.lean](Papers/arxiv_2404_08415/OrderedDAG.lean) | `KaryTree`, `RelaxedTree.unfoldTree`, `RelaxedTree.IsCompacted`, `CompactedTreeIsoClass`, `RelaxedTree.isCompacted_iff_children_injective`, `RelaxedTree.exists_isCherry_children_eq_of_not_isCompacted` |
| §2, Definition 2.4, Lemma 2.5, Proposition 2.6 / Eq. (1), Table 1 | [DecoratedPaths.lean](Papers/arxiv_2404_08415/DecoratedPaths.lean), [TreeBijections.lean](Papers/arxiv_2404_08415/TreeBijections.lean) | `HorizDecoratedPath`, `HorizDecoratedPathAt`, `relaxedPathCount`, `relaxedPathCount_eq_add`, `card_horizDecoratedPathAt`, `relaxedTreeIsoClassEquivHorizDecoratedPath`, `card_relaxedTreeIsoClass`, `relaxedPathCount_table_k2`..`k5` |
| §2, Proposition 2.8, Proposition 2.9, Table 2 | [CompactedPaths.lean](Papers/arxiv_2404_08415/CompactedPaths.lean), [TreeBijections.lean](Papers/arxiv_2404_08415/TreeBijections.lean) | `IsCkDecorated`, `CompactedDecoratedPath`, `CompactedDecoratedPathAt`, `compactedPathCount`, `compactedPathCount_eq`, `compactedTreeIsoClassEquivCompactedDecoratedPath`, `card_compactedTreeIsoClass`, `compactedPathCount_table_k2`..`k5` |
| §2, Proposition 2.10, Table 3 | [AutomaticPaths.lean](Papers/arxiv_2404_08415/AutomaticPaths.lean), [MinimalDFA.lean](Papers/arxiv_2404_08415/MinimalDFA.lean), [MinimalDFACount.lean](Papers/arxiv_2404_08415/MinimalDFACount.lean) | `IsMinimalDFA`, `DFAIso`, `MinimalFiniteDFA`, `MinimalFiniteDFAIsoClass`, `AutomaticBPath`, `AutomaticBPathAt`, `dfaPathCount`, `dfaPathCount_eq`, `minimalFiniteDFAIsoClassEquivAutomaticBPathAt`, `card_minimalFiniteDFAIsoClass`, `dfaPathCount_table_k2`..`k5` |
| §3.1, Eqs. (3)–(5) | [DyckRecurrence.lean](Papers/arxiv_2404_08415/DyckRecurrence.lean), [DyckBridge.lean](Papers/arxiv_2404_08415/DyckBridge.lean) | `tildeR`, `tildeR_eq_add`, `dyckWeightU`, `tildeU`, `dyckTildeD`, `dyckRecurrenceD`, `dyckTildeD_eq_tildeR`, `relaxedPathCount_diag_eq_dyckRecurrenceD`, `tildeStepDrift_sub_isBigO`, `dyckStepDrift_sub_isBigO`, `isEquivalent_relaxedPathCount_diag` |
| §3.2–§3.3, Lemmas 3.1–3.2 | [AiryWKB.lean](Papers/arxiv_2404_08415/AiryWKB.lean), [ExplicitBoundsPoly.lean](Papers/arxiv_2404_08415/ExplicitBoundsPoly.lean), [ExplicitBoundsDom.lean](Papers/arxiv_2404_08415/ExplicitBoundsDom.lean), [AiryLocalBounds.lean](Papers/arxiv_2404_08415/AiryLocalBounds.lean), [ExplicitBoundsDiff.lean](Papers/arxiv_2404_08415/ExplicitBoundsDiff.lean), [ExplicitBoundsBounded.lean](Papers/arxiv_2404_08415/ExplicitBoundsBounded.lean), [ExplicitBoundsLargeAux.lean](Papers/arxiv_2404_08415/ExplicitBoundsLargeAux.lean), [ExplicitBoundsLarge.lean](Papers/arxiv_2404_08415/ExplicitBoundsLarge.lean), [ExplicitBounds.lean](Papers/arxiv_2404_08415/ExplicitBounds.lean) | `airyLargestRoot`, `airyScaleB`, `polyP`, `tildeX`, `hatX`, `tildeS`, `hatS`, `tildeX_rec_le`, `hatX_rec_ge`, `hatX_pos`, `tildeX_nonpos_of_rpow_seven_twelfths_le`, `max_tildeX_rec_le` |
| §3.4, Eqs. (9), (11), (12), Lemma 3.3 | [DyckRecurrence.lean](Papers/arxiv_2404_08415/DyckRecurrence.lean), [MainAsymptotics.lean](Papers/arxiv_2404_08415/MainAsymptotics.lean) | `backwardPathWeightP`, `backwardPathWeightP_div_succ_anti`, `backwardPathWeightP_mul_le_succ_mul_zero`, `dyckTruncD`, `dyckRecurrenceD_sub_dyckTruncD_le_sum`, `binomial_chernoff_le_exp`, `dyckRecurrenceD_ge_mul_max_tildeX`, `dyckRecurrenceD_mul_zero_lower`, `dyckRecurrenceD_le_one_add_mul_dyckTruncD`, `dyckTruncD_le_mul_hatX`, `dyckRecurrenceD_mul_zero_upper` |
| Formalization-note counterexamples & Airy root enclosure (`arXiv:2404.08415v1`) | [TreeBijections.lean](Papers/arxiv_2404_08415/TreeBijections.lean), [AutomaticPaths.lean](Papers/arxiv_2404_08415/AutomaticPaths.lean), [DyckBridge.lean](Papers/arxiv_2404_08415/DyckBridge.lean), [DyckRecurrence.lean](Papers/arxiv_2404_08415/DyckRecurrence.lean), [ExplicitBounds.lean](Papers/arxiv_2404_08415/ExplicitBounds.lean), [AsymptoticsErrata.lean](Papers/arxiv_2404_08415/AsymptoticsErrata.lean) | `card_compactedDecoratedPath_length_four_ne`, `dfaPathCountUnrepaired_ne_card`, `tildeRUnrepaired_ne_rec`, `not_dyckRecurrenceD_three_three_le_pow_mul_choose`, `not_lem_RelaxedXLower_literal`, `not_lem_RelaxedXUpper_literal`, `prod_tildeS_two_neg`, `literalPointwiseTruncD_not_rec_at_cutoff` |

## Formalization Notes

During formalization of `main.tex` (`arXiv:2404.08415v1`), seven minor statement and proof-step discrepancies were encountered; each is witnessed by a compiling Lean counterexample under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) together with the repaired theorem used downstream:

1. **Proposition 2.8 (`main.tex:422–424`, `arXiv:2404.08415v1`) — Omitted endpoint condition for $C_k$-decorated paths.**
   The proposition states a bijection between compacted $k$-ary trees of size $n$ and $C_k$-decorated paths of length $kn$, without specifying the endpoint $((k - 1) n, n)$ from Lemma 2.5 and Proposition 2.9. Omitting the endpoint admits paths ending at $((k - 1) n + r, n - r)$ for $1 \le r \le n$: in [TreeBijections.lean](Papers/arxiv_2404_08415/TreeBijections.lean), `card_compactedTreeIsoClass_two_two` gives $3$ compacted binary trees with $2$ internal nodes, while `card_compactedDecoratedPath_length_four_ne` ($11 \neq 3$) and `card_compactedDecoratedPath_succ_length_four_ne` ($4 \neq 3$) show that unconstrained paths of length $4$ do not match. Repaired in `compactedTreeIsoClassEquivCompactedDecoratedPath` (`CompactedTreeIsoClass k n ≃ CompactedDecoratedPathAt k ((k - 1) * n) n` for $2 \le k$) and `card_compactedTreeIsoClass`.

2. **Proposition 2.10 (`main.tex:465–475`, `arXiv:2404.08415v1`) — Boundary domain $n \ge 0$ vs. $n \ge -1$.**
   The recurrence $b_{n, m} = 2 b_{n, m - 1} + (m + 1) b_{n - 1, m} - m\, b_{n - k, m - 1}$ ($1 \le m \le n / (k - 1)$) evaluates $b_{-1, 0}$ at $(n, m) = (k - 1, 1)$. Under the stated boundary $b_{n, 0} = 1$ for $n \ge 0$ (and $0$ for $n < 0$), `dfaPathCountUnrepaired_ne_card` ([AutomaticPaths.lean](Papers/arxiv_2404_08415/AutomaticPaths.lean)) shows `dfaPathCountUnrepaired 2 1 1 = 2` whereas `Fintype.card (AutomaticBPathAt 2 1 1) = 1` (matching Table 3's $m_2(1) = 1$). Extending the boundary to $b_{n, 0} = 1$ for $n \ge -1$ repairs the recurrence in `dfaPathCount`, `dfaPathCount_eq`, `card_automaticBPathAt`, and `card_minimalFiniteDFAIsoClass` ([MinimalDFACount.lean](Papers/arxiv_2404_08415/MinimalDFACount.lean)).

3. **Section 3.1 (`main.tex:520–524`, `arXiv:2404.08415v1`) — Rescaling denominator off the diagonal.**
   Setting $\tilde{r}_{n, m} = r_{n, m} / ((k - 1) n)!$ matches the diagonal $((k - 1) n, n)$ (`main.tex:601`), but off the diagonal for $k \ge 3$ it does not satisfy $\tilde{r}_{n, m} = \frac{m + 1}{n} \tilde{r}_{n - 1, m} + \tilde{r}_{n, m - 1}$: `tildeRUnrepaired_ne_rec` ([DyckBridge.lean](Papers/arxiv_2404_08415/DyckBridge.lean)) disproves the recurrence at $k = 3, n = 3, m = 1$. Rescaling instead by $n!$ (`tildeR`) satisfies `tildeR_eq_add`, `dyckTildeD_eq_tildeR`, and `relaxedPathCount_diag_eq_dyckRecurrenceD`.

4. **Lemmas 3.1 & 3.2 (`main.tex:710, 728, 736`, `arXiv:2404.08415v1`) — Transposed shift indices and variable names.**
   Lines 710 and 736 write $U(i, j) \tilde{X}_{i - 1, j + 1} + \tilde{X}_{i - 1, j - 1}$ and $U(i, j) \hat{X}_{i - 1, j + 1} + \hat{X}_{i - 1, j - 1}$ (transposing the Eq. (3) shifts $(j - 1, j + k - 1)$ and specializing to $k = 2$), and line 728 writes $+\eta m^4 / n^2$ instead of $+\eta j^4 / i^2$. In [ExplicitBounds.lean](Papers/arxiv_2404_08415/ExplicitBounds.lean), `not_lem_RelaxedXLower_literal` disproves the literal line 710 inequality for $k = 2, j = 2$ and large $i$, and `not_lem_RelaxedXUpper_literal` disproves the literal line 736 inequality for $k = 3, j = 0$, every $\eta \ge 0$, and large $i$. The Eq. (3)-aligned inequalities for all $k \ge 2$ are proved in `tildeX_rec_le` and `hatX_rec_ge` ([ExplicitBoundsPoly.lean](Papers/arxiv_2404_08415/ExplicitBoundsPoly.lean), [ExplicitBounds.lean](Papers/arxiv_2404_08415/ExplicitBounds.lean)).

5. **Section 3.4 (`main.tex:759, 765`, `arXiv:2404.08415v1`) — Product start index in the lower bound.**
   Display Eq. (9) (`main.tex:765`) writes the lower-bound product starting at $i = 1$. For $k = 2$, certified Airy root bounds (`airyLargestRoot_lt_neg_seven_fourths` and `neg_twelve_fifths_lt_airyLargestRoot` in [AsymptoticsErrata.lean](Papers/arxiv_2404_08415/AsymptoticsErrata.lean)) show $\tilde{s}_{2, 1} < 0$ (`tildeS_two_one_neg`) while $\tilde{s}_{2, i} > 0$ for all $i \ge 2$ (`tildeS_two_pos_of_two_le`), so `prod_tildeS_two_neg` gives $\prod_{i = 1}^{2n} \tilde{s}_{2, i} < 0$ for every $n \ge 1$ (opposite in sign to line 766). Starting the inductive product at $i = \tilde{i}_0 + 1$ (matching line 760) yields `dyckRecurrenceD_ge_mul_max_tildeX` and `dyckRecurrenceD_mul_zero_lower` ([MainAsymptotics.lean](Papers/arxiv_2404_08415/MainAsymptotics.lean)).

6. **Section 3.4 (Eq. (10), `main.tex:775–780`, `arXiv:2404.08415v1`) — Pointwise indicator cutoff vs. pathwise checkpoint truncation.**
   Display Eq. (10) defines $\tilde{d}_{i, j} = d_{i, j}$ for $0 \le j \le i^{3/4}, i > I$ and $0$ otherwise, which vanishes on row $I$ while remaining positive on row $I + 1$ and therefore fails the step recurrence at row $I + 1$ (`literalPointwiseTruncD_not_rec_at_cutoff` for all $k \ge 2$ at $I = k - 1$, and `literalPointwiseTruncD_two_not_rec` for $k = 2$ and every $I \ge 1$ in [AsymptoticsErrata.lean](Papers/arxiv_2404_08415/AsymptoticsErrata.lean)). Using the pathwise checkpoint definition stated on `main.tex:820` (`dyckTruncD` in [DyckRecurrence.lean](Papers/arxiv_2404_08415/DyckRecurrence.lean)) gives the inductive upper bound `dyckTruncD_le_mul_hatX` ([MainAsymptotics.lean](Papers/arxiv_2404_08415/MainAsymptotics.lean)).

7. **Lemma 3.3 proof (`main.tex:828, 843–844`, `arXiv:2404.08415v1`) — Up-step weight bound for $k \ge 3$.**
   The proof invokes $U(i, j) \le k - 1$ for all $i, j \ge 0$ to obtain $d_{kx, ky} \le (k - 1)^{(k - 1) x + y} \binom{kx}{x - y}$ (and writes $\varepsilon / (1 - \varepsilon)$ instead of $\varepsilon / (1 + \varepsilon)$ at `main.tex:828`). For $k \ge 3$ and $1 \le j \le k - 2$, Eq. (4) gives $U(i, j) > k - 1$; at $k = 3, x = 1, y = 1$, $d_{3, 3} = 32 / 3 > 8 = 2^3 \binom{3}{0}$ (`not_dyckRecurrenceD_three_three_le_pow_mul_choose` in [DyckRecurrence.lean](Papers/arxiv_2404_08415/DyckRecurrence.lean)). Including the polynomial factor $\binom{(k - 1) x + y + k - 2}{k - 2}$ (`dyckRecurrenceD_mul_le_choose_mul_pow_mul_choose`) and $\delta = \varepsilon / (1 + \varepsilon)$ proves Lemma 3.3 unconditionally for all $k \ge 2$ (`dyckRecurrenceD_le_one_add_mul_dyckTruncD` in [MainAsymptotics.lean](Papers/arxiv_2404_08415/MainAsymptotics.lean)).

## Build & Verification

Verify the entire formalization from the repository root with:

```bash
lake build
```
