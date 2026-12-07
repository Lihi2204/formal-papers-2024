# Group Complete-$\{s\}$ Pliable Index Coding (`arXiv:2405.07151v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Group Complete-$\{s\}$ Pliable Index Coding* by Sina Eghbal, Badri N. Vellambi, Lawrence Ong, and Parastoo Sadeghi (`arXiv:2405.07151v1`). All formalized definitions, constructions, lemmas, theorems, and corollaries live strictly inside `namespace Papers.arxiv_2405_07151` and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no external axiomatized megatheorems.

## Formalization Notes

This note records a mathematical discrepancy identified while formalizing the compiled text of *Group Complete-$\{s\}$ Pliable Index Coding* (`main.tex`, `arXiv:2405.07151v1`), together with compiling counterexamples and adjusted formulations in `Papers/arxiv_2405_07151/IncrementMAIS.lean` proved under standard Lean axioms.

### 1. Corollary 4 (`\label{cor:sabsentgroups}`, `main.tex:337-340`)

- **Published statement (`arXiv:2405.07151v1`)**:
  Under $(g - 1)(m - s) < t$ and $s + t \le g(m - s)$, Corollary 4 states that for every decoding choice $\mathcal{D}$, precisely $s$ groups are absent from $\mathrm{MAIS}(G_{\mathcal{D}})$ (`absentGroupCount G = s`).
- **Note**:
  Lemma 5 Case 1 (`main.tex:542`) only rules out $k > t$ sink nodes in a maximal acyclic induced subgraph $G$. Every sink receiver still witnesses at least $s$ absent groups (`s ≤ absentGroupCount G`), so $s$ is a valid lower bound (`Papers.arxiv_2405_07151.le_absentGroupCount_of_isMAIS`), but additional groups can also be absent whenever $|G| \le g(m - s - 1)$, both in the ungrouped setting ($g = 1$) and in the grouped setting ($g \ge 2$). In fact, equality `absentGroupCount G = s` fails even when $|\mathrm{MAIS}(G_{\mathcal{D}})| = s + t$.
- **Compiling counterexamples under all standing and local assumptions**:
  1. **Ungrouped counterexample (`g = 1`)** — `Papers.arxiv_2405_07151.corollary4_counterexample_g1` (`IncrementMAIS.lean`):
     For $(m, s, g, t) = (4, 1, 1, 1)$, we have $s = 1 \in \llbracket \lfloor (mg - t)/g \rfloor \rrbracket = \{1, 2, 3\}$, $(g - 1)(m - s) = 0 < 1 = t$, and $s + t = 2 \le 3 = g(m - s)$. Defining $\mathcal{D}(\{0\}) = \{X_1\}$ and $\mathcal{D}(\{i\}) = \{X_0\}$ for $i \in \{1, 2, 3\}$ yields a valid decoding choice with $|\mathrm{MAIS}(G_{\mathcal{D}})| = 2 = s + t$ whose message labels lie in $\{X_0, X_1\}$, so every MAIS omits $2 > 1 = s$ groups (`absentGroupCount G = 2` and `absentGroupCount G ≠ 1`).
  2. **Grouped counterexample (`g = 2`)** — `Papers.arxiv_2405_07151.corollary4_counterexample_g2` (`IncrementMAIS.lean`):
     For $(m, s, g, t) = (6, 1, 2, 6)$, we have $s = 1 \in \llbracket \lfloor (mg - t)/g \rfloor \rrbracket = \{1, 2, 3\}$, $(g - 1)(m - s) = 5 < 6 = t$, and $s + t = 7 \le 10 = g(m - s)$. Restricting all receivers' decoded sets to $\bigcup_{i \in \{0,1,2,3\}} \mathcal{G}_i$ produces a valid decoding choice in which every MAIS omits groups $\mathcal{G}_4$ and $\mathcal{G}_5$, giving `2 ≤ absentGroupCount G` and `absentGroupCount G ≠ 1`.
- **Adjusted formulations and impact on Theorems 2–3**:
  - `Papers.arxiv_2405_07151.le_absentGroupCount_of_isMAIS` establishes the unconditional lower bound `s ≤ absentGroupCount G` whenever $1 \le t$ and $s \le m$.
  - `Papers.arxiv_2405_07151.absentGroupCount_eq_of_isMAIS_of_gt` proves the sharp equality `absentGroupCount G = s` under the additional threshold $g(m - s - 1) < |G|$ (which is automatically satisfied at $|G| = s + t - 1$ in Theorem 2's regime $s + t = g(m - s)$ when $g \ge 1$).
  - Downstream converse proofs of Theorems 2 and 3 (`CriticalRegimes.lean`) require only the $s$ absent side-information groups of a sink receiver (`exists_receiver_forall_disjoint_of_isMAIS`) rather than `absentGroupCount G = s`, so Theorems 2 and 3 hold as stated without modification.

## Source & Attribution

- **Title**: *Group Complete-$\{s\}$ Pliable Index Coding*
- **Author(s)**: Sina Eghbal, Badri N. Vellambi, Lawrence Ong, Parastoo Sadeghi
- **Copyright**: Copyright © 2024 Sina Eghbal, Badri N. Vellambi, Lawrence Ong, Parastoo Sadeghi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.07151 (`arXiv:2405.07151v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Unconditional proofs**: Every theorem in `Papers.arxiv_2405_07151` depends strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). In particular, Lemma 6 (Theorem 4 of Liu–Tuninetti 2019) is proved combinatorially from scratch in `BinaryMatrix.lean`, and the zero-error broadcast-code lower bound in Theorem 5 is proved directly via finite-field injectivity in `BroadcastConverse.lean` rather than invoking asymptotic vanishing-error reductions.
- **Corollary 4 repair**: Corollary 4 (`\label{cor:sabsentgroups}`, `main.tex:337-340`) as stated claims equality `absentGroupCount G = s` without the lower bound `g * (m - s - 1) < G.card`. Both ungrouped (`g = 1`) and grouped (`g = 2`) counterexamples and the sharp inequality/equality repairs (`le_absentGroupCount_of_isMAIS`, `absentGroupCount_eq_of_isMAIS_of_gt`) are proved in `IncrementMAIS.lean` and documented in `## Formalization Notes`. Theorems 2 and 3 only require the valid inequality `s ≤ absentGroupCount G` (via `exists_receiver_forall_disjoint_of_isMAIS`) and remain unaffected.
- **Figures**: `RateRegion.pdf` (`main.tex:298-302`) illustrates Theorem 1's rate curve and the parameter regimes of Theorems 2–5; no definitions or proofs depend on the plot.

## Module Map

| File | Paper Coverage | Main Declarations (`Papers.arxiv_2405_07151.*`) |
|:--- |:--- |:--- |
| [Papers/arxiv_2405_07151.lean](Papers/arxiv_2405_07151/) | Root export | Re-exports all seven modules |
| [Defs.lean](Papers/arxiv_2405_07151/Defs.lean) | Sections II–III | `msgGroup`, `groupMessages`, `Receiver`, `sideInfoMessages`, `IsDecodingChoice`, `IsGenDecodingChoice`, `PliableIndexCode`, `PliableIndexCode.IsBroadcastCode`, `optimalRate`, `optimalBroadcastRate`, `picodDigraph`, `IsDistinctLabelAcyclic`, `maisSize`, `maisSize_le_rate`, `nodeLayer`, `emulationClosure` |
| [GraphTools.lean](Papers/arxiv_2405_07151/GraphTools.lean) | Lemma 1, Corollaries 1–3, Lemmas 2–4 | `lemma1_graphProperties`, `not_adj_of_nodeLayer_eq`, `corollary2_source_sink_notMem_sideInfo`, `maisSize_appendDecChoice`, `maisSize_emulationClosure`, `maisSize_eq_of_subset_emulationClosure`, `lemma3_decodeToMAIS`, `lemma4_maisToDecode` |
| [BinaryMatrix.lean](Papers/arxiv_2405_07151/BinaryMatrix.lean) | Appendix Lemma 6 | `lemma6_binaryMatrix_subset` |
| [Achievability.lean](Papers/arxiv_2405_07151/Achievability.lean) | Section IV Theorem 1 | `exists_achievable_broadcastCode`, `theorem1_optimalBroadcastRate_le`, `theorem1_achievable` |
| [IncrementMAIS.lean](Papers/arxiv_2405_07151/IncrementMAIS.lean) | Section IV Lemma 5 & Corollary 4 | `lemma5_incrementByOne`, `exists_maisSize_eq_pred_of_lt`, `exists_receiver_forall_disjoint_of_isMAIS`, `le_absentGroupCount_of_isMAIS`, `absentGroupCount_eq_of_isMAIS_of_gt`, `corollary4_counterexample_g1`, `corollary4_counterexample_g2` |
| [CriticalRegimes.lean](Papers/arxiv_2405_07151/CriticalRegimes.lean) | Section IV Theorems 2–4 | `maisSize_le_mul_sub`, `le_maisSize_of_le_mul_sub`, `le_maisSize_of_aboveLastCriticalPoint`, `theorem2_lastCriticalPoint`, `theorem2_lastCriticalPoint_mul_sub`, `theorem3_belowLastCriticalPoint`, `theorem4_aboveLastCriticalPoint`, `theorem4_aboveLastCriticalPoint_div` |
| [BroadcastConverse.lean](Papers/arxiv_2405_07151/BroadcastConverse.lean) | Section IV Theorem 5 | `broadcastedMessages`, `card_sdiff_broadcastedMessages_le_rate`, `exists_balanced_groupCounts`, `exists_fGroup_decodingChoice_maisSize_le`, `theorem5_restrictedConverse`, `theorem5_nonvacuous_instances`, `main_regimes_nonvacuous` |
