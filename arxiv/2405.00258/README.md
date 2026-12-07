# Formalization of `arXiv:2405.00258` — *On Nearly Perfect Covering Codes*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On Nearly Perfect Covering Codes*
- **Author(s)**: Avital Boruchovsky, Tuvi Etzion, Ron M. Roth
- **Copyright**: Copyright © 2025 Avital Boruchovsky, Tuvi Etzion, Ron M. Roth (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.00258 (`arXiv:2405.00258v2`); DOI: https://doi.org/10.1109/tit.2025.3528303; IEEE Transactions on Information Theory (Rank #113)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, and worked
examples in Sections I–VI of `main.tex` (`arXiv:2405.00258`, up to
`\label{sec:conclude}`), stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers and
verified strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) —
zero extra axioms or `sorry`s are used.

Four statement discrepancies in the compiled source text are refuted by compiling Lean 4
counterexamples on canonical carriers and proved in repaired form; see
[Formalization Notes](#formalization-notes). Section VII (`\label{sec:conclude}`, lines 2054–2089) poses five open
research questions for future work and contains no mathematical claims to prove.

## Module Map

### Paper Modules (`Papers/arxiv_2405_00258/`)

- [`Papers/arxiv_2405_00258.lean`](Papers/arxiv_2405_00258/): Root umbrella re-exporting all nine
  paper modules.
- [`Basic.lean`](Papers/arxiv_2405_00258/Basic.lean): Section I and Example 1 — binary
  sphere-packing, sphere-covering, and van Wee bounds, `IsNP1CC`, partner/Type I–II/Type A–B–C
  classification, and linear NP1CC families (`linearTypeACode`, `linearTypeBCode`).
- [`Structure.lean`](Papers/arxiv_2405_00258/Structure.lean): Section II — radius-`1` and radius-`2`
  over-covering counts, `IsMidword`, Fort–Hedlund application (`thm_cov_pairs_tri`), `lem_noD3`,
  `thm_adjacent_codewords`, unique `partner` partition (`cor_pair_parts`), `thm_covered_twice`,
  `cor_sufficient`, and Erratum 1 (`erratum_cor_nearly_part_disproof`, `cor_nearly_part`).
- [`Constructions.lean`](Papers/arxiv_2405_00258/Constructions.lean): Section III — puncturing
  and distance lemmas for extended zeroed `1`-perfect codes and their odd/even translates,
  `conGeneralCode`, Type A/B/C existence, `thm_typeA_twoEx`, `zeroedTypeAEquiv`, Erratum 2a
  (`erratum_thm_Con_general_disproof`, `thm_Con_general`), and Erratum 2b
  (`erratum_cor_typeA_from_twoEx_four_disproof`, `nonZeroedTypeATranslateEquiv`).
- [`WeightDist.lean`](Papers/arxiv_2405_00258/WeightDist.lean): Section IV.A, Example 2, and Section IV.B through Table 1 —
  nonlinear MacWilliams dual transform bounds (`thm_externaldistance`) and realization of the
  weight-transform system.
- [`WeightEnumerator.lean`](Papers/arxiv_2405_00258/WeightEnumerator.lean): Section IV.B (`\label{thm:weightenumerator}`
  through `\label{cor:evenpairs}`) — general NP1CC weight enumerator formula, Type A/B distance
  invariance and external distance, Type C non-distance-invariance and distance enumerator
  (`distEnumerator_of_np1cc`), `cor_evenweight`, and `cor_evenpairs`.
- [`Balanced.lean`](Papers/arxiv_2405_00258/Balanced.lean): Section V — `IsBalancedNP1CC`,
  `IsSelfDualSeq`, recursive doubling family (`doublePowPair`, `seedWindowCode`), distinctness,
  cardinality, covering, and balancedness (`lem_wordsCdistinct`, `cor_Cnum_codew`,
  `lem_C_covering1`, `lem_balanced_code`).
- [`BalancedExamples.lean`](Papers/arxiv_2405_00258/BalancedExamples.lean): Section V worked examples — `r = 3` base
  sequence pair and three affine decimation examples, existence of zeroed and non-zeroed balanced
  NP1CCs for all `r ≥ 3` (`exists_balancedNP1CC`), and the `r = 4` doubling verification
  (`r4_example_entries`).
- [`Extended.lean`](Papers/arxiv_2405_00258/Extended.lean): Section VI — `IsENP1CC`,
  `IsExtendedPartner`, unique distance-`2` partner partition (`lem_part_d_eq_2`,
  `cor_enp1cc_pair_partition`), puncturing classification (`lem_punctABC`, `cor_no_Punct_AB`),
  unique weight enumerator (`thm_weightenumerator_ENP1CC`), and distance invariance
  (`isDistanceInvariant_of_isENP1CC`).
- [`ExtendedConstructions.lean`](Papers/arxiv_2405_00258/ExtendedConstructions.lean): Section VI constructions — Erratum 3
  (`erratum_lem_PE_AB_disproof`, `lem_PE_AB`, `lem_PE_AB_linear`, `lem_PE_AB_converse`),
  Type A/C families (`lem_PE_AC`, `exists_ENP1CC_typeA_typeC`, `lem_PE_AC_converse`), and
  Type A/B/C families via Etzion–Vardy switching (`lem_cond_ABC`, `lem_PE_ABC`).

### Supporting `PaperLib` Modules

- [`PaperLib/InformationTheory/Coding/NonlinearPerfect.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Coding/NonlinearPerfect.lean):
  Extended zeroed `1`-perfect codes, parity extension/puncturing, Vasil'ev doubling, Etzion–Vardy
  switching, Fort–Hedlund bound, and van Wee binary `1`-covering bound.
- [`PaperLib/InformationTheory/Coding/NonlinearMacWilliams.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Coding/NonlinearMacWilliams.lean):
  Boolean group-ring duality for nonlinear binary codes, MacWilliams weight/distance transforms,
  external distance, and Delsarte–MacWilliams uniqueness.

## Formalization Notes

This file records mathematical discrepancies found while formalizing Boruchovsky, Etzion, and Roth,
*On Nearly Perfect Covering Codes* (`arXiv:2405.00258`, DOI
`https://doi.org/10.1109/tit.2025.3528303`, compiled source `main.tex`).
Each substantive discrepancy is paired with a compiling Lean 4 counterexample on canonical carriers
satisfying all standing hypotheses of the paper, together with a proved repaired statement under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Missing length lower bound in `\label{cor:nearly_part}` (`main.tex`, lines 702–716)

- **Source statement**: Corollary considers an `(n, M)` binary code
  $\mathcal{C}$ with $M$ even that partitions into $M / 2$ unordered pairs $\{\mathbf{c}, \mathbf{c}'\}$
  with $\mathsf{d}(\mathbf{c}, \mathbf{c}') \le 2$ whose capsules $\mathfrak{B}_1(\mathbf{c}) \cup
  \mathfrak{B}_1(\mathbf{c}')$ partition $\mathbb{F}_2^n$, and concludes without restricting $n$ that
  $\mathcal{C}$ is an NP1CC.
- **Discrepancy**: At length $n = 1$, $\mathcal{C} = \mathbb{F}_2^1$ has $M = 2$ (even), partitions
  into the single pair $\{0, 1\}$ with distance $1 \le 2$, and its single capsule $\mathfrak{B}_1(0) \cup
  \mathfrak{B}_1(1) = \mathbb{F}_2^1$ has size $2 = 2n$ and partitions $\mathbb{F}_2^1$. However, an
  NP1CC requires equality in the van Wee bound for $n = 2^r$ with $r \ge 1$ (so $n \ge 2$; at $n = 1$
  the code $\mathbb{F}_2^1$ already has covering radius $0$ and is not a nearly perfect $1$-covering
  code).
- **Lean counterexample**: `Papers.arxiv_2405_00258.erratum_cor_nearly_part_disproof` in
  `Papers/arxiv_2405_00258/Structure.lean`.
- **Repaired statement**: `Papers.arxiv_2405_00258.cor_nearly_part` in
  `Papers/arxiv_2405_00258/Structure.lean`, which adds the natural hypothesis `2 ≤ Fintype.card ι`.

### 2. Cardinality parameter typo in `\label{thm:Con_general}` (`main.tex`, lines 826–837)

- **Source statement**: Theorem takes $(n - 1 = 2^r - 1, M = 2^{n-r-1})$
  perfect codes $\mathcal{C}_1$ and $\mathcal{C}_2$ and states that $\mathcal{C} \triangleq
  \{(\mathbf{c}, 0) : \mathbf{c} \in \mathcal{C}_1\} \cup \{(\mathbf{c}, 1) : \mathbf{c} \in
  \mathcal{C}_2\}$ is an $(n, M)$ NP1CC.
- **Discrepancy**: Because the two halves differ in their appended coordinate, $\mathcal{C}$ is the
  disjoint union of two sets of size $M$, so $|\mathcal{C}| = 2M = 2^{n-r} \ne M$ (indeed, the proof
  on line 840 itself writes $|\mathcal{C}| = M = 2^{n-r}$).
- **Lean counterexample**: `Papers.arxiv_2405_00258.erratum_thm_Con_general_disproof` in
  `Papers/arxiv_2405_00258/Constructions.lean`.
- **Repaired statement**: `Papers.arxiv_2405_00258.thm_Con_general` in
  `Papers/arxiv_2405_00258/Constructions.lean`, proving `IsNP1CC (conGeneralCode C₁ C₂)` and
  `Nat.card (conGeneralCode C₁ C₂) = 2 * Nat.card C₁` (`= 2 ^ (2 ^ r - r)`).

### 3. Omitted "non-zeroed" restriction in `\label{cor:typeA_from_twoEx}`(4) (`main.tex`, lines 987–993)

- **Source statement**: Item (4) of Corollary asserts a one-to-one
  correspondence between pairs $(\mathcal{T}_1, \mathcal{T}_2)$ — where $\mathcal{T}_1$ is an even
  (non-code) translate of an extended zeroed $1$-perfect code of length $2^r$ and $\mathcal{T}_2$ is
  an odd translate of an extended zeroed $1$-perfect code of length $2^r$ — and all translates of
  zeroed Type A NP1CCs of length $2^r$.
- **Discrepancy**: In the terminology of Section III (line 787), an *even translate* is a proper
  even-weight coset $e + E$ not equal to $E$ itself, so $\mathbf{0} \notin \mathcal{T}_1$ and
  $\mathbf{0} \notin \mathcal{T}_2$. Consequently, $\mathcal{T}_1 \cup \mathcal{T}_2$ never contains
  $\mathbf{0}$ and can only represent *non-zeroed* translates (as stated in items (1) and (2) on lines
  970–979). Every zeroed Type A NP1CC $\mathcal{C}$ (such as `linearTypeACode 1`) is itself the
  zero translate $\mathbf{0} + \mathcal{C}$, so no bijection can exist onto all translates.
- **Lean counterexample**: `Papers.arxiv_2405_00258.erratum_cor_typeA_from_twoEx_four_disproof` in
  `Papers/arxiv_2405_00258/Constructions.lean`.
- **Repaired statement**: `Papers.arxiv_2405_00258.nonZeroedTypeATranslateEquiv` in
  `Papers/arxiv_2405_00258/Constructions.lean`, restricting the codomain to non-zeroed translates of
  zeroed Type A NP1CCs.

### 4. Nonlinear failure of `\label{lem:PE_AB}` for general odd translates (`main.tex`, lines 1895–1916)

- **Source statement**: Lemma states that if $\mathcal{C} = \mathcal{C}_1 \cup
  \mathcal{C}_2$ is obtained as the union of an extended zeroed $1$-perfect code $\mathcal{C}_1$ and
  an odd translate $\mathcal{C}_2$ of $\mathcal{C}_1$, then the extended code $\mathcal{C}^*$ is an
  ENP1CC whose punctured codes are of Type A and Type B.
- **Discrepancy**: Line 1905 of the proof writes "Noting that $\mathcal{C}_2 = \mathbf{e} +
  \mathcal{C}_1$ where $\mathsf{w}(\mathbf{e}) = 1$". That assumption always holds when
  $\mathcal{C}_1$ is linear (since every coset of a linear extended $1$-perfect code contains a
  weight-$1$ representative), but fails in general for nonlinear extended zeroed $1$-perfect codes. At
  length $16$ ($r = 4$), taking $\mathcal{C}_1$ to be the parity extension of a zeroed Vasil'ev
  $1$-perfect code of length $15$ and choosing an odd translate $\mathcal{C}_2 = \mathbf{e} +
  \mathcal{C}_1$ whose nearest codewords to $\mathbf{0}$ and to a second codeword $\mathbf{b} \in
  \mathcal{C}_1$ disagree on different coordinates yields an NP1CC $\mathcal{C}$ whose extension
  $\mathcal{C}^*$ admits a Type C punctured code.
- **Lean counterexample**: `Papers.arxiv_2405_00258.erratum_lem_PE_AB_disproof` in
  `Papers/arxiv_2405_00258/ExtendedConstructions.lean`.
- **Repaired statements**: `Papers.arxiv_2405_00258.lem_PE_AB` (adding the weight-$1$ translate
  condition `hammingNorm e = 1`, yielding $2$ Type A and $2^r - 1$ Type B punctured codes) and
  `Papers.arxiv_2405_00258.lem_PE_AB_linear` (proving the original statement whenever
  $\mathcal{C}_1$ is an `AddSubgroup`), both in
  `Papers/arxiv_2405_00258/ExtendedConstructions.lean`.

### 5. Minor Typographical and Indexing Notes

- **Capsule definition (`main.tex`, line 662)**: The capsule of $\{\mathbf{c}, \mathbf{c}'\}$ is
  printed as $\mathfrak{B}_1(\mathbf{c}) \cup \mathfrak{B}_2(\mathbf{c}')$ instead of
  $\mathfrak{B}_1(\mathbf{c}) \cup \mathfrak{B}_1(\mathbf{c}')$ (consistent with line 743 and the
  capsule cardinality $2n$).
- **Word length in the doubling construction (`main.tex`, lines 1647, 1664, 1744)**: Lines 1647 and
  1744 describe $V = (0, Z)$ as having length $2^r$, whereas line 1664 defines $\mathcal{E}$ to
  consist of even-weight words of length $2^{r-1}$ starting with $0$ (matching the block sums $X + V$
  on lines 1626 and 1650). Both $X$ and $V$ have length $2^{r-1}$.
- **Lexicographic index in the $r = 4$ example (`main.tex`, lines 1796–1799)**: In strict
  lexicographic order on the $64$ length-$8$ even-weight words starting with $0$, the prefix
  `01110111` printed as $\mathcal{P}_{61}$ has $1$-based index $60$ (omitting entry $61$, whose
  prefix is `01111000`), followed by $\mathcal{P}_{62}, \mathcal{P}_{63}, \mathcal{P}_{64}$. Both
  membership in the doubling family and the exact lexicographic ranks $1\text{–}8, 60, 62\text{–}64$
  are verified in `Papers.arxiv_2405_00258.r4_example_entries` in
  `Papers/arxiv_2405_00258/BalancedExamples.lean`.
