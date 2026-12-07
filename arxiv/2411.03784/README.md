# Optimal Prefix-Suffix Queries with Applications (`arXiv:2411.03784`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of Solon P. Pissis,
*"Optimal prefix-suffix queries with applications"* (`arXiv:2411.03784`), proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2411_03784`.

## Overview

Given a string $T$ of length $n$ over an integer alphabet $\Sigma = [0, \sigma)$, a
*prefix-suffix query* $\mathrm{PrefSuf}(i, j)$ ($i, j \in [0, n)$) asks for all occurrences of
$T$ in $T[0..i] T[j..n-1]$.

The formalization establishes:

1. **Combinatorial characterization (`Combinatorics.lean`)**: All compiled combinatorial results
   of Section 2 — Fact 1 (occurrences in strings of length $< 2|X|$ form a single arithmetic
   progression), Fact 2 (period-border duality), Lemma 1 (Weak Periodicity Lemma), Claim 1,
   Lemma 2 (characterization of interior occurrences via periodicity), Corollary 1 (arithmetic
   progression of occurrences in the periodic case), the LCP/LCS and Z-function boundary
   characterizations, the closed-form 3-word `CompactAP` encoding `prefSufCompact`, Remark 1
   ($T = \texttt{aababaab}$), and the Figure 1 periodic example ($T = \texttt{aabaabaabaaba}$).
2. **Theorem 1 (`WordRAM/OptimalPrefSufBuild.lean`, `WordRAM/OptimalPrefSuf.lean`)**:
   An explicit Word-RAM data structure built in $\mathcal{O}(n / \log_\sigma n)$ time
   ($\le 500{,}000 \cdot n / \log_\sigma n$ instructions) and $\mathcal{O}(n / \log_\sigma n)$
   words of space ($\le 2{,}000 \cdot n / \log_\sigma n$ words) from a $K$-packed input string
   $T$ (for all $n \ge 2$ and $\sigma \ge 2$, generalizing $\sigma = n^{\mathcal{O}(1)}$),
   answering every query $\mathrm{PrefSuf}(i, j)$ in $\mathcal{O}(1)$ worst-case time
   ($\le 400$ instructions) without modifying memory and outputting a 3-word `CompactAP`
   `(start, step, count)`. Unconditional non-vacuity witnesses are proved for both Regime 1
   (linear regime, $\tau < 3$) and Regime 2 (packed Four-Russians regime, $\tau \ge 3$).
3. **Theorem 2 (`BipartiteSpec.lean`, `WordRAM/Bipartite*.lean`)**:
   An explicit Word-RAM algorithm for bipartite pattern matching that preprocesses a pattern $P$
   of length $m$ in $\mathcal{O}(m)$ time ($\le 250 m + 120$ instructions) and answers any
   labeled bipartite graph $G = (U, V, E)$ of total label length $N = N_U + N_V$ in
   $\mathcal{O}(N + |E|)$ time ($\le 45 N + 280 |E| + 30$ instructions), outputting every
   matching edge $(u, v) \in E$ together with its exact 3-word `CompactAP` of spanning
   occurrences. Includes a concrete non-vacuity witness matching Figure 2 ($P = \texttt{ACTA}$).

## Claim Correspondence

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2411_03784.*`) |
| :--- | :--- |
| Fact 1 (`main.tex:75-77`) | `occurrences_isArithmeticProgression_of_length_lt_two_mul` |
| Fact 2 (`\label{fct:per}`, `main.tex:98-100`) | `border_of_isPeriod`, `maxBorderLen_eq_length_sub_minPeriod` |
| Lemma 1 (`\label{lem:periodicity}`, `main.tex:105-108`) | `isPeriod_gcd_of_add_le` |
| Claim 1 (`\label{clm:len}`, `main.tex:123-125`) | `overlap_length_eq` |
| Lemma 2 (`\label{lem:main_lemma}`, `main.tex:112-114`) | `exists_interior_occurrence_iff` |
| Figure 1 (`\label{fig:main_lemma}`, `main.tex:140-145`) | `fig1_periodic_example` |
| Corollary 1 (`\label{cor:compact}`, `main.tex:149-151`) | `prefSuf_occurrences_of_periodic` |
| LCP / LCS / Z-function query criteria (`main.tex:164-166`) | `prefSuf_prefix_occ_iff_lcp`, `prefSuf_suffix_occ_iff_lcs`, `prefSuf_prefix_occ_iff_zReverse`, `prefSuf_suffix_occ_iff_zFunction`, `mem_prefSufCompact_iff` |
| Remark 1 (`main.tex:168-172`) | `remark_aperiodic_prefix_and_suffix` |
| Theorem 1 (`\label{the:main}`, `main.tex:55-58`) | `theorem_main`, `theorem_main_nonvacuous_regime1`, `theorem_main_nonvacuous_regime2` |
| Theorem 2 (`\label{the:bpm}`, `main.tex:210-212`) & Figure 2 (`main.tex:183-188`) | `theorem_bpm`, `theorem_bpm_nonvacuous` |

## Upstream Library Reuse

This formalization builds directly on Mathlib, Cslib, and CslibFrontier:

- `CslibFrontier.Computability.WordRAM.*` (`ListArray`, `Notation`, `Call`, `SymbolicExec.Call`)
  and `Cslib.WordRAM` (`Code`, `Data`, `ExecWithin`, `Fits`, `Block.HoldsList`,
  `WP.exists_execWithin`, `execWithin_loop_potential`, `wram_exec`, `wram_simp`) for the standard
  Word-RAM execution model and verified subroutine composition.
- `CslibFrontier.Algorithms.Lean.KMP.{Basic,Search}` (`Cslib.Algorithms.Lean.KMP`: `IsPeriod`,
  `minPeriod`, `maxBorderLen`, `borderLen`, `nextLen`, `computePrefix`) for periods, borders, and
  KMP prefix tables.
- `CslibFrontier.Algorithms.Lean.ZFunction.Basic` &
  `CslibFrontier.Foundations.Data.List.CommonPrefix` (`zFunction`, `List.lcpLen`) for Z-arrays and
  longest common prefixes.
- `CslibFrontier.DataStructure.PackedLane` (`Cslib.DataStructure`: `laneGet`,
  `laneGet_eq_div_mod`, `testBit_laneGet`) for packed bit-lane extraction and Four-Russians table
  lemmas.

## Module Structure

- `Papers/arxiv_2411_03784.lean`: Top-level export module importing all submodules.
- `Combinatorics.lean`: Section 2 string combinatorics, `CompactAP`, `prefSufCompact`,
  Remark 1, and Figure 1.
- `BipartiteSpec.lean`: Bipartite labeled graph carrier `BipartiteLabeledGraph`, KMP scan
  specifications, and `bpmEdgeCompact` soundness.
- `PackedZSpec.lean`: Packed-string arithmetic (`charBits`, `tauParam`, `packChunk`,
  `packString`), Four-Russians tables (`firstDiffFn`, `revChunkFn`), and combinatorial lemmas
  for the $\mathcal{O}(n / \tau)$ packed Z-query structure (aperiodic Branch 1 and periodic
  Branch 2 Modes 1–2).
- `WordRAM/ZArray.lean`: Linear-time Word-RAM Z-array construction and `O(1)`-time
  `prefSufFromValuesCode`.
- `WordRAM/KMP.lean`: Linear-time Word-RAM KMP prefix table construction, KMP scanning, and
  string reversal.
- `WordRAM/LinearPrefSuf.lean`: Linear-time `O(n)` `PrefSuf` preprocessing and `O(1)` query
  (used in Theorem 2 and Theorem 1 Regime 1).
- `WordRAM/BipartitePrep.lean`, `WordRAM/BipartiteSteps.lean`, `WordRAM/Bipartite.lean`:
  Complete Word-RAM implementation and proof of Theorem 2 (`theorem_bpm`) and Figure 2 witness.
- `WordRAM/PackedOps.lean`, `WordRAM/PackedScan.lean`, `WordRAM/PackedLcp.lean`:
  Word-RAM packed chunk extraction, Four-Russians table construction, linear-time `T`/`T^R`
  repacking, and `O(1)`/`O(lcp / τ + 1)` packed LCP extension.
- `WordRAM/PackedZQuery.lean`, `WordRAM/PackedZOccs.lean`, `WordRAM/PackedZBranch1.lean`,
  `WordRAM/PackedZBr2Breaks.lean`, `WordRAM/PackedZBr2Special.lean`,
  `WordRAM/PackedZBranch2.lean`, `WordRAM/PackedZHeader.lean`, `WordRAM/PackedZBuild.lean`:
  Complete $\mathcal{O}(n / \tau)$-time packed Z-query and truncated minimum-period data
  structure with `O(1)` query time (`queryPackedZCode`).
- `WordRAM/OptimalPrefSufParams.lean`, `WordRAM/OptimalPrefSufBuild.lean`,
  `WordRAM/OptimalPrefSuf.lean`: space/time bounds and parameter computation, two-regime optimal
  preprocessing (`optimalPrefSufBuildCode`), `O(1)` query (`optimalPrefSufQueryCode`), Theorem 1
  (`theorem_main`), and non-vacuity witnesses for both regimes.

## Source & Attribution

- **Title**: *Optimal prefix-suffix queries with applications*
- **Author(s)**: Solon P. Pissis
- **Copyright**: Copyright © 2024 Solon P. Pissis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.03784 (`arXiv:2411.03784v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
