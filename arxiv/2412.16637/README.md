# A Lower Bound on the Ramsey Number $R_k(k+1,k+1)$ (`arXiv:2412.16637v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Pavel Pudlák, Vojtěch Rödl, and William J. Wesley, *A lower bound on the Ramsey number $R_k(k+1,k+1)$*, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Pavel Pudlák, Vojtěch Rödl, and William J. Wesley, *A lower bound on the Ramsey number $R_k(k+1,k+1)$*, `arXiv:2412.16637v4` (`on_ramsey4.tex`, published in *Advances in Combinatorics* 2026:3, DOI `10.19086/aic.2026.3`).

### 1. Appendix Proposition, Item 1 (`on_ramsey4.tex`, lines 294–301): Boundary Case $k = 4$

- **Compiled source statement**: The Appendix Proposition states that for every $k \ge 4$,
  $$R_k(k+1, k+2) \ge P_k(2, 3) \ge s(k - 4),$$
  where $s(m) := \max\{N \mid \chi(\mathrm{Sh}(N, m)) \le 3\}$ (Section 2, lines 145–147).
- **Note**: At $k = 4$, the argument of $s$ is $k - 4 = 0$. For every $N \in \mathbb{N}$, the shift graph $\mathrm{Sh}(N, 0)$ has a single vertex ($\emptyset$) and no edges, so $\chi(\mathrm{Sh}(N, 0)) \le 1 \le 3$ for all $N \in \mathbb{N}$. Hence the set $\{N \in \mathbb{N} \mid \chi(\mathrm{Sh}(N, 0)) \le 3\} = \mathbb{N}$ is unbounded and has no maximum, leaving $s(0)$ undefined. Correspondingly, the proof (lines 303–324) extracts five consecutive $(k - 4)$-subsets of each $k$-set and relies on consecutive subsets being adjacent in $\mathrm{Sh}(N, k - 4)$ so that $c_i \neq c_{i+1}$ (line 321); when $k - 4 = 0$, all five subsets equal $\emptyset$ and share the same color.
- **Lean counterexample** (`Papers/arxiv_2412_16637/Appendix.lean`):
  - `Papers.«arxiv_2412_16637».Finset.RamseyLowerBound.shiftGraph_zero_chromaticNumber_le_three`: `(Finset.shiftGraph N 0).chromaticNumber ≤ 3` for every `N : ℕ`.
  - `Papers.«arxiv_2412_16637».Finset.RamseyLowerBound.not_bddAbove_shiftColorable_three_zero`: `¬ BddAbove {N : ℕ | (Finset.shiftGraph N 0).chromaticNumber ≤ 3}`.
  - `Papers.«arxiv_2412_16637».Finset.RamseyLowerBound.not_exists_max_shiftColorable_three_zero`: `¬ ∃ M : ℕ, (Finset.shiftGraph M 0).chromaticNumber ≤ 3 ∧ ∀ N : ℕ, (Finset.shiftGraph N 0).chromaticNumber ≤ 3 → N ≤ M`.
- **Amended statement** (`Papers/arxiv_2412_16637/Appendix.lean`):
  - Restricting item 1 to $k \ge 5$ (so $k - 4 \ge 1$) gives `Papers.«arxiv_2412_16637».Finset.RamseyLowerBound.shiftColorMax_le_shiftPathRamsey₂_and_hypergraphRamsey₂_two_three` (`5 ≤ k → shiftColorMax 3 (k - 4) ≤ shiftPathRamsey₂ k 2 3 ∧ shiftPathRamsey₂ k 2 3 ≤ hypergraphRamsey₂ k (k + 1) (k + 2)`), with strict inequality `Papers.«arxiv_2412_16637».Finset.RamseyLowerBound.shiftColorMax_three_lt_shiftPathRamsey₂_two_three`.
  - The Abstract tower lower bound `Papers.«arxiv_2412_16637».Finset.RamseyLowerBound.four_mul_tower_le_hypergraphRamsey₂_add_one_add_two_all` still covers all $k \ge 4$ (with `four_mul_tower_le_hypergraphRamsey₂_add_one_add_two` covering $k \ge 8$).
  - Items 2 and 3 of the same Proposition hold for all $k \ge 4$ (and indeed for $k \ge 2$ and $k \ge 1$, respectively).

### 2. Proof Note: Lemma 3.2, Case 3 (`on_ramsey4.tex`, line 242)

- **Compiled source proof step**: The statement of Lemma 3.2 (that $[3]^4$ admits a $2$-coloring with no monochromatic $4$-bridge) and Wesley's explicit coloring $\chi : \mathbb{Z}_3^4 \to \{1, 2\}$ (lines 212–218) are valid. In Case 3 of the proof (lines 227–243), equations $(5)$–$(9)$ are the five four-coordinate sums and $(10)$–$(12)$ are the three $(1, 3)$-coordinate sums:
  - $(6)$: $a_1 + a_2 + a_3 + b_4 = -c$, $(7)$: $a_1 + a_2 + b_3 + b_4 = c$, $(8)$: $a_1 + b_2 + b_3 + b_4 = -c$, $(9)$: $b_1 + b_2 + b_3 + b_4 = c$;
  - $(10)$: $a_1 + a_3 = d$, $(11)$: $a_1 + b_3 = -d$, $(12)$: $b_1 + b_3 = d$.
  Line 242 correctly deduces $c = -d$ from $(7) - (6)$ and $(11) - (10)$, but then writes that subtracting $(10)$ from $(6)$ gives $a_2 + a_4 = -c - d = 0$ and subtracting $(11)$ from $(7)$ gives $a_2 + b_4 = c + d = 0$, concluding $a_4 = b_4$.
- **Note**: Subtracting $(10)$ ($a_1 + a_3 = d$) from $(6)$ ($a_1 + a_2 + a_3 + b_4 = -c$) yields $a_2 + b_4 = -c - d = 0$ rather than $a_2 + a_4 = 0$, duplicating $(7) - (11)$ ($a_2 + b_4 = c + d = 0$) and leaving $a_4$ unconstrained. Indeed, the first four bridge vertices (equations $(5)$–$(8)$ and $(10)$–$(11)$) can all receive color $2$ simultaneously without forcing $a_2 + a_4 = 0$ or $a_4 = b_4$.
- **Lean witness** (`Papers/arxiv_2412_16637/Bridges.lean`):
  - `Papers.«arxiv_2412_16637».Hypergraph.Bridge.wesleyColoring_case3_first_four_counterexample`: exhibits $a = (0, 0, 2, 2)$ and $b = (1, 1, 1, 0)$ in $\mathbb{Z}_3^4$ with $a_i \neq b_i$ for all $i$, all four vertices $j = 0, 1, 2, 3$ receiving color $2$ (encoded as `1 : Fin 2`) under `wesleyColoring`, and $a_2 + b_4 = 0$ while $a_2 + a_4 \neq 0$ (here $c = 1$, $d = -1$).
- **Repaired proof** (`Papers/arxiv_2412_16637/Bridges.lean`):
  - Using the fifth bridge vertex as well, $(9) - (8)$ gives $b_1 - a_1 = 2c$ and $(12) - (11)$ gives $b_1 - a_1 = 2d$, hence $c = d$ in $\mathbb{Z}_3$; combined with $c = -d$ this forces $2c = 0$, so $c = 0$, contradicting $c \in \{-1, 1\}$. This closes Case 3 in `Papers.«arxiv_2412_16637».Hypergraph.Bridge.isProperColoring_wesleyColoring`.

## Source & Attribution

- **Title**: *A lower bound on the Ramsey number $R_k(k+1,k+1)$*
- **Authors**: Pavel Pudlák, Vojtěch Rödl, William J. Wesley
- **Copyright**: Copyright © 2024–2026 Pavel Pudlák, Vojtěch Rödl, and William J. Wesley (retained by the authors under the Creative Commons license below)
- **Source**: [https://arxiv.org/abs/2412.16637](https://arxiv.org/abs/2412.16637) (`arXiv:2412.16637v4`, staged LaTeX source `on_ramsey4.tex`; also published in *Advances in Combinatorics* 2026:3, 9pp, 2026-04-24, DOI `10.19086/aic.2026.3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work is provided under `CC BY 4.0` without warranties (see Section 5 of the [CC BY 4.0 legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This directory (`Papers/arxiv_2412_16637/` and `README.md`) is an AI-generated Lean 4 formalization adapted from the source preprint, translating its definitions, lemmas, propositions, theorems, and proofs into machine-checked Lean 4 (with a computer-free combinatorial proof of the non-$2$-colorability results in Section 4, a boundary restriction $k \ge 5$ for Appendix Proposition item 1, and a corrected Case 3 derivation for Lemma 3.2 documented in `## Formalization Notes`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Module Structure

Every formalizable result of the compiled source (`on_ramsey4.tex`, Abstract, Sections 1–4, and Appendix) is formalized with zero `sorry`s, zero external axioms, and zero open-conjecture assumptions. In particular, both the shift-graph tower bounds $s(k) \ge 4\,\mathrm{tw}_{k-3}(2)$ and $s_4(k) \ge 4\,\mathrm{tw}_k(2)$ and the non-$2$-colorability of $\mathcal{B}_2$, $\mathcal{B}_3$, and $\mathcal{B}_4^4$ (originally verified by SAT solver in the paper) are proved directly from first principles.

- Package namespace: `Papers.«arxiv_2412_16637»` (`Bridges.lean`, `MainBound.lean`, `Appendix.lean`).
- Shared mathematical infrastructure reused and extended:
  - `PaperLib.Combinatorics.Ramsey.HypergraphRamsey`: canonical $r$-uniform hypergraph Ramsey numbers `Finset.hypergraphRamsey` and `Finset.hypergraphRamsey₂`.
  - `PaperLib.Combinatorics.Ramsey.ShiftGraph`: tower function `Finset.tower`, arity monotonicity `Finset.hypergraphRamsey₂_mono_arity` and `Finset.hypergraphRamsey₂_diag_mono`, directed and undirected shift graphs `Finset.ShiftDir` and `Finset.shiftGraph`, consecutive windows `Finset.consecWindow`, odd-cycle lower bound `3 ≤ (Finset.shiftGraph N k).chromaticNumber` (`2k + 1 ≤ N`), chromatic threshold `Finset.shiftColorMax q k`, Harner–Entringer / $4$-to-$3$ tower lower bounds `Finset.four_mul_tower_le_shiftColorMax_four` and `Finset.four_mul_tower_le_shiftColorMax_three`, and ordered shift-path Ramsey numbers `Finset.shiftPathRamsey` and `Finset.shiftPathRamsey₂` (including `P_k(m, n) ≤ R_k(k + m - 1, k + n - 1)`, `P_k(2, 2) ≤ 2k + 1`, and `P_l(2, 2, 2) = s(l) + 1`).
  - `PaperLib.Combinatorics.Hypergraph.Defs`: canonical `Hypergraph` and `Hypergraph.IsProperColoring`.

| Module | Source section (`on_ramsey4.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`Bridges.lean`](Papers/arxiv_2412_16637/Bridges.lean) | Section 3 (Lemma 3.2, lines 206–243) & Section 4 (lines 258–277) | `Papers.«arxiv_2412_16637».Hypergraph.Bridge.bridgeVertex`, `Papers.«arxiv_2412_16637».Hypergraph.Bridge.bridgeHypergraph`, `Papers.«arxiv_2412_16637».Hypergraph.Bridge.IsTwoColorable`, `Papers.«arxiv_2412_16637».Hypergraph.Bridge.wesleyColoring`, `Papers.«arxiv_2412_16637».Hypergraph.Bridge.isProperColoring_wesleyColoring`, `Papers.«arxiv_2412_16637».Hypergraph.Bridge.isTwoColorable_three_four`, `Papers.«arxiv_2412_16637».Hypergraph.Bridge.not_isTwoColorable_of_le`, `Papers.«arxiv_2412_16637».Hypergraph.Bridge.not_isTwoColorable_three_two`, `Papers.«arxiv_2412_16637».Hypergraph.Bridge.not_isTwoColorable_three_three`, `Papers.«arxiv_2412_16637».Hypergraph.Bridge.not_isTwoColorable_four_four`, `Papers.«arxiv_2412_16637».Hypergraph.Bridge.least_twoColorable_three` |
| [`MainBound.lean`](Papers/arxiv_2412_16637/MainBound.lean) | Abstract (line 96), Section 2 (lines 155–158), Section 3 (equation (4), Lemma 3.1, lines 171–249), Section 4 Claim 4.1 (lines 267–269) | `Papers.«arxiv_2412_16637».Finset.RamseyLowerBound.blockSegment`, `Papers.«arxiv_2412_16637».Finset.RamseyLowerBound.blockColorVec`, `Papers.«arxiv_2412_16637».Finset.RamseyLowerBound.specialSubset`, `Papers.«arxiv_2412_16637».Finset.RamseyLowerBound.isBridge_range_blockColorVec_specialSubset_four`, `Papers.«arxiv_2412_16637».Finset.RamseyLowerBound.exists_not_mono_specialSubset_wesley`, `Papers.«arxiv_2412_16637».Finset.RamseyLowerBound.shiftColorMax_le_hypergraphRamsey₂_of_isTwoColorable`, `Papers.«arxiv_2412_16637».Finset.RamseyLowerBound.shiftColorMax_three_le_hypergraphRamsey₂`, `Papers.«arxiv_2412_16637».Finset.RamseyLowerBound.four_mul_tower_le_hypergraphRamsey₂_diag`, `Papers.«arxiv_2412_16637».Finset.RamseyLowerBound.exists_intended_domain_witness_sixteen` |
| [`Appendix.lean`](Papers/arxiv_2412_16637/Appendix.lean) | Abstract (line 96), Section 1 (equation (2), lines 124–126), Appendix Proposition & remark (lines 291–340) | `Papers.«arxiv_2412_16637».Finset.RamseyLowerBound.shiftPathRamsey_three_two_eq`, `Papers.«arxiv_2412_16637».Finset.RamseyLowerBound.not_exists_max_shiftColorable_three_zero`, `Papers.«arxiv_2412_16637».Finset.RamseyLowerBound.shiftColorMax_le_shiftPathRamsey₂_and_hypergraphRamsey₂_two_three` (repaired to $k \ge 5$), `Papers.«arxiv_2412_16637».Finset.RamseyLowerBound.shiftColorMax_le_shiftPathRamsey₂_and_hypergraphRamsey₂_three_three`, `Papers.«arxiv_2412_16637».Finset.RamseyLowerBound.shiftColorMax_three_le_hypergraphRamsey₂_two_mul_add_one`, `Papers.«arxiv_2412_16637».Finset.RamseyLowerBound.four_mul_tower_le_hypergraphRamsey₂_add_one_add_two`, `Papers.«arxiv_2412_16637».Finset.RamseyLowerBound.four_mul_tower_le_hypergraphRamsey₂_add_two_add_two`, `Papers.«arxiv_2412_16637».Finset.RamseyLowerBound.four_mul_tower_le_hypergraphRamsey₂_add_one_two_mul_add_one` |
