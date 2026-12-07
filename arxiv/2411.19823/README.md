# Color Avoidance for Monotone Paths (`arXiv:2411.19823`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Eion Mulrenin, Cosmin Pohoata, and Dmitrii Zakharov**,
*Color Avoidance for Monotone Paths*, `arXiv:2411.19823` (Discrete Analysis 2025:23, 14 pp).

## Overview & Verification Scope

Every compiled definition, theorem, example, open question, and conjecture in `pohoata_2025.tex`
is formalized and proved inside `namespace Papers.arxiv_2411_19823` under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`).

In addition, the elementary proof of Theorem 1 of Alon–Brightwell–Kierstead–Kostochka–Winkler
(2006) — that every finite $2$-majority tournament has domination number at most $3$ — is
formalized as a reusable library module in
`PaperLib/Combinatorics/MajorityTournament/TwoMajority.lean`.

## Module Map

- `Papers/arxiv_2411_19823.lean` — Top-level umbrella importing all paper modules.
- `Papers/arxiv_2411_19823/Defs.lean` — Core definitions: tight monotone paths
  (`monotoneTightPathEdge`, linked to `TauCeti.UniformHypergraph.tightPathEdge`), monotone-path
  Ramsey numbers (`MS`, `colorAvoidingRamsey`), longest `S`-colored paths (`longestPathEnd`),
  generalized `S`-increasing sequences (`IterPowerset`, `SLess`, `IsSIncreasing`,
  `sIncreasingMaxLen`), and color-avoiding clique Ramsey numbers (`colorAvoidingCliqueRamsey`).
- `Papers/arxiv_2411_19823/Downsets.lean` — Iterated down-sets on `[n]^r`, exact count
  $\binom{2n}{n}$ on `[n]^2`, Seidenberg's reverse-recursive injection (Section 2.1), and tower
  cardinality bounds.
- `Papers/arxiv_2411_19823/MoshkovitzShapira.lean` — Erdős–Szekeres (1935) exact formulas
  $MS_2(n; 2) = n^2 + 1$ and $MS_3(n; 2) = \binom{2n}{n} + 1$, the $2$-edge bound
  $MS_2(2; R) \le 2^R + 1$, and both upper and lower tower bounds of Moshkovitz–Shapira (2014).
- `Papers/arxiv_2411_19823/Characterization.lean` — Section 5 explicit examples for $k = 3, 4$
  and Theorem `\ref{characterization}` relating $A_k(n; r, s)$ and
  $m_k(n; \binom{r}{s}, \binom{r-1}{s-1})$ (upper bound for all $r > s \ge 1$, matching lower
  bound and equality for $s \in \{1, r - 1\}$).
- `Papers/arxiv_2411_19823/Bounds.lean` — Section 1.1–1.2 color-grouping bounds, Section 2.2
  majority-tournament domination bounds (`kmaj_two`, `kmaj_general`), Section 3.1 explicit bound
  $A_3(n; 3, 2) \le n^9$, Theorem `\ref{main3}`, and Theorem `\ref{maink}`.
- `Papers/arxiv_2411_19823/Concluding.lean` — Section 6 open lower-bound question
  (`ColorAvoidingLowerBoundQuestion`), $3$-uniform clique conjecture
  (`ThreeUniformColorAvoidingCliqueConjecture`), and unconditional small-parameter checks.
- `PaperLib/Combinatorics/MajorityTournament/TwoMajority.lean` — Reusable library proof that
  every finite $2$-majority tournament satisfies $\gamma(D) \le 3$.

## Result Correspondence

| Paper Reference (`pohoata_2025.tex`) | Lean 4 Declaration(s) |
| --- | --- |
| Section 1.1, Erdős–Szekeres (1935) | `Papers.arxiv_2411_19823.erdos_szekeres_two`, `erdos_szekeres_three` |
| Section 1.1, Theorem `\ref{MS}` | `Papers.arxiv_2411_19823.moshkovitz_shapira_upper`, `moshkovitz_shapira_lower` |
| Section 1.1, Definition of $A_k(n; r, s)$ | `Papers.arxiv_2411_19823.colorAvoidingRamsey` |
| Sections 1.1–1.2, trivial bounds | `colorAvoidingRamsey_two_three_two_le`, `colorAvoidingRamsey_three_three_two_le`, `colorAvoidingRamsey_le_MS_ceil_le_tower` |
| Section 1.2 & Section 3.2, Theorem `\ref{main3}` | `Papers.arxiv_2411_19823.main3` |
| Section 1.2 & Section 3.1, $A_3(n; 3, 2) \le n^9$ | `Papers.arxiv_2411_19823.colorAvoidingRamsey_three_three_two_le_pow_nine` |
| Section 1.2 & Section 4, Theorem `\ref{maink}` | `Papers.arxiv_2411_19823.maink` |
| Section 2.1, Seidenberg's argument | `Papers.arxiv_2411_19823.exists_inj_iterDownset_of_not_hasMonoTightPath`, `card_le_choose_of_not_hasMonoTightPath_three` |
| Section 2.2, Theorem `\ref{kmaj}` | `Papers.arxiv_2411_19823.kmaj_two`, `kmaj_general` (via `Digraph.IsKMajorityTournament.dominationNumber_le_three`, `Digraph.exists_abkkw_const_dominationNumber_le`) |
| Section 5, Definition `\ref{Sincreasing}` & Example | `IterPowerset`, `SLess`, `IsSIncreasing`, `sIncreasingMaxLen`, `isSIncreasing_three_iff`, `isSIncreasing_four_iff` |
| Section 5, Theorem `\ref{characterization}` | `colorAvoidingRamsey_le_sIncreasingMaxLen_succ`, `sIncreasingMaxLen_lt_colorAvoidingRamsey`, `colorAvoidingRamsey_eq_sIncreasingMaxLen_succ` |
| Section 6, Open Question & Conjecture | `ColorAvoidingLowerBoundQuestion`, `ThreeUniformColorAvoidingCliqueConjecture` |

## Source & Attribution

- **Title**: *Color avoidance for monotone paths*
- **Author(s)**: Eion Mulrenin, Cosmin Pohoata, Dmitrii Zakharov
- **Copyright**: Copyright © 2025 Eion Mulrenin, Cosmin Pohoata, Dmitrii Zakharov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.19823 (`arXiv:2411.19823v2`); Discrete Analysis 2025:23, 14 pp
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
