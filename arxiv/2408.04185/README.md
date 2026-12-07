# Formalization of `arXiv:2408.04185`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **On a conjecture concerning the $r$-Euler-Mahonian statistic on permutations** (`arXiv:2408.04185`), proving Liu's conjecture that $(\mathrm{exc}_r, \mathrm{den}_r)$ is $r$-Euler-Mahonian for every integer $r \ge 1$ under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies observed while formalizing `main.tex` (`arXiv:2408.04185`).

### 1. Boundary Condition $r \ge n$ vs. $r > n$ in $\mathrm{den}_r(\pi) = \mathrm{inv}(\pi)$

- **Source location**: `main.tex` (`arXiv:2408.04185`), Section 1 (line 222) and Section 3 (lines 830–832).
- **Statement in source**:
  - Line 222: *"It should be mentioned that $\mathrm{den}_r$ reduces to $\mathrm{inv}$ when $r \ge n$, and reduces to $\mathrm{den}$ when $r = 1$."*
  - Lines 830–832: *"Notice that when $r \ge n$, we have $\mathrm{rdes}(\pi) = 0 = \mathrm{exc}_r(\pi)$ and $\mathrm{rmaj}(\pi) = \mathrm{inv}(\pi) = \mathrm{den}_r(\pi)$ for any $\pi \in \mathfrak{S}_n$. Therefore, $(\mathrm{rdes}, \mathrm{rmaj})$ and $(\mathrm{exc}_r, \mathrm{den}_r)$ are equidistributed over $\mathfrak{S}_n$ when $r \ge n$."*
- **Note**:
  - By definition (line 206), an index $i \in [n]$ belongs to $\mathrm{Excp}_r(\pi)$ iff $\pi_i > i$ and $\pi_i \ge r$.
  - When $r > n$, no letter $\pi_i \in \{1, \dots, n\}$ satisfies $\pi_i \ge r$, so $\mathrm{Excp}_r(\pi) = \emptyset$, $\mathrm{Nexcp}_r(\pi) = [n]$, and indeed $\mathrm{den}_r(\pi) = \mathrm{inv}(\pi)$ for every $\pi \in \mathfrak{S}_n$.
  - At the boundary $r = n$, however, the unique position $i$ with $\pi_i = n$ satisfies $\pi_i \ge n$, so $i \in \mathrm{Excp}_n(\pi)$ whenever $i < n$, and $\mathrm{den}_n(\pi)$ need not equal $\mathrm{inv}(\pi)$.
- **Formalized counterexamples and amended statements**:
  - **Counterexamples at $r = n = 3$** (`Papers/arxiv_2408_04185/Defs.lean`):
    - `Papers.arxiv_2408_04185.perm132_rDenert_three_ne_invCount`: for $\pi = 132 \in \mathfrak{S}_3$, $\mathrm{Excp}_3(132) = \{2\}$ and $\mathrm{Nexcp}_3(132) = \{1, 3\}$, so $\mathrm{den}_3(132) = 2 + \mathrm{inv}(3) + \mathrm{inv}(12) = 2 \ne 1 = \mathrm{inv}(132)$.
    - `Papers.arxiv_2408_04185.perm312_rDenert_three_ne_invCount`: for $\pi = 312 \in \mathfrak{S}_3$, $\mathrm{Excp}_3(312) = \{1\}$ and $\mathrm{Nexcp}_3(312) = \{2, 3\}$, so $\mathrm{den}_3(312) = 1 + \mathrm{inv}(3) + \mathrm{inv}(12) = 1 \ne 2 = \mathrm{inv}(312)$.
  - **Sharp pointwise identity for $r > n$** (`Papers/arxiv_2408_04185/Defs.lean`):
    - `Papers.arxiv_2408_04185.rDenert_eq_invCount_of_lt`: proves $\mathrm{den}_r(\pi) = \mathrm{inv}(\pi)$ for all $\pi \in \mathfrak{S}_n$ whenever $n < r$.
  - **Equidistribution for all $r \ge n$** (`Papers/arxiv_2408_04185/MainTheorem.lean`):
    - `Papers.arxiv_2408_04185.equidist_of_le`: proves that the equidistribution conclusion on line 832 still holds for all $r \ge n$ (including $r = n$), because inserting the maximum letter $n$ at index $i$ ($1 \le i \le n$) into $\pi \in \mathfrak{S}_{n-1}$ gives $\mathrm{den}_n = \mathrm{inv}(\pi) + i$ for $i < n$ and $\mathrm{den}_n = \mathrm{inv}(\pi)$ for $i = n$, which matches $\mathrm{inv}$ (and hence $\mathrm{rmaj}_n$) under reversing the insertion position, while $\mathrm{exc}_n = 0 = \mathrm{rdes}_n$.

## Source & Attribution

- **Title**: *On a conjecture concerning the r-Euler-Mahonian statistic on permutations*
- **Author(s)**: Kaimei Huang, Zhicong Lin, Sherry H. F. Yan
- **Copyright**: Copyright © 2025 Kaimei Huang, Zhicong Lin, Sherry H. F. Yan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.04185 (`arXiv:2408.04185v1`); DOI: https://doi.org/10.1016/j.jcta.2025.106008; *Journal of Combinatorial Theory, Series A* 213 (2025), 106008
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All definitions, intermediate lemmas, running examples, and main theorems from `main.tex` are formalized in `namespace Papers.arxiv_2408_04185` on `Equiv.Perm (Fin n)` (using 0-indexed `0, ..., n - 1` in correspondence with 1-indexed `1, ..., n`) and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Specifically, the formalization covers:

1. **Permutation statistics & $r$-Euler-Mahonian equidistribution (Section 1)**: inversion number `invCount`, Denert's statistic `denert`, Rawlings's $r$-descent number `rDescentCount` and $r$-major index `rMajorIndex`, Liu's $r$-level Denert statistic `rDenert` and $r$-level excedance number `rExcedanceCount`, boundary reductions ($r = 1$ and $r > n$), and general equidistribution `IsREulerMahonian`.
2. **Rawlings's insertion method (Section 2.1, Lemma `\ref{Raw}`)**: the $r$-space labeling `rawlingsSpaceLabelEquiv`, insertion bijection `rawlingsMapEquiv : Perm (Fin m) × Fin (m + 1) ≃ Perm (Fin (m + 1))`, its effect on `rDescentCount` and `rMajorIndex`, and the $q$-factorial generating identities for `rMajorIndex` and `invCount`.
3. **Han's insertion method (Section 2.2, Lemma `\ref{Han}`)**: Liu's den-labeling `denLabelEquiv`, Han's insertion bijection `hanMapEquiv : Perm (Fin m) × Fin (m + 1) ≃ Perm (Fin (m + 1))`, its preservation/increment laws for `excedanceCount` and `denert`, and the characterization of the greatest grande-fixed place (`grandeFixedSet`).
4. **Bijection $\phi^{\mathrm{den}}_{r, n}$ and Liu's conjecture (Section 3, Theorem `\ref{thden}` & Conjecture `\ref{con1}`)**:
   - $r$-level den-labeling `rDenLabelEquiv`, Remark `\ref{ob1}`, and $r$-level grande-fixed subsets $\mathfrak{S}_{n,r}$ (`rGrandeFixedCompl`) and $\mathfrak{S}^*_{n,r}$ (`rGrandeFixedComplStar`).
   - Common $r$-level value shift `rShift` and Lemma `\ref{lemtheta}` (properties of $\phi_n$ when $c = 0$ or $x \ge r$).
   - Injection $\alpha_{r,n} : \mathcal{X}_{n,r} \to \mathfrak{S}^*_{n,r}$ (`rAlphaMap`) and Lemma `\ref{lemalpha}`.
   - Injection $\beta_{r,n} : \mathcal{Y}_{n,r} \to \mathfrak{S}_{n,r} \setminus \mathfrak{S}^*_{n,r}$ (`rBetaMap`) and Lemma `\ref{lembeta}`.
   - Main bijection `rDenMapEquiv` ($\phi^{\mathrm{den}}_{r,n}$, Theorem `\ref{thden}`) and proof that $(\mathrm{exc}_r, \mathrm{den}_r)$ is $r$-Euler-Mahonian for all $r \ge 1$ (`rExcedanceCount_rDenert_isREulerMahonian`, Conjecture `\ref{con1}`, including the boundary range $r \ge n$).

## Module Structure

| Module | Source Reference | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2408_04185.Defs` | Section 1 (lines 103–239) | `invCount`, `denert`, `rDescentCount`, `rMajorIndex`, `rDenert`, `rExcedanceCount`, `IsREulerMahonian`, `fin9_running_example_stats` |
| `Papers.arxiv_2408_04185.Rawlings` | Section 2.1 (lines 242–302), Lemma `\ref{Raw}` | `rawlingsSpaceLabelEquiv`, `insertValueTopEquiv`, `rawlingsMapEquiv`, `rDescentCount_rawlingsMap`, `rMajorIndex_rawlingsMap`, `sum_perm_pow_rMajorIndex_eq_sum_perm_pow_invCount` |
| `Papers.arxiv_2408_04185.Han` | Section 2.2 (lines 303–358), Lemma `\ref{Han}` | `denLabelEquiv`, `hanInsertionLetter`, `hanMapEquiv`, `grandeFixedSet`, `excedanceCount_hanMap`, `denert_hanMap`, `greatest_grandeFixed_hanMap_zero`, `le_of_mem_grandeFixedSet_hanMap_pos` |
| `Papers.arxiv_2408_04185.RDenLabel` | Section 3 (lines 360–430), Remark `\ref{ob1}` | `rLowExcedancePlaces`, `rLowNonExcedancePlaces`, `rDenLabelEquiv`, `rDenLabel_castSucc_eq_denLabel_of_le`, `rGrandeFixedCompl`, `rGrandeFixedComplStar` |
| `Papers.arxiv_2408_04185.Theta` | Section 3 (lines 443, 576, 726–798), Lemma `\ref{lemtheta}` | `rMinExcl`, `rShift`, `rExcedanceCount_hanMap_of_ge`, `rDenert_hanMap_of_ge`, `hanMap_not_mem_rGrandeFixedCompl_of_ge` |
| `Papers.arxiv_2408_04185.Alpha` | Section 3 (lines 431–569), Lemma `\ref{lemalpha}` | `rAlphaDomain`, `rAlphaMap`, `rExcedanceCount_rAlphaMap`, `rDenert_rAlphaMap`, `rAlphaMap_mem_rGrandeFixedComplStar`, `rAlphaMap_injective` |
| `Papers.arxiv_2408_04185.Beta` | Section 3 (lines 570–725), Lemma `\ref{lembeta}` | `rBetaDomain`, `rCycleDown`, `rCycleUp`, `rBetaMap`, `rExcedanceCount_rBetaMap`, `rDenert_rBetaMap`, `rBetaMap_mem_rGrandeFixedCompl_sdiff`, `rBetaMap_injective` |
| `Papers.arxiv_2408_04185.MainTheorem` | Section 1 (lines 233–238) & Section 3 (lines 403–419, 811–833), Theorem `\ref{thden}` & Conjecture `\ref{con1}` | `rDenMap`, `rDenMapEquiv`, `rExcedanceCount_rDenMap`, `rDenert_rDenMap`, `rExcedanceCount_rDenert_isREulerMahonian`, `sum_perm_mul_pow_rExcedanceCount_rDenert`, `sum_perm_mul_pow_excedanceCount_denert` |
| `Papers.arxiv_2408_04185` | Root module | Re-exports all eight modules above |
