# Polygonal Equalities and $p$-Negative Type (`arXiv:2404.06658`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free, standard Lean axioms Lean 4 (`v4.36.0`, `module` system) formalization of:

> Ian Doust and Anthony Weston, *Polygonal equalities and $p$-negative type*, `arXiv:2404.06658` (`main.tex`).

## Formalization Notes

All formalizable theorem, proposition, lemma, and corollary statements in `main.tex` are mathematically valid as stated, and several hold in slightly greater generality across pseudometric spaces and arbitrary $p \in \mathbb{R}$. Three minor typographical slips in the source prose/proofs were noted without requiring any hypothesis repair:

- **Section 2 (`main.tex`, line 322)**: In defining nontrivial $p$-polygonal equalities, the source writes $\gamma_p(X) = 0$ as a typographical slip for $\gamma_p(Q) = 0$; the formalization uses `Q.gap p = 0`.
- **Proof of Theorem 3.1 (`main.tex`, line 366)**: The displayed equation for $\boldsymbol{\xi}_s = \mathbf{0}$ writes $t$ on the right-hand side where the intermediate parameter $s$ is intended; the Lean proof avoids this slip.
- **Remark 3.3 (`main.tex`, line 400)**: When deducing $P_{\mathcal{C}_q} = (0, \infty)$ from $\wp(\mathcal{C}_q) = 0$ for the infinite space $\mathcal{C}_q$, the remark cites finite-space Corollary 3.2; the actual deduction uses Theorem 1.3 together with strict $0$-negative type (`polygonalEqualitySet_eq_Ioi_zero_of_supremalPNegativeType_eq_zero`).

## Source & Attribution

- **Title**: *Polygonal equalities and $p$-negative type*
- **Author(s)**: Ian Doust, Anthony Weston
- **Copyright**: Copyright © 2024 Ian Doust, Anthony Weston (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.06658 (`arXiv:2404.06658v1`); DOI: https://doi.org/10.1090/bproc/263; Proc. Amer. Math Soc. Ser. B, 12 (2025), 166-171
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Background Results

- All background results cited in Section 2 of the paper (Schoenberg's Hilbert embedding and closed-interval theorems, Deza–Maehara–Weston positivity of $\wp(X)$ on finite metric spaces, Li–Weston strictness and finite-endpoint theorems, Sánchez's endpoint kernel and inverse-all-ones characterizations, Faver et al.'s ultrametric characterization of $\wp(X) = \infty$, and isometric universality / $\wp(C([0, 1], \mathbb{R})) = 0$) are proved unconditionally under standard Lean axioms in `PaperLib.Topology.MetricSpace.NegativeType`.
- Regarding two non-proved external remarks mentioned in the paper's Abstract / Remark 3.3 ($\wp(\mathcal{C}_q) = 0$ for $q \neq 2$ by Dahma–Lennard [Dah], and $\wp(\ell_q^{(3)}) = 0$ for $q > 2$): the abstract structural theorem linking $\wp(X) = 0$ to $P_X = (0, \infty)$ (`Papers.arxiv_2404_06658.Metric.polygonalEqualitySet_eq_Ioi_zero_of_supremalPNegativeType_eq_zero`) is proved unconditionally for every metric space $(X, d)$, and instantiated directly on $C([0, 1], \mathbb{R})$ (`Papers.arxiv_2404_06658.Metric.polygonalEqualitySet_continuousMap_Icc`), as well as on finite and Hilbert benchmark spaces ($\{0, 1, 2\}$, $\mathbb{R}$, $K_{n,n}$, and `Fin 2`).

## Architecture & Module Map

### Layer 3 — Reusable `PaperLib` Infrastructure (`PaperLib.Topology.MetricSpace.NegativeType`)
Exposition: `PaperLib/Topology/MetricSpace/NegativeType`.

| Module | Scope |
|:--- |:--- |
| `PaperLib/Topology/MetricSpace/NegativeType/Basic.lean` | Zero-sum hyperplane `EuclideanSpace.zeroSumSubmodule`, `Metric.distPow` ($0^0 = 0$), `Metric.pDistMatrix`, `Metric.pDistLin`, `Metric.IsPNegativeType`, `Metric.IsStrictPNegativeType`, `Metric.supremalPNegativeType`, `TauCeti.IsConditionallyNegDef` bridge, isometric invariance, $0$-negative type, pair vectors, and two-point spaces. |
| `PaperLib/Topology/MetricSpace/NegativeType/Schoenberg.lean` | Schoenberg's Hilbert-space isometric embedding theorem (`Metric.isPNegativeType_iff_exists_hilbert_embedding`, `Metric.two_le_supremalPNegativeType_iff_exists_hilbert_isometry`), downward monotonicity (`Metric.IsPNegativeType.mono`) and closed-interval structure (`Metric.setOf_isPNegativeType_eq_Icc`, `Metric.setOf_isPNegativeType_eq_Ici`), and Li–Weston strictness below $\wp(X)$ (`Metric.isStrictPNegativeType_of_lt_supremalPNegativeType`). |
| `PaperLib/Topology/MetricSpace/NegativeType/Ultrametric.lean` | Openness of strict $p$-negative type and Deza–Maehara–Weston positivity (`Metric.supremalPNegativeType_pos_of_fintype`), Faver et al.'s ultrametric characterization (`Metric.supremalPNegativeType_eq_top_iff_isUltrametricDist`), complete bipartite spaces `Metric.CompleteBipartite`, isometric universality of $C([0, 1], \mathbb{R})$, and $\wp(C([0, 1], \mathbb{R})) = 0$. |
| `PaperLib/Topology/MetricSpace/NegativeType/Supremal.lean` | Li–Weston finite-endpoint theorem (`Metric.li_weston_endpoint`), Sánchez's endpoint kernel and inverse-all-ones characterizations (`Metric.ker_pDistLin_le_zeroSumSubmodule_at_supremal`, `Metric.sanchez_singular_at_supremal`, `Metric.sanchez_invertible_at_supremal`, `Metric.sanchez_matrix_inv_at_supremal`), and exact values $\wp(\{0, 1, 2\}) = \wp(\mathbb{R}) = \wp(H) = 2$. |
| `PaperLib/Topology/MetricSpace/NegativeType.lean` | Sub-umbrella re-exporting `Basic`, `Schoenberg`, `Ultrametric`, and `Supremal`. |

### Layer 4 — Paper Formalization (`Papers.arxiv_2404_06658`)

| Source item (`main.tex`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Definition 1.1, Eq. (1.1), & Section 2 signed simplex / $\gamma_p(Q)$ | `Metric.SignedSimplex`, `Metric.SignedSimplex.gap`, `Metric.SignedSimplex.IsPolygonalEquality` | `SignedSimplex.lean` |
| Theorem 1.2 ([KMOW, Lemma 3.21]) | `Metric.IsPNegativeType.isStrictPNegativeType_iff_not_admitsNontrivialPolygonalEquality` | `PolygonalEquality.lean` |
| Theorem 1.3 | `Metric.isStrictPNegativeType_iff_not_admitsNontrivialPolygonalEquality`, `Metric.polygonalEqualitySet_eq` | `PolygonalEquality.lean` |
| Definition 2.1, Eq. (2.1) | `Metric.IsPNegativeType`, `Metric.IsStrictPNegativeType`, `Metric.supremalPNegativeType` | `NegativeType/Basic.lean` |
| Section 2 background (Schoenberg, Deza–Maehara–Weston, Li–Weston, Faver et al.) | `Metric.isPNegativeType_iff_exists_hilbert_embedding`, `Metric.setOf_isPNegativeType_eq_Icc`, `Metric.supremalPNegativeType_pos_of_fintype`, `Metric.isStrictPNegativeType_of_lt_supremalPNegativeType`, `Metric.li_weston_endpoint`, `Metric.supremalPNegativeType_eq_top_iff_isUltrametricDist` | `NegativeType/{Schoenberg,Ultrametric,Supremal}.lean` |
| Definition 2.2, Eq. (2.2), & reduction dichotomy | `Metric.SignedSimplex.IsCompletelyRefined`, `Metric.SignedSimplex.inner_pDistLin_toFintypeZeroSumVec`, `Metric.SignedSimplex.reduce`, `Metric.SignedSimplex.reduce_dichotomy`, `Metric.SignedSimplex.IsDegenerate`, `Metric.SignedSimplex.IsNondegenerate` | `SignedSimplex.lean` |
| Theorem 2.3 | `Metric.admitsNontrivialPolygonalEquality_iff_exists_zeroSumVec`, `Metric.admitsNontrivialPolygonalEquality_iff_exists_finset_zeroSumVec` | `SignedSimplex.lean` |
| Remark 2.4 (Sánchez [San, Corollary 2.5]) | `Metric.ker_pDistLin_le_zeroSumSubmodule_at_supremal`, `Metric.sanchez_singular_at_supremal`, `Metric.sanchez_invertible_at_supremal`, `Metric.sanchez_matrix_inv_at_supremal` | `NegativeType/Supremal.lean` |
| Theorem 3.1 | `Metric.isStrictPNegativeType_tfae_of_fintype`, `Metric.isStrictPNegativeType_iff_forall_inner_pDistLin_ne_zero` | `PolygonalEquality.lean` |
| Corollary 3.2 & finite interval dichotomy | `Metric.polygonalEqualitySet_eq_Ici_of_finite`, `Metric.polygonalEqualitySet_eq_Ici_or_empty_of_finite` | `PolygonalEquality.lean` |
| Remark 3.3 & Abstract $C[0, 1]$ application | `Metric.polygonalEqualitySet_eq_Ici_or_Ioi`, `Metric.polygonalEqualitySet_eq_Ioi_zero_of_supremalPNegativeType_eq_zero`, `Metric.polygonalEqualitySet_continuousMap_Icc`, `Metric.admitsNontrivialPolygonalEquality_continuousMap_Icc` | `PolygonalEquality.lean` |
| Remark 3.4 (two-point discrete space & ultrametric $P_X = \emptyset$) | `Metric.polygonalEqualitySet_fin_two`, `Metric.polygonalEqualitySet_eq_empty_iff_isUltrametricDist` | `PolygonalEquality.lean` |

## Verification Commands

```bash
lake build --no-ansi -q PaperLib.Topology.MetricSpace.NegativeType 'Papers.arxiv_2404_06658'
lake exe runLinter --no-build PaperLib.Topology.MetricSpace.NegativeType 'Papers.arxiv_2404_06658'
lake exe module-system PaperLib Papers
lake exe axioms --module PaperLib.Topology.MetricSpace.NegativeType
lake exe axioms --module 'Papers.arxiv_2404_06658'
```
