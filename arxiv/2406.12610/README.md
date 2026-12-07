# Modified difference ascent sequences and Fishburn structures

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Modified difference ascent sequences and Fishburn structures* by Giulio Cerbai, Anders Claesson, and Bruce E. Sagan (`arXiv:2406.12610`), proved under standard Lean axioms.

## Formalization Notes

The notes below record verified mathematical discrepancies found while formalizing Giulio Cerbai, Anders Claesson, and Bruce E. Sagan, *Modified difference ascent sequences and Fishburn structures* (`arXiv:2406.12610`, DOI `10.1016/j.disc.2025.114719`), from `mda.tex`.

### 1. Functional Equation Typo for $P_d(q, x)$ in Section 8 (`mda.tex`, line 3124)

- **Compiled location**: Section 8 (Pattern avoidance in $\mathcal{F}_d$), displayed equation at `mda.tex:3124`.
- **Printed statement**: Under $\varphi(\mathtt{U}) = x$, $\varphi(\mathtt{D}) = 1$, and $\varphi(\mathtt{U}') = q x^{d+1}$ applied to the grammar equation
  $$
  \mathcal{P}_d = 1 + \mathtt{U} \mathcal{P}_d \mathtt{D} \mathcal{P}_d + \mathtt{U}' \mathcal{P}_d (\mathtt{D} \mathcal{P}_d)^{d-1}
  $$
  (`mda.tex:3112`), line 3124 prints
  $$
  P_d(q, x) = 1 + x P_d(q, x)^2 + q x^{d+1} P_d(q, x)^{d-1}.
  $$
- **Note**: There are $1 + (d - 1) = d$ copies of $\mathcal{P}_d$ in the third summand $\mathtt{U}' \mathcal{P}_d (\mathtt{D} \mathcal{P}_d)^{d-1}$, so applying the homomorphism $\varphi$ gives $P_d(q, x)^d$, not $P_d(q, x)^{d-1}$. At $d = 1$, the printed equation reduces the third term to $q x^2 P_1(q, x)^0 = q x^2$ instead of $q x^2 P_1(q, x)$.
- **Formal counterexample (`EnumerativeSeries.lean`)**: Defining `pBadSeries : PowerSeries ℚ` as the unique solution to the printed $d = 1, q = -1$ equation $P = 1 + x P^2 - x^2$ (`pBadSeries_eq`) and setting
  $$
  \mathrm{qBadSeries} = \frac{1}{1 - \frac{x}{1 - x\,\mathrm{pBadSeries}}},
  $$
  we prove:
  - `Papers.arxiv_2406_12610.coeff_five_qBadSeries`: `PowerSeries.coeff 5 qBadSeries = 36`.
  - `Papers.arxiv_2406_12610.coeff_five_QSeriesAtNegOne_one`: `PowerSeries.coeff 5 (QSeriesAtNegOne 1) = 35`.
  - `Papers.arxiv_2406_12610.card_dFishburn_avoids213_one_five`: $\#\mathcal{F}_{1, 5}(213) = 35$ (matching Table 1 at `mda.tex:3179`).
  - `Papers.arxiv_2406_12610.qBadSeries_ne_QSeriesAtNegOne_one`: `qBadSeries ≠ QSeriesAtNegOne 1`.
- **Corrected identity (`DyckCluster.lean`)**: For all $d \ge 1$, the true functional equation is
  $$
  P_d(q, x) = 1 + x P_d(q, x)^2 + q x^{d+1} P_d(q, x)^d,
  $$
  formalized in `Papers.arxiv_2406_12610.PSeries_pos_eq` (and `PSeriesAtNegOne_pos_eq` at $q = -1$), from which `factor_distrib` (`dyck_dduFactor_distrib`), `ogf_dFishburn_avoids213`, and the $d = 1, 2$ quadratic identities follow.

## Source & Attribution

- **Title**: *Modified difference ascent sequences and Fishburn structures*
- **Author(s)**: Giulio Cerbai, Anders Claesson, Bruce E. Sagan
- **Copyright**: Copyright © 2026 Giulio Cerbai, Anders Claesson, Bruce E. Sagan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.12610 (`arXiv:2406.12610v2`); DOI: https://doi.org/10.1016/j.disc.2025.114719; Discrete Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, theorem, and corollary in Sections 2–8 (including the cited Zang–Zhou Lemma 2.5, proved directly) and the formalized conjecture, initial-value, and generalized-injection results in Section 9 are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.

- **Section 9 open conjecture, finite counts, and problems**: The four conjectured pattern-restricted bijections of `maxhat` (`mda.tex:3278–3286`) are formalized as the predicate `Papers.arxiv_2406_12610.Asc0MaxHatConjecture` and unconditionally verified for all lengths `n ≤ 3` (`asc0MaxHatConjecture_le_three`). Exact initial counts $|\hat{\mathcal{I}}_n| = 1, 1, 3, 10, 43$ are proved for `n ≤ 4` (`card_modInversionSeq_zero` through `card_modInversionSeq_four`, matching the prefix of the sequence up to `n = 8` reported at `mda.tex:3264`), and Table 1 (`mda.tex:3172–3188`) is spot-checked at `d = 1, n = 5` and `d = 2, n = 5` alongside the general generating-function and stabilization theorems. The two open-ended questions in Section 9 (`mda.tex:3267–3270`, `3293–3297`) are research problems rather than mathematical claims.
- **Note**: A typographical exponent misprint in the displayed functional equation for $P_d(q, x)$ at `mda.tex:3124` (`d - 1` instead of `d`) is refuted at `d = 1, q = -1, [x^5]` (`36 ≠ 35`) and repaired in `Papers.arxiv_2406_12610.PSeries_pos_eq`; see `## Formalization Notes`.

## Module Overview

### Reusable Library Modules (`PaperLib/`)

- `PaperLib/Combinatorics/PermutationPattern/CayleyPerm.lean`: Canonical carrier `Combinatorics.CayleyPerm n` for Cayley permutations, `maxVal`, `nub`, `standardize`, `sort`, the bijection `orderedPartitionEquiv` with ordered set partitions, and Cayley pattern avoidance (including `pat112` and `pat213`).
- `PaperLib/Combinatorics/PermutationPattern/BurgeTranspose.lean`: Weak descents on Cayley permutations, two-row `Combinatorics.BurgeWord` biwords and their involutive transpose, the specialized `burgeTranspose` to `Equiv.Perm (Fin n)`, Fishburn bases `fishburnBasis`, and the Cerbai–Claesson pattern transport theorem.

### Paper Formalization (`Papers/arxiv_2406_12610/`)

- `Papers/arxiv_2406_12610.lean`: Root umbrella module re-exporting all 11 paper modules.
- `Papers/arxiv_2406_12610/Defs.lean`: Endofunctions, bridges to `Combinatorics.InversionSequence n`, $d$-ascents and `DAscentSeq d n`, exact cardinalities for $n \le d + 2$ and $n = d + 3$ (`card_dAscentSeq_of_le`, `card_dAscentSeq_add_three`), and the `dHatSeq` modification operator with its recursive step formula (`mda.tex:1210–1214`).
- `Papers/arxiv_2406_12610/ModifiedAscent.lean`: Last-two-entry formulas, `ModDAscentSeq d n`, recursive characterizations (`IsRecModDAscentSeq`, `IsRecModAscentZero`), the `Asc = nub` (`mda.tex:972–974`) and Cayley-mesh characterizations of $\hat{\mathcal{A}}_0$, minimal parameter `dmin`, pairwise-disjoint hat sets `hatSet`, injectivity of `dHat`, and `dHatEquiv`.
- `Papers/arxiv_2406_12610/ModifiedInversion.lean`: Preservation of `Asc_0`, `wDes`, and `rlMinP` on `hatSet` (`props_of_hatSet`), modified inversion sequences `ModInversionSeq n`, `hatInv`, the `maxHatPermEquiv` bijection `I_n ≃ S_n`, and flat-step / flat-mesh correspondence (`maxHatFlatFreeEquiv`).
- `Papers/arxiv_2406_12610/RunDecomposition.lean`: Rightmost insertion `liftLastPerm` / `deleteLastPerm`, unique maximal run decomposition `maximalRuns` / `incRuns` / `decRuns`, run-index identity `incRunIndex_eq_sub_prefixAscCount` (`mda.tex:2081–2083`), and ir-/dr-subdiagonal and superdiagonal symmetries.
- `Papers/arxiv_2406_12610/SubdiagonalPerm.lean`: Bijection between $0$-ascent sequences and ir-subdiagonal permutations (`dAscentZeroEquivIRSubdiagonal`), primitive $0$-ascent restriction, weak descent sequences `WeakDescentSeq n`, `weakDescentEquivDRSubdiagonal`, and the generating-tree label isomorphism (`genTreeLabelEquiv`, `mda.tex:2293–2303`) yielding `primitiveAscentZeroEquivWeakDescent`.
- `Papers/arxiv_2406_12610/FinalRemarks.lean`: Exact initial counts $|\hat{\mathcal{I}}_n| = 1, 1, 3, 10, 43$ for $n \le 4$, `Asc0MaxHatConjecture` and `asc0MaxHatConjecture_le_three`, and generalized parameterized injections `paramHatMap` and `dminHatMap`.
- `Papers/arxiv_2406_12610/DifferenceFishburn.lean`: $d$-active elements and $d$-Fishburn permutations `IsDFishburn`, pattern avoidance equivalence (`isDFishburn_iff_avoidsDFishburnPattern`), $d$-active sites `fishburnInsertion`, Zang–Zhou Lemma 2.5 (`isDFishburn_insertMax_iff`), injectivity of `burgeTranspose` on `ModDAscentSeq`, active-site coincidence `act_iff`, and $\Phi_d = \mathtt{t} \circ \mathrm{hat}_d$ (`fishburnInsertion_eq_burgeTranspose_dHat`).
- `Papers/arxiv_2406_12610/DyckCluster.lean`: Contiguous $\mathtt{D}\mathtt{D}\mathtt{U}^{d+1}$ factors in `DyckWord`, cluster-method bivariate generating functions `PSeries` and `QSeries` and their specializations at $q = -1$, functional equations (`PSeries_zero_eq`, `PSeries_pos_eq`), and `dyck_dduFactor_distrib` (Proposition 8.4).
- `Papers/arxiv_2406_12610/PhiBijection.lean`: Head decomposition `headDecompEquiv` and the standard recursive bijection `phiEquiv : S_n(213) ≃ Dyck_n`.
- `Papers/arxiv_2406_12610/PatternAvoidance.lean`: Bivincular pattern $\sigma_d$ (`ContainsSigmaPattern`), $\mathcal{F}_d \subseteq \mathfrak{S}(\sigma_d)$ and equality for $d \le 1$, $\mathcal{F}_d(213) = \mathfrak{S}(\sigma_d, 213)$, and Lemmas 8.2–8.3 (`incr_prefix`, `sigma_iff_factor`, `dFishburn213EquivDyckAvoid`).
- `Papers/arxiv_2406_12610/EnumerativeSeries.lean`: Generating function `ogf_dFishburn_avoids213` (Theorem 8.5), explicit $d = 0, 1, 2$ formulas, Catalan stabilization and convergence (`tendsto_QSeriesAtNegOne_catalanSeries`), formal disproof of the `mda.tex:3124` display misprint (`coeff_five_qBadSeries = 36 ≠ 35`), and Burge-transpose pattern transport `dModAscentAvoidsEquiv` (Theorem 8.6) with specialization to $\{112, 213\}$.

## Verification

Build the paper umbrella and verify axioms under standard Lean axioms:

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2406_12610'
```
