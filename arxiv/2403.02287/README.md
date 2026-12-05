# Formalization of `arXiv:2403.02287`: *Note on the Spectra of Steiner Distance Hypermatrices*

Lean 4 formalization of Joshua Cooper and Zhibin Du, *Note on the Spectra of Steiner Distance
Hypermatrices* (`arXiv:2403.02287`, *The Electronic Journal of Combinatorics* 31(3), Paper 3.47,
DOI `10.37236/12850`).

## Scope

All Lean declarations in `Papers.arxiv_2403_02287` and their supporting `PaperLib` modules
compile with zero `sorry`s **under standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`) — with **zero** megatheorems and **zero** conjecture axioms (including an
unconditional proof of the Cooper–Dutle all-ones characteristic polynomial theorem
`Hypermatrix.charPoly_allOnesTensor`).

This formalization covers **every sound definition, intermediate lemma, construction, two
independent proofs of the $n = 2$ hyperdeterminant formula, spectral-radius corollary, Section 3
conjecture/question bridges, and sound cases of Theorem 1.1** in the compiled LaTeX
source (`main.tex`, lines `1–231` up to `\end{document}`; discarded
post-`\end{document}` notes at lines `233–284` are excluded). It also proves a formal disproof of
the literal biconditional statement of Theorem 1.1 (`main.tex:41-43`) and the
cited Cooper–Tauscheck (2024b) even-order non-vanishing claim (`main.tex:39`) on the star tree
$K_{1,350}$ at order $k = 6$; accordingly, the refuted `n ≥ 3`, even-`k` non-vanishing direction is
omitted.

## Formalization Notes

This document records mathematical discrepancies identified during the formalization of Joshua
Cooper and Zhibin Du, *Note on the Spectra of Steiner Distance Hypermatrices* (`arXiv:2403.02287`,
*The Electronic Journal of Combinatorics* 31(3), Paper 3.47, DOI `10.37236/12850`).

### Statement Discrepancy: Theorem 1.1 (`main.tex:41-43`) and Cooper–Tauscheck (2024b) (`main.tex:39`)

- **Source location**: `main.tex`, lines `39` and `41–43`
  (`arXiv:2403.02287`), citing J. Cooper and G. Tauscheck, *A generalization of the Graham–Pollak
  Tree Theorem to even-order Steiner distance* (2024).
- **Compiled statements**:
  - Line `39` states that Cooper–Tauscheck (2024b) showed $\det(D_k(T)) \neq 0$ for trees $T$ on
    $n \ge 3$ vertices when $k$ is even.
  - Theorem 1.1 (`main.tex:41-43`) states: *"The Steiner distance
    hyperdeterminant $\det(D_k(T))$ of a tree $T$ on $n$ vertices vanishes iff $n=1$, $k$ is odd
    and $n>2$, or $k \equiv 1\,(\bmod\,6)$ and $n=2$."*
- **Formalization finding**:
  While the sufficiency direction (`←`) and all cases with $n \le 2$ or odd $k$ hold
  unconditionally (`Papers.arxiv_2403_02287.steinerHyperdet_tree_eq_zero_of_conditions`,
  `Papers.arxiv_2403_02287.steinerHyperdet_tree_eq_zero_iff_of_card_le_two`,
  `Papers.arxiv_2403_02287.steinerHyperdet_tree_eq_zero_of_odd`), the necessity direction (`→`)
  for $n \ge 3$ and even order $k$ — together with the cited even-order non-vanishing claim of
  Cooper–Tauscheck (2024b) — does not hold in full generality.
- **Constructive counterexample (`k = 6`, star tree $K_{1,350}$)**:
  Let $T = K_{1,350}$ (`Papers.arxiv_2403_02287.starFin 350`) be the `351`-vertex star tree with
  center `0` and `350` leaves (`1, ..., 350`), and take even order $k = 6$. Let
  $\zeta := \exp(2\pi i / 5) \in \mathbb{C}$, $a := -(\zeta + \zeta^2)$,
  $b := -(\zeta + \zeta^3)$, and $c := 1/2$. Define $x \in \mathbb{C}^{351}$
  (`Papers.arxiv_2403_02287.cooperCounterexampleVec`) by assigning $a$ to `31` leaves, $b$ to
  `31` leaves, $c$ to `288` leaves, and $x_0 := 1 - (31a + 31b + 288c)$ to the center, so that
  $x \neq 0$ (`cooperCounterexampleVec_ne_zero`) and $\sum_z x_z = 1$
  (`sum_cooperCounterexampleVec`).

  Since $1 + \zeta + \zeta^2 + \zeta^3 + \zeta^4 = 0$ and $\zeta^5 = 1$, we have
  $1 - a = \zeta^2 a$ and $1 - b = \zeta b$, whence $(1 - x_v)^5 = x_v^5$ for every leaf $v$, and
  moreover $a^5 + b^5 = 11$, so
  \[
    31(1 - a^5) + 31(1 - b^5) + 288(1 - c^5)
    = 31(2 - 11) + 288\left(1 - \frac{1}{32}\right)
    = -279 + 279 = 0.
  \]
  By the tree edge-cut contraction identity
  (`SimpleGraph.IsTree.contract_steinerHypermatrix_eq_sum`), every component of the contraction of
  $D_6(K_{1,350})$ at $x$ evaluates to $\sum_{v=1}^{350} (1 - x_v^5) = 0$
  (`Papers.arxiv_2403_02287.contract_starFin_350_six_cooperCounterexampleVec`), forcing
  $\det(D_6(K_{1,350})) = 0$
  (`Papers.arxiv_2403_02287.starFin_350_steinerHyperdet_six_eq_zero`).
- **Lean theorems (verified under standard Lean axioms)**:
  - `Papers.arxiv_2403_02287.not_mainthm`
  - `Papers.arxiv_2403_02287.not_coTa24b`
  - `Papers.arxiv_2403_02287.exists_even_order_tree_steinerHyperdet_eq_zero`
  - `Papers.arxiv_2403_02287.standing_hypotheses_nonvacuous`
- **Resolution in formalization**:
  All sound cases of Theorem 1.1 (the `←` direction for all $n, k$, the complete iff
  for $n \le 2$, and the odd-$k$ vanishing result for $n > 2$), both $n = 2$ proofs, Theorem 2.2,
  Corollary 2.3, and the Section 3 notes are proved in full; the refuted `→` claim
  for $n \ge 3$ and even $k$ is omitted.

## Source & Attribution

- **Title**: *Note on the Spectra of Steiner Distance Hypermatrices*
- **Author(s)**: Joshua Cooper, Zhibin Du
- **Copyright**: Copyright © 2024 Joshua Cooper, Zhibin Du (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.02287 (`arXiv:2403.02287`); DOI: https://doi.org/10.37236/12850; The Electronic Journal of Combinatorics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Theorem 1.1 (`main.tex:41-43`, `arXiv:2403.02287`)**: disproved literally under standard Lean axioms by `Papers.arxiv_2403_02287.not_mainthm`, using the star tree `starFin 350` (`K_{1,350}`, `351` vertices) at order `k = 6` with explicit null vector `Papers.arxiv_2403_02287.cooperCounterexampleVec` (`Papers.arxiv_2403_02287.starFin_350_steinerHyperdet_six_eq_zero`), paired with the standing-hypothesis non-vacuity check `Papers.arxiv_2403_02287.standing_hypotheses_nonvacuous`; see `## Formalization Notes`.
- **Cited claim of Cooper–Tauscheck (2024b) (`main.tex:39`, `arXiv:2403.02287`)**: disproved for even-order trees with `n > 2` vertices under standard Lean axioms by `Papers.arxiv_2403_02287.not_coTa24b` and `Papers.arxiv_2403_02287.exists_even_order_tree_steinerHyperdet_eq_zero` (`starFin 350` at `k = 6`); see `## Formalization Notes`.

Downstream results not formalized (depend on refuted Theorem 1.1 / Cooper–Tauscheck (2024b)): the `→` (non-vanishing) direction of Theorem 1.1 (`main.tex:41-43`) at $n \ge 3$ and even order $k \ge 2$ (and the cited Cooper–Tauscheck (2024b) claim at `main.tex:39`). All sound components — $n = 1$ (`steinerHyperdet_tree_eq_zero_of_card_eq_one`), $n > 2$ odd $k$ (`steinerHyperdet_tree_eq_zero_of_odd`), the full $n = 2$ equivalence (`steinerHyperdet_tree_eq_zero_iff_of_card_eq_two`), the sufficiency direction (`steinerHyperdet_tree_eq_zero_of_conditions`), Proof 1, Theorem 2.2, Proof 2, Corollary 2.3, and Section 3 base notes — are formalized in full under standard Lean axioms.

## Module Map

### Paper Modules (`Papers.arxiv_2403_02287`)

- `Papers/arxiv_2403_02287.lean`: public export root re-exporting all submodules.
- `Papers/arxiv_2403_02287/Defs.lean`:
  - Qi's binary Sylvester hyperdeterminant proposition (Proposition 2.1, `main.tex:51-68`):
    `qiBinarySylvester`, `hyperdet_eq_det_qiBinarySylvester`.
  - Star trees `starFin m`, `isTree_starFin`, `starFin_edgeFinset`, `starFin_edgeSide_leaf`,
    `starFin_edgeSide_center`.
  - Section 3 conjecture and open-question links (`main.tex:206-226`): `paperConjectureOne`,
    `paperConjectureOne_iff_exists_fn`, `paperConjectureTwo`,
    `SteinerSpectralRadiusPathMaxAllGraphsConjecture`,
    `steinerSpectralRadiusPathMaxAllGraphsConjecture_iff_connected`.
- `Papers/arxiv_2403_02287/ProofOne.lean`:
  - Section 2 Proof 1 (`main.tex:69-163`): `k2Entry`,
    `steinerHypermatrix_completeGraph_fin_two_eq_k2Entry`, upper/lower binomial blocks `blockA`,
    `blockB`, row-circulant reduction `blockA_add_blockB_add_one`, Sylvester block matrix
    `qiBinarySylvester_k2Entry_reindex`, unimodular similarity
    `unimodularUinv_mul_k2Blocks_mul_unimodularU`, `det_qiBinarySylvester_k2Entry`,
    `steinerHyperdet_completeGraph_fin_two_eq_wendtDet`,
    `steinerHyperdet_completeGraph_fin_two_eq_prod_exp`, Lehmer vanishing criterion
    `steinerHyperdet_completeGraph_fin_two_eq_zero_iff` (`↔ k % 6 = 1`), and concrete `k = 2`,
    `k = 7` witnesses.
- `Papers/arxiv_2403_02287/ProofTwoAndSpectral.lean`:
  - Cooper–Dutle all-ones characteristic polynomial (Theorem 2.2, `main.tex:168-172`):
    `thm_charpolyJ_pow`.
  - Shift identity (`main.tex:180-182`): `charPoly_sub_unitTensor`,
    `charPoly_steinerHypermatrix_completeGraph_fin_two_eq_comp`.
  - Proof 2 of the $n = 2$ factorization and determinant recovery (`main.tex:174-191`):
    `charPoly_steinerHypermatrix_completeGraph_fin_two`,
    `charPoly_allOnesTensor_fin_two_from_charpolyJ`,
    `charPoly_steinerHypermatrix_completeGraph_fin_two_from_charpolyJ`,
    `steinerHyperdet_completeGraph_fin_two_from_charPoly_eval_zero`.
  - Spectral radius corollary (Corollary 2.3, `main.tex:195-200`): `spectralRadius_completeGraph_fin_two`
    (`= 2^(k - 1) - 1`), `isEigenvalue_completeGraph_fin_two_iff`,
    `norm_le_two_pow_sub_one_of_isEigenvalue`,
    `isEigenvalue_completeGraph_fin_two_two_pow_sub_one`.
- `Papers/arxiv_2403_02287/MainTheoremAndRefutation.lean`:
  - Sound cases of Theorem 1.1: `steinerHyperdet_tree_eq_zero_of_card_eq_one`,
    `steinerHyperdet_tree_eq_zero_of_odd`, `steinerHyperdet_tree_eq_zero_iff_of_card_eq_two`,
    `steinerHyperdet_tree_eq_zero_of_conditions`, `steinerHyperdet_tree_eq_zero_iff_of_card_le_two`.
  - Disproof of Theorem 1.1 and Cooper–Tauscheck (2024b): `cooperCounterexampleVec`,
    `contract_starFin_350_six_cooperCounterexampleVec`, `starFin_350_steinerHyperdet_six_eq_zero`,
    `exists_even_order_tree_steinerHyperdet_eq_zero`, `not_coTa24b`, `not_mainthm`,
    `standing_hypotheses_nonvacuous`.
  - Section 3 remarks and base checks (`main.tex:210-226`):
    `conjectureOne_holds_of_card_le_three`, `conjectureOne_holds_of_odd`,
    `conjectureTwo_holds_of_card_eq_one`, `conjectureTwo_holds_of_card_eq_two`,
    `conjectureTwo_holds_of_odd_of_two_lt_card`, `questionTwo_base_card_le_two`. (Question 1 at
    `main.tex:218-220` is an open research prompt asking for degree-sequence spectral-radius bounds
    rather than a theorem or closed conjecture.)

### Reusable Shared Modules Imported (`PaperLib`)

- `PaperLib/LinearAlgebra/Determinant/Wendt.lean`: `Matrix.wendtDet`,
  `Matrix.wendtDet_eq_prod_roots_of_unity`, `Matrix.wendtDet_eq_prod_exp`, and Lehmer's criterion
  `Matrix.wendtDet_eq_zero_iff_six_dvd`.
- `PaperLib/Combinatorics/SimpleGraph/SteinerHypermatrixTree.lean`:
  `SimpleGraph.steinerHyperdet_eq_resultantDet`, `SimpleGraph.Iso.steinerHyperdet_eq`,
  `SimpleGraph.IsTree.contract_steinerHypermatrix_eq_sum`,
  `SimpleGraph.IsTree.steinerHyperdet_eq_zero_of_odd`,
  `SimpleGraph.IsTree.nonempty_iso_of_card_le_three`, `SimpleGraph.SteinerHyperdetTreeInvariantConjecture`,
  `SimpleGraph.SteinerSpectralRadiusPathMaxConjecture`, and base cases.
- `PaperLib/LinearAlgebra/NonnegativeTensor/AllOnesSpectrum.lean`: unconditional proof of
  Cooper–Dutle's all-ones characteristic polynomial `Hypermatrix.charPoly_allOnesTensor`,
  `Hypermatrix.pow_charPoly_allOnesTensor_eq_prod_multinomial`, and coordinate bridges.
