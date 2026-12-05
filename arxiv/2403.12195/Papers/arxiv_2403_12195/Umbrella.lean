module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Garrison, Marijn J. H. Heule,
   Bernardo Subercaseaux, "PackIt! Gamified Rectangle Packing", arXiv:2403.12195 (v1),
   https://arxiv.org/abs/2403.12195v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12195.Defs
public import Papers.arxiv_2403_12195.Arithmetic
public import Papers.arxiv_2403_12195.Dusart
public import Papers.arxiv_2403_12195.TwoRowPacking
public import Papers.arxiv_2403_12195.Witnesses
public import Papers.arxiv_2403_12195.SatEncoding
public import Papers.arxiv_2403_12195.ComplexityNP
public import Papers.arxiv_2403_12195.ComplexityBackward
public import Papers.arxiv_2403_12195.Complexity

/-!
# PackIt! Gamified Rectangle Packing (`arXiv:2403.12195v1`)

Lean 4 formalization of *PackIt! Gamified Rectangle Packing* by Thomas Garrison,
Marijn J. H. Heule, and Bernardo Subercaseaux (`arXiv:2403.12195v1`). All core modules
(`Defs`, `Arithmetic`, `TwoRowPacking`, `Witnesses`, `SatEncoding`, `ComplexityNP`,
`ComplexityBackward`, `Complexity`) are proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`); `Dusart` additionally formalizes the paper's alternative proof
of Theorem 4 via Dusart's published pillar `Nat.dusart_exists_prime_Icc` (and verified finite
prime chain `3299..397763`).

## Module Organization

- `Papers.arxiv_2403_12195.Defs`: canonical grid rectangles (`Combinatorics.Grid.GenIntRect 2`),
  valid turn sequences, solitaire perfect packings (`AdmitsPerfectPacking`), two-player sequential
  game (`FirstPlayerWinsFrom`, `TwoPlayerFirstWins`), triangular numbers (`tri`, `tau`), turn count
  `K m n`, gap `gamma m n`, prime gap set `primeGapSet m n`, and the decision problem
  `solitairePackItLanguage`.
- `Papers.arxiv_2403_12195.Arithmetic`: Lemma 1 (`K_eq_of_isPerfectPacking`), Lemma 2
  (`expansionTurnCount_eq_gamma`), Theorem 1 (`not_admitsPerfectPacking_of_small_gap`), Theorem 2
  (`not_admitsPerfectPacking_of_large_gap`, `not_admitsPerfectPacking_of_large_gap_sq`),
  Conjecture 1 (`MainConjecture`), Theorem 3 (`infinite_not_admitsPerfectPacking`,
  `infinite_pell_solutions`), Claim 1.4 (`seven_mul_add_four_div_five_le_K`, `real_claim_one_four`),
  Pell composition and conversion (`pell_nonhom_step`, `K_and_gamma_of_pell_sol`), and Theorem 4
  (`finite_admitsPerfectPacking_of_gamma_eq`).
- `Papers.arxiv_2403_12195.Dusart`: Proposition `prop:dusar`
  (`dusart_exists_prime_gt_of_gt_3275`), iterated prime count (`card_primes_Ioc_ge_of_dusart`),
  and Dusart-based proof of Theorem 4 (`finite_admitsPerfectPacking_of_gamma_eq_via_dusart`).
- `Papers.arxiv_2403_12195.TwoRowPacking`: Theorem 2-row (`admitsPerfectPacking_two_mul_half_sq`,
  `admitsPerfectPacking_two_mul_half_sq_of_dvd`) showing every $2 \times (n^2 / 2)$ grid for even
  $n \ge 2$ admits a perfect packing.
- `Papers.arxiv_2403_12195.Witnesses`: constructive perfect packings for $n \in \{0, 1, 2, 3, 4,
  5, 24, 36, 50\}$ (`admitsPerfectPacking_*`), the $5 \times 5$ imperfect prefix of Figure 1
  (`imperfectExample5x5_*`), and two-player outcomes (`twoPlayerFirstWins_one`,
  `not_twoPlayerFirstWins_zero`).
- `Papers.arxiv_2403_12195.SatEncoding`: dynamic-programming rectangle-selection table `rectDP`
  (`rectDP_eq_true_iff`, `rectDP_table_size_le`), repaired $O(n^3)$ CNF encoding
  (`repairedPackingCNF_satisfiable_iff`), and counterexamples to the omitted reverse/boundary
  clauses in the written SAT display (`writtenHorizCNF_nonMonotone_counterexample`,
  `writtenHorizCNF_emptyWidth_counterexample`).
- `Papers.arxiv_2403_12195.ComplexityNP`: membership `solitairePackItLanguage_inNP` and
  polynomial-time computability `computableInPolyTime_packItReduction` of the gadget reduction from
  `4-Restricted-3-Partition`.
- `Papers.arxiv_2403_12195.ComplexityBackward`: width-1 column forcing
  (`eq_gadgetRect_of_disjoint`), empty-cell accounting (`emptyCells_card_eq`), and backward
  direction of Lemma 1 (`packItReduction_of_mem_fourRestricted`).
- `Papers.arxiv_2403_12195.Complexity`: proper turns (`ProperTurn`), Claim 1
  (`proper_turn_of_perfectPacking`), Lemma 1 (`packItReduction_mem_iff`), and Theorem 5
  (`solitairePackItLanguage_isNPComplete`).
-/

public section

namespace Papers.arxiv_2403_12195

end Papers.arxiv_2403_12195
