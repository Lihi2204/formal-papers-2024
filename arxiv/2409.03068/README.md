# The Pattern Complexity of the 2-Dimensional Paperfolding Sequence (`arXiv:2409.03068v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Johan Nilsson, *The Pattern Complexity of the 2-Dimensional Paperfolding Sequence*, `arXiv:2409.03068v1` (2024).

## Formalization Notes

- **Paper**: Johan Nilsson, *The Pattern Complexity of the 2-Dimensional Paperfolding Sequence*, `arXiv:2409.03068v1` (https://arxiv.org/abs/2409.03068, 2024).

None.

## Source & Attribution

- **Title**: *The Pattern Complexity of the 2-Dimensional Paperfolding Sequence*
- **Author(s)**: Johan Nilsson
- **Copyright**: Copyright © 2024 Johan Nilsson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.03068 (`arXiv:2409.03068v1`, `arXiv:2409.03068`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live in `namespace Papers.arxiv_2409_03068` and are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms and no unproved conjecture hypotheses.

The formalization covers Sections 1–6 of `arXiv:2409.03068v1`:

1. **Geometric crease structures and `2 × 2` block substitutions (Section 2)**:
   - Recursive 2-dimensional paperfolding mountain–valley crease patterns `paperfoldCreases n` ($\mathcal{S}_n$) with coordinate reflections (`reflectX`, `reflectY`, `reflectXY`) using `OrigamiFlatFold.CreaseSign` and `OrigamiFlatFold.StampCrease`, verification of Figures 1–5 and cell decorations, and proof that decorating $S_n$ yields the upper-right quadrant of $\mathcal{S}_{n+1}$ (`decoratePattern_tileS_eq_upperRightQuadrant`).
   - Auxiliary 16-letter alphabet `LetterA`, 4-letter coding alphabet `LetterB`, `2 × 2` block substitutions `mu` and `phi`, finite supertiles `tileT` ($T_n$) and coded grids `tileS` ($S_n$), and infinite upper-right-anchored limit grids `infT` ($T$) and `infS` ($S$).
2. **Subpattern sets, plateau stabilization, and phase decompositions (Section 3)**:
   - Finite and infinite rectangular subpattern sets (`patternsOf`, `patternsInf`, `patternsInfT`, `patternsInfS`) and the square pattern complexity function `patternComplexity` ($A_n = |P(S, n \times n)|$).
   - Nested supertile inclusion (`tileT_mem_patternsOf_succ`), plateau stabilization (`patternsOf_tileT_eq_of_plateau`, `patternsOf_tileT_eq_patternsInfT_of_plateau`), and enumerative verification of the `2 × 2`, `3 × 3`, and `4 × 4` plateaus (`card_patternsInfT_two_two`, `patternsOf_tileT_six_four_eq_seven`, `patternsOf_tileT_six_three_eq_infT`, `card_patternsInfT_four_four`).
   - Level-1 and level-2 phase decompositions `patternsPijT`, `patternsPijS`, and `patternsQijT`, pairwise disjointness (`pairwiseDisjoint_patternsPijT`, `pairwiseDisjoint_patternsPijS`, `pairwiseDisjoint_patternsQijT`, plus small-dimension sharpness counterexamples), coding equivalence (`muSubst_subpattern1_eq_iff_phiSubst_subpattern1_eq`), and equality $|P(T, n \times n)| = |P(S, n \times n)|$ for $n \ge 3$ (`card_patternsInfT_eq_card_patternsInfS`).
3. **Bijective pattern extensions (Section 4)**:
   - Phase-split cardinality sequences `termA` ($a_{i,j}(n)$), `termB` ($b_{i,j}(n)$), and `termC` ($c_{i,j}(n)$).
   - Unique top-row and right-column `P`-extensions (`existsUnique_patternsPijT_top_ext`, `existsUnique_patternsPijT_right_ext`), the $3 \times 3 \to 4 \times 4$ extension (`existsUnique_patternsPijT_one_one_four_ext`), the even/odd `a, b, c` equalities (`first_abc_equalities`, `abc_equalities_four_mul`), and the level-2 `Q`-extension from $(4n+1) \times (4n+2)$ to $(4n+7) \times (4n+7)$ (`existsUnique_patternsQijT_ext`, `card_patternsQijT_four_four_eq_one_two`).
4. **Coupled mod-4 recursion systems and initial values (Section 5 & Table 1)**:
   - One-dimensional level-2 window-shift cardinality rules on `patternsQijT`, all 23 level-2 `Q`-sum deductions, and all 48 equations of the mod-4 recursion systems for $a_{i,j}$, $b_{i,j}$, and $c_{i,j}$ (`recursion_system_A`, `recursion_system_B`, `recursion_system_C`), together with all entries of Table 1 for $1 \le n \le 10$.
5. **Simplified complexity recursions and Main Theorem (Sections 1 & 6)**:
   - Auxiliary identities (`second_abc_equalities`, `termA_plus_four_equalities`), the decoupled even/odd recursions $A_{2n} = 4 A_n + 12$ and $A_{2n+1} = 2 A_n + 2 A_{n+1}$ for $n \ge 3$ (`patternComplexity_two_mul`, `patternComplexity_two_mul_add_one`, `patternComplexity_recursion_system`), and the exact closed-form formula $A_1 = 4$, $A_2 = 68$, and
     $$A_n = 12 n^2 + 24 n \cdot 2^{\lfloor \log_2 (n - 1) \rfloor} - 16 \cdot 4^{\lfloor \log_2 (n - 1) \rfloor} - 4 \quad (n \ge 3)$$
     stated over $\mathbb{R}$, $\mathbb{Z}$, and $\mathbb{N}$ (`main_patternComplexity`, `patternComplexity_real_eq`, `patternComplexity_int_eq`, `patternComplexity_eq_nat_formula`).

## Module Map

- `Papers/arxiv-2409.03068.lean`: Top-level umbrella re-exporting all modules of the formalization.
- `Papers/arxiv-2409.03068/Prerequisites.lean`: Alphabets `LetterA` and `LetterB`, rectangular patterns `Pattern`, `2 × 2` block substitutions `mu`, `phi`, `mu2`, supertiles `tileT` and `tileS`, and infinite grids `infT` and `infS`.
- `Papers/arxiv-2409.03068/CreaseGeometry.lean`: Geometric 2-dimensional paperfolding crease structures `CreasePattern`, reflections, `paperfoldCreases`, unit-cell decorations, and upper-right quadrant correspondence.
- `Papers/arxiv-2409.03068/Patterns.lean`: Subpattern sets `patternsOf`, `patternsInf`, `patternsInfT`, `patternsInfS`, `patternComplexity`, nested inclusions, plateau stabilization, four-sided extendability, and `2 × 2` plateau enumeration.
- `Papers/arxiv-2409.03068/PhaseDecomp.lean`: Level-1 and level-2 phase decompositions `patternsPijT`, `patternsPijS`, and `patternsQijT`, disjointness theorems, coding equivalence, and $|P(T, n \times n)| = |P(S, n \times n)|$ for $n \ge 3$.
- `Papers/arxiv-2409.03068/Plateau4x4.lean`: Full 16-phase decomposition of `patternsInfT` and `4 × 4` / `3 × 3` plateau stabilization (`|P(T, 4 \times 4)| = 316`).
- `Papers/arxiv-2409.03068/PhaseCounts.lean`: Phase-split cardinality sequences `termA`, `termB`, `termC`, period-2 invariance, level-2 sum decompositions, and aligned even-dimension `Q`-to-`P` bridges.
- `Papers/arxiv-2409.03068/InitialValues.lean`: Base values of `termA`, `termB`, `termC` (`n = 1, 2, 3`, plus `termA` at `n = 4`) and `patternComplexity` (`n = 1..4`).
- `Papers/arxiv-2409.03068/WindowShifts.lean`: Ten 1D level-2 boundary-shift and boundary-trim cardinality bijections on `patternsQijT`.
- `Papers/arxiv-2409.03068/Extensions.lean`: Unique `P`- and `Q`-pattern extensions and the Section 4 `a, b, c` and `Q` cardinality equalities.
- `Papers/arxiv-2409.03068/Recursions.lean`: Section 5 `a`- and `b`-deductions and mod-4 recursion systems `recursion_system_A` and `recursion_system_B`.
- `Papers/arxiv-2409.03068/VerticalRecursions.lean`: Section 5 `c`-deductions and mod-4 recursion system `recursion_system_C`.
- `Papers/arxiv-2409.03068/TableVerification.lean`: Verification of all remaining Table 1 entries for $n = 4..10$.
- `Papers/arxiv-2409.03068/ComplexityFormula.lean`: Section 6 auxiliary identities, simplified even/odd recursions for $A_n$, and the closed-form Main Theorem for $A_n$.
