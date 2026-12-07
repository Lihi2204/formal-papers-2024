# On $\{1, 2\}$-Distance-Balancedness of Generalized Petersen Graphs (`arxiv-2407.02635`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free, standard Lean axioms Lean 4 formalization of:

> Gang Ma, Jianfeng Wang, and Sandi Klavžar, *On $\{1, 2\}$-distance-balancedness of generalized Petersen graphs*, Discrete Mathematics (2025), `arXiv:2407.02635` (`main.tex`).

## Source & Attribution

- **Title**: *On $\{1,2\}$-distance-balancedness of generalized Petersen graphs*
- **Author(s)**: Gang Ma, Jianfeng Wang, Sandi Klavžar
- **Copyright**: Copyright © 2024 Gang Ma, Jianfeng Wang, Sandi Klavžar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.02635 (`arXiv:2407.02635v1`); DOI: https://doi.org/10.1016/j.disc.2025.114579; Discrete Math. 348 (2025) Paper 114579
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Layout

- **Layer 3 (`PaperLib/`)**:
  - `PaperLib/Combinatorics/SimpleGraph/DistanceBalanced.lean` (`PaperLib/Combinatorics/SimpleGraph/DistanceBalanced`): closer vertex sets $W_{xy}$ (`SimpleGraph.closerSet`), equidistant vertex sets ${}_xW_y$ (`SimpleGraph.equidistantSet`), pairwise distance balance (`SimpleGraph.AreDistanceBalanced`), $\ell$-distance-balanced and distance-balanced graphs (`SimpleGraph.IsLDistanceBalanced`, `SimpleGraph.IsDistanceBalanced`), three-way vertex partitions, isomorphism invariance, and the strict-majority obstruction (`SimpleGraph.not_isLDistanceBalanced_of_card_lt`).
  - `PaperLib/Combinatorics/SimpleGraph/GeneralizedPetersen/Basic.lean` and `PaperLib/Combinatorics/SimpleGraph/GeneralizedPetersen/DistanceBalanced.lean` (`PaperLib/Combinatorics/SimpleGraph/GeneralizedPetersen`): generalized Petersen graphs `SimpleGraph.generalizedPetersenGraph n k` on `ZMod n ⊕ ZMod n`, cubic regularity, connectedness, dihedral shift/reflection/swap automorphisms (`SimpleGraph.gpShift`, `SimpleGraph.gpReflect`, `SimpleGraph.gpDihedralSwap`), exact closed-form distances in the quadratic regime $k^2 \le n$ (`SimpleGraph.gpClosedDist`, `SimpleGraph.gpCloserFinset`), orbit reductions for $1$- and $2$-distance-balancedness, and the open Miklavič–Šparl conjecture (`SimpleGraph.miklavicSparlThreshold`, `SimpleGraph.IsGPNonLDistanceBalancedAbove`, `SimpleGraph.MiklavicSparlConjectureAt`, `SimpleGraph.MiklavicSparlConjecture`, registered in `PaperLib/CONJECTURES.md`).
- **Layer 4 (`Papers/arxiv_2407_02635/`)**:
  - `Papers/arxiv_2407_02635/OneDistanceBalanced.lean`: Section 1 and Section 2 (Conjecture 1, Theorem 2, Theorem 4, and the unconditional $\ell = 1$ upper-tail case of Conjecture 3).
  - `Papers/arxiv_2407_02635/TwoDistanceBalanced.lean`: Section 3 (Theorem 5, sharp quadratic parity strengthenings, and the unconditional $\ell = 2$ upper-tail case of Conjecture 3).
  - `Papers/arxiv_2407_02635.lean`: paper umbrella re-exporting all Layer 4 results.

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) |
|:--- |:--- |
| Definitions of $W_{xy}$, ${}_xW_y$, balanced pairs, $\ell$-distance-balanced, distance-balanced (lines 63–67, 137–139) | `SimpleGraph.closerSet`, `SimpleGraph.equidistantSet`, `SimpleGraph.AreDistanceBalanced`, `SimpleGraph.IsLDistanceBalanced`, `SimpleGraph.IsDistanceBalanced` |
| Definition of $GP(n, k)$ (lines 71–75) | `SimpleGraph.generalizedPetersenGraph` |
| Conjecture 1 (lines 78–80, proved in literature) | `Papers.arxiv_2407_02635.exists_pos_forall_not_isDistanceBalanced_gp` |
| Theorem 2 (lines 84–86) | `Papers.arxiv_2407_02635.not_isDistanceBalanced_gp_of_six_mul_sq_lt` |
| Conjecture 3 (lines 90–101, open for general $\ell$; $\ell \in \{1, 2\}$ upper tails proved unconditionally) | `SimpleGraph.miklavicSparlThreshold`, `SimpleGraph.IsGPNonLDistanceBalancedAbove`, `SimpleGraph.MiklavicSparlConjectureAt`, `SimpleGraph.MiklavicSparlConjecture`, `SimpleGraph.miklavicSparlConjectureAt_iff_isLeast`, `Papers.arxiv_2407_02635.not_isDistanceBalanced_gp_of_miklavicSparlThreshold_lt`, `Papers.arxiv_2407_02635.not_isLDistanceBalanced_two_gp_of_miklavicSparlThreshold_lt` |
| Theorem 4(i) (lines 108–109) | `Papers.arxiv_2407_02635.not_isDistanceBalanced_gp_of_mul_add_two_lt`, `Papers.arxiv_2407_02635.isDistanceBalanced_gp_mul_add_two` |
| Theorem 4(ii) (lines 110–112) | `Papers.arxiv_2407_02635.not_isDistanceBalanced_gp_two_of_ten_lt`, `Papers.arxiv_2407_02635.isDistanceBalanced_gp_ten_two` |
| Theorem 5(i) (lines 120–121) | `Papers.arxiv_2407_02635.not_isLDistanceBalanced_two_gp_of_even`, strengthened to `Papers.arxiv_2407_02635.not_isLDistanceBalanced_two_gp_of_even_of_mul_add_two_lt` |
| Theorem 5(ii) (lines 122–123) | `Papers.arxiv_2407_02635.not_isLDistanceBalanced_two_gp_of_odd`, strengthened to `Papers.arxiv_2407_02635.not_isLDistanceBalanced_two_gp_of_odd_of_mul_add_one_lt` |
| Theorem 5(iii) (lines 124–127) | `Papers.arxiv_2407_02635.not_isLDistanceBalanced_two_gp_two_of_ten_lt`, `Papers.arxiv_2407_02635.not_isLDistanceBalanced_two_gp_three_of_ten_lt`, `Papers.arxiv_2407_02635.not_isLDistanceBalanced_two_gp_four_of_twentyOne_lt`, `Papers.arxiv_2407_02635.not_isLDistanceBalanced_two_gp_of_small_k`, `Papers.arxiv_2407_02635.isLDistanceBalanced_two_gp_ten_two`, `Papers.arxiv_2407_02635.isLDistanceBalanced_two_gp_ten_three`, `Papers.arxiv_2407_02635.isLDistanceBalanced_two_gp_twentyOne_four` |
| Lemma 6 (lines 141–144) | `SimpleGraph.not_isLDistanceBalanced_of_card_lt` |

## Conditional Hypotheses

- **Open conjectures**: Conjecture 3 (Miklavič–Šparl 2018) remains open for general $\ell \ge 3$ and is defined as a `Prop` predicate (`SimpleGraph.MiklavicSparlConjectureAt`, `SimpleGraph.MiklavicSparlConjecture`) in `PaperLib.Combinatorics.SimpleGraph.GeneralizedPetersen.DistanceBalanced`. None of the theorems in `Papers/arxiv_2407_02635/` assume `MiklavicSparlConjecture` as a hypothesis; its $\ell = 1$ and $\ell = 2$ upper-tail cases are proved unconditionally under standard Lean axioms for all $k \ge 2$.

## Intended-Domain Witnesses & Proof Notes

- **Intended-domain witnesses**:
  - $\ell = 1$: `GP(10, 2)` vs. `GP(11, 2)`, `GP(15, 3)` vs. `GP(16, 3)`, and `GP(24, 4)` vs. `GP(25, 4)` (`OneDistanceBalanced.lean`).
  - $\ell = 2$: `GP(10, 2)` vs. `GP(11, 2)`, `GP(10, 3)` vs. `GP(11, 3)`, `GP(21, 4)` vs. `GP(22, 4)`, `GP(58, 6)` (even $k \ge 6$), and `GP(48, 5)` (odd $k \ge 5$) (`TwoDistanceBalanced.lean`).
- **Proof notes**:
  - Every statement in `main.tex` holds as stated without formalization notes.
  - In Section 2 Case 2.2 (`main.tex` line 213), the boundary inner vertices $v_{\pm(\lfloor n/(2k)\rfloor + 1)k}$ are only needed (and only guaranteed to lie in $W_{v_0 u_0}$) when $\lfloor n/(2k)\rfloor = (k + 1)/2$; when $\lfloor n/(2k)\rfloor > (k + 1)/2$, the $2\lfloor n/(2k)\rfloor + 1$ inner multiples $0 \le i \le \lfloor n/(2k)\rfloor$ already yield $2\lvert W_{v_0 u_0}\rvert + \lvert {}_{v_0}W_{u_0}\rvert > 2n$.
  - In Section 3 (`TwoDistanceBalanced.lean`), applying the dihedral swap `SimpleGraph.gpDihedralSwap n k (-(k : ZMod n))` to the distance-$2$ pair $(u_0, v_{-k})$ yields the sharp bounds $n > k(k + 2)$ for all even $k \ge 4$ and $n > k(k + 1)$ for all odd $k \ge 3$, from which Theorem 5(i)–(ii) (formulated over `ℚ` to avoid natural-number division truncation) follow immediately.
