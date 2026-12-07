# Report on the 49th Annual United States of America Mathematical Olympiad (`arXiv:2404.11639v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Béla Bajnok**, *"Report on the 49th Annual United States of America
Mathematical Olympiad"*, `arXiv:2404.11639v1`.

## Formalization Notes

All six Olympiad problem statements and their main answers in Béla Bajnok, *"Report on the 49th
Annual United States of America Mathematical Olympiad"* (`arXiv:2404.11639v1`; *Mathematics
Magazine*, v. 138, pp. 138–147, 2021) hold without modification. During formalization in Lean 4,
two minor boundary notes were identified in intermediate remarks within the solutions to Problems 4
and 5:

1. **Problem 4, Second Solution — $n = 4$ boundary case for $b_n \ge 2$**
   (`USAMO2020toMathMag.tex`, lines 170–173, `arXiv:2404.11639v1`):
   - **Compiled text**: After noting that $N \le 2n - 3$ holds for $n = 2$ and $n = 3$, the Second
     Solution assumes $n \ge 4$, orders the distinct nonnegative integer pairs $(a_1, b_1), \dots,
     (a_n, b_n)$ so that $\max(a_n, b_n) \ge \max(a_i, b_i)$ for all $1 \le i \le n$ and $a_n \le
     b_n$, and writes: *"Note that our assumptions imply that $b_n \ge 2$, since we can only have
     $b_n = 1$ for $n \le 3$."* Lines 172–173 then use $b_n \ge 2$ to deduce that $|a_i b_n - a_n
     b_i| = 1$ implies $a_i \le b_i$ and $b_i \ne 0$.
   - **Note**: Because the problem allows arbitrary distinct ordered pairs of *nonnegative*
     integers (including $(0, 0)$), the box $\{0, 1\} \times \{0, 1\}$ contains four distinct pairs:
     $(0, 0), (1, 0), (1, 1), (0, 1)$. For $n = 4$ with $P_1 = (0, 0)$, $P_2 = (1, 0)$,
     $P_3 = (1, 1)$, and $P_4 = (0, 1)$, all standing and local assumptions of line 170 hold
     ($\max(a_4, b_4) = 1 \ge \max(a_i, b_i)$ and $a_4 = 0 \le 1 = b_4$), yet $b_4 = 1 < 2$;
     moreover, for $i = 2$, $|a_2 b_4 - a_4 b_2| = |1 \cdot 1 - 0 \cdot 0| = 1$ holds with
     $a_2 = 1 > 0 = b_2$ and $b_2 = 0$.
   - **Counterexample and amended statement**: Formalized in
     `Papers/arxiv_2404_11639/Problem4.lean` as `unitBoxQuadruple` and
     `unitBoxQuadruple_properties`, together with the sharp threshold `two_le_max_of_five_le_card`
     (which guarantees $b_n \ge 2$ for every $n \ge 5$). Treating $n = 2, 3, 4$ as base cases
     completes the Farey-sequence induction in `enchantedFinsetCount_le_farey`, leaving the main
     theorem `isGreatest_enchantedOrderedPairCount` (and `isGreatest_enchantedOrderedPairCount_100`)
     unchanged.

2. **Problem 5, Solution — zero-polynomial case in the interpolating-polynomial characterization**
   (`USAMO2020toMathMag.tex`, line 185, `arXiv:2404.11639v1`):
   - **Compiled text**: Problem 5 (line 181) defines a finite set $S \subset \mathbb{R}^2$ to be
     *overdetermined* if $|S| \ge 2$ and there exists a *nonzero* polynomial $P(t) \in \mathbb{R}[t]$
     of degree at most $|S| - 2$ satisfying $P(x) = y$ for every $(x, y) \in S$. Line 185 introduces
     the unique interpolating polynomial $f_S$ of degree at most $|S| - 1$ for any nonempty finite
     set $S$ with pairwise distinct $x$-coordinates and remarks: *"Thus we can say that $S$ is
     overdetermined if, and only if, it has at least two elements and its interpolating polynomial
     has degree at most $|S| - 2$."*
   - **Note**: When all points of $S$ have ordinate $y = 0$ (for example,
     $S = \{(1, 0), (2, 0)\}$), the unique interpolating polynomial of degree at most $|S| - 1$ is
     the zero polynomial $f_S = 0$, whereas no *nonzero* polynomial $P \in \mathbb{R}[t]$ of degree
     at most $|S| - 2$ can vanish at all $|S|$ distinct abscissas of $S$. Thus $S = \{(1, 0),
     (2, 0)\}$ is not overdetermined under line 181's definition even though $f_S = 0$.
   - **Counterexample and amended statement**: Formalized in
     `Papers/arxiv_2404_11639/Problem5.lean` as `zeroOrdinatesPair`,
     `interpolatingPoly_zeroOrdinatesPair`, and `not_isOverdetermined_zeroOrdinatesPair`, alongside
     the exact characterization `isOverdetermined_iff_interpolatingPoly` (and
     `isOverdetermined_iff_interpolatingPoly_of_injOn`), which includes the condition $f_S \ne 0$.
     In the main induction (line 194), $f_{A \setminus \{P_1\}}$ is already nonzero by hypothesis,
     so the main theorem `isGreatest_overdeterminedSubsetCount` holds verbatim under line 181's
     definition without modification.

## Source & Attribution

- **Title**: *Report on the 49th Annual United States of America Mathematical Olympiad*
- **Author(s)**: Bela Bajnok
- **Copyright**: Copyright © 2024 Bela Bajnok (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.11639 (`arXiv:2404.11639v1`); Mathematics Magazine, v. 138, pp. 138--147, 2021
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes all six problems and solutions of the 49th Annual USA Mathematical
Olympiad (USAMO 2020) as presented in `arXiv:2404.11639v1` (including both the geometric/vector
First Solution and the Farey-sequence Second Solution to Problem 4, as well as the geometric
constructions depicted in `A1-313-figure.pdf` and `A2-366-fig.pdf`).

Every declaration in `Papers.arxiv_2404_11639` is proved unconditionally in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorem axioms and
zero open-conjecture hypotheses. All paper-specific definitions, lemmas, and theorems reside inside
`namespace Papers.arxiv_2404_11639`.

## Section-to-Module Mapping

| Source section (`USAMO2020toMathMag.tex`) | Lean module(s) | Mathematical content & headline results |
|:--- |:--- |:--- |
| Problem 1 & Solution (lines 60–76, `A1-313-figure.pdf`) | `Problem1Support.lean`, `Problem1.lean` | Acute triangle $ABC$ inscribed in circle $\omega$ (center $O$) in a 2D Euclidean affine plane, open minor arc $AB$, chord intersection $D = CX \cap AB$, circumcenters $O_1, O_2$ of $\triangle ADX, \triangle BDX$, area formula $\mathrm{Area}(\triangle OO_1O_2) = \frac{AB \cdot CD}{8 \sin \angle ADC}$ (`volume_triangleOO1O2`), and unique area minimizer $CX \perp AB$ (`isLeast_volume_triangleOO1O2`, `existsUnique_minimizer_volume_triangleOO1O2`). |
| Problem 2 & Solution (lines 82–121, `A2-366-fig.pdf`) | `Problem2Support.lean`, `Problem2.lean` | Solid cube $[0, n]^3 \subset \mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`), $1 \times 1 \times n$ rectangular-prism beams on opposite face unit cells ($3n^2$ positions, `ncard_isPlacedBeam`), disjoint topological interiors and lateral face-interior touching (`IsValidBeamConfig`), explicit $3n/2$-beam construction (`bajnokBeamConfig`), layer-covering lower bound $N_x + N_y \ge n$, and sharp minimum $3n/2$ for positive even $n$ (`isLeast_validBeamConfig_card`) and $3030$ for $n = 2020$ (`isLeast_validBeamConfig_card_2020`). |
| Problem 3 & Solution (lines 126–145) | `Problem3.lean` | Quadratic non-residues modulo an odd prime $p$ (`IsQuadNonResidue`), set $A = \{1 \le a < p : a \text{ and } 4 - a \text{ non-residues}\}$ (`nonResidueShiftedSet`, `nonResidueShiftedSetInt`), unordered-pair bijection $\{n, 4 - n\} \mapsto n(4 - n)$ onto $B \subseteq \mathbb{F}_p$ (`zmodPairEquiv`), and exact remainder $\prod_{a \in A} a \equiv 2 \pmod p$ (`prod_nonResidueShiftedSet_mod_eq_two`, `prod_nonResidueShiftedSetInt_emod_eq_two`). |
| Problem 4, First & Second Solutions (lines 150–177) | `Problem4.lean` | Distinct nonnegative integer pairs with $|a_i b_j - a_j b_i| = 1$ (`AreEnchanted`), Shoelace area-$1/2$ equivalence (`origin_triangle_volume_eq_half_iff_areEnchanted`), parallel-displacement upper bound (`enchantedFinsetCount_le`), Farey-neighbor upper bound and mediant construction (`enchantedFinsetCount_le_farey`, `iteratedMediantTuple`), and sharp maximum $2n - 3$ for $n \ge 2$ (`isGreatest_enchantedOrderedPairCount`) and $197$ for $n = 100$ (`isGreatest_enchantedOrderedPairCount_100`). |
| Problem 5 & Solution (lines 181–202) | `Problem5.lean` | Overdetermined planar point sets (`IsOverdetermined`), Lagrange interpolating polynomials (`interpolatingPoly`, `isOverdetermined_iff_interpolatingPoly`), extremal $n$-point construction with $2^{n-1} - n$ overdetermined subsets (`extremalSet`, `overdeterminedSubsetCount_extremalSet`), binomial threshold induction $N_m > \binom{n-1}{m}$ (`forall_subset_isOverdetermined_of_choose_lt`), and sharp maximum $2^{n-1} - n$ for $n \ge 2$ (`isGreatest_overdeterminedSubsetCount`). |
| Problem 6, Lemma & Solution (lines 207–244) | `Problem6.lean` | Rearrangement bounds on $S_n$ (`permPairing_le_one`, `permPairing_revPerm_le`), zero-sum spread inequality $a_1 - a_k \ge 2\sqrt{A/k}$ (`two_mul_sqrt_div_le_sub_of_sum_Icc_eq_zero`), first and second permutation moments $0$ and $n(n-2)!$ (`sum_permPairing_eq_zero`, `sum_permPairing_sq`), and sharp inequality $\sum_{i=1}^n (x_i y_i - x_i y_{n+1-i}) \ge \frac{2}{\sqrt{n-1}}$ (`two_div_sqrt_sub_one_le_sum_mul_sub_rev`, `two_div_sqrt_sub_one_le_sum_Icc_mul_sub_rev`). |
