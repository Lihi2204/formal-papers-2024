# A Problem of Erdős About Rich Distances (`arXiv:2407.01174v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Krishnendu Bhowmick, *"A problem of Erdős about rich distances"*,
`arXiv:2407.01174v3` (2024), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero additional axioms or megatheorems.

## Formalization Notes

The following notes record statement and proof details encountered when formalizing
`main.tex` (`arXiv:2407.01174v3`):

1. **Unquantified parameter $m$ and boundary case $m = 0$ in Theorem 1.2 (`\label{thm:richdistance2}`, `main.tex:171-173`)**:
   - *Source statement*: "For all $n \in \mathbb{N}$, there exist a set of $n$ points such that at
     least $\big\lfloor \frac{n}{2(m+1)} \big\rfloor$ distances occur at least $n + m$ times."
   - *Note*: The parameter $m$ is left unquantified in the displayed theorem statement (introduced
     informally as a generalization of Theorem 1.1, which corresponds to $m = 1$). For $m = 0$, the
     displayed bound $\lfloor n / 2 \rfloor$ distances occurring at least $n$ times does not hold
     for any positive even $n = 2q$ ($q \ge 1$): $q$ distinct distances each occurring at least
     $2q$ times would require at least $2q^2$ unordered pairs of distinct points, exceeding the
     total number $\binom{2q}{2} = q(2q - 1)$ of point pairs in a $2q$-point set (for instance, at
     $m = 0, n = 2$, a 2-point set determines only $\binom{2}{2} = 1 < 2$ pair). Moreover, the
     final floor step $\lfloor (k + 1) / 2 \rfloor \ge \lfloor n / (2(m + 1)) \rfloor$ in
     `main.tex:373` fails at $m = 0$ when $k + 1$ is odd and $r = 2$ (e.g. $m = 0, k = 2, n = 4$).
   - *Formalization*: `theorem_rich_distance_generalized` in `Papers/arxiv_2407_01174/TheoremTwo.lean`
     quantifies explicitly over `{m : ℕ}` with `1 ≤ m`, for which the theorem holds for all
     $n \in \mathbb{N}$ (recovering Theorem 1.1 at $m = 1$). The failure at $m = 0$ on genuine
     planar point sets is verified in `not_rich_distance_generalized_zero_two` ($n = 2$) and
     `not_rich_distance_generalized_zero_even` (every even $n = 2q \ge 2$).

2. **Collision-avoiding choices in the proof of Theorem 1.2 (`main.tex:370`)**:
   - *Note*: The prose proof writes "take $(r - 2)$ arbitrary rotations of the $(k + 2)$-gon around
     $v_1$" and "iteratively reflect the $(k + 2)$-gon over an edge $v_i, v_{i+1}$ ... then chose
     another edge of any the $(k + 2)$-gon and reflect again with a total of $(m + 2 - r)$
     reflections." To ensure that vertices from distinct polygons do not unexpectedly coincide, the
     formalization in `ReflectionChain.lean` and `TheoremTwo.lean` constructs an explicit
     monotone-abscissa strip/staircase of $(m + 2 - r)$ edge reflections (sharing exactly the two
     endpoints of each reflected edge with all prior polygons) and then selects $(r - 2)$ rotation
     angles in $(0, 2\pi)$ avoiding the finite set of vertex-collision angles.

## Source & Attribution

- **Title**: *A problem of Erd\H{o}s about rich distances*
- **Author(s)**: Krishnendu Bhowmick
- **Copyright**: Copyright © 2024 Krishnendu Bhowmick (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.01174 (`arXiv:2407.01174v3`, `arXiv:2407.01174v3`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical claims proved in the paper are formalized on canonical Euclidean planar point sets
`Finset (EuclideanSpace ℝ (Fin 2))` and regular polygons (`Polygon.regular`, `Polygon.IsRegular`)
under standard Lean axioms:

1. **Pairwise distance multiplicities (`Defs.lean`)**: unordered distance-`d` pairs `distPairs`,
   distance multiplicity `distMultiplicity`, rich-distance configurations `HasRichDistances`,
   isometry invariance, union overlap bounds, $\binom{|S|}{2}$ multiplicity summation bounds, and
   compatibility bridges to `Set.distances` and `SimpleGraph.unitDistCount`.
2. **Regular $m$-gon chord multiplicities (`RegularPolygon.lean`)**:
   `claim_regular_mgon` and `claim_regular_mgon_canonical` prove that in any nondegenerate regular
   $m$-gon ($m \ge 3$), the $\lfloor (m - 1) / 2 \rfloor$ chord/side step distances are pairwise
   distinct positive real numbers and each occurs with exact multiplicity $m$.
3. **Erdős's rich-distance problem & Theorem 1.1 (`TheoremOne.lean`)**: `theorem_rich_distance` constructs for every $n \in \mathbb{N}$ a planar
   $n$-point set in which $\lfloor n / 4 \rfloor$ distinct distances each occur at least $n + 1$
   times (via vertex-reflected regular $(m + 1)$-gons for $n = 2m + 1$ and edge-reflected regular
   $(m + 1)$-gons for $n = 2m$, with explicit checks matching Figures 1–3 for $n = 9, 10, 11$), and
   `erdos_rich_distance_problem` deduces an affirmative answer to Erdős's 1997 question.
4. **Non-overlapping reflection chains & Theorem 1.2 (`ReflectionChain.lean`, `TheoremTwo.lean`)**: `exists_reflection_polygon_chain` constructs collision-free edge
   reflection chains of regular $(k + 2)$-gons across all parities ($p = 3$, even $p \ge 4$, and
   odd $p \ge 5$), and `theorem_rich_distance_generalized` combines them with collision-avoiding
   rotations around a shared vertex to construct, for every $m \ge 1$ and $n \in \mathbb{N}$, a
   planar $n$-point set in which at least $\lfloor n / (2(m + 1)) \rfloor$ distinct distances occur
   at least $n + m$ times (together with an explicit 8-point verification matching Figure 4 for
   $m = 3, n = 8$).

Section 4 (*Further Research*) of `arXiv:2407.01174v3` consists solely of expository open problems
from the literature (Erdős's distinct distance problem, the Erdős–Pach multiplicity question, and
Erdős's unit distance problem) that are neither proved nor assumed by the paper's results. See
`## Formalization Notes` for formalization notes on the domain hypothesis $m \ge 1$ in Theorem 1.2.
