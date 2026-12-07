# Report on the 12th Annual USA Junior Mathematical Olympiad (`arXiv:2406.11094v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Report on the 12th Annual USA Junior Mathematical Olympiad*
- **Author(s)**: Bela Bajnok, Evan Chen
- **Copyright**: Copyright © 2024 Bela Bajnok, Evan Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.11094 (`arXiv:2406.11094v1`); College Journal of Mathematics, v. 53, no. 1, 2022, pp.13-20
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a complete Lean 4 formalization of all six competition problems, official solutions, and remarks from Béla Bajnok and Evan Chen, *Report on the 12th Annual USA Junior Mathematical Olympiad* (`arXiv:2406.11094v1`, compiled source `JMO_CMJ_09_10.tex` and accompanying geometric diagrams).

All definitions, intermediate lemmas, constructions, and main theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

## Module & Theorem Map

| Module | Source Reference | Summary & Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2406_11094.lean` | Lines 58–322 | Root module re-exporting `Problem1` through `Problem6`. |
| `Papers/arxiv_2406_11094/Problem1.lean` | Problem 1 (lines 58–76) | Strong-induction proof using Pythagorean triples $(u^2-v^2)^2 + (2uv)^2 = (u^2+v^2)^2$ that $f \equiv 1$ is the unique function $f : \mathbb{N}^+ \to \mathbb{N}^+$ satisfying $f(a^2+b^2)=f(a)f(b)$ and $f(a^2)=f(a)^2$ (`problem1_iff`, `problem1_nat_iff`). |
| `Papers/arxiv_2406_11094/Problem2.lean` | Problem 2 (lines 82–107, `fig-mo1-jmo2.pdf`) | Outward rectangles $BCC_1B_2$, $CAA_1C_2$, $ABB_1A_2$ on an acute triangle $ABC$ with $\angle BC_1C + \angle CA_1A + \angle AB_1B = \pi$: concurrency of $B_1C_2$, $C_1A_2$, $A_1B_2$ at the common point of the three circumcircles (`altitudeFootA_mem_and_unique`, `outward_rectangles_lines_concurrent`, `outward_rectangles_nonvacuous`). |
| `Papers/arxiv_2406_11094/Problem3.lean` | Problem 3 & Remark (lines 113–172, `fig-jmo3*.pdf`) | Packing $n$ interior-disjoint inverted unit equilateral triangles inside an upright equilateral triangle of side $L > 0$: upper bound $n \le \frac{2}{3} L^2$ via inscribed regular hexagons of side $1/2$ (`problem3_upper_bound`) and asymptotic sharpness $n \ge (\frac{2}{3} - \varepsilon) L^2$ via honeycomb tessellation (`problem3_sharpness`). |
| `Papers/arxiv_2406_11094/Problem4.lean` | Problem 4 (lines 177–223, `fig-jmo4-bbox.pdf`) | Minimum number of unit lattice moves for three pins from the origin to form a triangle of area $2021$ is $128$, via the bounding-box inequality $\mathrm{Area}(\triangle ABC) \le \frac{1}{2}\ell w$ and witness $A=(-3,-18), B=(61,0), C=(0,46)$ (`planeTriangleArea_le_half_bbox`, `achievable_128`, `lower_bound_128`, `problem4_isLeast`). |
| `Papers/arxiv_2406_11094/Problem5.lean` | Problem 5 (lines 226–254) | Classification of finite sets $S \subset \mathbb{N}^+$ where every $(s, d)$ with $s \in S$ and $d \mid s$ has a unique $t \in S$ with $\gcd(s, t) = d$: $|S| = 0$ or $|S| = 2^k$ (`gcdWitnessSet`, `squarefree_of_mem_isValidGcdSet`, `problem5_iff`, `problem5_pnat_iff`). |
| `Papers/arxiv_2406_11094/Problem6.lean` | Problem 6 (lines 268–322) | Uniqueness of the positive real solution $a_{2i-1} = 1$, $a_{2i} = 2$ to the $2n$-variable cyclic system ($n \ge 4$), formalizing both the HM–AM / QM–AM proof (`problem6_first_solution`) and the extremal $\min$/$\max$ proof (`problem6_second_solution`, `problem6_iff`, `problem6_nat_iff`). |
