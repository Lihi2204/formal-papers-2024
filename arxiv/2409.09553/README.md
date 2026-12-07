# The Number of Real Zeros of Polynomials with Constrained Coefficients

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of:

> Tamás Erdélyi,
> *The number of real zeros of polynomials with constrained coefficients*,
> `arXiv:2409.09553` (staged LaTeX source in `main.tex`).

## Formalization Notes

No mathematical errors or substantive omissions affect the compiled manuscript (`main.tex`, `arXiv:2409.09553`). Two benign formalization normalizations are recorded below:

- **Lemma 4.1 (`Papers.arxiv_2409_09553.lemma_4_1`, `main.tex` lines 132–140):** The source statement contains minor typographical slips in the shifted Jensen formula, writing $f(z) = \sum_{j=h}^{m} a_j (z - z_0)^j$, $|z_j|$ in the sum $\sum_{j=1}^{m} \log(R / |z_j|)$, and $f(R e^{i\theta})$ in the boundary integral (while applying the standard shifted formula with $\sum_{j=h}^{\infty}$, $|z_j - z_0|$, and $f(z_0 + R e^{i\theta})$ throughout Section 4, e.g. Lemmas 4.4, 4.5, 4.8, and 4.9). `lemma_4_1` formalizes the standard shifted Jensen formula for a function `f` analytic on `Metric.closedBall z₀ R` (`0 < R`) with `a_h ≠ 0`, using `‖u - z₀‖` and `Real.circleAverage (fun z ↦ Real.log ‖f z‖) z₀ R`.
- **Lemma 4.2 (`Papers.arxiv_2409_09553.lemma_4_2`, `main.tex` lines 69–70 and 144–147):** Section 2 (`main.tex` line 69) defines $\|f\|_I := \sup_{x \in I} |f(x)|$ for a *continuous* function on $I$. Because `Complex.IsDiskGrowth 1 f` ($\mathcal{S}_1$) only requires analyticity on the open unit disk `Metric.ball 0 1`, `lemma_4_2` states explicitly the Section 2 continuity hypothesis `ContinuousOn (fun x : ℝ ↦ f x) (Set.Icc (1 - b) 1)` (relevant at the endpoint `x = 1`) so that `Real.sSup` on `[1 - b, 1]` is bounded above and non-degenerate.

## Source & Attribution

- **Title**: *The number of real zeros of polynomials with constrained coefficients*
- **Author(s)**: Tamás Erdélyi
- **Copyright**: Copyright © 2024 Tamás Erdélyi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.09553 (`arXiv:2409.09553v5`); arXiv math.CA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, and main theorems in the compiled manuscript
(Sections 1–5 of `main.tex`: equation (1.1), Section 2 notation,
Lemmas 4.1–4.11, and Theorems 3.1–3.3) are formalized unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms. In
particular, the Borwein–Erdélyi–Kós radial interval lower bound (`Lemma 4.2`), the tangent-subdisk
circle average bound (`Lemma 4.7`), and the geometric covering argument for polygons inscribed in
the unit circle (`Theorem 3.3`) are proved completely from first principles.

## Shared PaperLib Foundations

Reusable complex-analytic foundations used by this formalization live in:

- `PaperLib.Analysis.Complex.DiskGrowth.Defs` (disk growth classes $\mathcal{S}_M$, scaling,
  radial dilation invariance, and polynomial membership)
- `PaperLib.Analysis.Complex.DiskGrowth.ConformalMajorant` (unit-disk Möbius automorphisms,
  Joukowsky annulus three-circles interpolation, the right half-disk slit conformal map, zero-free
  concentric circles, and Poisson–Jensen harmonic majorants)
- `PaperLib.Analysis.Complex.DiskGrowth.RadialLowerBound` (the Borwein–Erdélyi–Kós radial
  interval lower bound on $[1 - b, 1 - b / 2]$ and $[1 - b, 1]$ for functions in $\mathcal{S}_1$,
  its rescaled form for $\mathcal{S}_M$, and decay-rate witnesses)
- `PaperLib.Analysis.Complex.DiskGrowth.TangentCircleAverage` (chord-distance bounds for
  internally tangent circles and explicit circle-average bounds for $\log |f|$ on internally
  tangent subdisks)

## Module Overview

Entry point: `Papers.arxiv_2409_09553` (`Papers/arxiv_2409_09553.lean`).

| Module | Paper Section | Key Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2409_09553/Defs.lean` | Sections 1–2 | Constrained polynomial predicate `IsConstrainedPoly` for equation (1.1), zero-counting functions `zeroCountIn` and `realZeroCountIn` (with algebraic multiplicity), symmetry under $z \mapsto -z$ and unit-circle rotations, pointwise modulus bounds, and Jensen's inequality disk bound `zeroCountIn_closedBall_le_of_bound`. |
| `Papers/arxiv_2409_09553/JensenFormula.lean` | Section 4 | Shifted Jensen formula for analytic functions (`lemma_4_1`), nonzero complex polynomials (`lemma_4_1_polynomial`), and the circle-average zero-count lower bound `zeroCountIn_closedBall_mul_log_div_le_circleAverage`. |
| `Papers/arxiv_2409_09553/RadialCore.lean` | Section 4 | Borwein–Erdélyi–Kós radial interval lower bounds on $[1 - b, 1]$ for $\mathcal{S}_1$ (`lemma_4_2`) and on $[1 - 5a/4, 1 - a]$ for constrained polynomials (`lemma_4_3`). |
| `Papers/arxiv_2409_09553/RadialBounds.lean` | Section 4 | Real-interval and central-disk zero-count bounds on $J_{n,M}$, $I_a$, and `Metric.closedBall 0 (1 / 4)` (`lemma_4_4`, `lemma_4_5`, `lemma_4_6`), together with auxiliary logarithmic, supremum-witness, and modulus bounds. |
| `Papers/arxiv_2409_09553/TangentCore.lean` | Section 4 | Tangent-circle average upper bound (`lemma_4_7`, `lemma_4_7_circleAverage`) and lower- and upper-semicircle chord-distance bounds (`lemma_4_10`, `lemma_4_11`). |
| `Papers/arxiv_2409_09553/TangentBounds.lean` | Section 4 | Boundary-disk zero-count bound $O(n^{1/2} + nr)$ at any unit-circle center `u` (`lemma_4_8`) and internally tangent subdisk zero-count bound (`lemma_4_9`). |
| `Papers/arxiv_2409_09553/ZeroBounds.lean` | Sections 3 & 5 | Main real-zero bounds `theorem_3_2` ($O((1 + \log M)/a)$ on $[-1 + a, 1 - a]$) and `theorem_3_1` ($O(\sqrt{n(1 + \log M)})$ on $[-1, 1]$). |
| `Papers/arxiv_2409_09553/PolygonTriangulation.lean` | Section 5 | Carathéodory triangulation of polygonal convex hulls into origin-anchored triangles (`mem_convexHull_triple_iff`, `mem_convexHull_zero_pair_iff`, `convexHull_finset_subset_zero_pairs`). |
| `Papers/arxiv_2409_09553/SectorCover.lean` | Section 5 | Bisection and rotational covering of unit-circle-vertex origin triangles by symmetric sector triangles (`exists_sector_cover`). |
| `Papers/arxiv_2409_09553/SectorBalls.lean` | Section 5 | Explicit four-disk covering of fundamental sector triangles for large `n` (`exists_sector_parameters`). |
| `Papers/arxiv_2409_09553/PolygonZeros.lean` | Sections 3 & 5 | Sector-triangle zero-count bound `sectorTriangle_zeroCount_le`, the $O(\sqrt{n})$ bound `theorem_3_3` (together with the open-interior corollary `theorem_3_3_interior`), and the joint-hypothesis non-vacuity witness `headline_hypotheses_nonvacuous_witness`. |

## Source Correspondence

| Compiled Source Item | Lean Declaration(s) |
|:--- |:--- |
| Section 1, equation (1.1) (line 64) | `Papers.arxiv_2409_09553.IsConstrainedPoly`, `Papers.arxiv_2409_09553.isConstrainedPoly_def`, `Papers.arxiv_2409_09553.isConstrainedPoly_iff` |
| Section 2, Notation (lines 69–77) | `Papers.arxiv_2409_09553.zeroCountIn`, `Papers.arxiv_2409_09553.realZeroCountIn`, `Complex.IsDiskGrowth` |
| Section 3, Theorem 3.1 (lines 87–90 & 355–359) | `Papers.arxiv_2409_09553.theorem_3_1` |
| Section 3, Theorem 3.2 (lines 96–99 & 341–353) | `Papers.arxiv_2409_09553.theorem_3_2` |
| Section 3, Theorem 3.3 (lines 122–126 & 361–373) | `Papers.arxiv_2409_09553.sectorTriangle_zeroCount_le`, `Papers.arxiv_2409_09553.theorem_3_3`, `Papers.arxiv_2409_09553.theorem_3_3_interior` |
| Section 4, Lemma 4.1 (lines 132–140) | `Papers.arxiv_2409_09553.lemma_4_1`, `Papers.arxiv_2409_09553.lemma_4_1_polynomial` |
| Section 4, Lemma 4.2 (lines 144–147) | `Papers.arxiv_2409_09553.lemma_4_2` |
| Section 4, Lemma 4.3 (lines 151–164) | `Papers.arxiv_2409_09553.lemma_4_3` |
| Section 4, Lemma 4.4 (lines 168–201) | `Papers.arxiv_2409_09553.lemma_4_4` |
| Section 4, Lemma 4.5 (lines 205–226) | `Papers.arxiv_2409_09553.lemma_4_5` |
| Section 4, Lemma 4.6 (lines 228–238) | `Papers.arxiv_2409_09553.lemma_4_6` |
| Section 4, Lemma 4.7 (lines 243–252) | `Papers.arxiv_2409_09553.lemma_4_7` |
| Section 4, Lemma 4.8 (lines 256–278) | `Papers.arxiv_2409_09553.lemma_4_8` |
| Section 4, Lemma 4.9 (lines 282–301) | `Papers.arxiv_2409_09553.lemma_4_9` |
| Section 4, Lemma 4.10 (lines 308–324) | `Papers.arxiv_2409_09553.lemma_4_10` |
| Section 4, Lemma 4.11 (lines 326–337) | `Papers.arxiv_2409_09553.lemma_4_11` |
