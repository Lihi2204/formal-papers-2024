# A Modified Proximal Contraction Principle with Applications to Variational Inequality Problems (`arXiv:2405.02635v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Aftab Alam, *A modified proximal contraction principle with applications to variational inequality problems* (`arXiv:2405.02635`, version `arXiv:2405.02635v1`, dated `2024-05-04`).

## Formalization Notes

Notes on Aftab Alam, *A modified proximal contraction principle with applications to variational inequality problems* (`arXiv:2405.02635`, version `arXiv:2405.02635v1`, dated `2024-05-04`, `main.tex`).

### 1. Typographical Domain $y \in A$ in the Preliminary Display of $B_0$

- **Source location**: Section 2 (*Preliminaries*, `main.tex`, line 79), together with the symmetry and nonemptiness assertions at lines 82–83 and Remark 3 at lines 106–107.
- **Note**: Line 79 writes
  $$B_0 := \{y \in A : d(x, y) = d(A, B),\; \text{for some } x \in A\},$$
  with a typographical $y \in A$ in place of $y \in B$. Under the literal formula $y \in A$, on $X = \mathbb{R}$ with non-degenerate compact intervals $A = [0, 1]$ and $B = [3, 4]$ (where $A$ is compact, $B$ is approximatively compact with respect to $A$, $d(A, B) = 2$, and $A_0 = \{1\}$ is nonempty), every pair $x, y \in A$ satisfies $|x - y| \le 1 < 2$, so the literal set is empty, contradicting both the equivalence "$A_0$ is nonempty if and only if $B_0$ is nonempty" (line 83) and Remark 3 (lines 106–107).
- **Lean counterexample**: `Papers.arxiv_2405_02635.errata_literalB0_empty_Icc` (for `Papers.arxiv_2405_02635.literalB0`) in `Papers/arxiv_2405_02635/Defs.lean`.
- **Amended formalization**: Replacing $y \in A$ by $y \in B$ yields the standard dual proximal subset `Metric.proximalSubset B A` ($\{y \in B \mid \exists x \in A,\, d(x, y) = d(A, B)\}$ via `Metric.mem_proximalSubset_symm_iff`), under which lines 82–83 (`Metric.exists_mem_proximalSubset_of_mem`, `Metric.proximalSubset_nonempty_iff`), Remark 3 (`Metric.IsCompact.proximalSubset_nonempty_of_isApproximativelyCompactWRT`), Theorem 1, and Theorem 2 all hold as stated.

### 2. Domain Typo in Definition 7 (Proximal Continuity)

- **Source location**: Section 3 (*Main Results*, Definition 7, `main.tex`, line 170).
- **Note**: After defining proximal continuity of $T : A \to B$ at a point $x \in A$, line 170 states that "$T$ is called proximally continuous if it is proximally continuous at each point of $X$", a minor domain typo for "each point of $A$".
- **Formalization**: `Papers.arxiv_2405_02635.IsProximallyContinuous` in `Papers/arxiv_2405_02635/Defs.lean` quantifies over `a : A`, matching the domain of $T$ and the use of proximal continuity in Theorem 2.

## Source & Attribution

- **Title**: *A modified proximal contraction principle with applications to variational inequality problems*
- **Author(s)**: Aftab Alam
- **Copyright**: Copyright © 2024 Aftab Alam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.02635 (`arXiv:2405.02635`, version `arXiv:2405.02635v1`, submitted `2024-05-04`); `arXiv math.FA (2024)`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2405_02635.lean` and `Papers/arxiv_2405_02635/*.lean`) and companion `README.md` form an AI-generated mathematical formalization adapted from `main.tex`. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope & Foundational Assumptions

- **Axioms**: Every definition, lemma, proposition, and theorem is formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no external megatheorems or unproved hypotheses.
- **Canonical Carriers**: Metric separation, point-to-set distance, classical best proximity points, proximal contractions, and approximative compactness are stated over `Metric.infDist`, `ContractingWith`, `Metric.setInfDist`, and `PaperLib.Topology.FixedPoint.BestProximity` (`Metric.proximalSubset`, `Metric.IsBestProximityPoint`, `Metric.IsProximalContraction`, `Metric.IsApproximativelyCompactWRT`). Section 4 is stated over arbitrary real Hilbert spaces (`[NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]`) using `GameTheory.hilbertProjection` and `GameTheory.IsVariationalInequalitySol` from `PaperLib.Optimization.GameTheory.VariationalInequality`.
- **Preliminaries $B_0$ Notation Note**: In `main.tex:79`, the display for $B_0$ prints $y \in A$ in place of $y \in B$; the formalization uses the intended dual proximal subset `Metric.proximalSubset B A` and records a non-degenerate counterexample to the literal formula in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section | `main.tex` | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Umbrella export | Entire paper | `Papers.arxiv_2405_02635` | Re-exports `Defs`, `MainTheorem`, `VariationalInequality` |
| §2 Preliminaries ($d(A, B)$, $d(x, B)$, $A_0, B_0$, Definitions 1–3, Remarks 1–3, Theorem 1) | Lines 72–121 | `PaperLib.Topology.FixedPoint.BestProximity`, `Papers.arxiv_2405_02635.Defs`, `Papers.arxiv_2405_02635.MainTheorem` | `Metric.proximalSubset`, `Metric.IsBestProximityPoint`, `Metric.IsProximalContraction`, `Metric.isProximalContraction_discontinuousProximalMap`, `Metric.not_continuous_discontinuousProximalMap`, `Metric.IsApproximativelyCompactWRT`, `Metric.IsCompact.proximalSubset_nonempty_of_isApproximativelyCompactWRT`, `Metric.IsProximalContraction.existsUnique_isBestProximityPoint_of_isApproximativelyCompactWRT`, `Papers.arxiv_2405_02635.isProximalContraction_univ_iff_exists_contractingWith`, `Papers.arxiv_2405_02635.errata_literalB0_empty_Icc`, `Papers.arxiv_2405_02635.basha_bestProximityPoint_of_main_theorem` |
| §3 Main Results (Definitions 4–7, Remark 4, Proposition 1, Eq. (1)) | Lines 124–173 | `Papers.arxiv_2405_02635.Defs` | `Papers.arxiv_2405_02635.IsProximalSeq`, `Papers.arxiv_2405_02635.isProximalSeq_univ_iff_iterate`, `Papers.arxiv_2405_02635.IsProximallyComplete`, `Papers.arxiv_2405_02635.isProximallyComplete_of_isComplete`, `Papers.arxiv_2405_02635.IsProximallyClosed`, `Papers.arxiv_2405_02635.isProximallyClosed_of_isClosed`, `Papers.arxiv_2405_02635.isProximallyClosed_proximalSubset_of_isApproximativelyCompactWRT`, `Papers.arxiv_2405_02635.IsProximallyContinuousAt`, `Papers.arxiv_2405_02635.IsProximallyContinuous`, `Papers.arxiv_2405_02635.isProximallyContinuous_of_continuous` |
| §3 Main Results (Theorem 2, Remark 5, 2D non-closed witness) | Lines 174–261 | `Papers.arxiv_2405_02635.MainTheorem` | `Papers.arxiv_2405_02635.existsUnique_proximalSeq`, `Papers.arxiv_2405_02635.dist_succ_le_pow_mul_of_isProximalContractionWith`, `Papers.arxiv_2405_02635.dist_le_div_one_sub_of_isProximalContractionWith`, `Papers.arxiv_2405_02635.cauchySeq_of_isProximalSeq`, `Papers.arxiv_2405_02635.existsUnique_bestProximityPoint_of_proximallyComplete`, `Papers.arxiv_2405_02635.banach_contraction_of_main_theorem`, `Papers.arxiv_2405_02635.mainTheorem_witness_euclideanPlane` |
| §4 Variational Inequality Application (Eq. (7), Proposition 2, Lemma 1, Theorem 3, 2D witness) | Lines 263–288 | `Papers.arxiv_2405_02635.VariationalInequality` | `Papers.arxiv_2405_02635.existsUnique_nearestPoint_hilbertProjection`, `Papers.arxiv_2405_02635.mem_and_inner_sub_nonneg_iff_eq_hilbertProjection`, `Papers.arxiv_2405_02635.inner_sub_nonneg_iff_eq_hilbertProjection`, `Papers.arxiv_2405_02635.isVariationalInequalitySol_iff_eq_hilbertProjection`, `Papers.arxiv_2405_02635.projForwardMap`, `Papers.arxiv_2405_02635.viRecursiveSeq`, `Papers.arxiv_2405_02635.existsUnique_isVariationalInequalitySol_of_isProximalContraction`, `Papers.arxiv_2405_02635.variationalInequality_witness_closedBall_fin2` |
