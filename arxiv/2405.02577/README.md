# Formalization of *"A combinatorial problem related to the classical probability"*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the staged LaTeX source
`A_combinatorial_problem_related_to_the_classical_probability.tex`
([arXiv:2405.02577v1](https://arxiv.org/abs/2405.02577v1), submitted `2024-05-04`; published in
*Discrete Mathematics* 347 (2024) 114067, DOI `10.1016/j.disc.2024.114067`).

### 1. Theorem 2.3 (label `thm2.3`): Missing incomplete-block hypothesis $k < v$

- **Source location**: `A_combinatorial_problem_related_to_the_classical_probability.tex`, Section 1 (line 110) and Section 2, Theorem 2.3 (label `thm2.3`, lines 169–189).
- **Note**: Section 1 defines a $2$-$(v, k, \lambda)$ design as a set of $v$ points together with a set system of $k$-element subsets such that every pair of points occurs in $\lambda$ blocks (which permits complete blocks $k = v$). Theorem 2.3 states that if there exists a $2$-$(v, k, \lambda)$ design with $\frac{\lambda(v-1)^2}{(k-1)^2} = n$ for a positive integer $n$, then $g(n) \ge v + 1$.
  When $k = v \ge 2$ and $\mathcal{B} = \{V\}$ (so $\lambda = 1$, $r = 1$, $b = 1$, and $n = \frac{1 \cdot (v-1)^2}{(v-1)^2} = 1$), the dual sets $A_i = \{j \mid p_i \in B_j\}$ in the proof all coincide with $\{1\} = \Omega$, yielding a family $\{A_1, \dots, A_v, \Omega\}$ of cardinality $1$ rather than $v + 1$, and indeed $g(1) = 1 < v + 1$.
- **Compiling Lean counterexample**: `Papers.arxiv_2405_02577.ProbabilityTheory.exists_isBIBD_complete_counterexample` in `Papers/arxiv_2405_02577/DesignsAndGraphs.lean` exhibits `V = Fin 2` and `B = (Finset.univ : Finset (Fin 2)).powersetCard 2`, proving `B.IsBIBD 2 2 1` and `((1 : ℚ) * ((2 : ℚ) - 1) ^ 2) / (((2 : ℚ) - 1) ^ 2) = (1 : ℕ)` while `maxIntersectingIndepCount 1 < 2 + 1`.
- **Formalized statement**: Adding the standard incomplete-block assumption $k < v$ ensures $r > \lambda > 0$, $n > r$, and pairwise distinctness of $A_1, \dots, A_v, \Omega$; formalized in `Papers.arxiv_2405_02577.ProbabilityTheory.maxIntersectingIndepCount_ge_add_one_of_isBIBD` and `Papers.arxiv_2405_02577.ProbabilityTheory.maxIntersectingIndepCount_ge_add_one_of_blockIncidenceIsBIBD`.

### 2. Section 3 (Hadamard generalized Johnson clique number) and Theorem 2.1 proof: Omission of $4 \mid n$ for sporadic Hadamard orders $n \in \{1, 2\}$

- **Source location**: `A_combinatorial_problem_related_to_the_classical_probability.tex`, Section 2 (Hadamard matrix definition on line 115; proof of Theorem 2.1 on lines 153–159) and Section 3 (lines 209–214).
- **Note**: Section 2 defines a Hadamard matrix of order $n$ as an $n \times n$ matrix with entries in $\{1, -1\}$ satisfying $HH^\top = n I_n$. Under this definition, Hadamard matrices exist at $n = 1$ and $n = 2$ (as well as orders divisible by $4$).
  - In Section 3 (lines 209–214), the paper claims $\omega(n, n/2, n/4) = n - 1$ whenever a Hadamard matrix of order $n$ exists, by citing the construction of $n - 1$ subsets $C_i$ with $|C_i| = n/2$ and $|C_i \cap C_j| = n/4$ from the proof of Theorem 2.1 and applying Proposition 3.1 (which requires positive integers $n > r > s$). At $n = 1$ and $n = 2$, $n/4$ is not an integer (and even under floor division `n / 2`, `n / 4`, $\omega(1, 0, 0) = 1 \ne 0$ and $\omega(2, 1, 0) = 2 \ne 1$).
  - Similarly, in the proof of Theorem 2.1 (lines 153–159), the symmetric $2$-$(n-1, n/2-1, n/4-1)$ design reduction requires $n \ge 8$ (and $4 \mid n$, since $\lambda = n/4 - 1 = 0$ at $n = 4$ and $n/4 - 1 < 0$ at $n \in \{1, 2\}$), though the statement of Theorem 2.1 itself ($g(n) \le n$ with equality for Hadamard orders) holds unconditionally for every positive integer $n$, including $n = 1, 2, 4$.
- **Compiling Lean verification**: `Papers.arxiv_2405_02577.SimpleGraph.not_four_dvd_hadamardOne_and_hadamardTwo` and `Papers.arxiv_2405_02577.SimpleGraph.cliqueNum_generalizedJohnsonGraph_ne_hadamardOne_and_hadamardTwo` in `Papers/arxiv_2405_02577/DesignsAndGraphs.lean` prove that `Matrix.hadamardOne` (order $1$) and `Matrix.hadamardTwo` (order $2$) both satisfy `Matrix.IsHadamard` while `¬ 4 ∣ 1` and `¬ 4 ∣ 2`, and that `(generalizedJohnsonGraph (Fin n) (n / 2) (n / 4)).cliqueNum ≠ n - 1` at `n = 1` and `n = 2`.
- **Amended theorems**: `Papers.arxiv_2405_02577.ProbabilityTheory.maxIntersectingIndepCount_eq_of_isHadamard` proves Theorem 2.1 for all $n > 0$ (handling $n = 1$, $n = 2$, and $4 \mid n$), and `Papers.arxiv_2405_02577.SimpleGraph.cliqueNum_generalizedJohnsonGraph_of_isHadamard` formalizes $\omega(n, n/2, n/4) = n - 1$ under the explicit hypothesis `h4 : 4 ∣ n`.

## Source & Attribution

- **Title**: *A combinatorial problem related to the classical probability*
- **Author**: Jiang Zhou (College of Mathematical Sciences, Harbin Engineering University)
- **Copyright**: Copyright © 2024 Jiang Zhou (retained under CC BY 4.0)
- **Source**: [arXiv:2405.02577v1](https://arxiv.org/abs/2405.02577v1) (`https://arxiv.org/abs/2405.02577v1`, staged LaTeX source `A_combinatorial_problem_related_to_the_classical_probability.tex`, submitted `2024-05-04`); published in *Discrete Mathematics* 347 (2024) 114067 ([DOI: 10.1016/j.disc.2024.114067](https://doi.org/10.1016/j.disc.2024.114067))
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work is provided as-is and without warranties as described in Section 5 of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 formalization (`Papers/arxiv_2405_02577.lean`, `Papers/arxiv_2405_02577/*.lean`, and `Papers/arxiv_2405_02577/README.md`) is an AI-generated adaptation translated and formalized from the source paper. No endorsement by or affiliation with the original author or publisher is implied.

## Mathematical Scope

This formalization covers all definitions, theorems, examples, and propositions in Sections 1–3 of `A_combinatorial_problem_related_to_the_classical_probability.tex` before `\end{document}`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

- **Classical probability & extremal counts**: The uniform probability measure on `Fin n` is modeled via `ProbabilityTheory.uniformOn Set.univ`, with explicit equivalences between `ProbabilityTheory.IndepSet`, the real-valued condition `(1.2)`, and `n * #(A ∩ B) = #A * #B`.
- **Hadamard upper bounds & equality**: Theorems 2.1 and 2.2 (`g(n) ≤ n`, `f(n) ≤ n + 1`, and equality for Hadamard orders `n`) are proved unconditionally for all positive integers `n` (handling `n = 1`, `n = 2`, and all `4 ∣ n` via row/column normalization of integer Hadamard matrices `Matrix.IsHadamard`).
- **Two formalization notes (`## Formalization Notes`)**: Theorem 2.3 (label `thm2.3`) requires the incomplete-block assumption `k < v`, and Section 3's generalized Johnson clique evaluation $\omega(n, n/2, n/4) = n - 1$ requires `4 ∣ n` (excluding the sporadic Hadamard orders $n = 1, 2$); compiling counterexamples and amended statements are included.
- **Conjectural Hadamard characterization**: The closing conjecture `g(n) = n` for positive `n` divisible by `4` is proved conditionally on the open Hadamard conjecture `Matrix.HadamardConjecture`, alongside unconditional proofs for all powers of two `n = 2^k`.

## Section-to-Module Mapping

| Paper Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §1: Classical probability `(1.1)`–`(1.2)`, `f(n)`, `g(n)`, `f(n) = g(n) + 1` | [Basic.lean](Papers/arxiv_2405_02577/Basic.lean) | `Papers.arxiv_2405_02577.ProbabilityTheory.classicalMeasure`, `Papers.arxiv_2405_02577.ProbabilityTheory.indepSet_classicalMeasure_iff`, `Papers.arxiv_2405_02577.ProbabilityTheory.IsPairwiseIndepEvents`, `Papers.arxiv_2405_02577.ProbabilityTheory.IsIntersectingIndepFamily`, `Papers.arxiv_2405_02577.ProbabilityTheory.maxPairwiseIndepCount`, `Papers.arxiv_2405_02577.ProbabilityTheory.maxIntersectingIndepCount`, `Papers.arxiv_2405_02577.ProbabilityTheory.maxPairwiseIndepCount_eq_maxIntersectingIndepCount_add_one` |
| §2: Theorem 2.1 (label `thm3.1`) | [HadamardBound.lean](Papers/arxiv_2405_02577/HadamardBound.lean) | `Papers.arxiv_2405_02577.ProbabilityTheory.eventIncidenceMatrix`, `Papers.arxiv_2405_02577.ProbabilityTheory.transpose_mul_eventIncidenceMatrix`, `Papers.arxiv_2405_02577.ProbabilityTheory.posDef_transpose_mul_eventIncidenceMatrix`, `Papers.arxiv_2405_02577.ProbabilityTheory.maxIntersectingIndepCount_le_and_eq_of_isHadamard` |
| §2: Theorem 2.2 (label `thm2.2`) | [HadamardBound.lean](Papers/arxiv_2405_02577/HadamardBound.lean) | `Papers.arxiv_2405_02577.ProbabilityTheory.maxPairwiseIndepCount_le_and_eq_of_isHadamard` |
| §2: Theorem 2.3 (label `thm2.3`, repaired with `k < v`) | [DesignsAndGraphs.lean](Papers/arxiv_2405_02577/DesignsAndGraphs.lean) | `Papers.arxiv_2405_02577.ProbabilityTheory.maxIntersectingIndepCount_ge_add_one_of_isBIBD`, `Papers.arxiv_2405_02577.ProbabilityTheory.maxIntersectingIndepCount_ge_add_one_of_blockIncidenceIsBIBD`, `Papers.arxiv_2405_02577.ProbabilityTheory.exists_isBIBD_complete_counterexample` |
| §2: Example 2.4 (projective planes) | [DesignsAndGraphs.lean](Papers/arxiv_2405_02577/DesignsAndGraphs.lean) | `Papers.arxiv_2405_02577.ProbabilityTheory.maxIntersectingIndepCount_projectiveDesign_bounds`, `Papers.arxiv_2405_02577.ProbabilityTheory.maxIntersectingIndepCount_existsFiniteProjectivePlane_bounds`, `Papers.arxiv_2405_02577.ProbabilityTheory.maxIntersectingIndepCount_prime_pow_projective_bounds` |
| §3: Power set graph `G(Ω)` and maximum cliques | [DesignsAndGraphs.lean](Papers/arxiv_2405_02577/DesignsAndGraphs.lean) | `Papers.arxiv_2405_02577.SimpleGraph.powerSetGraph`, `Papers.arxiv_2405_02577.SimpleGraph.isClique_powerSetGraph_iff`, `Papers.arxiv_2405_02577.SimpleGraph.cliqueNum_powerSetGraph_eq`, `Papers.arxiv_2405_02577.SimpleGraph.empty_mem_of_isMaximumClique_powerSetGraph`, `Papers.arxiv_2405_02577.SimpleGraph.univ_mem_of_isMaximumClique_powerSetGraph` |
| §3: Proposition 3.1 (label `pro3.1`) & Hadamard evaluation | [DesignsAndGraphs.lean](Papers/arxiv_2405_02577/DesignsAndGraphs.lean) | `Papers.arxiv_2405_02577.SimpleGraph.generalizedJohnsonGraphEmbedPowerSetGraph`, `Papers.arxiv_2405_02577.SimpleGraph.maxPairwiseIndepCount_ge_cliqueNum_generalizedJohnsonGraph_add_two`, `Papers.arxiv_2405_02577.SimpleGraph.cliqueNum_generalizedJohnsonGraph_of_isHadamard`, `Papers.arxiv_2405_02577.SimpleGraph.not_four_dvd_hadamardOne_and_hadamardTwo`, `Papers.arxiv_2405_02577.SimpleGraph.cliqueNum_generalizedJohnsonGraph_ne_hadamardOne_and_hadamardTwo` |
| §3: Prime `n` (`g(n) = 2`) | [Basic.lean](Papers/arxiv_2405_02577/Basic.lean) | `Papers.arxiv_2405_02577.ProbabilityTheory.maxIntersectingIndepCount_of_prime`, `Papers.arxiv_2405_02577.ProbabilityTheory.maxPairwiseIndepCount_of_prime` |
| §3: Closing Hadamard conjecture | [DesignsAndGraphs.lean](Papers/arxiv_2405_02577/DesignsAndGraphs.lean) | `Papers.arxiv_2405_02577.ProbabilityTheory.maxIntersectingIndepCount_eq_of_four_dvd_of_hadamardConjecture`, `Papers.arxiv_2405_02577.ProbabilityTheory.maxIntersectingIndepCount_pow_two` |
