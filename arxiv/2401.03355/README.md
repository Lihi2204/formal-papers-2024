# Periodic Cohomology

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Wajid Mannan's paper *Periodic cohomology* (`arXiv:2401.03355v1`, *Homology, Homotopy and Applications*, Vol. 10 (2008), No. 2, pp. 135–137), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Periodic cohomology*
- **Author(s)**: Wajid Mannan
- **Copyright**: Copyright © 2023 Wajid Mannan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.03355 (`arXiv:2401.03355v1`); DOI: https://doi.org/10.4310/HHA.2008.v10.n2.a6; *Homology, Homotopy and Applications* Vol. 10 (2008), No. 2, pp. 135–137.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

All definitions, implications, and main theorems of `arXiv:2401.03355v1` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms:

1. **Cohomological Period & Period-Two Cyclicity (§2)**:
   - The three equivalent period conditions $\mathcal{C}_1(n)$, $\mathcal{C}_2(n)$, and $\mathcal{C}_3(n)$ for a finite group $G$ and integer $n > 0$ (`ConditionC1`, `ConditionC2`, `ConditionC3`, `IsCohomologicalPeriod`).
   - Dimension-shifting periodicity from a periodic projective resolution ($\mathcal{C}_2(n) \implies \mathcal{C}_1(n)$), iterated periodicity $\widehat{H}^{an+k}(G;\,\mathbb{Z}) \cong \widehat{H}^{bn+k}(G;\,\mathbb{Z})$, degree-$n$ and degree-$(-n)$ cyclic Tate cohomology ($\mathcal{C}_1(n) \implies \mathcal{C}_3(n)$), and integral homology $H_{n-1}(G;\,\mathbb{Z}) \cong \mathbb{Z}/|G|\mathbb{Z}$ for $n \ge 2$.
   - **Theorem 2.1** (`theorem_2_1`, `theorem_2_1_of_conditionC1`, `theorem_2_1_of_conditionC2`, `theorem_2_1_of_conditionC3`): any finite group $G$ having cohomological period $2$ is cyclic.
   - Explicit non-vacuity witness on $C_2 = \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ at period $2$ (`isCohomologicalPeriod_multiplicative_zmod_two`).
2. **Stably Free Resolutions over Finite Groups (§1 & §3)**:
   - **Proposition 3.1** (`proposition_3_1`, `proposition_3_1_of_rank_gt_one`): any finitely generated stably free $\mathbb{Z}[G]$-module of $\mathbb{Z}[G]$-rank greater than $1$ (equivalently $|G| < \mathrm{rk}_{\mathbb{Z}}(M)$) over a finite group $G$ is free over $\mathbb{Z}[G]$.
   - **Theorem A** (`theorem_A`): for any finite group $G$ and any finitely generated stably free resolution $\cdots \to S_2 \xrightarrow{d_1} S_1 \xrightarrow{d_0} S_0 \xrightarrow{\varepsilon} \mathbb{Z} \to 0$ over $\mathbb{Z}[G]$, both $S_1$ and $S_2$ are free $\mathbb{Z}[G]$-modules. (As noted at the end of §3 of the paper, $S_0$ itself need not be free, e.g. for $G = Q_{32}$.)

## Section-to-Module Mapping

| Paper Section | Source Items | Lean Module | Key Declarations |
| --- | --- | --- | --- |
| §1 Introduction | Theorem A statement | [`Papers/arxiv_2401_03355/StablyFreeResolutions.lean`](Papers/arxiv_2401_03355/StablyFreeResolutions.lean) | [`theorem_A`](Papers/arxiv_2401_03355/StablyFreeResolutions.lean) |
| §2 Cohomological Period | Conditions $\mathcal{C}_1(n)$, $\mathcal{C}_2(n)$, $\mathcal{C}_3(n)$, homology remark, Theorem 2.1 | [`Papers/arxiv_2401_03355/CohomologicalPeriod.lean`](Papers/arxiv_2401_03355/CohomologicalPeriod.lean) | [`ConditionC1`](Papers/arxiv_2401_03355/CohomologicalPeriod.lean), [`ConditionC2`](Papers/arxiv_2401_03355/CohomologicalPeriod.lean), [`ConditionC3`](Papers/arxiv_2401_03355/CohomologicalPeriod.lean), [`IsCohomologicalPeriod`](Papers/arxiv_2401_03355/CohomologicalPeriod.lean), [`conditionC2_implies_conditionC1`](Papers/arxiv_2401_03355/CohomologicalPeriod.lean), [`conditionC1_implies_conditionC3`](Papers/arxiv_2401_03355/CohomologicalPeriod.lean), [`conditionC1_groupHomology_pred`](Papers/arxiv_2401_03355/CohomologicalPeriod.lean), [`theorem_2_1`](Papers/arxiv_2401_03355/CohomologicalPeriod.lean) |
| §3 Stably Free Resolutions | Proposition 3.1, Proof of Theorem A | [`Papers/arxiv_2401_03355/StablyFreeResolutions.lean`](Papers/arxiv_2401_03355/StablyFreeResolutions.lean) | [`proposition_3_1`](Papers/arxiv_2401_03355/StablyFreeResolutions.lean), [`proposition_3_1_of_rank_gt_one`](Papers/arxiv_2401_03355/StablyFreeResolutions.lean), [`theorem_A`](Papers/arxiv_2401_03355/StablyFreeResolutions.lean) |

### Supporting Reusable Infrastructure (`PaperLib`)

- [`PaperLib/RingTheory/KrullSchmidt/StableRangeTwo.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/KrullSchmidt/StableRangeTwo.lean): stable range $2$ for $\mathbb{Z}$-finite rings and $\mathbb{Z}[G]$, cancellation for finitely generated stably free $\mathbb{Z}[G]$-modules of $\mathbb{Z}[G]$-rank $\ge 2$, and freeness over finite cyclic/abelian groups.
- [`PaperLib/RepresentationTheory/Homological/PeriodicCohomology.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RepresentationTheory/Homological/PeriodicCohomology.lean): Tate cohomology dimension shifting along periodic projective sequences and period-$2$ cyclicity via abelianization.
