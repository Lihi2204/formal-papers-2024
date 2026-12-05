# A Finiteness Condition for Complex Continued Fraction Algorithms (`arXiv:2406.18689v2`)

Lean 4 formalization of Charlene Kalle, Fanni M. Sélley, and Jörg M. Thuswaldner, *"A finiteness condition for complex continued fraction algorithms"*, *Proceedings of the American Mathematical Society* (2025), DOI `10.1090/proc/17380` (`arXiv:2406.18689v2`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Boundary behavior in Lemma 3.1 (Section 3, `arXiv:2406.18689v2`)**
   - **Note**: Lemma 3.1 states an equivalence between $\boldsymbol{\alpha} \in \mathcal{D}$ and convergence $z = [a_1, a_2, \dots]_{\boldsymbol{\alpha}}$ for every $z \in U_{\boldsymbol{\alpha}}$ satisfying $T_{\boldsymbol{\alpha}}^n(z) \neq 0$ for all $n \in \mathbb{N}$. Both implications fail at specific boundary points of $\mathcal{D}$:
     1. *(Forward implication at $\boldsymbol{\alpha} = (1 - \sqrt{3}/2, 1/2) \in \partial\mathcal{D}$)*: Although $\boldsymbol{\alpha} = (1 - \sqrt{3}/2, 1/2)$ lies in $\mathcal{D}$ (as $(1 - \sqrt{3}/2)^2 + (1/2)^2 = 2 - \sqrt{3} < 1$ and $(\sqrt{3}/2)^2 + (1/2)^2 = 1$), the point $z_0 = -\sqrt{3}/2 - i/2 \in U_{\boldsymbol{\alpha}}$ satisfies $z_0^{-1} = -\sqrt{3}/2 + i/2$ and $\lfloor z_0^{-1} \rfloor_{\boldsymbol{\alpha}} = i$, so $T_{\boldsymbol{\alpha}}(z_0) = z_0$. Hence $T_{\boldsymbol{\alpha}}^n(z_0) = z_0 \neq 0$ for every $n \in \mathbb{N}$ with constant digits $a_n = i$ ($n \ge 1$), while every third convergent denominator $q_{3k+2}(z_0)$ vanishes ($q_{3k+2}(z_0) = 0$) and neither the formal convergents $p_n/q_n$ nor the continued fraction truncations converge to $z_0$.
     2. *(Converse implication at $\boldsymbol{\alpha} = (3/5, 4/5) \notin \mathcal{D}$)*: The point $\boldsymbol{\alpha} = (3/5, 4/5)$ satisfies $(3/5)^2 + (4/5)^2 = 1$, so $\boldsymbol{\alpha} \notin \mathcal{D}$, yet $\|w\| \cdot \|T_{\boldsymbol{\alpha}}(w)\| \le 11/12 < 1$ holds uniformly for every $w \in U_{\boldsymbol{\alpha}}^*$, so $p_n/q_n \to z$ for every $z \in \mathbb{C}$ with non-terminating expansion.
   - **Formalization and counterexamples**:
     - Forward counterexample: `Papers.arxiv_2406_18689.lem_D_counterexample_at_excludedCorner` in `Papers/arxiv_2406_18689/ConvergenceAndExamples.lean` (and `AlphaHurwitzContFract.excludedCorner_divergent_witness`).
     - Converse counterexample: `Papers.arxiv_2406_18689.lem_D_exterior_convergent_witness` in `Papers/arxiv_2406_18689/ConvergenceAndExamples.lean` (and `AlphaHurwitzContFract.three_fifths_four_fifths_contraction_witness`).
     - Sharp amended theorem: for every $\boldsymbol{\alpha} \in \mathcal{D} \setminus \{(1 - \sqrt{3}/2, 1/2)\}$ (and in particular for every rational parameter $\boldsymbol{\alpha} \in \mathcal{D} \cap \mathbb{Q}^2$), every $z \in \mathbb{C}$ with non-terminating $\boldsymbol{\alpha}$-Hurwitz expansion satisfies $p_n/q_n \to z$, proved in `Papers.arxiv_2406_18689.tendsto_alphaConvergent_of_mem_admissibleSet_ne_corner` and `Papers.arxiv_2406_18689.tendsto_alphaConvergent_of_rat_mem_admissibleSet`.

2. **Sign of the imaginary line parameter in $\mathcal{G}_0$ (Section 4, `arXiv:2406.18689v2`)**
   - **Note**: Under the generalized circle convention $M(a,b,c) = \{z \in \mathbb{C} : a|z|^2 - \bar{b}z - b\bar{z} + c = 0\}$ (Equation (5), Section 4), setting $a = 0$, $b = -si$, and $c = 2r$ gives $-si\bar{z} + siz + 2r = 0$, i.e., $\operatorname{Im}(z) = -r/s$ rather than $\operatorname{Im}(z) = r/s$.
   - **Formalization**: Taking $b = si$ yields $M(0, si, 2(r - s)) = \{z \in \mathbb{C} : \operatorname{Im}(z) = r/s - 1\}$ and $M(0, si, 2r) = \{z \in \mathbb{C} : \operatorname{Im}(z) = r/s\}$, matching the horizontal boundary lines of $U_{(p/q, r/s)}$ in `Papers.arxiv_2406_18689.initialBoundaryCircles` and `Papers.arxiv_2406_18689.frontier_alphaSquare_subset_initialBoundaryCircles` (`Papers/arxiv_2406_18689/BoundaryRecurrence.lean`).

## Source & Attribution

- **Title**: *A finiteness condition for complex continued fraction algorithms*
- **Author(s)**: Charlene Kalle, Fanni M. Sélley, Jörg M. Thuswaldner
- **Copyright**: Copyright © 2025 Charlene Kalle, Fanni M. Sélley, Jörg M. Thuswaldner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.18689 (`arXiv:2406.18689v2`); DOI: https://doi.org/10.1090/proc/17380; *Proceedings of the American Mathematical Society* (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all main definitions, lemmas, theorems, examples, and boundary refinements of `arXiv:2406.18689v2` under standard Lean axioms:

1. **Hurwitz and $\boldsymbol{\alpha}$-Hurwitz continued fraction maps (Sections 2–3)**:
   - Fundamental domains $U = [-1/2, 1/2)^2$ and $U_{\boldsymbol{\alpha}} = [\alpha_1 - 1, \alpha_1) \times [\alpha_2 - 1, \alpha_2)$, maps $T$ and $T_{\boldsymbol{\alpha}}$, one-step cylinders $[b]_{\boldsymbol{\alpha}}$, multi-step cylinders $[b_1, \dots, b_n]_{\boldsymbol{\alpha}}$, cylinder images $R_{\boldsymbol{\alpha}}(b_n, \dots, b_1)$, the finite range condition, and the full equivalence between existence of a finite partition for $T_{\boldsymbol{\alpha}}$ and the finite range condition (`exists_isFinitePartition_iff_satisfiesFiniteRangeCondition`).
   - Sharp convergence on $\mathcal{D} \setminus \{(1 - \sqrt{3}/2, 1/2)\}$ and on all rational admissible parameters $\mathcal{D} \cap \mathbb{Q}^2$ (`tendsto_alphaConvergent_of_mem_admissibleSet_ne_corner`, `tendsto_alphaConvergent_of_rat_mem_admissibleSet`), together with explicit boundary and exterior witnesses for Lemma 3.1 (`lem_D_counterexample_at_excludedCorner`, `lem_D_exterior_convergent_witness`; see `## Formalization Notes`).
2. **Generalized circles and boundary orbit recurrence (Section 4)**:
   - Generalized circles $M(a,b,c) = \{z \in \mathbb{C} : a|z|^2 - \bar{b}z - b\bar{z} + c = 0\}$, reciprocal and translation Möbius identities (`image_inv_sdiff_zero_genCircleM`, `image_sub_genCircleM`), initial boundary lines $\mathcal{G}_0$, the generalized-circle boundary finiteness criterion (`exists_isFinitePartition_of_orbit_subset`, Lemma 4.1), the integer/Gaussian-integer recurrence (`orbitRecStep`), discriminant invariance (`orbitCoeff_discriminant`), radius formula $\rho_n^2 = |B_0|^2 / (4 A_{n-1}^2)$ (`orbitRadius_sq_eq`, Lemma 4.3), recursive circle containment (`orbitSetSeq_subset_genCircleM`, Lemma 4.2), and orbit circle cover (`orbitFrontier_subset_iUnion_isOrbitGenCircle`).
3. **Uniform radius bounds, coefficient growth bounds, and Main Theorem (Sections 3–4)**:
   - Minimal boundary distance $\rho_{\min}(\boldsymbol{\alpha}) > 0$ on $\mathcal{D}^\circ$ (`rhoMin_pos_of_mem_strictAdmissibleSet`), uniform circle radius bounds $\rho_{\min}(\boldsymbol{\alpha}) < \rho_n \le |B_0|/2$ (`rhoMin_lt_orbitRadius_le`, Lemma 4.4), single-step transition inequalities (`abs_orbitCoeffA_lt_of_disjoint_sphere`, `abs_orbitCoeffA_le_six_mul_add`, `abs_orbitCoeffA_le_add_of_inter_sphere`), uniform coefficient bounds (`exists_orbitCoeff_bound_of_rat_mem_admissibleSet`), finite generalized-circle cover of the boundary orbit (`exists_finset_genCircle_cover_orbitFrontier`), and Main Theorem (`exists_isFinitePartition_of_rat_mem_admissibleSet`, `satisfiesFiniteRangeCondition_of_rat_mem_admissibleSet`, Theorem 3.1).
4. **Explicit rational parameter examples**:
   - Concrete finite-partition and finite-range instantiations at $(1/2, 1/2)$, $(2/3, 1/2)$, $(2/3, 2/3)$, $(1/5, 3/5)$, and $(2/5, 1/5)$.

## Source-to-Module Mapping

| Source Section / Result | Lean Module | Key Declarations (`Papers.arxiv_2406_18689`) |
|:--- |:--- |:--- |
| Sections 2–3 | `Papers/arxiv_2406_18689/Basic.lean` | `hurwitzSquare`, `hurwitzMap`, `alphaSquare`, `alphaGaussMap`, `alphaCylinder`, `admissibleDomain`, `wordCylinder`, `cylinderImage`, `SatisfiesFiniteRangeCondition`, `exists_isFinitePartition_iff_satisfiesFiniteRangeCondition` |
| Section 4 (Equations (5)–(8)) | `Papers/arxiv_2406_18689/Basic.lean` | `genCircleM`, `genCircleM_eq_sphere`, `image_inv_sdiff_zero_genCircleM`, `image_sub_genCircleM` |
| Section 4 ($\mathcal{G}_0$, Lemma 4.1, Equations (10)–(13), Lemmas 4.2–4.3) | `Papers/arxiv_2406_18689/BoundaryRecurrence.lean` | `initialBoundaryCircles`, `frontier_alphaSquare_subset_initialBoundaryCircles`, `exists_isFinitePartition_of_orbit_subset`, `orbitRecStep`, `orbitCoeff_discriminant`, `orbitRadius_sq_eq`, `orbitSetSeq_subset_genCircleM`, `IsValidOrbitChain`, `IsOrbitGenCircle`, `orbitFrontier_subset_iUnion_isOrbitGenCircle` |
| Section 4 (Lemma 4.4) | `Papers/arxiv_2406_18689/RadiusBound.lean` | `rhoMin`, `rhoMin_pos_of_mem_strictAdmissibleSet`, `rhoMin_lt_orbitRadius_le`, `abs_orbitCoeffA_lt_of_disjoint_sphere`, `abs_orbitCoeffA_le_six_mul_add`, `abs_orbitCoeffA_le_add_of_inter_sphere` |
| Section 3 (Theorem 3.1) and Section 4 | `Papers/arxiv_2406_18689/MainTheorem.lean` | `exists_orbitCoeff_bound_of_rat_mem_admissibleSet`, `exists_finset_genCircle_cover_orbitFrontier`, `exists_isFinitePartition_of_rat_mem_admissibleSet`, `satisfiesFiniteRangeCondition_of_rat_mem_admissibleSet` |
| Section 3 (Lemma 3.1, Figures 1 and 4) | `Papers/arxiv_2406_18689/ConvergenceAndExamples.lean` | `alphaDigit`, `alphaRem`, `alphaConvergent`, `tendsto_alphaConvergent_of_mem_admissibleSet_ne_corner`, `tendsto_alphaConvergent_of_rat_mem_admissibleSet`, `lem_D_counterexample_at_excludedCorner`, `lem_D_exterior_convergent_witness`, `example_finitePartition_*` |
| Root export | `Papers/arxiv_2406_18689.lean` | Public re-export of all paper modules |
