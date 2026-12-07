# Counting cusp excursions of reciprocal geodesics (`arXiv:2402.10437v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ara Basmajian and Robert Suzzi Valli, *Counting cusp excursions of
reciprocal geodesics* (`arXiv:2402.10437v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Counting cusp excursions of reciprocal geodesics*
- **Author(s)**: Ara Basmajian, Robert Suzzi Valli
- **Copyright**: Copyright © 2024 Ara Basmajian, Robert Suzzi Valli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.10437 (`arXiv:2402.10437v1`); arXiv math.GT
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: This formalization covers all numbered theorems, lemmas, displayed
  equations, Table 1 growth formulas, and introduction remarks of `arXiv:2402.10437v1`:
  - Free-product presentation `PSL(2, ℤ) ≃* (ℤ/2ℤ) * (ℤ/3ℤ)`, generators `A` and `B`,
    parabolicity of `AB` and `AB⁻¹`, word length, cyclically reduced words, and conjugacy-class
    minimal word length (`ModularWords.lean`).
  - Geometric definition of reciprocal elements as hyperbolic elements of `PSL(2, ℤ)` whose
    hyperbolic axis in `ℍ` passes through an order-two fixed point, equivalence with conjugates
    of `a (γ a γ⁻¹)`, and conjugacy to inverse (`HyperbolicReciprocal.lean`).
  - Reciprocal normal forms `a b^{ε_1} ⋯ a b^{ε_t} a b^{-ε_t} ⋯ a b^{-ε_1}`, exact 2-to-1
    conjugacy fibers, and conjugacy invariance of cyclic run-exceedance counts
    (`ReciprocalNormalForms.lean`).
  - Compositions `C_t`, bounded compositions `C_{t, D}`, excursion compositions `C_t^{n, D}`,
    projectivized tuples `PX_t ≃ C_t`, the depth-`1` binomial count, and the single-excursion
    decomposition Equations `(3.1)`–`(3.2)` (`Compositions.lean`).
  - Characteristic polynomial `z^D - z^{D-1} - ⋯ - 1`, its unique positive Pisot root `α_D`,
    bounds `2 (1 - 2^{-D}) ≤ α_D < 2`, strict monotonicity, `α_D → 2`, and the Dresden–Du
    uniform Binet error bound `< 1/2` yielding Equation `(2.1)` (`DominantRoot.lean`,
    `RoundingFormula.lean`).
  - Double-sum coarse lower/upper bounds Equations `(3.3)`–`(3.5)`, Lemma 3.2, limit
    `d_D^2 / (α_D^D (α_D - 1)) → 0`, and cumulative growth rates (`ExcursionAsymptotics.lean`).
  - Reciprocal geodesics `N_{4t}`, excursion classes `ℰ_{2n}^D`, disjoint partition
    `⋃_{n=0}^∞ ℰ_{2n}^D`, Section 3 correspondences, Table 1 counts, Theorem 3.1, Equation `(3.2)`,
    Theorem 3.3, Theorem 1.1, and cumulative growth rates for `|γ| ≤ 4t`
    (`ReciprocalGeodesics.lean`).
- **Modeling boundary**: As in the paper (Section 1, lines 156–157, citing Lemma 7.1 of Basmajian
  and Suzzi Valli, *Groups Geom. Dyn.* 2022), cusp excursions of depth greater than `D` are
  formalized via the conjugacy-invariant cyclic run-length count on reciprocal normal forms; the
  cited external horocycle-boundary characterization of the `D`-thick subsurface `S_D` is not
  re-proved separately.

## Section-to-Module Map

| Paper section / result | Lean module | Key declarations |
| :--- | :--- | :--- |
| Section 1–2 (`PSL(2, ℤ) ≃* ℤ_2 * ℤ_3`, word length) | `Papers/arxiv_2402_10437/ModularWords.lean` | `psl2zCoprodIEquiv`, `wordLength_genSet_eq_coprodWord_length`, `conjWordLength`, `isConj_iff_isRotated_of_isCyclicallyReduced` |
| Section 1–2 (hyperbolic axis & reciprocal elements) | `Papers/arxiv_2402_10437/HyperbolicReciprocal.lean` | `IsOrderTwoFixedPoint`, `IsReciprocalElement`, `isReciprocalElement_iff_conj_involution_prod`, `isConj_inv_of_isReciprocalElement` |
| Section 2–3 (normal forms, 2-to-1 fibers, cyclic runs) | `Papers/arxiv_2402_10437/ReciprocalNormalForms.lean` | `normalForm`, `card_normalForm_conj_fiber`, `cyclicExcursionCount_eq_two_mul`, `cyclicExcursionCount_eq_of_isConj_normalForm` |
| Section 2–3 (`C_t`, `C_{t,D}`, `C_t^{n,D}`, `PX_t`, Eqs. `(3.1)`–`(3.2)`) | `Papers/arxiv_2402_10437/Compositions.lean` | `ExcursionComposition`, `projSignedTupleEquivComposition`, `card_excursionComposition_depth_one`, `card_excursionComposition_one_fixed`, `card_excursionComposition_one_eq_sum` |
| Section 2 (`α_D`, bounds, monotonicity, Pisot, Binet) | `Papers/arxiv_2402_10437/DominantRoot.lean` | `charPoly`, `alphaD`, `two_mul_one_sub_pow_le_alphaD`, `alphaD_lt_two`, `alphaD_strictMono`, `alphaD_isPisot`, `generalizedFib_eq_sum_binetCoeffC` |
| Section 2 (Equation `(2.1)` rounding formula) | `Papers/arxiv_2402_10437/RoundingFormula.lean` | `abs_generalizedFib_sub_coeffD_mul_pow_lt_half`, `card_boundedComposition_eq_floor_add_half` |
| Section 3.2 (Eqs. `(3.3)`–`(3.5)`, Lemma 3.2, `D → ∞`, cumulative sums) | `Papers/arxiv_2402_10437/ExcursionAsymptotics.lean` | `excursionEstimate`, `doubleSumMain_isEquivalent`, `doubleSumLeft_isBigO`, `doubleSumRight_isBigO`, `doubleSumConst_isBigO`, `tendsto_excursionAsymptoticConst_atTop` |
| Section 1 & 3 (Table 1, Thm. 3.1, Eq. `(3.2)`, Thm. 3.3, Thm. 1.1) | `Papers/arxiv_2402_10437/ReciprocalGeodesics.lean` | `IsReciprocalGeodesic`, `excursionClass`, `ncard_reciprocalGeodesicsOfLength_eq_pow`, `ncard_excursionClassOfLength`, `thm_2n_excursions`, `ncard_excursionClassOfLength_two_eq_sum`, `tendsto_excursionClassOfLength_two`, `main_theorem`, `tendsto_excursionClassLeLength_depth_one`, `tendsto_excursionClassLeLength_two` |
| Umbrella re-export | `Papers/arxiv_2402_10437.lean` | Re-exports all eight modules |

## Formalization Notes

1. **Table 1, rows 3 and 4 (`Cusp_Excursions_and_Rec_geodesics_Accepted.tex`, lines 280 and 284, `arXiv:2402.10437v1`)**:
   - **Discrepancy**: In Section 2 (line 252), the paper defines $C_t^{n, D}$ as the set of
     compositions of $t$ with exactly $n$ parts strictly greater than $D$ and all other parts at
     most $D$, and in Section 3 (lines 349, 379, and 414) correctly places reciprocal geodesics
     of length $4t$ in $\mathcal{E}_{2n}^D$ in bijection with $C_t^{n, D}$ (in particular,
     $C_t^{n, 1}$ for $\mathcal{E}_{2n}^1$ and $C_t^{1, D}$ for $\mathcal{E}_2^D$). Rows 3 and 4
     of Table 1 print $C_t^{2n, 1}$ and $C_t^{2, D}$ in the middle column instead of $C_t^{n, 1}$
     and $C_t^{1, D}$.
   - **Lean verification**: For $t = 2, n = 1, D = 1$, $|C_2^{2, 1}| = 0 \neq 1 = \binom{2}{2} =
     |\{\gamma \in \mathcal{E}_2^1 : |\gamma| = 8\}|$ (`table1_row3_counterexample` in
     `Papers/arxiv_2402_10437/ReciprocalGeodesics.lean`). Similarly, for $t = 3, D = 2$,
     $|C_3^{2, 2}| = 0 \neq 1 = |\{\gamma \in \mathcal{E}_2^2 : |\gamma| = 12\}|$
     (`table1_row4_counterexample`).
   - **Corrected statement**: Formalized in `ncard_excursionClassOfLength` and
     `nonempty_equiv_excursionClassOfLength_excursionComposition`
     (`Papers/arxiv_2402_10437/ReciprocalGeodesics.lean`), matching Section 3: for $t \ge 1$,
     $\{\gamma \in \mathcal{E}_{2n}^D : |\gamma| = 4t\}$ is in bijection with $C_t^{n, D}$.
