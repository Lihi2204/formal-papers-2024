# Characteristic Polynomials of Deformations of Coxeter Arrangements Via Levels of Regions (`arXiv:2411.03756`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ningxin Zhang, *Characteristic Polynomials of Deformations of Coxeter Arrangements Via Levels of Regions* (`arXiv:2411.03756v1`, DOI `10.1007/s00454-026-00826-w`).

## Formalization Notes

The notes below record mathematical statement discrepancies observed during the Lean 4 formalization of Ningxin Zhang, *Characteristic Polynomials of Deformations of Coxeter Arrangements Via Levels of Regions* (`arXiv:2411.03756v1`, DOI `10.1007/s00454-026-00826-w`).

### 1. Prime-Power Cardinality vs. Field Characteristic in Theorem 2.3

- **Source location**: `main.tex`, Section 2.1, Theorem 2.3 (lines 185–187), citing Athanasiadis (1996).
- **Statement in source**:
  > Let $\mathcal{A}$ be a rational arrangement in $\mathbb{R}^n$. Given a sufficiently large prime power $q$, then $\chi_{\mathcal{A}}(q)$ is equal to the number of points in $\mathbb{F}_q^n$ that do not belong to any of the hyperplanes in arrangement $\mathcal{A}$.
- **Note**: Athanasiadis's finite-field theorem requires the **characteristic** $p = \mathrm{char}(\mathbb{F}_q)$ of the finite field $\mathbb{F}_q$ ($q = p^r$) to be sufficiently large, rather than merely the prime-power cardinality $q$ being sufficiently large. If the characteristic $p$ is held fixed while the extension degree $r \to \infty$, distinct parallel rational hyperplanes whose offsets differ by a multiple of $p$ collapse modulo $p$ for arbitrarily large $q = p^r$.
- **Compiling Lean counterexample**: In `PaperLib/Geometry/HyperplaneArrangement/FiniteField.lean`, let $\mathcal{A} = \{\{x_1 = 0\}, \{x_1 = 2\}\}$ in $\mathbb{R}^1$ (`HyperplaneArrangement.twoPointOneArr`). This is a nonempty rational affine arrangement (`isRationalArrangement_twoPointOneArr`) with characteristic polynomial $\chi_{\mathcal{A}}(t) = t - 2$ (`charPolySet_twoPointOneArr`). Over every finite field $F$ of characteristic $2$ — including $F = \mathbb{F}_{2^r}$ of arbitrarily large prime-power order $q = 2^r$ — both primitive defining equations $1 \cdot x_1 = 0$ and $1 \cdot x_1 = 2$ cut out $\{0\} \subseteq F^1$, so
  $$|F^1 \setminus \bigcup_{H \in \mathcal{A}} H_F| = q - 1 \neq q - 2 = \chi_{\mathcal{A}}(q)$$
  (`natCard_modComplement_twoPointOneArr_of_ringChar_two` and `not_exists_card_threshold_charPolySet_eval`, exported in `Papers/arxiv_2411_03756/Background.lean` as `Papers.arxiv_2411_03756.athanasiadis_finite_field_formula_prime_power_card_counterexample`). Note that within the paper itself, Theorem 2.3 is applied only to the Coxeter arrangements $\operatorname{Cox}_A(n)$ and $\operatorname{Cox}_B(n)$, whose primitive equations involve only coefficients in $\{0, \pm 1\}$ and therefore hold for all prime powers $q$ (with $q$ odd in type $B$).
- **Amended formalization**: `HyperplaneArrangement.exists_charPolySet_eval_eq_natCard_modComplement_of_ringChar_ge` (and `Papers.arxiv_2411_03756.athanasiadis_finite_field_formula` in `Papers/arxiv_2411_03756/Background.lean`) proves that for every finite rational arrangement $\mathcal{A}$ in $\mathbb{R}^n$, there exists a threshold $P_0 \in \mathbb{N}$ such that $\chi_{\mathcal{A}}(|F|) = |F^n \setminus \bigcup_{H \in \mathcal{A}} H_F|$ for every finite field $F$ satisfying $\mathrm{char}(F) \ge P_0$.

### Routine Formalization Notes

The following minor typographical details in `arXiv:2411.03756v1` are resolved directly in the formalization without affecting the mathematical validity of the results:

- **Example 1.6 (line 116)**: The prose mentions $\mathbb{R}^3$ and five labels $\{H_1, \dots, H_5\}$ before listing the four planar lines $H_1 : x_1 = 0$, $H_2 : x_1 - x_2 = 0$, $H_3 : x_2 = 0$, $H_4 : x_1 + x_2 = 1$ in $\mathbb{R}^2$ (matching Figure 1(b) and $\chi_{\mathcal{B}}(t) = t^2 - 4t + 5$). `exampleTypeBTwoArr` formalizes these four hyperplanes in `EuclideanSpace ℝ (Fin 2)`.
- **Theorem 3.3 (lines 415–419)**: For $\bar{\mathcal{A}}_n = \{x_i - x_j = a \mid 1 \le i \neq j \le n,\; a \in A\}$ and $\mathcal{C}^*_{n,A} = \{x_i - x_j = \pm a \mid 1 \le i \neq j \le n,\; a \in A\}$ to be non-degenerate deformations of $\operatorname{Cox}_A(n)$ (and for the identity to hold when $n \ge 2$), the parameter set $A$ must be nonempty (`hA : A.Nonempty`), and the right-hand side sums over $r_k(\bar{\mathcal{A}}_n)$ rather than $r_k(\mathcal{A}_n)$. Both are reflected in `charPolyRat_barArrangement` and `charPolyRat_semiorderTypeArrangement`.
- **Theorem 3.4 (lines 429–434)**: The index set $[m] = \{1, \dots, m\}$ and ambient space $\mathbb{R}^n$ carry the standard combinatorial bounds $1 \le n$, $1 \le m$, and $k \le n$, which are stated explicitly in `mul_regionLevelCount_mCatalanArrangement`, `regionLevelCount_mCatalanArrangement`, and `charPolyRat_mCatalanArrangement`.

## Source & Attribution

- **Title**: *Characteristic Polynomials of Deformations of Coxeter Arrangements Via Levels of Regions*
- **Author(s)**: Ningxin Zhang
- **Copyright**: Copyright © 2026 Ningxin Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.03756v1 (`arXiv:2411.03756v1`); DOI: https://doi.org/10.1007/s00454-026-00826-w; *Discrete & Computational Geometry*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**:
  - All results in Sections 1, 2, 3.1, 3.2, and 3.3 — including Theorem 1.1, Remark 1.2, Example 1.3, Theorem 1.4, Remark 1.5, Example 1.6, Lemma 2.2, Theorem 2.3 (repaired), Theorem 2.4, Example 2.6, Lemma 3.1, Lemma 3.2, Theorem 3.3, Theorem 3.4, and the explicit characteristic polynomial of the $m$-Catalan arrangement $\mathcal{C}_{n,[m]}$ — are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
  - Theorem 2.3 is formalized in its mathematically sharp form requiring sufficiently large finite-field characteristic (`athanasiadis_finite_field_formula`), accompanied by a compiling public counterexample showing failure for large prime powers of fixed small characteristic (`athanasiadis_finite_field_formula_prime_power_card_counterexample`; see `## Formalization Notes`).
  - Theorem 3.4 (cited in the source from Chen–Wang–Yang–Zhao, `arXiv:2410.10198`) is proved unconditionally via $S_n$ Weyl-chamber symmetry, a level-preserving bijection between fundamental-chamber regions of $\mathcal{C}_{n,[m]}$ and $m$-subdiagonal monotone sequences with diagonal hit counts, and generating-series Lagrange–Bürmann inversion (`mul_regionLevelCount_mCatalanArrangement`, `regionLevelCount_mCatalanArrangement`), yielding the unconditional closed-form characteristic polynomial `charPolyRat_mCatalanArrangement`.

## Module Layout and Source Mapping

All declarations live inside `namespace Papers.arxiv_2411_03756` and are re-exported by `Papers/arxiv_2411_03756/Umbrella.lean`:

| Source Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (Def. 2.1, Lemma 2.2, Thm. 2.3, Thm. 2.4, Def. 2.5, Ex. 2.6) | `Papers/arxiv_2411_03756/Background.lean` | `choosePoly`, `halfSubOneChoosePoly`, `charPolyRat`, `charPolyRat_eq_sub_restrictAlong`, `athanasiadis_finite_field_formula`, `athanasiadis_finite_field_formula_prime_power_card_counterexample`, `zaslavsky_region_count`, `parallel_insert_regionLevelCount`, `exampleLevelTwoArr`, `charPolySet_exampleLevelTwoArr`, `regionCount_exampleLevelTwoArr`, `subsetLevel_exampleDeltaZero`, `subsetLevel_exampleDeltaOne`, `subsetLevel_exampleDeltaTwo`, `regionLevelCount_exampleLevelTwoArr` |
| Section 1 (Eq. (1), Thm. 1.1, Rem. 1.2, Ex. 1.3) & Section 3.1 (Lemma 3.1) | `Papers/arxiv_2411_03756/TypeA.lean` | `typeAHyperplane`, `coxeterTypeA`, `IsTypeADeformation`, `IsNondegTypeADeformation`, `omitCoordEquiv`, `isNondegTypeADeformation_restrictAlong_typeA`, `charPolySet_coxeterTypeA`, `regionCount_coxeterTypeA`, `regionLevelCount_coxeterTypeA`, `charPolyRat_eq_of_isNondegTypeADeformation`, `zaslavsky_consistency_typeA`, `exampleTypeAThreeArr`, `isNondegTypeADeformation_exampleTypeAThreeArr`, `charPolySet_exampleTypeAThreeArr`, `regionCount_exampleTypeAThreeArr`, `regionLevelCount_exampleTypeAThreeArr`, `charPolyRat_exampleTypeAThreeArr` |
| Section 1 (Eq. (2), Thm. 1.4) & Section 3.2 (Lemma 3.2) | `Papers/arxiv_2411_03756/TypeB.lean` | `typeBCoordHyperplane`, `typeBDiffHyperplane`, `typeBSumHyperplane`, `coxeterTypeB`, `IsTypeBDeformation`, `IsNondegTypeBDeformation`, `isNondegTypeBDeformation_restrictAlong_typeB`, `charPolySet_coxeterTypeB`, `regionCount_coxeterTypeB`, `regionLevelCount_coxeterTypeB`, `charPolyRat_eq_of_isNondegTypeBDeformation` |
| Section 1 (Rem. 1.5, Ex. 1.6, Fig. 1(b)) | `Papers/arxiv_2411_03756/TypeBExamples.lean` | `zaslavsky_consistency_typeB`, `exampleTypeBTwoArr`, `isNondegTypeBDeformation_exampleTypeBTwoArr`, `charPolySet_exampleTypeBTwoArr`, `regionCount_exampleTypeBTwoArr`, `regionLevelCount_exampleTypeBTwoArr`, `charPolyRat_exampleTypeBTwoArr` |
| Section 3.3 (Def. of $\bar{\mathcal{A}}_n$, $\mathcal{C}_{n,A}$, $\mathcal{C}^*_{n,A}$, $\mathcal{C}_{n,[m]}$; Thm. 3.3) | `Papers/arxiv_2411_03756/Applications.lean` | `barArrangement`, `catalanTypeArrangement`, `semiorderTypeArrangement`, `mCatalanArrangement`, `mem_mCatalanArrangement_iff`, `charPolyRat_barArrangement`, `charPolyRat_catalanTypeArrangement`, `charPolyRat_semiorderTypeArrangement` |
| Section 3.3 (Thm. 3.4 combinatorial enumeration) | `Papers/arxiv_2411_03756/MCatalanEnumeration.lean` | `ShiftedSubdiagSeq`, `shiftedSubdiagSeries`, `shiftedSubdiagSeries_zero_eq_raneyCatalanSeries`, `SubdiagHitSeq`, `subdiagHitCount`, `PrimSubdiagSeq`, `primSubdiagSeries_eq_X_mul_pow`, `card_subdiagHitSeq_eq_coeff`, `mul_coeff_raneyCatalanSeries_pow_eq_choose`, `mul_card_subdiagHitSeq_eq_choose` |
| Section 3.3 (Thm. 3.4 Weyl-chamber symmetry & bijection) | `Papers/arxiv_2411_03756/MCatalanBijection.lean` | `ChamberRegion`, `regionEquivPermChamber`, `regionLevelCount_mCatalanArrangement_eq_factorial_mul`, `pointSubdiagFun`, `regionToSubdiagHit`, `chamberRegionEquivSubdiagHit` |
| Section 3.3 (Thm. 3.4 & $m$-Catalan characteristic polynomial) | `Papers/arxiv_2411_03756/MCatalanLevels.lean` | `regionLevel_chamberRegion_eq_subdiagHitCount`, `mul_regionLevelCount_mCatalanArrangement`, `regionLevelCount_mCatalanArrangement`, `charPolyRat_mCatalanArrangement` |

Supporting general prerequisites are imported from `PaperLib/Geometry/HyperplaneArrangement/{AffineArrangement,SubsetLevel,FiniteField,Zaslavsky}.lean` and `PaperLib/Combinatorics/Analytic/LagrangeInversion.lean`.
