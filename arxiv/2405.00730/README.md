# Formalization of `arXiv:2405.00730`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vina Apriliani, Masato Kimura, and Hiroshi Ohtsuka, *Two-step minimization approach to an $L^\infty$-constrained variational problem with a generalized potential*, The Science Reports of Kanazawa University, 67, pp. 57–68 (2024) (`arXiv:2405.00730`).

## Source & Attribution

- **Title**: *Two-step minimization approach to an $L^\infty$-constrained variational problem with a generalized potential*
- **Author(s)**: Vina Apriliani, Masato Kimura, Hiroshi Ohtsuka
- **Copyright**: Copyright © 2024 Vina Apriliani, Masato Kimura, Hiroshi Ohtsuka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.00730 (`arXiv:2405.00730v2`); The Science Reports of Kanazawa University, 67, pp.57-68 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, construction, lemma, theorem, and corollary from the compiled paper (`main.tex`) is formalized inside `namespace Papers.arxiv_2405_00730` using canonical `Mathlib`, `TauCeti`, and `PaperLib` spaces (`TauCeti.W1p`, `TauCeti.Wkp`, `TauCeti.symmetricBilinearMaps`, `MeasureTheory.VectorMeasure.boundedVariationSubmodule`). All proofs are complete with zero `sorry`s and depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map & Paper Correspondence

| Paper section / label | Description | Module | Key declarations (`Papers.arxiv_2405_00730.*`) |
|:--- |:--- |:--- |:--- |
| Sec. 2 (`sec:3.1`) | Sobolev space $H^1(\mathbb{R})$ and Banach space $X$ | `PotentialSpace.lean` | `H1R`, `PotentialSpace`, `PotentialSpace.norm_eq_sSup`, `PotentialSpace.mkOfBound` |
| Sec. 2 (`sec:3.1`) | Embeddings $L^p(\mathbb{R}) \hookrightarrow X$, $\mathcal{M}_1(\mathbb{R}) \hookrightarrow X$, $\delta_a$, $L^1 \subset \mathcal{M}_1$ | `Embeddings.lean` | `ofLp`, `ofLp_injective`, `SignedMeasureBV`, `diracBV`, `norm_diracBV`, `ofSignedMeasure`, `ofSignedMeasure_injective`, `lpOneToSignedMeasure`, `norm_lpOneToSignedMeasure`, `ofLp_one_eq_ofSignedMeasure` |
| Sec. 2 (`mV`, `sti`), Sec. 3 (`bddV`), Sec. 5 (`V01`) | Functionals $I, R, m, M$, Sobolev-type inequality, $L^\infty + \mathcal{M}_1$, $K_a$, $F(a; V)$ | `Defs.lean` | `energy`, `rayleigh`, `mVal`, `minimizersSet`, `sobolevIneq_iff_zero_lt_mVal`, `sobolevIneq_bestConstant`, `InLInftyPlusSignedMeasure`, `lp_mem_inLInftyPlusSignedMeasure`, `constraintSet`, `firstStepMin`, `IsBoundedPositive`, `IsSplitPotential` |
| Sec. 2 (`decomposition`, `infF`) | Convexity/weak closedness of $K_a$ and decomposition principle | `Decomposition.lean` | `convex_constraintSet`, `isClosed_constraintSet`, `isWeakSeqClosed_constraintSet`, `decomposition_principle` |
| Sec. 3 (`sec:2.1`, `th1`, `uaua`, `p1`–`p3`, `nondecreasingV`) | Weighted Hilbert norm, first-step minimizer regularity and bounds, nondecreasing potentials | `WeightedHilbert.lean`, `BoundedPositive.lean` | `weightedInner`, `weightedNorm`, `weightedNorm_equiv`, `existsUnique_boundedPositive_firstStepMin`, `nondecreasing_potential_properties` |
| Sec. 4 (`cpmV`, `cpsbc`, `newcor`, `cor4.2`, `mu+-`) | Comparison principle, monotonicity, signed-measure TV perturbation bounds | `Comparison.lean` | `comparison_principle`, `mVal_le_of_sub_nonneg`, `mVal_le_of_le`, `mVal_add_signedMeasure_bounds` |
| Sec. 4 (`limv`, `limFa`, `kam2`) | Perturbation theorem and Kametaka-type Dirac delta Sobolev inequality | `Perturbation.lean` | `mVal_add_eq_and_minimizersSet_subset`, `mVal_add_eq_and_minimizersSet_subset_toReal`, `kametaka_dirac_mVal`, `kametaka_dirac_sobolevIneq` |
| Sec. 5 (`newlem`, `L1`, `fms1`, `Iua`) | Coercivity, weak lower semicontinuity of $I(\cdot; V)$, first-step existence | `Coercivity.lean` | `h1_norm_sq_le_energy_add_sup_sq`, `isWeakSeqLowerSemicontinuous_energy`, `exists_firstStepMin_attained` |
| Sec. 5 (`fms2`, `baru`, `JJ`, `vineq`) | Strict positivity and $W^{2,1}(J)$ regularity of first-step minimizers | `Minimizers.lean` | `pos_and_memW21_of_isFirstStepMin` |
| Sec. 5 (`Lebsgue`, `lemlem`, `FC0`) | Translation continuity of $I(\cdot; V)$ and continuity of $F(\cdot; V)$ | `ContinuityPotentialWell.lean` | `tendsto_energy_translate_add_zero`, `tendsto_energy_translate_zero`, `continuous_firstStepMin_toReal`, `continuous_firstStepMin` |
| Sec. 5 (`pw`, `claim1`, Remark) | Potential-well trapped mode under $\sqrt{\beta}(c - b) \ge \pi$ | `PotentialWell.lean` | `firstStepMin_Icc_le`, `exists_potentialWell_trappedMode` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2405_00730'
lake exe axioms --module 'Papers.arxiv_2405_00730'
```
