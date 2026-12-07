# The submodularity of the covolume function in global function fields

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gukyeong Bang's paper *The submodularity of the covolume function in global function fields* (`arXiv:2403.19453`, 2024), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

See `## Formalization Notes`.

## Source & Attribution

- **Title**: *The submodularity of the covolume function in global function fields*
- **Author(s)**: Gukyeong Bang
- **Copyright**: Copyright © 2024 Gukyeong Bang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.19453 (`arXiv:2403.19453v4`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live inside `namespace Papers.arxiv_2403_19453` and are built directly on canonical `Mathlib` and `TauCeti` carriers (`TauCeti.Place`, `TauCeti.IsFunctionField`, `TauCeti.holomorphyRing`, `TauCeti.genus`, `ExteriorAlgebra`, `exteriorPower.ιMulti`, `TauCeti.plucker`, `Matrix.GeneralLinearGroup`, and `MeasureTheory.addCovolume`). Every definition, lemma, proposition, corollary, remark, and the main theorem (Theorem 1.4) in the compiled source `main.tex` is formalized and proved under standard Lean axioms, together with the Haar covolume formulas cited from `[BPP, Lemmas 14.3–14.4]` and an explicit instantiation on the rational function field `K = 𝔽_q(T)` at the place at infinity `ν = ∞` showing strict submodularity in `K_∞^3`.

Expository motivation in Section 1 discussing real-case analogues (`SL_n(ℝ)/SL_n(ℤ)`, Margulis functions, and Harder–Narasimhan filtrations) is background commentary rather than proved results of the paper and is not formalized.

## Section-to-Module Map

| Paper section / items | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1 (Definitions 1.1–1.2, Remark 1.3; submodularity, ultrametric completion norm, `R_ν`, genus cokernel, exterior power max-norm, `R_ν`-bases, lattices, `Δ`-rational subspaces, `d_Δ`, algebraic & Haar covolumes) | `Papers/arxiv_2403_19453/Basic.lean` | `IsSubmodularOn`, `affineRing`, `isDedekindDomain_affineRing`, `finrank_quotient_affinePlusIntegers_eq_genus`, `exists_finset_decomp_completion`, `norm_ιMulti_eq_iSup_plucker`, `IsRBasis`, `IsLatticeIn`, `IsFullLattice`, `IsRationalSubspace`, `relDet`, `relDet_eq_norm_ιMulti`, `covolume`, `latticeCovolume`, `toReal_haarCovolume_stdLattice`, `toReal_haarCovolume_eq` |
| Section 2 (Definitions 2.1, 2.2, 2.9; Remark 2.3; Lemmas 2.4, 2.5, 2.7; Proposition 2.8; Corollaries 2.6, 2.10, 2.11) | `Papers/arxiv_2403_19453/Orthogonality.lean` | `IsOrthogonal`, `IsOrthonormal`, `orthoGroup`, `specialOrthoGroup`, `isOrthonormal_cols_of_mem_orthoGroup`, `mem_orthoGroup_of_isOrthonormal`, `norm_exteriorPower_map_eq_of_mem_orthoGroup`, `norm_exteriorAlgebra_map_eq_of_mem_orthoGroup`, `norm_map_eq_of_isOrthonormal`, `exists_mem_specialOrthoGroup_cols_prefix`, `exists_isOrthonormalBasis_of_submodule`, `IsOrthonormalBasisOf`, `norm_ιMulti_append_le`, `norm_mul_ιMulti_le`, `exists_unit_smul_map_ιMulti_eq` |
| Section 3 (Lemma 3.2 discreteness TFAE, Remark 3.3, projection `π_{α,β}`, Lemma 3.4 projected discreteness) | `Papers/arxiv_2403_19453/DiscreteLattice.lean` | `firstMinimum`, `HasShortestNonzeroVector`, `tfae_discrete_submodule`, `projAlong`, `discreteTopology_map_projAlong` |
| Section 3 (Definition 3.1 primitivity, Lemma 3.5 `R_ν` vs `K_ν` linear independence, Proposition 3.6 PID submodules & primitive extension, Lemma 3.7 closure of `Δ`-rational subspaces) | `Papers/arxiv_2403_19453/PrimitiveExtension.lean` | `IsPrimitiveSubmodule`, `IsPrimitiveFamily`, `IsPrimitiveSet`, `linearIndependent_completion_of_affineRing`, `isLatticeIn_of_le_lattice`, `exists_isRBasis_extend_primitive`, `exists_isRBasisSet_extend_primitive`, `isRationalSubspace_sup`, `isRationalSubspace_inf`, `isRationalSubspace_sup_and_inf` |
| Section 3 & Theorem 1.4 (`\label{emm_lem_5.6}`, projection factorization Claim 1, submodularity of `d_Δ`, `Covol`, and `log Covol`) | `Papers/arxiv_2403_19453/Submodularity.lean` | `relDet_eq_relDet_projAlong_mul`, `relDet_inf_mul_sup_le`, `relDet_inf_mul_sup_le_iff_covolume_inf_mul_sup_le`, `covolume_inf_mul_sup_le`, `latticeCovolume_inf_mul_sup_le`, `isSubmodularOn_log_relDet`, `isSubmodularOn_log_covolume`, `isSubmodularOn_log_latticeCovolume` |
| Section 1 standard example (`K = 𝔽_q(T)`, `ν = ∞`, `R_∞ ≃ 𝔽_q[T]` PID) and strict submodularity in `K_∞^3` | `Papers/arxiv_2403_19453/Examples.lean` | `affineRingInftyEquivPolynomial`, `isPrincipalIdealRing_affineRing_infty`, `strict_submodularity_example`, `strict_submodularity_zmod2` |
| Umbrella re-export | `Papers/arxiv_2403_19453.lean` | Imports all six modules above |
