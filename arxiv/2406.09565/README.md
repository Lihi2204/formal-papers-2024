# Compactness in Lorentz Sequence Spaces (`arXiv:2406.09565`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Compactness in Lorentz sequence spaces*
- **Author(s)**: Paweł Sawicki
- **Copyright**: Copyright © 2024 Paweł Sawicki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.09565 (`arXiv:2406.09565v1`); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Canonical Carriers

This directory contains a complete, `sorry`-free Lean 4 formalization of the entire compiled mathematical content (Sections 2–4) of Paweł Sawicki's preprint `main.tex` (`arXiv:2406.09565`, 2024-06-13).

All declarations in `Papers/arxiv_2406_09565/` live inside `namespace Papers.arxiv_2406_09565` and are stated on canonical shared carriers:

- **Real $\ell_p$ spaces**: `Mathlib.Analysis.Normed.Lp.lpSpace` (`lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)` and `Memℓp`)
- **Decreasing rearrangements**: `TauCeti.Topology.Order.DecreasingRearrangement` (`TauCeti.decreasingRearrangement`)
- **Regular seminorm families & GKM precompactness**: `PaperLib.Analysis.Noncompactness.Equinormed` (`Seminorm.IsNormingDirected`, `Seminorm.HasBoundedCauchySubseq`, `Seminorm.IsEquinormed`, `Seminorm.totallyBounded_iff_isBounded_and_isEquinormed_sub`, `Seminorm.isCompact_closure_iff_isBounded_and_isEquinormed_sub`)

### Indexing Convention

The source paper indexes sequences over $\{1, 2, 3, \dots\}$; this formalization uses `0`-indexed natural numbers `ℕ = {0, 1, 2, ...}` with `w 0 = 1`, `truncFun n a k = if k < n then a k else 0`, and `tailSeq i a k = a (i + k)`.

## Module Structure

| Module | Source Section | Mathematical Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2406_09565.lean` | Sections 2–4 | Public umbrella exporting all submodules |
| [`Defs.lean`](Papers/arxiv_2406_09565/Defs.lean) | Section 2 | Core types `WeightSequence`, `eLorentzPermSum`, `eLorentzNorm`, `MemLorentzSeq`, `LorentzSeq` |
| [`LorentzSpace.lean`](Papers/arxiv_2406_09565/LorentzSpace.lean) | Section 2 | `harmonicWeight`, `invSqrtWeight`, `shiftedWeight`, `lorentzTermSeq`/`lorentzTermLp`, Minkowski inequality |
| [`Basic.lean`](Papers/arxiv_2406_09565/Basic.lean) | Section 2 | Banach space structure (`NormedAddCommGroup`, `NormedSpace ℝ`, `CompleteSpace`), `lp` embedding, Theorem 2.1 |
| [`Rearrangement.lean`](Papers/arxiv_2406_09565/Rearrangement.lean) | Section 2 | Rearrangement inequalities, greedy `optimalRearrangement`, bridge to `TauCeti.decreasingRearrangement`, Theorem 2.2 (`basicth2`), Remark 2.1, Cases 2.1–2.2 |
| [`RegularTruncation.lean`](Papers/arxiv_2406_09565/RegularTruncation.lean) | Section 3 | Coordinate projections `truncProj`, seminorms `truncSeminorm`, finite-permutation attainment, regularity (`isRegularSeminormFamily_truncSeminorm`), Corollary 3.1 |
| [`UniformDecay.lean`](Papers/arxiv_2406_09565/UniformDecay.lean) | Section 4 | `mainlem1`–`mainlem3`, `minEquinormIndex`, `gamma`/`gammaInv` + compact non-$L_{1,w}$ witness `invSqrtBasis` |
| [`TailEstimates.lean`](Papers/arxiv_2406_09565/TailEstimates.lean) | Section 4 | `tailSeq`, `tailComplementPow` ($\tilde{S}_i$), `invWeight`, $H_i, \tilde{H}_i, W_i, \tilde{W}_i, T_i$, `mainlem4_chain`, `mainrem2` |
| [`Compactness.lean`](Papers/arxiv_2406_09565/Compactness.lean) | Section 4 | `mainlem5`, Lemma 4.6, `mainlem7`, Main Theorem 4.1 (`totallyBounded_iff_isBounded_and_isEquinormed`), `mainth9`, Corollary 4.1 |

## Section-to-Declaration Mapping

- **Section 2 — Basic definitions & norm realization (`Defs.lean`, `LorentzSpace.lean`, `Basic.lean`, `Rearrangement.lean`)**:
  - Weight sequences & examples: `WeightSequence`, `harmonicWeight`, `invSqrtWeight`, `shiftedWeight`
  - Lorentz `(p, w)`-norm & Banach space: `lorentzTermSeq`, `lorentzTermLp`, `eLorentzPermSum`, `eLorentzNorm`, `MemLorentzSeq`, `LorentzSeq`, `lpToLorentzSeqCLM`
  - Injection vs permutation supremum (Theorem 2.1): `iSup_embedding_eLorentzPermSum`, `eLorentzNorm_eq_iSup_embedding`, `LorentzSeq.norm_rpow_eq_iSup_embedding`, `LorentzSeq.norm_eq_iSup_embedding`
  - Greedy optimal rearrangement & Theorem 2.2 (`basicth2`): `optimalRearrangement`, `abs_optimalRearrangement_eq_decreasingRearrangement`, `norm_rpow_eq_tsum_optimalRearrangement`, `norm_rpow_eq_tsum_decreasingRearrangement`, `exists_embedding_norm_eq`, `exists_antitone_embedding_norm_eq`
  - Remark 2.1 & Cases 2.1–2.2: `not_memLorentzSeq_of_antitone_not_tendsto_zero`, `memLorentzSeq_of_memℓp_and_tendsto`, `case1_harmonic_memLorentzSeq`, `case1_harmonic_norm` ($= \pi^2 / 6$), `case2_invSqrt_tendsto_zero`, `case2_invSqrt_not_memLorentzSeq`
- **Section 3 — Regular truncation seminorms (`RegularTruncation.lean`)**:
  - Truncations & seminorms: `truncFun`, `truncProj`, `truncSeminorm`, `truncSeminorm_rpow_eq_iSup_perm_fin`, `exists_embedding_truncSeminorm_rpow_eq`
  - Three regularity conditions: `monotone_truncSeminorm`, `tendsto_truncSeminorm`, `exists_subseq_truncSeminorm_cauchySeq`, `isNormingDirected_truncSeminorm`, `hasBoundedCauchySubseq_truncSeminorm`, `isRegularSeminormFamily_truncSeminorm`
  - Equinormedness & GKM corollary: `isEquinormed_truncSeminorm_iff_tendstoUniformlyOn`, `isEquinormed_truncSeminorm_iff_rpow`, `isEquinormed_truncSeminorm_iff_tendstoUniformlyOn_rpow`, `totallyBounded_iff_isEquinormed_sub_and_isBounded`, `isCompact_closure_iff_isEquinormed_sub_and_isBounded`
- **Section 4 — Main compactness criteria (`UniformDecay.lean`, `TailEstimates.lean`, `Compactness.lean`)**:
  - Repetition bound & dichotomy: `exists_nat_abs_optimalRearrangement_lt` (`mainlem1`), `truncNormPow`, `minEquinormIndex`, `isEquinormed_sub_of_bddAbove_minEquinormIndex` (`mainlem2`)
  - Uniform decay to `0` & `γ⁻¹` witness: `tendsto_zero_uniform_of_isBounded_and_isEquinormed` (`mainlem3`), `gamma`, `gammaInv`, `abs_le_gammaInv`, `invSqrtBasis`, `isCompact_closure_range_invSqrtBasis`, `not_memLorentzSeq_gammaInv_range_invSqrtBasis`
  - Head/tail functionals & Lemma 4.4 / Remark 4.2: `tailSeqLorentz`, `tailComplementPow` ($\tilde{S}_i$), `invWeight`, `normHead` ($H_i$), `normTail` ($\tilde{H}_i$), `weightHead` ($W_i$), `weightTail` ($\tilde{W}_i$), `tailNormPow` ($T_i$), `mainlem4_chain`, `isEquinormed_of_uniform_tailNormPow` (`mainrem2`)
  - Compactness theorems: `uniform_tailNormPow_sub` (`mainlem5`), `uniform_weightTail_of_isBounded_and_isEquinormed`, `uniform_tailNormPow_of_isBounded_and_isEquinormed` (`mainlem7`), `totallyBounded_iff_isBounded_and_isEquinormed`, `isCompact_closure_iff_isBounded_and_isEquinormed`, `isEquinormed_iff_uniform_normTail` (`mainth9`), `totallyBounded_iff_isBounded_and_uniform_normTail`, `isCompact_closure_iff_isBounded_and_uniform_normTail`
