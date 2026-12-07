# Evolutionary Approach to S-box Generation (`arXiv:2407.03510`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical foundations in Oleksandr Kuznetsov, Nikolay
Poluyanenko, Emanuele Frontoni, Marco Arnesano, and Oleksii Smirnov, *"Evolutionary Approach to
S-box Generation: Optimizing Nonlinear Substitutions in Symmetric Ciphers"* (`arXiv:2407.03510`).

## Source & Attribution

- **Title**: *Evolutionary Approach to S-box Generation: Optimizing Nonlinear Substitutions in Symmetric Ciphers*
- **Author(s)**: Oleksandr Kuznetsov, Nikolay Poluyanenko, Emanuele Frontoni, Marco Arnesano, Oleksii Smirnov
- **Copyright**: Copyright © 2024 Oleksandr Kuznetsov, Nikolay Poluyanenko, Emanuele Frontoni, Marco Arnesano, Oleksii Smirnov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.03510 (`arXiv:2407.03510v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This package formalizes all mathematical definitions, cryptographic criteria, algebraic-immunity
characterizations, search-operator properties, Walsh–Hadamard Spectrum (`WHS`) objective bounds,
and genetic-algorithm invariants presented in Sections 2–4 and Section 5.2 of `arXiv:2407.03510`:

- **Cryptographic properties of vectorial Boolean functions (S-boxes)** (Section 3,
  `paper.md:71-145`): Walsh–Hadamard transform, Parseval's identity, Hamming-distance and
  Reed–Muller (`RM(1, n)`) equivalence of nonlinearity, bent (`NL ≤ 120`) and balanced
  (`NL ≤ 118`) upper bounds for `8 × 8` S-boxes, balancedness characterizations, differential
  uniformity bounds, algebraic degree via unique multilinear extensions (ANF), and the
  finite-field inversion S-box (`δ ≤ 4`, `AI ≤ 2`).
- **Algebraic immunity & Gröbner basis theory** (Section 3, `paper.md:95-133`): exact Boolean
  quotient isomorphism (`ker(eval) = boolIdeal`), equivalence between the S-box Boolean relation
  ideal and the graph-indicator annihilator ideal, low algebraic immunity (`AI ≤ 2`) of
  finite-field inversion S-boxes (including AES at `n = 8`), and exact characterization of
  algebraic immunity via the unique graded reverse lexicographic (`DegRevLex`) reduced Gröbner
  basis.
- **Evolutionary operators, initialization, and the `WHS` objective** (Sections 2 & 4,
  `paper.md:27, 191-278`): exact `(2^8)! ∈ (10^506, 10^507)` search-space bounds, two-point
  segment crossover bijectivity analysis, two-element swap-mutation invariants, transitivity on
  bijective S-boxes, exact Walsh–Hadamard swap-delta (`∈ {-4, 0, 4}`) and `|ΔNL| ≤ 2` Lipschitz
  bounds, exact uniformity of the Fisher–Yates shuffle, and monotonicity, Parseval, bent,
  balanced, symmetry, and `L^∞` convergence theorems for the Clark et al. `WHS` objective.
- **Modified genetic algorithm and hill-climbing equivalence** (Sections 4.1, 4.5, 5.2,
  `paper.md:217-247, 285-299, 311-319`): lexicographic `(NL, -WHS)` ranking, elitist selection,
  early-stopping soundness, bijectivity and balancedness preservation, monotonicity of the best
  candidate, evaluation-budget bounds (`K_Sbox ≤ K_iter * K_pop * K_mut`, with equality on
  exhaustion), exact reduction at `K_pop = 1` to `(1 + K_mut)`-stochastic hill climbing, and
  concrete non-degenerate witnesses on both `3 × 3` (`cubicSBox3`) and `8 × 8` (`GaloisField 2 8`
  inversion) S-boxes.

**Empirical material outside deductive formalization**: Section 5's C++ high-performance
computing parameter sweep, empirical convergence plots (Figures 1–12), and Tables 1–2 empirical
iteration-count benchmarks are computational experiments rather than mathematical theorems and
are not formalized.

## Module Structure

All declarations live in `namespace Papers.arxiv_2407_03510` and are re-exported by
`Papers/arxiv_2407_03510.lean`:

| Module | Contents |
|---|---|
| `Papers/arxiv_2407_03510/Defs.lean` | Core definitions: `SBox`, `componentFunc`, `walshHadamard`, `nonlinearity`, `diffCount`, `differentialUniformity`, `anfPoly`, `boolAlgDegree`, `algebraicDegree`, `IsBalanced`, `sboxBooleanIdeal`, `graphIndicator`, `annihilatorIdeal`, `algebraicImmunity`, `fieldIdeal`, `sboxPolyIdeal`, `sboxLiftedIdeal`, `swapMutate`, `whsObjective`, `whsPaperObjective`. |
| `Papers/arxiv_2407_03510/CryptographicProperties.lean` | Fourier/Parseval bridge, Reed–Muller Hamming-distance equivalence, bent & balanced `8 × 8` nonlinearity bounds, balancedness equivalences, differential uniformity bounds, algebraic degree characterizations, and finite-field inversion S-box (`invSBox`, `δ ≤ 4`). |
| `Papers/arxiv_2407_03510/AlgebraicImmunity.lean` | Boolean quotient theorem, ideal vs. annihilator equivalence, `AI ≤ 2` for finite-field inversion, `DegRevLex` reduced Gröbner basis characterization, `3 × 3` witness (`cubicSBox3`), and formalization-note counterexamples. |
| `Papers/arxiv_2407_03510/MutationAndWHS.lean` | Search-space bounds, two-point crossover bijectivity analysis, swap-mutation transitivity & Walsh–Hadamard delta bounds, Fisher–Yates exact uniformity, and `WHS` objective theory. |
| `Papers/arxiv_2407_03510/GeneticAlgorithm.lean` | Lexicographic ranking, elitist selection, modified GA formalization, soundness/invariance/budget theorems, `K_pop = 1` hill-climbing equivalence, and `3 × 3` & `8 × 8` joint witnesses. |

## Upstream Libraries Reused

- `Mathlib`: finite fields (`GaloisField`, `ZMod 2`), `MvPolynomial`, `Ideal`, `Equiv.Perm`,
  `PMF`, `Real.rpow`, `ConvexOn`, and `Filter.Tendsto`.
- `Cslib`: `Cslib.BitString`, `Cslib.BooleanFunction` (`Cslib.Foundations.Data.BitString`).
- `CslibFrontier`: `Cslib.BooleanFunction.fourierCoeff`, `sum_fourierCoeff_sq_signVal`,
  `lowDegree`, `subsetMobius`, `multilinearExtension`, `Cslib.BitString.boolIdeal`,
  `ker_evalCubeHom`, `Cslib.Code.reedMuller`, `Cslib.Probability.PMF.uniformOfFintype`, and
  `uniformOfFintype_bind_map`.
- `TauCeti`: `TauCeti.MonomialOrder.degRevLex`, `TauCeti.DegRevLex.monotone_degree`,
  `MonomialOrder.IsReducedGroebnerBasis`, and `existsUnique_isReducedGroebnerBasis`.

## Statement Correspondence

| Source Reference (`paper.md`) | Lean Declaration (`Papers.arxiv_2407_03510.*`) | Status |
|---|---|---|
| Search space size `(2^8)! ≈ 10^506` (`paper.md:27`) | `card_bijective_sbox`, `card_bijective_sbox_eight_bounds` | Proved |
| Nonlinearity via Walsh–Hadamard & Hamming distance to `RM(1, n)` (`paper.md:77-81`) | `walshHadamard_eq_two_pow_mul_fourierCoeff`, `sum_walshHadamard_sq`, `mem_reedMuller_one_iff_affine`, `nonlinearity_le_hammingDist_reedMuller`, `exists_hammingDist_reedMuller_eq_nonlinearity` | Proved |
| Bent & balanced `8 × 8` nonlinearity upper bounds (`NL ≤ 120`, `NL ≤ 118`) (`paper.md:77, 88`) | `nonlinearity_le_bent_bound`, `nonlinearity_le_120_eight`, `four_dvd_walshHadamard_of_isBalanced`, `nonlinearity_le_118_of_isBalanced_eight` | Proved |
| Balancedness characterizations (`paper.md:88`) | `isBalanced_iff_card_fiber`, `isBalanced_iff_bijective`, `isBalanced_iff_walshHadamard_zero` | Proved |
| Differential uniformity properties (`paper.md:83-85`) | `even_diffCount`, `even_differentialUniformity`, `two_le_differentialUniformity`, `sum_diffCount_eq`, `differentialUniformity_le_two_pow`, `differentialUniformity_symm` | Proved |
| Algebraic degree via ANF / Reed–Muller (`paper.md:86`) | `boolAlgDegree_le_iff_mem_lowDegree`, `boolAlgDegree_le_iff_mem_reedMuller`, `algebraicDegree_eq_sup_coord`, `algebraicDegree_le_sub_one_of_isBalanced` | Proved |
| Finite-field inversion S-box (`AES` archetype: `δ ≤ 4`, `AI ≤ 2`) (`paper.md:127`) | `invSBox`, `invSBox_bijective`, `invSBox_isBalanced`, `invSBox_differentialUniformity_le_four`, `invSBox_algebraicImmunity_le_two`, `exists_galoisField_linearEquiv` | Proved |
| Algebraic immunity: ideal vs. graph-indicator annihilator equivalence (`paper.md:95-115`) | `ker_evalBoolHom_eq_fieldIdeal`, `mem_sboxLiftedIdeal_iff_eval_mem`, `sboxBooleanIdeal_eq_annihilatorIdeal`, `algebraicImmunity_eq_minAnnihilatorDegree`, `one_le_algebraicImmunity` | Proved |
| DegRevLex reduced Gröbner basis characterization of `AI(S)` (`paper.md:103`) | `totalDegree_eq_degRevLex_degree`, `min_totalDegree_eq_min_degRevLex_groebner`, `mem_restrictDegree_of_mem_reducedGroebnerBasis`, `existsUnique_degRevLex_reducedGroebnerBasis`, `algebraicImmunity_eq_degRevLex_reducedGroebnerBasis` | Proved |
| Two-point segment crossover bijectivity analysis (`paper.md:191-199`) | `twoPointCrossover`, `bijective_twoPointCrossover_fst_iff`, `twoPointCrossover_not_always_bijective` | Proved |
| Swap-mutation invariants, transitivity, and Walsh–Hadamard swap delta (`paper.md:242, 249-256`) | `swapMutate_bijective_iff`, `swapMutate_isBalanced_iff`, `exists_swapSeq_eq_of_bijective`, `walshHadamard_swapMutate_sub`, `walshHadamard_swapMutate_sub_mem`, `abs_nonlinearity_swapMutate_sub_le` | Proved |
| Fisher–Yates uniform initialization (`paper.md:240-241`) | `fisherYatesPMF`, `fisherYatesPMF_eq_uniform`, `fisherYatesSBoxPMF`, `fisherYatesSBoxPMF_eq_uniform` | Proved |
| Clark et al. `WHS` objective properties & `L^∞` limit (`paper.md:258-278`) | `whsObjective_nonneg`, `whsObjective_zero_two`, `maxAbsWalsh_rpow_le_whsObjective`, `nonlinearity_ge_of_whsObjective`, `whsObjective_le_parseval_bound`, `whsObjective_ge_bent_bound`, `whsObjective_ge_balanced_bound`, `tendsto_whsObjective_rpow_inv`, `whsObjective_swap_indices`, `whsObjective_symm` | Proved |
| Modified GA soundness, invariance, elitism, and `K_Sbox` budget (`paper.md:217-247, 285-299`) | `modifiedGA`, `modifiedGA_sound`, `modifiedGA_bijective`, `modifiedGA_isBalanced`, `modifiedGA_best_monotone`, `modifiedGA_evalCount_le`, `modifiedGA_evalCount_eq_of_none` | Proved |
| Structural equivalence to stochastic hill climbing at `K_pop = 1` (`paper.md:311-319`) | `stochasticHillClimb`, `modifiedGA_kPop_one_eq_hillClimb` | Proved |
| Non-degenerate concrete `3 × 3` and `8 × 8` witnesses | `cubicSBox3_bijective`, `cubicSBox3_nonlinearity`, `cubicSBox3_differentialUniformity`, `cubicSBox3_algebraicImmunity`, `modifiedGA_cubic3_witness`, `paper_eight_by_eight_witness` | Proved |

## Formalization Notes

1. **Graph-indicator quantifier (`paper.md:111`, `arXiv:2407.03510`)**: The indicator function
   `G(x, y)` of the S-box graph is printed in `paper.md:111` as `G(x, y) = 1` iff
   `∀ i, j: f_i(x) = y_j`, whereas the intended graph indicator requires matching indices
   `∀ i: f_i(x) = y_i` (`graphIndicator`). Under the literal cross-index condition
   (`literalGraphIndicator`), the linear polynomial `y_0 + y_1` annihilates `literalGraphIndicator S`
   for every S-box with `m ≥ 2` (`Papers.arxiv_2407_03510.literalGraphIndicator_minAnnihilatorDegree_le_one`),
   yielding minimum annihilator degree `≤ 1` even when `algebraicImmunity S = 2`, as witnessed on
   the bijective `3 × 3` S-box `cubicSBox3`
   (`Papers.arxiv_2407_03510.literalGraphIndicator_annihilator_counterexample`). The main
   equivalence theorem (`algebraicImmunity_eq_minAnnihilatorDegree`) uses the intended diagonal
   indicator `graphIndicator`.
2. **Boolean quotient / field equations in `I(S)` (`paper.md:95-100`, `arXiv:2407.03510`)**:
   The text writes `I(S) = (y_1 - f_1(x), ..., y_m - f_m(x))` without explicitly displaying the
   field-equation generators `x_i^2 - x_i` and `y_j^2 - y_j` of the Boolean ring
   `𝔽₂[x, y] / (x_i^2 - x_i, y_j^2 - y_j)`. Without adjoining `fieldIdeal (n + m)`, the raw
   polynomial ideal `sboxPolyIdeal S` can have strictly larger minimum total degree than
   `algebraicImmunity S`: for `and3SBox : SBox 3 1` (`x ↦ x_0 x_1 x_2`), every nonzero element of
   `sboxPolyIdeal and3SBox` has total degree at least `3`, whereas `algebraicImmunity and3SBox ≤ 2`
   via `(1 + x_0) y_0` (`Papers.arxiv_2407_03510.rawPolyIdeal_degree_counterexample`). Working
   with `sboxLiftedIdeal S = sboxPolyIdeal S ⊔ fieldIdeal (n + m)` restores exact agreement with
   the Boolean quotient ideal (`mem_sboxLiftedIdeal_iff_eval_mem`) and with the `DegRevLex`
   reduced Gröbner basis (`algebraicImmunity_eq_degRevLex_reducedGroebnerBasis`).
3. **Bijectivity under two-point segment crossover (`paper.md:191-199`, `arXiv:2407.03510`)**:
   Naive two-point segment splicing (`twoPointCrossover`) between two bijective S-boxes yields a
   bijective offspring if and only if the two parents map the spliced index window to the exact
   same set of outputs (`Papers.arxiv_2407_03510.bijective_twoPointCrossover_fst_iff`), and fails
   in general (`Papers.arxiv_2407_03510.twoPointCrossover_not_always_bijective`), explaining why
   the paper's modified genetic algorithm removes crossover and operates exclusively via
   bijectivity-preserving two-element swap mutations (`swapMutate_bijective_iff`).
4. **Early-stopping threshold typography (`paper.md:231`, `arXiv:2407.03510`)**: The pseudocode
   guard on `paper.md:231` has an OCR artifact (`If N_f \( 1 0 1 0 s`); `paper.md:275` and
   `paper.md:298` specify the intended condition `NL(S') ≥ 104`, formalized parametrically as
   `targetNL ≤ nonlinearity S'` in `mutateParent` and `modifiedGA`.
5. **Index-label conventions in the `WHS` formula (`paper.md:262-267`, `arXiv:2407.03510`)**:
   The informal prose at `paper.md:266-267` swaps the verbal descriptions of the outer and inner
   summation indices relative to the formula at `paper.md:262`. For every bijective `n × n` S-box
   `S`, swapping the two summation roles leaves `WHS(S; X, R)` strictly unchanged
   (`Papers.arxiv_2407_03510.whsObjective_swap_indices`).
