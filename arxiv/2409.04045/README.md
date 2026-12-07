# Extending a Result of Carlitz and McConnel to Polynomials Which Are Not Permutations (`arXiv:2409.04045`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (with standard axioms) of:

> Bence Csajbók, *"Extending a result of Carlitz and McConnel to polynomials which are not permutations"*, [arXiv:2409.04045](https://arxiv.org/abs/2409.04045) (`arXiv:2409.04045v1`).

## Source & Attribution

- **Title**: *Extending a result of Carlitz and McConnel to polynomials which are not permutations*
- **Author(s)**: Bence Csajbók
- **Source**: [https://arxiv.org/abs/2409.04045](https://arxiv.org/abs/2409.04045) (formalized version: [`arXiv:2409.04045v1`](https://arxiv.org/abs/2409.04045v1), 2024-09-06)
- **Copyright**: Copyright © 2024 Bence Csajbók (retained by the original author / copyright holder under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2409_04045.lean` and `Papers/arxiv_2409_04045/**/*.lean`) and accompanying `README.md` files are an AI-generated formalization adapted from the source preprint: informal definitions, lemmas, theorems, and corollaries were translated into Lean 4 declarations with machine-checked proofs. Nothing in this formalization implies endorsement by, or affiliation with, the original author or copyright holder.

## Mathematical Scope & Foundations

- **Foundations**: Every declaration in `Papers.arxiv_2409_04045` and its finite-field direction dependencies is proved without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **`megatheorem`s used**: None (`0`). All cited background theorems — including the Ball–Blokhuis–Brouwer–Storme–Szőnyi (1999) and Ball (2003) Direction Theorem, Yip's (2024) permutation rigidity theorem (`arXiv:2407.21362`, Theorem 1.2), the Carlitz (1960) and McConnel (1963) theorem, and the McGuire–Göloğlu (2014) additive direction theorem — are proved under standard Lean axioms.
- **Open-conjecture / conditional hypotheses used**: None (`0`).
- **Scope**: Covers all compiled definitions, background results, theorems, and corollaries of `arXiv:2409.04045v1` (Sections 1–2).
- **Formalization notes**: None (`## Formalization Notes`).

## Mathematical Carriers & Definitions

- **Finite fields and univariate polynomials**: arbitrary `[Field F] [Finite F]` of cardinality `Nat.card F` and prime characteristic `ringChar F`, together with `Polynomial F` and `Polynomial.IsPermutation` (`PaperLib.FieldTheory.Finite.PermutationPolynomial`).
- **Direction sets and line intersection counts**: `FiniteField.directionSet` and `FiniteField.lineIntersectionCount` (`PaperLib.FieldTheory.FiniteDirection.Defs`).
- **Nonzero-inversion sets and power subgroups**: `FiniteField.nonzeroInvSet A = {x : F | x ≠ 0 ∧ x⁻¹ ∈ A}` (modeling $A^{-1} = \{a^{-1} : a \in A \setminus \{0\}\}$ while guarding against `0⁻¹ = 0`), `Pointwise` set multiplication `A * B`, and `FiniteField.powSet F d = {x ^ d | x ≠ 0}` (`PaperLib.FieldTheory.FiniteDirection.CarlitzMcConnel`).
- **Linearized polynomials**: `Polynomial.IsQLinearized` (`PaperLib.FieldTheory.Finite.LinearizedPolynomial`).

All paper-specific declarations live in `namespace Papers.arxiv_2409_04045`.

## Module Mapping (`arXiv:2409.04045v1`)

| Module | Source items (`arXiv:2409.04045v1`) | Main Lean declarations |
|:--- |:--- |:--- |
| `PaperLib/FieldTheory/FiniteDirection/CarlitzMcConnel.lean` | Reusable foundations: $A^{-1}$, $M_d$, $p$-linearized representation of additive maps, BBBSSz–Ball affine theorem, Yip's Theorem 1.2, Carlitz–McConnel theorem | `FiniteField.nonzeroInvSet`, `FiniteField.powSet`, `FiniteField.exists_pLinearized_poly_of_addMonoidHom`, `FiniteField.exists_addMonoidHom_add_const_of_ncard_directionSet_le`, `FiniteField.exists_const_add_mul_pow_char_of_bijective`, `FiniteField.exists_const_add_mul_pow_char_of_directionSet_subset_powSet` |
| [`Prelims.lean`](Papers/arxiv_2409_04045/Prelims.lean) | Section 1: degree-$< q$ polynomial representation, additive & affine polynomial functions, Result 1.1, Result 1.2 | `existsUnique_poly_natDegree_lt_eval_eq`, `IsAdditiveFun`, `isAdditiveFun_iff_exists_pLinearized_poly`, `isAdditiveFun_iff_exists_frobenius_sum`, `IsAffinePolyFun`, `IsAffinePolyFun.directionSet_eq`, `carlitz_mcconnel`, `bbbssz_ball_affine`, `bbbssz_ball_affine_poly` |
| [`MainTheorems.lean`](Papers/arxiv_2409_04045/MainTheorems.lean) | Section 2: Theorem 2.1 and Theorem 2.2 | `directionSet_sub_mul_sub`, `directionSet_comp_add`, `ncard_directionSet_sub_ratio_ge_of_lineIntersectionCount_fun`, `ncard_directionSet_sub_ratio_ge_of_lineIntersectionCount`, `isPermutation_of_ncard_directionSet_ratio_lt`, `bijective_eval_of_ncard_directionSet_ratio_lt` |
| [`Corollaries.lean`](Papers/arxiv_2409_04045/Corollaries.lean) | Section 1 Result 1.3, Section 2 Corollary 2.3, Corollary 2.4 (Sziklai's conjecture), Corollary 2.5, and finite-field witnesses | `bijective_of_ncard_directionSet_ratio_le_half`, `isPermutation_of_ncard_directionSet_ratio_le_half`, `sziklai_conjecture`, `sziklai_conjecture_poly`, `mcguire_gologlu`, `exists_mul_pow_char_add_const_of_ncard_triple_ratio_le_half`, `exists_poly_eq_mul_X_pow_char_add_C_of_ncard_triple_ratio_le_half` |

## Explicit Witnesses & Sharpness Checks

- **Carlitz–McConnel witness (`GaloisField 3 2`)**: `FiniteField.witness_carlitzMcConnel_galoisField_three_two` verifies that $x \mapsto x^3$ over $\mathbb{F}_9$ ($d = 2 \mid 8$) determines slopes in $M_2(\mathbb{F}_9)$.
- **Sharpness of $(q + 1) / 2$ in Yip's Theorem (`ZMod 5`)**: `FiniteField.witness_cube_zmod_five` shows that the permutation $x \mapsto x^3$ on $\mathbb{F}_5$ is not of the form $a x^{5^k} + b$ and has $|D_f^{-1} \cup D_f^{-1} D_f D_f^{-1}| = 4 > (5 + 1) / 2 = 3$.
- **Sharpness of Theorem 2.1 (`ZMod 5`)**: `witness_main_theorem_quad_zmod_five` verifies that $y = 1$ meets $X^2 \in \mathbb{F}_5[X]$ in $k = 2$ points and attains $|D_f^{-1} D_f| = 5 - 2 + 2 = 5$.
- **Theorem 2.2 & Sziklai's Conjecture outside odd-$q$ / even-$d$ (`GaloisField 2 4`)**: `witness_main2_frobenius_galoisField_two_four` and `witness_sziklai_odd_index_galoisField_two_four` verify Theorem 2.2 ($|D_f^{-1} D_f| = 5 < 16 - 4 + 2 = 14$ for $X^4 \in \mathbb{F}_{16}[X]$) and Sziklai's conjecture at even field order $q = 16$ and odd index $d = 3 \mid 15$ on both the non-affine-linear Frobenius map $x \mapsto x^4$ and a non-permutation constant function.

## Building

```bash
lake build
```
