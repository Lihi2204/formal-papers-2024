# Classification of $\lambda$-Homomorphic Braces on $\mathbb{Z}^2$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of T. Nasybullov and I. Novikov, *"Classification of $\lambda$-homomorphic braces on $\mathbb{Z}^2$"* (`arXiv:2408.06589v1`), proving all definitions, lemmas, and theorems under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Classification of $\lambda$-homomorphic braces on $\mathbb{Z}^2$*
- **Author(s)**: T. Nasybullov, I. Novikov
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2408.06589 (`arXiv:2408.06589v1`, 2024-08-12); arXiv math.GR (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

- **Skew brace & $\lambda$-homomorphic preliminaries (Section 2, Lemmas 1–3)**: Formalized on canonical `SkewLeftBrace` and `LeftBrace` carriers in `PaperLib.Algebra.SkewBrace.Holomorph` and `PaperLib.Algebra.SkewBrace.LambdaHomomorphic` (`Holomorph.IsRegularSubgroup`, `SkewLeftBrace.regularSubgroup`, `SkewLeftBrace.regularSubgroupBraceEquiv`, `SkewLeftBraceOn.equivRegularSubgroup`, `SkewLeftBrace.IsLambdaHomomorphic`, `LeftBrace.ofLambdaHomOnGenerators`, and `SkewLeftBrace.existsUnique_lambdaHom_of_isLambdaHomomorphic`).
- **Torsion orders & centralizers in $\mathrm{GL}_2(\mathbb{Z})$ (Section 2, Lemmas 4–5)**: Formalized on `GL (Fin 2) ℤ` in `PaperLib.LinearAlgebra.GeneralLinearGroup.IntegralRankTwo` and `PaperLib.LinearAlgebra.GeneralLinearGroup.RankTwoCentralizer` (`orderOf_eq_one_iff` through `orderOf_eq_six_iff`, `orderOf_mem_of_int`, `centralizer_eq_of_orderOf_eq_two` through `centralizer_eq_of_orderOf_eq_six`, and `exists_orderOf_eq_zero_centralizer_eq`).
- **Generating-set matrix characterization (Section 3, Lemma 6)**: `Papers.arxiv_2408_06589.lemma6_generator_conditions_iff` proves that automorphisms $\varphi, \psi \in \mathrm{GL}_2(\mathbb{Z})$ assigned to the standard basis $\{(1,0), (0,1)\}$ of $\mathbb{Z} \times \mathbb{Z}$ induce a $\lambda$-homomorphic brace iff $\varphi\psi = \psi\varphi$ and the four matrix power relations (`SatisfiesBraceMatrixEqs`) hold.
- **Complete 12-case matrix classification (Section 1 Table 1 & Section 3 Theorem 1)**: `Papers.arxiv_2408_06589.theorem1_iff` proves `SatisfiesBraceMatrixEqs φ ψ ↔ SatisfiesTable1 φ ψ`, covering finite orders $|\varphi| \in \{1, 2, 3, 4, 6\}$ (`theorem1_order2_necessary`, `theorem1_order3_necessary`, `theorem1_order4_necessary`, `theorem1_order6_necessary`), infinite order $|\varphi| = \infty$ (`theorem1_infinite_order_necessary`), coordinate-swap symmetry (`SatisfiesTable1.swap_conj`, `SatisfiesBraceMatrixEqs.swap_conj`), and converse sufficiency across all twelve Table 1 cases (`theorem1_sufficient`).
- **Classification of $\lambda$-homomorphic braces on $\mathbb{Z}^2$ (Section 1 & Section 3, Theorem A)**: `Papers.arxiv_2408_06589.z2LambdaLeftBrace` constructs the $\lambda$-homomorphic `LeftBrace (ℤ × ℤ)` for every Table 1 pair $(\varphi, \psi)$, and `Papers.arxiv_2408_06589.theoremA_classification` / `theoremA_iff` prove that every $\lambda$-homomorphic left brace $B$ with additive group $\mathbb{Z} \times \mathbb{Z}$ has multiplication $(a_1, a_2) \odot (b_1, b_2) = (a_1, a_2) + \varphi^{a_1}\psi^{a_2}(b_1, b_2)$ for a Table 1 pair $(\varphi, \psi)$.
- **Specializations & Non-vacuity**: `bardakov_neshchadim_yadav_family1` and `bardakov_neshchadim_yadav_family2` recover both infinite families of Bardakov, Neshchadim, and Yadav (2022) as Cases 1.2 and 4.1, and `witness_case1_1` through `witness_case4_2` exhibit concrete matrices in every Table 1 family.

## Section-to-Module Map

| Source Section (`arXiv:2408.06589v1`) | Lean Module | Key Declarations |
|---|---|---|
| Section 1 (`Table 1`, `Theorem A`, Eq. (3)) | `Papers/arxiv_2408_06589/Defs.lean`, `Papers/arxiv_2408_06589/Classification.lean` | `IsCongruentMod`, `Table1Case1_1` .. `Table1Case4_2`, `SatisfiesTable1`, `z2LambdaLeftBrace`, `theoremA_classification`, `theoremA_iff`, `bardakov_neshchadim_yadav_family1`, `bardakov_neshchadim_yadav_family2`, `witness_case1_1` .. `witness_case4_2` |
| Section 2 (Lemmas 1–3: holomorph & $\lambda$-homomorphic braces) | `PaperLib/Algebra/SkewBrace/LambdaHomomorphic.lean` | `SkewLeftBraceOn.equivRegularSubgroup`, `Holomorph.graphSubgroup`, `Holomorph.exists_subgroup_coe_eq_graphSet_iff`, `SkewLeftBrace.IsLambdaHomomorphic`, `SkewLeftBrace.addGraphSet_lambdaAddGroupHom`, `LeftBrace.ofLambdaHomOnGenerators`, `SkewLeftBrace.existsUnique_lambdaHom_of_isLambdaHomomorphic` |
| Section 2 (Lemmas 4–5: orders & centralizers in $\mathrm{GL}_2(\mathbb{Z})$) | `PaperLib/LinearAlgebra/GeneralLinearGroup/IntegralRankTwo.lean`, `PaperLib/LinearAlgebra/GeneralLinearGroup/RankTwoCentralizer.lean` | `orderOf_eq_one_iff` .. `orderOf_eq_six_iff`, `orderOf_mem_of_int`, `centralizer_eq_of_orderOf_eq_two` .. `centralizer_eq_of_orderOf_eq_six`, `exists_orderOf_eq_zero_centralizer_eq` |
| Section 3 (`Lemma 6`, Eqs. (4)) | `Papers/arxiv_2408_06589/Defs.lean` | `SatisfiesBraceMatrixEqs`, `addAutZ2MulEquivGL2`, `z2ActionHom`, `lemma6_generator_conditions_iff` |
| Section 3 (`Theorem 1`, Cases 1–4) | `Papers/arxiv_2408_06589/FiniteOrderCases.lean` | `theorem1_order2_necessary`, `theorem1_order3_necessary`, `theorem1_order4_necessary`, `theorem1_order6_necessary`, `table1_finite_order_sufficient` |
| Section 3 (`Theorem 1`, Case 5 & `Theorem A`) | `Papers/arxiv_2408_06589/Classification.lean` | `theorem1_infinite_order_necessary`, `table1_case1_2_sufficient`, `theorem1_necessary`, `theorem1_sufficient`, `theorem1_iff`, `theoremA_classification`, `theoremA_iff` |
