# Schur Rings over Free Abelian Group of Rank Two (`arXiv:2402.00383`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gang Chen, Jiawei He, and Zhiman Wu, *Schur rings over Free Abelian Group of Rank Two* (`arXiv:2402.00383`, DOI: `10.1016/j.jalgebra.2024.07.042`, *Journal of Algebra*).

## Overview & Scope

All results in this formalization are proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

We formalize the general theory of Schur rings over arbitrary (including infinite) groups in reusable `PaperLib.Algebra.SchurRing.*` modules and prove the full classification of Schur rings $\mathcal{A}$ over $G = \langle a \rangle \times \langle b \rangle \cong \mathbb{Z} \times \mathbb{Z}$ over an arbitrary field $\mathbb{F}$ of characteristic $0$ such that $\langle a^k \rangle$ is an $\mathcal{A}$-subgroup for some nonzero integer $k$:

- **Formalization note and adjusted formulation (Subcase 2.4 / Type `(viii)`)**: As documented in [Formalization Notes](#formalization-notes), the claimed eighth partition `typeVIIIPartition n` in Theorem 1.1 `(viii)` and Subcase 2.4 (`Schur_rings_over_Z_times_Z.tex:277-285, 920-961`) does **not** span a Schur ring over $\mathbb{Z} \times \mathbb{Z}$ over any characteristic-$0$ field: for $D = \{b, a^n b^{-1}\}$ ($n \neq 0$), $\underline{D}^2 = b^2 + a^{2n}b^{-2} + 2a^n$ has coefficient $2 \neq 0$ at $a^n$ and $0$ at $a^{-n} \neq a^n$, violating constancy on $\{a^n, a^{-n}\}$. We formally prove `Papers.arxiv_2402_00383.subcase_2_4_impossible` and `Papers.arxiv_2402_00383.not_exists_typeVIII_schurRing`, establish the sharp seven-family classification showing that **all** realized Schur rings satisfying the hypothesis of Theorem 1.1 are traditional (`Papers.arxiv_2402_00383.theorem_1_1_sharp`, `Papers.arxiv_2402_00383.theorem_1_1_all_traditional`), also derive the literal eight-case disjunction (`Papers.arxiv_2402_00383.theorem_1_1_classification`), verify non-vacuity and pairwise distinctness of all seven realized families (`Papers.arxiv_2402_00383.theorem_1_1_types_realized`, `Papers.arxiv_2402_00383.theorem_1_1_types_distinct`), and formalize the combinatorial non-orbit and non-tensor-product proofs on `typeVIIIPartition n` (`Papers.arxiv_2402_00383.not_orbit_typeVIIIPartition`, `Papers.arxiv_2402_00383.not_tensorProd_typeVIIIPartition`).
- **Factor ordering in Type `(iii)`**: In the paper, Type `(iii)` is written $\mathbb{F}[\mathcal{Z}] \otimes \mathbb{F}[\mathcal{Z}]^{\pm}$ in both Subcase 1.2 (where $\langle a \rangle$ is discrete and $\langle b \rangle$ is symmetric) and Subcase 2.1 (where $\langle a \rangle$ is symmetric and $\langle b \rangle$ is discrete). In Lean these are distinguished as `typeIIIa F` and `typeIIIb F` and shown to be intertwined by swapping the two factors (`Papers.arxiv_2402_00383.theorem_1_1_typeIII_swap`).

## Module Map

### Paper Modules (`Papers.arxiv_2402_00383`)
- `Papers/arxiv_2402_00383.lean`: Umbrella export for the formalization.
- `Papers/arxiv_2402_00383/Defs.lean`: Carrier `Z2 = Multiplicative ℤ × Multiplicative ℤ`, generators `genA`/`genB`, coordinate constructor `elem`, automorphisms `autPhi1`/`autPhi2`, the seven realized families `typeI`, `typeII`, `typeIIIa`, `typeIIIb`, `typeIV`, `typeV`, `typeVI`, `typeVII`, and the partition `typeVIIIPartition`.
- `Papers/arxiv_2402_00383/BasicSetB.lean`: Reduction from $\langle a^k \rangle$ ($k \neq 0$) to $\langle a \rangle$ (and symmetrically for $b$), basic-set dichotomy on $\langle a \rangle$, Claims 1–3, Theorem 3.1, and Corollary 3.1.
- `Papers/arxiv_2402_00383/Case1And2Early.lean`: Case 1 (Subcases 1.1–1.3), Case 2 (Subcases 2.1–2.4), impossibility of Subcase 2.4, Type `(viii)` disproof `not_exists_typeVIII_schurRing`, and non-orbit / non-tensor-product proofs on `typeVIIIPartition n`.
- `Papers/arxiv_2402_00383/Subcase25.lean`: Subcase 2.5 and Claims 4–6 establishing `typeVII`.
- `Papers/arxiv_2402_00383/Main.lean`: Main classification theorems (`theorem_1_1_sharp`, `theorem_1_1_classification`, `theorem_1_1_all_traditional`), factor symmetry of Type `(iii)`, non-triviality / non-wedge-product theorems on `Z2`, and non-vacuity and pairwise distinctness witnesses for all seven families.

### Reusable Schur Ring Modules (`PaperLib.Algebra.SchurRing.*`)
- `PaperLib/Algebra/SchurRing/Defs.lean`: `Algebra.SchurRing F G`, simple quantities, Hadamard product, star involution, $\mathcal{A}$-sets, and $\mathcal{A}$-subgroups.
- `PaperLib/Algebra/SchurRing/BasicExt.lean`: Singleton translation lemma, Wielandt–BBHMT characterization, coefficient-map closure, Schur–Wielandt principle, subgroup generation by supports, restriction to $\mathcal{A}$-subgroups, and homomorphic/quotient images.
- `PaperLib/Algebra/SchurRing/Traditional.lean`: Discrete, trivial, tensor-product, orbit, symmetric, wedge-product, and traditional Schur rings.
- `PaperLib/Algebra/SchurRing/Abelian.lean`: Frobenius maps on abelian group rings, torsion subgroup as an $\mathcal{A}$-subgroup, and the classification of Schur rings over the infinite cyclic group.

## Paper-to-Lean Correspondence

| Paper Item (`Schur_rings_over_Z_times_Z.tex`) | Lean Declaration |
|---|---|
| Definition 2.1 (`L295-301`) | `Algebra.SchurRing` |
| Lemma 2.1 (`L326-329`) | `Algebra.SchurRing.mul_left_mem_basicSets_of_singleton`, `Algebra.SchurRing.mul_right_mem_basicSets_of_singleton` |
| Theorem 2.1 (`L333-334`) | `Algebra.SchurRing.exists_schurRing_eq_of_span_iff`, `Algebra.SchurRing.exists_schurRing_toSubalgebra_eq_iff` |
| Proposition 2.1 (`L343-345`) | `Algebra.SchurRing.applyFun_mem` |
| Corollary 2.1 (`L349-354`) | `Algebra.SchurRing.isASet_coeff_eq` |
| Proposition 2.2 (`L361-363`) | `Algebra.SchurRing.isASubgroup_closure_support` |
| Lemma 2.2 (`L372-373`) | `Algebra.SchurRing.map`, `Algebra.SchurRing.quotient` |
| Section 2.2 Traditional Schur rings (`L381-414`) | `Algebra.SchurRing.discrete`, `Algebra.SchurRing.trivial`, `Algebra.SchurRing.tensorProd`, `Algebra.SchurRing.orbit`, `Algebra.SchurRing.IsWedgeProduct`, `Algebra.SchurRing.IsTraditional` |
| Theorem 2.2 (`L418-419`) | `Algebra.SchurRing.schurRing_infiniteCyclic_dichotomy`, `Algebra.SchurRing.schurRing_multiplicativeInt_dichotomy` |
| Lemma 3.1 (`L433-434`) | `Algebra.SchurRing.frobeniusMap_mem`, `Algebra.SchurRing.frobeniusMap_mem_of_torsionFree` |
| Lemma 3.2 (`L437-438`) | `Algebra.SchurRing.isASubgroup_torsion`, `Algebra.SchurRing.isASubgroup_torsion_of_exponent_ne_zero` |
| Reduction $\langle a^k \rangle \to \langle a \rangle$ (`L446-464`) | `Papers.arxiv_2402_00383.isASubgroup_zpowers_genA_of_zpow` |
| Claim 1 (`L529-540`) | `Papers.arxiv_2402_00383.claim1_slice_card_le_two` |
| Claim 2 (`L542-588`) | `Papers.arxiv_2402_00383.claim2_slice_card_eq` |
| Claim 3 (`L630-648`) | `Papers.arxiv_2402_00383.claim3_not_two_j1_eq_neg_i2` |
| Theorem 3.1 (`L479-493`) | `Papers.arxiv_2402_00383.theorem_3_1_basicSet_genB` |
| Corollary 3.1 (`L663-676`) | `Papers.arxiv_2402_00383.corollary_3_1_of_singleton` |
| Case 1 (`L723-776`) | `Papers.arxiv_2402_00383.case1_not_iii`, `case1_not_v`, `subcase_1_1`, `subcase_1_2`, `subcase_1_3` |
| Case 2, Subcases 2.1–2.3 (`L781-916`) | `Papers.arxiv_2402_00383.subcase_2_1`, `subcase_2_2`, `subcase_2_3` |
| Case 2, Subcase 2.4 / Type `(viii)` (`L277-285, 920-961`) | `Papers.arxiv_2402_00383.subcase_2_4_impossible`, `not_exists_typeVIII_schurRing` (see `## Formalization Notes`) |
| Case 2, Subcase 2.5 & Claims 4–6 (`L965-1099`) | `Papers.arxiv_2402_00383.claim4_not_inv_pair`, `claim5_not_refl_pair`, `claim6_not_cross_pair`, `subcase_2_5_classification` |
| Non-traditionality checks on Type `(viii)` (`L1104-1137`) | `Papers.arxiv_2402_00383.not_isTrivial_Z2`, `not_isWedgeProduct_Z2`, `not_orbit_typeVIIIPartition`, `not_tensorProd_typeVIIIPartition` |
| Theorem 1.1 (`L258-285`) | `Papers.arxiv_2402_00383.theorem_1_1_sharp`, `theorem_1_1_classification`, `theorem_1_1_all_traditional`, `theorem_1_1_types_realized`, `theorem_1_1_types_distinct` |

## Formalization Notes

**Paper**: Gang Chen, Jiawei He, and Zhiman Wu, *Schur rings over Free Abelian Group of Rank Two*, `arXiv:2402.00383` (DOI: `10.1016/j.jalgebra.2024.07.042`, *Journal of Algebra*).
**Source file**: `Schur_rings_over_Z_times_Z.tex`.

### 1. Theorem 1.1 (viii) and Subcase 2.4: The Claimed Eighth Partition Is Not a Schur Ring

- **Location**: Theorem 1.1 `(viii)` and closing sentence (`Schur_rings_over_Z_times_Z.tex:277-285`), Subcase 2.4 (`Schur_rings_over_Z_times_Z.tex:920-961`), and the non-traditionality proof (`Schur_rings_over_Z_times_Z.tex:1104-1137`).
- **Claimed statement**: Over any field $\mathbb{F}$ of characteristic $0$ and $G = \langle a \rangle \times \langle b \rangle \cong \mathbb{Z} \times \mathbb{Z}$, for any fixed $n \in \mathbb{Z} \setminus \{0\}$, the partition
  $$\mathcal{D}_n = \bigl\{\{a^i, a^{-i}\} : i \in \mathbb{Z}\bigr\} \cup \bigl\{\{a^{nj+i} b^{-j}, a^i b^j\} : i, j \in \mathbb{Z},\, j \neq 0\bigr\}$$
  spans a non-traditional Schur ring over $\mathbb{Z} \times \mathbb{Z}$ (arising in Subcase 2.4, where the basic set containing $a$ is $\{a, a^{-1}\}$ and the basic set containing $b$ is $\{a^n b^{-1}, b\}$).
- **Counterexample (under all standing hypotheses)**: Take the basic set $D = \{b, a^n b^{-1}\} \in \mathcal{D}_n$ (corresponding to $i = 0, j = 1$). Its simple quantity $\underline{D} = b + a^n b^{-1} \in \mathbb{F}[G]$ satisfies
  $$\underline{D}^2 = (b + a^n b^{-1})^2 = b^2 + a^{2n} b^{-2} + 2 a^n.$$
  Because $n \neq 0$, the elements $a^n$ and $a^{-n}$ are distinct in $\mathbb{Z} \times \mathbb{Z}$ and belong to the same putative basic set $\{a^n, a^{-n}\} \in \mathcal{D}_n$. However, the coefficient of $\underline{D}^2$ at $a^n$ is $2 \neq 0$ (since $\mathrm{char}(\mathbb{F}) = 0$), while its coefficient at $a^{-n}$ is $0$. Therefore $\underline{D}^2 \notin \mathrm{Span}_{\mathbb{F}}\{\underline{C} : C \in \mathcal{D}_n\}$, so $\mathcal{D}_n$ fails axiom (3) of a Schur ring. (At $n = 0$, the same obstruction occurs for $\{a b, a b^{-1}\}$, whose square has coefficient $2$ at $a^2$ and $0$ at $a^{-2}$.)
- **Source of the oversight**: In Subcase 2.4 (`Schur_rings_over_Z_times_Z.tex:937-945`), the product of two off-axis simple quantities $(a^{i_1}b^{j_1} + a^{i_1+nj_1}b^{-j_1})(a^{i_2}b^{j_2} + a^{i_2+nj_2}b^{-j_2})$ is written as the sum of two pairs with $b$-exponents $\pm(j_1 + j_2)$ and $\pm(j_1 - j_2)$. When $j_1 = j_2 \neq 0$ (or $j_1 = -j_2 \neq 0$), one of these pairs collapses onto the axis $\langle a \rangle$ as $2 a^{i_1+i_2+nj_1}$ (respectively $2 a^{i_1+i_2}$), which is not a linear combination of the symmetric basic-set sums $a^m + a^{-m}$ whenever the resulting $a$-exponent $m$ is nonzero.
- **Adjusted formulation and formalization**:
  - `Papers.arxiv_2402_00383.subcase_2_4_impossible` proves under all standing hypotheses that no Schur ring over $\mathbb{Z} \times \mathbb{Z}$ over a characteristic-$0$ field satisfies both $C = \{a, a^{-1}\}$ and $D = \{a^n b^{-1}, b\}$ ($n \neq 0$).
  - `Papers.arxiv_2402_00383.not_exists_typeVIII_schurRing` proves for every $n \in \mathbb{Z}$ and every field $\mathbb{F}$ of characteristic $0$ that no Schur ring over $\mathbb{Z} \times \mathbb{Z}$ has basic-set partition `typeVIIIPartition n`.
  - Consequently, Theorem 1.1 strengthens: every Schur ring $\mathcal{A}$ over $\mathbb{Z} \times \mathbb{Z}$ over a characteristic-$0$ field having $\langle a^k \rangle$ ($k \neq 0$) as an $\mathcal{A}$-subgroup belongs to one of the **seven** realized families `(i)`–`(vii)`, and **all** such Schur rings are traditional (`Papers.arxiv_2402_00383.theorem_1_1_sharp`, `Papers.arxiv_2402_00383.theorem_1_1_all_traditional`). The literal eight-case disjunction of Theorem 1.1 also holds (`Papers.arxiv_2402_00383.theorem_1_1_classification`), with the eighth disjunct vacuous.
  - The combinatorial arguments at `Schur_rings_over_Z_times_Z.tex:1112-1134` showing that `typeVIIIPartition n` is neither an orbit partition nor a tensor-product partition remain valid for that partition and are formalized as `Papers.arxiv_2402_00383.not_orbit_typeVIIIPartition` and `Papers.arxiv_2402_00383.not_tensorProd_typeVIIIPartition`.

## Source & Attribution

- **Title**: *Schur rings over free Abelian group of rank two*
- **Author(s)**: Gang Chen, Jiawei He, Zhiman Wu
- **Copyright**: Copyright © 2025 Gang Chen, Jiawei He, Zhiman Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.00383 (`arXiv:2402.00383v1`); DOI: https://doi.org/10.1016/j.jalgebra.2024.07.042; Journal of Algebra
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
