# Formalization of *Square commutative groups* (`arXiv:2410.07645`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Square commutative groups*
- **Author(s)**: Weicai Wu, Mingxuan Yang, Yangbo Zhou, Chao Rong
- **Copyright**: Copyright © 2024 Weicai Wu, Mingxuan Yang, Yangbo Zhou, Chao Rong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.07645 (`arXiv:2410.07645v2`, dated 2024-10-10); arXiv math.GR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

This project formalizes all mathematical definitions, examples, lemmas, propositions, theorems, and corollaries in Sections 1–5 of `main.tex` (`arXiv:2410.07645v2`, dated 2024-10-10) **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero open-conjecture axioms.

Every compiled claim in the paper is proved in full; where literal statements in `main.tex` overlook edge cases or compatibility hypotheses (Example 4.7, Proposition 5.3, Corollary 5.5(i)–(iii), and the Section 2 involutive-$D_8$ remark), the formalization proves explicit counterexamples to the unguarded statements alongside sharp repaired equivalences and classifications (detailed in `## Formalization Notes` below).

## Module Map

- [`Papers/arxiv-2410.07645.lean`](Papers/arxiv_2410_07645/): Public export umbrella re-exporting all six formalization modules.
- [`Defs.lean`](Papers/arxiv_2410_07645/Defs.lean):
  - Definition 2.1 (`IsSquareCommutative`), central $2$-torsion subgroup $Z_G^2$ (`centerTwoTorsion`), central-$2$-torsion quotient $\widehat{G} = G / Z_G^2$ (`CentralTwoQuotient`), equivalence relation `SquareEquivRel` ($\sim$), square sets `sqSet` ($X^{[2]}$) and `sqImage` ($G^{[2]}$).
  - Basic invariance/closure properties under isomorphisms, subgroups, and surjective quotients.
  - Proposition 2.2(i) (`IsSquareCommutative.conj_zpow_commute`), Proposition 2.2(ii) (`isMulCommutative_iff_generators_commute`, `isMulCommutative_freeGroup_iff`), and Lemma 2.4 (`IsSquareCommutative.sq_comm_of_sqComm`, `IsSquareCommutative.sq_mem_center`).
- [`TwoGen.lean`](Papers/arxiv_2410_07645/TwoGen.lean) (Section 2):
  - Example 2.3 (`Ex1_1'Group`, `ex1_1'_mulEquiv_dihedralThree`, `ex1_1'_ab_sq`, `not_isSquareCommutative_ex1_1'`).
  - $C_2 = \{1, a, b, ab\}$ (`twoGenSet`), Proposition 2.5 (`even_zpow_mem_center`, `sq_mem_center_of_mem_twoGenSet`), Proposition 2.6 (`univ_subset_twoGenSet_mul_center`, `isSquareCommutative_of_twoGen_rels`), Theorem 2.7 = Intro Theorem 2.6 (`isSquareCommutative_twoGen_iff`, `univ_subset_twoGenSet_mul_center_of_isSquareCommutative`), Corollary 2.8 (`exists_zpow_mul_zpow_mul_sq_of_isSquareCommutative`), Corollary 2.9 (`isSquareCommutative_twoGen_iff_of_sq_eq_one`), Theorem 2.10 (`isSquareCommutative_iff_isMulCommutative_of_odd_pow`), Corollary 2.11 (`twoGen_rels_iff_commute_of_odd_pow`).
  - Involutive two-generator $D_8$ characterization (`UniversalD8Group`, `universalD8_mulEquiv_dihedralFour`, `universalD8_center`, `nonabelian_twoGen_involution_mulEquiv_dihedralFour`, `kleinFour_twoGen_rels_not_mulEquiv_dihedralFour`, `isSquareCommutative_dihedralGroup_iff`).
- [`MultiGen.lean`](Papers/arxiv_2410_07645/MultiGen.lean) (Section 3):
  - Lemma 3.1 (`IsSquareCommutative.mul_list_prod_sq_comm`, `lemma_5_1`, `lemma_5_1_mem_range`).
  - Ordered generator words $C_n$ (`orderedGenWords`), Proposition 3.2(i)–(iv) (`prop_5_3_i`, `prop_5_3_ii`, `prop_5_3_iii`, `prop_5_3_iv`), Proposition 3.3(i)–(ii) (`prop_5_4_i`, `prop_5_4_ii`), Theorem 3.4 (`theorem_5_5_iff`, `theorem_5_5`, `theorem_5_5_iff_of_injective`), and Corollary 3.5 (`corollary_5_5'`).
- [`AbelianRel.lean`](Papers/arxiv_2410_07645/AbelianRel.lean) (Section 4):
  - Proposition 4.1 (`IsSquareCommutative.isMulCommutative_quotient_center`), Remark 4.2 on `TauCeti.HeisenbergGroup ℝ` (`heisenbergGroup_center_eq_zAxis`, `heisenbergGroup_quotient_center_mulEquiv`, `heisenbergReal_sq_counterexample`, `not_isSquareCommutative_heisenbergReal`), Proposition 4.3 and its four-way equivalence (`comm_center_sq_tfae`, `isSquareCommutative_twoGen_iff_quotient_center_and_*`).
  - Theorem 4.4 (`IsSquareCommutative.squareEquivRel_mul_comm`, `isSquareCommutative_iff_isMulCommutative_centralTwoQuotient`, `theorem_5_9`), Corollary 4.5 (`isSquareCommutative_iff_isMulCommutative_of_isPGroup`, `isSquareCommutative_iff_isMulCommutative_of_prime_pow_card`), Example 4.6 (`card_center_eq_prime_or_prime_cube`, `example_5_10_of_card_center_eq_prime`, `heisenbergZMod_example_5_10`).
  - Example 4.7 counterexample at $k = 1$ and sharp repairs (`example_5_11_counterexample_k_one`, `dihedral_two_mul_centralTwoQuotient_mulEquiv`, `isSquareCommutative_dihedral_two_mul_iff_of_two_le`, `isSquareCommutative_dihedral_two_mul_iff`).
  - Theorem 4.8 (`sqImage_subset_center_iff_isSquareCommutative`).
- [`BaumslagSolitar.lean`](Papers/arxiv_2410_07645/BaumslagSolitar.lean) (Section 5, Part 1):
  - Lemma 5.1 via $\mathrm{GL}_2(\mathbb{Q})$ (`bsToGL2ℚ`, `not_isOfFinOrder_baumslagSolitar_a_swap`, `orderOf_baumslagSolitar_a`).
  - Proposition 5.2 (`sqComm_rel_zpow_of_odd`, `sqComm_rel_zpow_of_even`, `isSquareCommutative_iff_isMulCommutative_of_odd_rel`).
  - Order-12 counterexample $G_{12}$ (`Order12Presented`, `order12PresentedMulEquiv`, `not_isSquareCommutative_bs_even_self`), Proposition 5.3 counterexample and sharp classification (`bsNegOneNegOneMulEquiv`, `isSquareCommutative_bs_neg_one_neg_one`, `not_prop2_1'_unrepaired`, `isSquareCommutative_bs_iff`, `isSquareCommutative_bs_iff_of_pos`), and order-16 counterexample $G_{16}$ (`Order16Presented`, `order16PresentedMulEquiv`, `not_isSquareCommutative_order16Presented`).
- [`BaumslagSolitarExtensions.lean`](Papers/arxiv_2410_07645/BaumslagSolitarExtensions.lean) (Section 5, Part 2):
  - Theorem 5.4 (`isSquareCommutative_iff_of_mul_eq_mul_zpow_odd`, `isSquareCommutative_iff_of_mul_eq_mul_zpow_even`, `isSquareCommutative_iff_of_mul_eq_mul_zpow`).
  - Corollary 5.5(i)–(iii) literal disproofs, counterexamples (`(6, 3)`, `(4, 2)`, `(5, 2, 2)`, `(4, 3, 3)`, `(6, 3, 5)`, `(8, 2, 5)`, `DihedralGroup 4`, `Multiplicative (ℤ × ZMod 2)`, `Multiplicative (ZMod 3 × ZMod 2)`, `UnivA2B_B2Group`), and sharp repairs (`isSquareCommutative_cor1_9_i_iff_of_coprime`, `cor1_9_iiMulEquiv`, `natCard_cor1_9_ii`, `isSquareCommutative_cor1_9_ii_iff`, `cor1_9_iiDihedralMulEquiv`, `cor1_9_iiD8MulEquiv_universalD8`, `isSquareCommutative_iff_of_zpow_rel_of_b_sq_eq_one`).
  - Proposition 5.6 (`isSquareCommutative_iff_quotient_center_commutative`).

## Canonical Upstream Carriers Reused

- `FreeGroup` (`Mathlib.GroupTheory.FreeGroup.Basic`) and `PresentedGroup` (`Mathlib.GroupTheory.PresentedGroup`)
- `Subgroup.center` (`Mathlib.GroupTheory.Subgroup.Center`) and `QuotientGroup` (`Mathlib.GroupTheory.QuotientGroup.Basic`)
- `DihedralGroup` (`Mathlib.GroupTheory.SpecificGroups.Dihedral`) and `IsPGroup` (`Mathlib.GroupTheory.PGroup`)
- `Matrix.GeneralLinearGroup` (`Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs`)
- `TauCeti.HeisenbergGroup`, `TauCeti.dihedralHom`, and `TauCeti.affineAction`
- `BaumslagSolitar`, `SplitMetacyclicGroup`, and `SemidihedralGroup` (`PaperLib.GroupTheory.SpecificGroups.*`)

## Formalization Notes

The following six statement clarifications record edge cases and compatibility conditions identified while formalizing `main.tex` (`arXiv:2410.07645v2`). In each case, the formalization proves explicit counterexamples to the unguarded literal statement alongside the sharp repaired characterization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Example 4.7 (`main.tex:407-408`, `arXiv:2410.07645v2`)

- **Source statement**: For $D_{2n} = \langle a, b \mid a^n = b^2 = 1, aba = b \rangle$ with $n = 2k$ and $k \in \mathbb{N}$ (where `main.tex:137` defines $\mathbb{N} := \{x \in \mathbb{Z} \mid x > 0\}$), the text states $Z_{D_{2n}} = \{e, a^k\}$, $\widehat{D_{2n}} \cong D_{2k}$, "$D_{2k}$ is a non-abelian group except for the case $k = 2$", and "If $D_{2n}$ is a square commutative group, then $n = 4$".
- **Clarification**: The case $k = 1$ ($n = 2$, i.e., `DihedralGroup 2` $\simeq V_4$ of order $4$) lies in $\mathbb{N}$ and is abelian:
  1. $Z_{D_4} = D_4$ has cardinality $4 \neq 2$.
  2. $\widehat{D_4} = D_4 / Z_{D_4}^2$ is trivial of cardinality $1$, so $\widehat{D_4} \not\simeq D_2$.
  3. $D_2 = \mathrm{DihedralGroup}\ 1$ is abelian (alongside $k = 2$).
  4. $D_4 = \mathrm{DihedralGroup}\ (2 \cdot 1)$ is square commutative while $n = 2 \neq 4$.
- **Lean formalization (`AbelianRel.lean`)**:
  - Counterexample at $k = 1$: `Papers.arxiv_2410_07645.example_5_11_counterexample_k_one`.
  - Sharp repairs for $k \ge 2$: `Papers.arxiv_2410_07645.dihedral_two_mul_center_eq`, `Papers.arxiv_2410_07645.dihedral_two_mul_centerTwoTorsion_eq`, `Papers.arxiv_2410_07645.dihedral_two_mul_centralTwoQuotient_mulEquiv`, `Papers.arxiv_2410_07645.isMulCommutative_dihedral_two_mul_half_iff`, and `Papers.arxiv_2410_07645.isSquareCommutative_dihedral_two_mul_iff_of_two_le`.
  - Sharp classification for all $k \ge 1$: `Papers.arxiv_2410_07645.isSquareCommutative_dihedral_two_mul_iff` ($k = 1 \vee k = 2$).

### 2. Proposition 5.3 (`main.tex:464-466`, `arXiv:2410.07645v2`)

- **Source statement**: Under the standing Section 5 convention $p, q \in \mathbb{Z}^*$ (`main.tex:416`), Proposition 5.3 states that "$BS(p,q)$ is a square commutative group if and only if $p = q = 1$."
- **Clarification**: For $p = q = -1 \in \mathbb{Z}^*$, the relation $a^{-1} b = b a^{-1}$ is equivalent to $a b = b a$, so $\mathrm{BS}(-1, -1) \simeq \mathbb{Z} \times \mathbb{Z}$ is abelian and therefore square commutative.
- **Lean formalization (`BaumslagSolitar.lean`)**:
  - Counterexample and literal disproof: `Papers.arxiv_2410_07645.bsNegOneNegOneMulEquiv`, `Papers.arxiv_2410_07645.isSquareCommutative_bs_neg_one_neg_one`, and `Papers.arxiv_2410_07645.not_prop2_1'_unrepaired`.
  - Sharp repaired classifications for $p, q \in \mathbb{Z}^*$: `Papers.arxiv_2410_07645.isSquareCommutative_bs_swap_iff` and `Papers.arxiv_2410_07645.isSquareCommutative_bs_iff` (`(p = 1 ∧ q = 1) ∨ (p = -1 ∧ q = -1)`).
  - Positive-parameter specializations ($p, q > 0$): `Papers.arxiv_2410_07645.isSquareCommutative_bs_swap_iff_of_pos` and `Papers.arxiv_2410_07645.isSquareCommutative_bs_iff_of_pos`.

### 3. Corollary 5.5(i) (`main.tex:551`, `arXiv:2410.07645v2`)

- **Source statement**: For $G = \langle a, b \mid a^n = e, ab = ba^j \rangle$ with $2 \le n$, $j \in \mathbb{N}$ ($\mathbb{N} = \mathbb{Z}_{>0}$, `main.tex:137`), and $j < n$, Corollary 5.5(i) claims that "$G$ is a square commutative group if and only if $j$ is odd and $n = 2(j - 1)$."
- **Clarification**: Without requiring $j \ge 2$ and $\gcd(n, j) = 1$, the generator $a$ need not have order $n$:
  1. At $j = 1$, `Cor1_9_iGroup n 1` $\simeq \mathbb{Z}_n \times \mathbb{Z}$ is abelian and square commutative (`isSquareCommutative_cor1_9_i_one`) while $2(1 - 1) = 0 \neq n$.
  2. Even for $2 \le j < n$, when $\gcd(n, j) > 1$ the relations $a^n = 1$ and $ab = ba^j$ can force a smaller order for $a$: in `Cor1_9_iGroup 6 3` one has $a^2 = 1$ (`isSquareCommutative_cor1_9_i_six_three`), and in `Cor1_9_iGroup 4 2` one has $a = 1$ (`isSquareCommutative_cor1_9_i_four_two`), so both are abelian and square commutative despite $n \neq 2(j - 1)$.
- **Lean formalization (`BaumslagSolitarExtensions.lean`)**:
  - Counterexamples and literal disproofs: `Papers.arxiv_2410_07645.isSquareCommutative_cor1_9_i_one`, `Papers.arxiv_2410_07645.isSquareCommutative_cor1_9_i_six_three`, `Papers.arxiv_2410_07645.isSquareCommutative_cor1_9_i_four_two`, `Papers.arxiv_2410_07645.not_cor1_9_i_literal`, and `Papers.arxiv_2410_07645.not_cor1_9_i_literal_two_le`.
  - Sharp repair for $2 \le j < n$ and $\gcd(n, j) = 1$: `Papers.arxiv_2410_07645.orderOf_cor1_9_i_of_coprime` ($\mathrm{ord}(a) = n$) and `Papers.arxiv_2410_07645.isSquareCommutative_cor1_9_i_iff_of_coprime`.

### 4. Corollary 5.5(ii) (`main.tex:553-554`, `arXiv:2410.07645v2`)

- **Source statement**: For $G = \langle a, b \mid a^n = b^m = e, ab = ba^j \rangle$ with $2 \le n, m$, $j \in \mathbb{N}$, and $j < n$, Corollary 5.5(ii) asserts $G = \{b^i a^k \mid 0 \le i < m, 0 \le k < n\}$, $|G| = mn$, "$G$ is a square commutative group, so that $n = 2(j - 1)$, and if $j = n - 1$, then $n = 4$", and "Further, if $m = 2$, then $G$ is a dihedral group, $|G| = 2n$".
- **Clarification**:
  1. For a split metacyclic presentation $\langle a, b \mid a^n = b^m = 1, ab = ba^j \rangle$ to have order $mn$ (and $\mathrm{ord}(a) = n$), one needs the semidirect-product compatibility condition $n \mid j^m - 1$ (since $a = b^{-m} a b^m = a^{j^m}$ forces $a^{j^m - 1} = 1$). Even with $2 \le j < n$ and $\gcd(n, j) = 1$:
     - `(n, m, j) = (5, 2, 2)` collapses to `Multiplicative (ZMod 2)` of order $2 \neq 10$ and is square commutative while $j = 2$ is even and $5 \neq 2(2 - 1)$.
     - `(n, m, j) = (4, 3, 3)` collapses to `Multiplicative (ZMod 6)` of order $6 \neq 12$.
     - `(n, m, j) = (6, 3, 5)` satisfies $j = n - 1$ and is abelian/square commutative while $n = 6 \neq 4$.
  2. When $m = 2$ without $j = n - 1$, the group need not be dihedral even under $n \mid j^m - 1$: `(n, m, j) = (8, 2, 5)` satisfies $8 \mid 5^2 - 1$ and is square commutative of order $16$, yet is not isomorphic to any `DihedralGroup k`.
- **Lean formalization (`BaumslagSolitarExtensions.lean`)**:
  - Counterexamples and literal disproofs: `Papers.arxiv_2410_07645.cor1_9_ii_5_2_2MulEquiv`, `Papers.arxiv_2410_07645.natCard_cor1_9_ii_5_2_2`, `Papers.arxiv_2410_07645.isSquareCommutative_cor1_9_ii_5_2_2`, `Papers.arxiv_2410_07645.cor1_9_ii_4_3_3MulEquiv`, `Papers.arxiv_2410_07645.natCard_cor1_9_ii_4_3_3`, `Papers.arxiv_2410_07645.isSquareCommutative_cor1_9_ii_6_3_5`, `Papers.arxiv_2410_07645.not_cor1_9_ii_card_literal`, `Papers.arxiv_2410_07645.not_cor1_9_ii_sqComm_literal`, `Papers.arxiv_2410_07645.not_cor1_9_ii_j_eq_n_sub_one_literal`, and `Papers.arxiv_2410_07645.not_mulEquiv_dihedral_cor1_9_ii_8_2_5`.
  - Sharp repairs under $n \mid j^m - 1$: `Papers.arxiv_2410_07645.cor1_9_iiMulEquiv`, `Papers.arxiv_2410_07645.natCard_cor1_9_ii`, `Papers.arxiv_2410_07645.cor1_9_ii_eq_b_pow_mul_a_pow`, `Papers.arxiv_2410_07645.orderOf_cor1_9_ii`, `Papers.arxiv_2410_07645.isSquareCommutative_cor1_9_ii_iff`, `Papers.arxiv_2410_07645.cor1_9_ii_eq_four_of_j_eq_sub_one`, `Papers.arxiv_2410_07645.cor1_9_iiDihedralMulEquiv`, `Papers.arxiv_2410_07645.isSquareCommutative_cor1_9_ii_dihedral_iff`, `Papers.arxiv_2410_07645.isSquareCommutative_cor1_9_ii_dihedral_iff_of_three_le`, and `Papers.arxiv_2410_07645.cor1_9_iiD8MulEquiv_universalD8`.

### 5. Corollary 5.5(iii) (`main.tex:556`, `arXiv:2410.07645v2`)

- **Source statement**: Under $a^p b = b a^q$, $b^2 = e$, $|p|, |q| \ge 2$ (`main.tex:416`, $G = \langle a, b \rangle$), Corollary 5.5(iii) states that "$G$ is the square commutative group if and only if $a, b$ satisfy the relation $(ab)^2 = (ba)^2$, $p = q = \pm 2$."
- **Clarification**: The sufficiency direction ($(ab)^2 = (ba)^2$ and $p = q = \pm 2$) holds (`Papers.arxiv_2410_07645.isSquareCommutative_of_sq_comm_of_sq_eq_one`), because $a^{\pm 2} b = b a^{\pm 2}$ and $b^2 = 1$ imply $a^2 b = b a^2$ and $a b^2 = b^2 a$. However, the necessity direction fails:
  1. Non-abelian witness: `DihedralGroup 4` ($D_8$) satisfies $a^4 b = b a^4$ and $b^2 = 1$ with $(p, q) = (4, 4)$.
  2. Infinite-order-$a$ witness: `Multiplicative (ℤ × ZMod 2)` satisfies $a^3 b = b a^3$ and $b^2 = 1$ with $(p, q) = (3, 3)$ and infinite-order $a$.
  3. Distinct-$p, q$ witness: `Multiplicative (ZMod 3 × ZMod 2)` satisfies $a^2 b = b a^5$ and $b^2 = 1$ with $(p, q) = (2, 5)$.
- **Lean formalization (`BaumslagSolitarExtensions.lean`)**:
  - Sound sufficiency: `Papers.arxiv_2410_07645.isSquareCommutative_of_sq_comm_of_sq_eq_one`.
  - Witnesses and literal disproofs: `Papers.arxiv_2410_07645.dihedralFour_cor1_9_iii_witness`, `Papers.arxiv_2410_07645.intProdZMod2_cor1_9_iii_witness`, `Papers.arxiv_2410_07645.zmod3ProdZMod2_cor1_9_iii_witness`, `Papers.arxiv_2410_07645.not_cor1_9_iii_literal`, `Papers.arxiv_2410_07645.not_cor1_9_iii_literal_nonabelian`, and `Papers.arxiv_2410_07645.not_cor1_9_iii_literal_infinite_order`.
  - Sharp repair: `Papers.arxiv_2410_07645.isSquareCommutative_iff_of_zpow_rel_of_b_sq_eq_one` and `Papers.arxiv_2410_07645.eq_of_isSquareCommutative_of_not_isOfFinOrder` (together with `Papers.arxiv_2410_07645.not_isSquareCommutative_univA2B_B2Group` showing $(ab)^2 = (ba)^2$ cannot be omitted).

### 6. Section 2 Involutive-$D_8$ Remark (`main.tex:214-215`, `arXiv:2410.07645v2`)

- **Source remark**: At `main.tex:214-215`, the text writes that if $a, b$ satisfy $a^2 = b^2 = e$ and $(ab)^2 = (ba)^2$, then $Z_G = \{e, (ab)^2\}$ and $G \cong D_8$, "which is the only square commutative group in the dihedral group".
- **Lean formalization (`TwoGen.lean`)**:
  - For the universal presentation `UniversalD8Group` $= \langle a, b \mid a^2 = b^2 = 1, (ab)^2 = (ba)^2 \rangle$ (`Papers.arxiv_2410_07645.universalD8_mulEquiv_dihedralFour`, `Papers.arxiv_2410_07645.universalD8_center`), and for any *non-abelian* two-generator group $G = \langle a, b \rangle$ satisfying $a^2 = b^2 = 1$ and $(ab)^2 = (ba)^2$ (`Papers.arxiv_2410_07645.nonabelian_twoGen_involution_mulEquiv_dihedralFour`), both $Z_G = \{1, (ab)^2\}$ and $G \simeq^* \mathrm{DihedralGroup}\ 4$ hold.
  - Arbitrary abelian quotients such as the Klein four-group `Multiplicative (ZMod 2 × ZMod 2)` satisfy the relations with $Z_G = G \neq \langle (ab)^2 \rangle$ and $G \not\simeq^* D_8$ (`Papers.arxiv_2410_07645.kleinFour_twoGen_rels_not_mulEquiv_dihedralFour`).
  - Among all dihedral groups `DihedralGroup n` ($n \in \mathbb{N}$), `Papers.arxiv_2410_07645.isSquareCommutative_dihedralGroup_iff` shows `IsSquareCommutative (DihedralGroup n) ↔ n = 1 ∨ n = 2 ∨ n = 4` (so $D_8 = \mathrm{DihedralGroup}\ 4$ is the unique *non-abelian* square commutative dihedral group).
