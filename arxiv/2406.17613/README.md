# Counting of Surfaces and Computational Complexity in Column Sums of Symmetric Group Character Tables

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of `arXiv:2406.17613v1` inside
`namespace Papers.arxiv_2406_17613`, exported via `Papers/arxiv_2406_17613.lean`.

## Formalization Notes

The notes below record four localized formula discrepancies encountered in the compiled LaTeX source
`Column_Sum_CC_V18.tex` of `arXiv:2406.17613v1` (*Counting of surfaces and computational complexity
in column sums of symmetric group character tables*, Joseph Ben Geloun and Sanjaye Ramgoolam). None
of these items alters the main theorems of the paper; each is accompanied inside
`namespace Papers.arxiv_2406_17613` by both a Lean counterexample to the literal printed sub-step
and a proof of the intended statement.

---

### 1. Section 5.2, Proof of Theorem 6 (`\label{coro:RIBn}`, lines 1368 and 1373)

- **Source location**: `Column_Sum_CC_V18.tex`, Section 5.2, lines 1368 and 1373 (`arXiv:2406.17613v1`).
- **Note**: In Step 3 of the proof of Theorem 6, for a partition
  $\lambda = [c_1^{k_1}, \dots, c_L^{k_L}] \vdash n$ with part parities $p(c_i) = c_i \bmod 2$ and
  multiplicity parities $p(k_i) = k_i \bmod 2$, line 1368 writes
  $$(-1)^{\sum_{i=1}^L p(k_i)(p(c_i) + 1)} = \prod_{i=1}^L (-1)^{p(k_i)} (-1)^{p(c_i) + 1},$$
  and line 1373 repeats the factor $(-1)^{p(k_i)}(-1)^{p(c_i)+1}$. Because
  $(-1)^{p(k_i)}(-1)^{p(c_i)+1} = (-1)^{p(k_i) + p(c_i) + 1}$ rather than
  $(-1)^{p(k_i)(p(c_i)+1)}$, the right-hand factor evaluates to $-1$ instead of $+1$ whenever both
  $c_i$ and $k_i$ are even ($p(c_i) = p(k_i) = 0$). For instance, on $\lambda = [2^2] \vdash 4$
  ($L = 1$, $c_1 = 2$, $k_1 = 2$), the column sum is $G_{[2^2]} = 7 > 0$ and
  $(-1)^{p(2)(p(2)+1)} = 1$, whereas $(-1)^{p(2)}(-1)^{p(2)+1} = -1$.
  *(Minor typographical note: on line 1401 of Corollary 1 `\label{coro:Scaled}`, the summation
  subscript on $T_{\alpha\lambda}$ is written $R \vdash n$ rather than $R \vdash \alpha n$.)*
- **Lean counterexample**: `Papers.arxiv_2406_17613.counterexample_theorem6_step3_printed_factor`
  (`PositivityAndScaling.lean`).
- **Amended Lean statements**:
  `Papers.arxiv_2406_17613.columnSum_pos_toPartition_iff_parity_prod`,
  `Papers.arxiv_2406_17613.inP_columnSum_pos_binary`, and
  `Papers.arxiv_2406_17613.inP_columnSum_pos_unary` (`PositivityAndScaling.lean`), proving both the
  exact product formula $\prod_{i=1}^L (-1)^{p(k_i)(p(c_i)+1)} = 1$ and polynomial-time membership
  of Theorem 6 in binary and unary encodings.

---

### 2. Section 6.1, Proposition 2 (`\label{enumFacto21}`, lines 1633–1647)

- **Source location**: `Column_Sum_CC_V18.tex`, Section 6.1, lines 1626–1647 (`arXiv:2406.17613v1`).
- **Note**: Lemma 4 factors the open segment $[1 \to 2 \to \dots \to p]$
  ($p > 1$) as $\sigma_1 \sigma_2$, where $\sigma_1 \in S_p$ and $\sigma_2$ is an involution on the
  $(p - 1)$-element domain $\{2, \dots, p\}$ (as noted on lines 1626–1628, $\sigma_2$ extends to
  $S_p$ only upon setting $\sigma_2(1) = 1$). Proposition 2 mixes these two domains across its two
  cases for $\sigma_2$:
  1. For even $p$, bullet 1 states that $\sigma_2$ has cycle structure $[2^{p/2 - 1}, 1]$, which is
     its cycle structure on $\{2, \dots, p\}$ (extended to $S_p$ via $\sigma_2(1) = 1$, its cycle
     structure is $[2^{p/2 - 1}, 1^2]$; e.g., at $p = 4$, extended $\sigma_2 = (2\,4)(1)(3)$ has
     parts $[2, 1, 1]$).
  2. For odd $p$, bullet 2 states that $\sigma_2$ has cycle structure $[2^{(p-1)/2}, 1]$, which is
     its cycle structure when extended to $S_p$ via $\sigma_2(1) = 1$ (on $\{2, \dots, p\}$ it is a
     fixed-point-free involution of cycle structure $[2^{(p-1)/2}]$, as used later on lines 1769,
     1827, and 1950; e.g., at $p = 3$, $\sigma_2 = (2\,3)$ on $\{2, 3\}$ has parts $[2]$).
- **Lean counterexamples**:
  `Papers.arxiv_2406_17613.counterexample_enumFacto21_odd_on_tail` ($p = 3$ on $\{2, 3\}$) and
  `Papers.arxiv_2406_17613.counterexample_enumFacto21_even_extended` ($p = 4$ extended to $S_4$)
  (`CycleFactorizations.lean`).
- **Amended Lean statements**:
  `Papers.arxiv_2406_17613.parts_partition_segmentFactor2_of_even` ($[2^{p/2 - 1}, 1]$ on
  $\{2, \dots, p\}$), `Papers.arxiv_2406_17613.parts_partition_segmentFactor2_of_odd`
  ($[2^{(p-1)/2}]$ on $\{2, \dots, p\}$),
  `Papers.arxiv_2406_17613.parts_partition_segmentFactor2Ext_of_even` ($[2^{p/2 - 1}, 1^2]$ on
  $S_p$), and `Papers.arxiv_2406_17613.parts_partition_segmentFactor2Ext_of_odd`
  ($[2^{(p-1)/2}, 1]$ on $S_p$) (`CycleFactorizations.lean`).

---

### 3. Section 7, Block-Factorized Class-Sum Display (lines 2910–2926)

- **Source location**: `Column_Sum_CC_V18.tex`, Section 7, lines 2910–2926 (`arXiv:2406.17613v1`).
- **Note**: After noting on line 2919 that the full $S_{n_1 + n_2}$ class sum
  $T_{\mu^{(1)} \circ \mu^{(2)}}$ differs from the block-restricted sum
  $T_{\mu^{(1)}} \circ T_{\mu^{(2)}} \in k[S_{n_1} \times S_{n_2}]$, line 2922 writes
  $$\delta(T_{\mu^{(1)} \circ \mu^{(2)}} T_{\mu^{(1)} \circ \mu^{(2)}} \sigma_3^*) =
    \delta(T_{\mu^{(1)}} T_{\mu^{(1)}} \sigma_3^{*(1)})
    \delta(T_{\mu^{(2)}} T_{\mu^{(2)}} \sigma_3^{*(2)}),$$
  and line 2914 defines $G_{\mathrm{fac}}$ using the same full class sum
  $T_{\mu^{(1)} \circ \mu^{(2)}}$. For the full class sum in $S_{n_1 + n_2}$, permutations in
  $\mathcal{C}_{\mu^{(1)} \circ \mu^{(2)}}$ need not preserve the $S_{n_1} \times S_{n_2}$ blocks:
  at $n_1 = n_2 = 2$ with $\mu^{(1)} = \mu^{(2)} = [2]$ and
  $\sigma_3^* = (1\,2)(3\,4) \in \mathcal{C}_{[2,2]}$, we have
  $(1\,3)(2\,4) \cdot (1\,4)(2\,3) \cdot (1\,2)(3\,4) = \mathrm{id}$, so
  $\delta(T_{[2,2]}^2 \sigma_3^*) = 2$, whereas no two transpositions in $S_2$ multiply to a
  $2$-cycle, giving $\delta(T_{[2]}^2 \sigma_3^{*(1)})\delta(T_{[2]}^2 \sigma_3^{*(2)}) = 0$.
  Moreover, summing the full-class expression over all ordered pairs $(\mu^{(1)}, \mu^{(2)})$ on
  line 2914 would double-count partitions $\mu = \mu^{(1)} \sqcup \mu^{(2)}$ admitting multiple
  ordered splits. As the proof argument on lines 2927–2939 explicitly restricts $\sigma_1, \sigma_2$
  to block permutations $\sigma_i^{*(1)} \circ \sigma_i^{*(2)} \in \mathcal{C}_{\mu^{(1)}} \times
  \mathcal{C}_{\mu^{(2)}}$, replacing $T_{\mu^{(1)} \circ \mu^{(2)}}$ in lines 2914 and 2922 by the
  block-restricted sum $T_{\mu^{(1)}} \circ T_{\mu^{(2)}}$ makes both the factorization identity and
  the pairwise disjointness into $\mathcal{C}_\mu \times \mathcal{C}_\mu$ hold cleanly, leaving
  lines 2952–3016 (`\eqref{eq:additive}`) and Theorem 11 unchanged.
- **Lean counterexample**: `Papers.arxiv_2406_17613.counterexample_delta_disjointUnion_classSum`
  (`Superadditivity.lean`).
- **Amended Lean statements**:
  `Papers.arxiv_2406_17613.groupAlgebraDelta_blockClassSum_sq_mul_of`,
  `Papers.arxiv_2406_17613.pairwiseDisjoint_blockFactorizationPairs`,
  `Papers.arxiv_2406_17613.factorizedColumnSum_le_columnSum`,
  `Papers.arxiv_2406_17613.zPart_ratio_mul_columnSum_le`, and
  `Papers.arxiv_2406_17613.rescaledColumnSum_disjointUnionPartition_ge` (`Superadditivity.lean`).

---

### 4. Appendix A, Structure-Constant Index-Raising Denominator (`\eqref{craising}`, lines 3138–3139)

- **Source location**: `Column_Sum_CC_V18.tex`, Appendix A, equation `\eqref{craising}`, lines
  3134–3139 (`arXiv:2406.17613v1`).
- **Note**: Line 3134 establishes
  $$C_{\nu \lambda}^{\;\;\;\mu} \lvert \mathcal{C}_\mu \rvert =
    C_{\mu \nu}^{\;\;\;\lambda} \lvert \mathcal{C}_\lambda \rvert,$$
  and lines 3138–3139 divide through as
  $C_{\nu \lambda}^{\;\;\;\mu} = C_{\mu \nu}^{\;\;\;\lambda}
  \lvert \mathcal{C}_\lambda \rvert / \lvert \mathcal{C}_\nu \rvert$, writing
  $\lvert \mathcal{C}_\nu \rvert$ in the denominator in place of $\lvert \mathcal{C}_\mu \rvert$.
  At $n = 3$ with $\mu = [2, 1]$, $\nu = [1^3]$, and $\lambda = [2, 1]$, one has
  $C_{[1^3],[2,1]}^{\;\;\;[2,1]} = 1$ and $C_{[2,1],[1^3]}^{\;\;\;[2,1]} = 1$, while
  $\lvert \mathcal{C}_{[2,1]} \rvert / \lvert \mathcal{C}_{[1^3]} \rvert = 3 / 1 = 3 \ne 1$.
  Subsequent lines of Appendix A do not depend on line 3139.
- **Lean counterexample**: `Papers.arxiv_2406_17613.counterexample_craising_printed_denominator`
  (`Defs.lean`).
- **Amended Lean statements**:
  `Papers.arxiv_2406_17613.classStructureConstant_mul_classSize` and
  `Papers.arxiv_2406_17613.classStructureConstant_eq_mul_div_classSize` (`Defs.lean`).

## Source & Attribution

- **Title**: *Counting of surfaces and computational complexity in column sums of symmetric group character tables*
- **Author(s)**: Joseph Ben Geloun, Sanjaye Ramgoolam
- **Copyright**: Copyright © 2024 Joseph Ben Geloun, Sanjaye Ramgoolam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.17613 (`arXiv:2406.17613v1`); arXiv hep-th (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, lemma, proposition, theorem, corollary, equation, and concrete
benchmark across Sections 2–7 and Appendices A and B.2 of `arXiv:2406.17613v1` is formalized and
proved under **standard Lean axioms** (`propext`, `Classical.choice`, and `Quot.sound`), with no
additional axioms or conditional conjecture hypotheses.

- **Open problems in Section 6.3.3 (Problems 1–2)**: The paper poses two open extremal questions on
  partition multiplicities ($\max_{\lambda \vdash n} \prod_c m_c$ and
  $\max_{\lambda \vdash n} \prod_c \lfloor m_c / 2 \rfloor$). Their objective functions are
  formalized as `prodPartMultiplicity`, `maxProdPartMultiplicity`, `prodHalfPartMultiplicity`, and
  `maxProdHalfPartMultiplicity` in `LowerBoundSpecializations.lean`.
- **Prose discussion & code listings**: Section 1 (introduction), Section 8 (outlook and future
  directions), and Appendices B.1, B.3, and B.4 (illustrative GAP, Python, and SageMath scripts)
  do not state separate mathematical theorems beyond the complexity primitives formalized in
  `FactorizationComplexity.lean` (Appendix B.2) and the numerical table entries verified in
  `LowerBoundSpecializations.lean`.
- **Statement discrepancies**: Four localized formula discrepancies in `arXiv:2406.17613v1` (in an
  intermediate factor of Theorem 6, the domain convention of Proposition 2, an intermediate
  class-sum display in Section 7, and the denominator of equation `(A.6)` (`\eqref{craising}`) in
  Appendix A) are documented with both Lean counterexamples and amended statements in `## Formalization Notes`.

## Mathematical Carriers

Definitions and theorems are stated directly on shared `Mathlib`, `TauCeti`, and `PaperLib`
carriers:

- **Symmetric groups, partitions, and class algebra**: `Equiv.Perm (Fin n)`, `Nat.Partition n`,
  `ConjClasses (Equiv.Perm (Fin n))`, `TauCeti.partitionEquivConjClasses`, `TauCeti.zPart`,
  `TauCeti.partMultiplicity`, `Equiv.Perm.reflectionLength`, `finRotate`, `Equiv.Perm.finSumPerm`,
  `TauCeti.classSum`, `TauCeti.classSumCenter`, `TauCeti.structureConstant`, and
  `TauCeti.productOneTriples`.
- **Representations and characters**: `TauCeti.spechtModuleℂ`, `TauCeti.spechtChar`,
  `TauCeti.spechtCharValue`, `TauCeti.normalizedSpechtChar`, and
  `TauCeti.Representation.centralCharacter`.
- **Ribbon graphs and branched surfaces**: `TauCeti.PermutationTriple`,
  `TauCeti.PermutationTriple.IsoClass`, and `TauCeti.BipartiteRibbonGraph`.
- **Computational complexity**: `Computability.ComputableInPolyTime`, `Computability.InP`,
  `Computability.InNP`, `Computability.InSharpP`, `Computability.unaryUnit`,
  `Computability.encodeBinaryNat`, and `Computability.encodeBinaryNatList`.

## Section-to-Module Mapping

| Paper section (`arXiv:2406.17613v1`) | Module | Principal formalized results |
|:--- |:--- |:--- |
| §2.1–2.2 & App. A (`\eqref{craising}`) | `Defs.lean` | `conjClassOfPartition`, `classSize`, `centralClassSum`, `classStructureConstant`, `classMultiplicationMatrix`, `groupAlgebraDelta`, `tripleStructureConstant`, `classStructureConstant_eq_mul_div_classSize`, `isEvenPartition`, `isTwoOnePartition`, `twoOnePartition` |
| §2.3 & App. A (Prop. 1, Lemma 5) | `ColumnSum.lean` | `spechtAlgChar`, `spechtAlgChar_mul_center`, `sum_inv_classSize_mul_spechtAlgChar_sq`, `normalizedCentralChar`, `isIntegral_normalizedCentralChar`, `classMultiplicationMatrix_vecMul_normalizedCentralChar`, `columnSum`, `columnSumNat`, `columnSum_eq_sum_classStructureConstant`, `columnSum_ones` |
| §3 & App. B.2 (Thms. 1–3, Lemmas 1–2) | `FactorizationComplexity.lean` | `factPrime`, `factTriples`, `factUnion`, `columnSum_eq_card_factUnion`, `computableInPolyTime_memConjClass`, `computableInPolyTime_permMul`, `computableInPolyTime_permTrans`, `factTriples_inSharpP`, `factTriples_nonempty_inNP`, `columnSumNat_inSharpP`, `factUnion_nonempty_inNP` |
| §4.1–4.3 (Def. 1, Thm. 4, Figs. 1–2) | `RibbonGraphs.lean` | `multiComponentGenus`, `torusThreeTriple`, `card_isoClass_eq_sum_zPart`, `ribbonOrbit`, `ribbonAutOrder`, `ribOfStructure`, `card_permutationTriple`, `zPart_div_ribbonAutOrder_eq_relIndex`, `columnSum_eq_sum_ribOfStructure`, `columnSum_eq_sum_genus_ribOfStructure`, `isPlanar_ribbonGraph_of_isTwoOnePartition`, `two_mul_genus_eq_of_le_three_indiscrete` |
| §5.1–5.2 (Lemma 3, Thms. 5–6, Cor. 1, Figs. 3–5) | `PositivityAndScaling.lean` | `finRotate_odd_splitting`, `finRotate_even_splitting_left`, `finRotate_even_splitting_right`, `twoBlockCycle_even_splitting`, `even_perm_factor_twoOne`, `cycle_even_sign_factor_twoOne`, `columnSum_pos_iff_isEvenPartition`, `columnSum_eq_zero_iff_not_isEvenPartition`, `inP_columnSum_pos_unary`, `inP_columnSum_pos_binary`, `scalePartition`, `columnSum_eq_zero_of_scalePartition_eq_zero`, `columnSum_pos_of_scalePartition_pos_of_odd` |
| §6.1 (Lemma 4, Prop. 2, Thms. 7–8, Figs. 6–7) | `CycleFactorizations.lean` | `fixedPointCount`, `IsDihedralFactor`, `segmentFactor1`, `segmentFactor2`, `segmentFactor2Ext`, `existsUnique_segment_factorization`, `parts_partition_segmentFactor2_of_even`, `parts_partition_segmentFactor2Ext_of_odd`, `card_odd_cycle_splittings`, `card_cycle_involution_splittings`, `even_cycle_splittings_summary` |
| §6.2 (Thm. 9, Figs. 8–9) | `DihedralFactorizations.lean` | `cycleLength`, `dihedralCyclePerm`, `dihedralEvenSignSet`, `fixedPointCount_of_isDihedralFactor`, `card_isDihedralFactor_fiber`, `lengthPreservingInvolutionsEquiv`, `twoBlockCycle`, `not_exists_twoBlockCycle_splitting_of_ne`, `card_twoBlockCycle_splittings_mul`, `twoBlockCycle_four_benchmark` |
| §6.3.3 & §6.4 (`\eqref{Cmu_ell}`, Thm. 10) | `LowerBounds.lean` | `oddPartCount`, `evenPartCount`, `oddPairCap`, `evenPairCap`, `muEll`, `classStructureConstant_muEll_splitting`, `classStructureConstant_muEll_diag`, `twoOneColumnSumNat`, `cast_twoOneColumnSumNat_eq_formula`, `columnSum_lowerBound_general` |
| §6.3.1–6.3.3, §6.4 & App. B.4 (Tables 1–3, Probs. 1–2) | `LowerBoundSpecializations.lean` | `rectPartition`, `columnSum_lowerBound_indiscrete_odd`, `pow_mul_factorial_dvd_rect_odd`, `columnSum_lowerBound_rect_odd`, `columnSum_lowerBound_all_odd`, `columnSum_lowerBound_rect_even`, `pow_mul_factorial_dvd_rect_even`, `rect_two_even_term_eq_nat`, `columnSumNat_lowerBound_rect_two_even`, `columnSum_lowerBound_all_even`, `maxProdPartMultiplicity`, `maxProdHalfPartMultiplicity` |
| §7 (`\eqref{eq:additive}`, Thm. 11) | `Superadditivity.lean` | `disjointUnionPartition`, `zPart_mul_dvd_zPart_disjointUnionPartition`, `blockClassSum`, `groupAlgebraDelta_blockClassSum_sq_mul_of`, `factorizedColumnSum_le_columnSum`, `zPart_ratio_mul_columnSum_le`, `rescaledColumnSum`, `rescaledColumnSum_disjointUnionPartition_ge`, `log_rescaledColumnSum_add_le` |
