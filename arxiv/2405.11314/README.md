# Multi-Indices Coproducts from ODEs to Singular SPDEs (`arXiv:2405.11314`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yvain Bruned and Yingtong Hou, *Multi-indices coproducts from ODEs to singular SPDEs* (`arXiv:2405.11314v2`, DOI `10.1090/tran/9411`, *Transactions of the American Mathematical Society*), from the compiled source `Explicit_formulae_coproduct_Main.tex` (lines 1–4009).

## Source & Attribution

- **Title**: *Multi-indices coproducts from ODEs to singular SPDEs*
- **Author(s)**: Yvain Bruned, Yingtong Hou
- **Copyright**: Copyright © 2024 Yvain Bruned, Yingtong Hou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.11314 (`arXiv:2405.11314v2`); DOI: https://doi.org/10.1090/tran/9411; *Transactions of the American Mathematical Society*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Zero sorrys / standard axioms only**: Every declaration across all 15 modules and the root umbrella [`Papers/arxiv_2405_11314.lean`](Papers/arxiv_2405_11314/) is proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero external megatheorems, and zero conjecture axioms.
- **Section 5 infinite sums via finite bigrading boxes**: In Sections 5.2–5.3 (Propositions 5.1 and 5.5, Theorems 5.3 and 5.6), the source notes that the dual coproducts involve formal infinite sums controlled by the BHZ bigrading. In Lean, we formalize the exact finite box truncations `Spde.spdeLotBox` / `Spde.spdeLotBoxAlt` (indexed by any finite decoration box `S_N : Finset (Fin (d + 1) → ℕ)` and summing over all nonzero admissible forests `f ≠ 0`, including pure spatial-derivative `r = 0, k ≠ 0` forests) and `Spde.spdeEcBox` / `Spde.spdeEcBoxAlt` (indexed by any finite canonical-word box `S_W : Finset (CanonWord d)`), establish stabilization whenever `S_N ⊆ S_N'` or `S_W ⊆ S_W'` (`Spde.spdeTensorPair_spdeLotBox_stabilize`, `Spde.spdeEcTensorPair_spdeEcBox_stabilize`), and prove exact duality, equality of direct and adjoint forms, and span uniqueness on every box.
- **Statement discrepancies**: Printed discrepancies in the source preprint are verified under standard Lean axioms in [`Counterexamples.lean`](Papers/arxiv_2405_11314/Counterexamples.lean) and [`SpdeLotExample.lean`](Papers/arxiv_2405_11314/SpdeLotExample.lean) and formalized in their sharp repaired forms across Sections 3–5; see [Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Scope | Key Contents |
| :--- | :--- | :--- |
| [`Papers/arxiv_2405_11314.lean`](Papers/arxiv_2405_11314/) | Umbrella | Publicly re-exports all 15 submodules |
| [`OdeMultiIndex.lean`](Papers/arxiv_2405_11314/OdeMultiIndex.lean) | Section 2 | `Ode.fertility`, `Ode.IsPopulated`, `Ode.Populated`, `Ode.odeDeriv`, `Ode.NovikovAlg`, `Ode.elemDiff`, `Ode.symFactor`, `Ode.forestExtSym`, `Ode.forestSym`, `Ode.pair`, `Ode.forestPair` |
| [`OdeCoproducts.lean`](Papers/arxiv_2405_11314/OdeCoproducts.lean) | Sections 3.1–3.2 | `Ode.forestSum`, `Ode.tensorPair`, `Ode.starTwo`, `Ode.starTwoPair`, `Ode.odeDerivAdj` ($\bar{D}$), `Ode.odeDerivAdj_exBarD` |
| [`OdeLotCoproduct.lean`](Papers/arxiv_2405_11314/OdeLotCoproduct.lean) | Section 3.3 | `Ode.admissibleForests`, `Ode.lotCoprod`, `Ode.lotCoprodAlt`, duality, global uniqueness, `Ode.lotCoprod_exOne` |
| [`OdeEcCoproduct.lean`](Papers/arxiv_2405_11314/OdeEcCoproduct.lean) | Section 3.4 | `Ode.insertProd`, `Ode.starOne`, `Ode.ecCoprod`, `Ode.ecCoprodAlt`, duality, `Ode.ecCoprod_exEC`, `Ode.iterate_odeDerivAdj_eq_sum_populated`, `Ode.ecCoeffTupleAlt_ne_without_forestExtSym` |
| [`SpdeWordAlgebra.lean`](Papers/arxiv_2405_11314/SpdeWordAlgebra.lean) | Section 4.1 | `Spde.SpdeAlg` (`RingQuot` via Bergman Diamond Lemma), `Spde.CanonWord`, `Spde.canonElem`, `Spde.spdeBasis`, `Spde.spdeVar`, homogeneity of `canonLength` |
| [`SpdeMultiIndex.lean`](Papers/arxiv_2405_11314/SpdeMultiIndex.lean) | Section 4.2 | `Spde.spdeFertility`, `Spde.IsSpdePopulated`, `Spde.spdePartial`, `Spde.spdePartialPow`, `Spde.spdeDeriv`, `Spde.spdeWordOp`, `Spde.SpdeForestVar`, `Spde.wordSym`, `Spde.spdeSym`, `Spde.spdeForestExtSym`, `Spde.spdeForestSym`, `Spde.spdePair`, `Spde.spdeForestPair` |
| [`SpdeAdjoints.lean`](Papers/arxiv_2405_11314/SpdeAdjoints.lean) | Section 5.1 | `Spde.spdeStarTwo`, `Spde.spdeTensorPair`, `Spde.spdePartialAdjPow`, `Spde.spdeDerivAdj`, `Spde.spdeForestAdjOp`, `Spde.spdeWordOpAdj`, `Spde.spdeDerivAdjFamilySeries`, `Spde.coeff_spdeDerivAdjFamilySeries_exSpde1` |
| [`SpdeLotCoproduct.lean`](Papers/arxiv_2405_11314/SpdeLotCoproduct.lean) | Section 5.2 | BHZ bigrading, `Spde.spdeAdmissibleForests`, `Spde.spdeLotTargetBox`, `Spde.spdeLotBox`, `Spde.spdeLotBoxAlt`, full $\star_2$-duality, stabilization, span uniqueness |
| [`SpdeLotExample.lean`](Papers/arxiv_2405_11314/SpdeLotExample.lean) | Section 5.2 (Example 5.4) | Partition classification (`spdeAdmissibleForests_exSpde1_partitions`), `spdeCoordB_exSpde1_remainders`, `exSpde1_partition4_comm`, `spdeLotBox_exSpde1_coeff_and_pairing`, `spdeLotBoxAlt_summand_exSpde1_two_zero_and_one_one`, `spdeLotBox_purePartial_witness`, `spdeLotBox_exSpde1_purePartial_witness` |
| [`SpdeBaseForests.lean`](Papers/arxiv_2405_11314/SpdeBaseForests.lean) | Section 5.3 setup | `Spde.IsSpdeBaseZero`, `Spde.SpdeBaseZero`, `Spde.spdeBaseTupleMultiIndex`, `Spde.spdeTreeBasis`, `Spde.spdeTreeSym`, `Spde.spdeEcTensorPair` |
| [`SpdeInsertion.lean`](Papers/arxiv_2405_11314/SpdeInsertion.lean) | Section 5.3 ($\blacktriangleright$, $\star_1$) | `Spde.spdeInsertProd`, `Spde.spdeStarOneTuple`, `Spde.spdeStarOne`, `Spde.spdePair_spdeStarOne_monomial` |
| [`SpdeEcBoxes.lean`](Papers/arxiv_2405_11314/SpdeEcBoxes.lean) | Section 5.3 finiteness boxes | `Spde.spdeSetMaxNCoord`, `Spde.spdeEcPopulatedBox`, `Spde.spdeEcForestsOfNorm`, `Spde.spdeEcPopTuplesOfNorm`, vanishing outside boxes |
| [`SpdeEcCoproduct.lean`](Papers/arxiv_2405_11314/SpdeEcCoproduct.lean) | Section 5.3 ($\Delta^-$) | `Spde.spdeEcBox`, `Spde.spdeEcBoxAlt`, duality, stabilization, span uniqueness (`spdeEcBox_eq_of_tensorPair_eq`), `spdeEcBox_witness` |
| [`Counterexamples.lean`](Papers/arxiv_2405_11314/Counterexamples.lean) | Discrepancy witnesses | Disproofs and witnesses for the source discrepancies listed in [Formalization Notes](#formalization-notes) |
| [`MainResults.lean`](Papers/arxiv_2405_11314/MainResults.lean) | Synthesis & remaining examples | `Ode.ecSpanSet`, `Ode.ecCoprod_eq_of_tensorPair_eq`, `Ode.ecCoprodAlt_exEC`, `Ode.ecCoprod_witness`, `Ode.odeDerivAdj_coeff_depends_on_target`, `Spde.exMultiIndex_canonElem_witness`, `main_theorem`, `main_theorem_witnesses` |

## Paper-to-Lean Correspondence

| Paper Item (`Explicit_formulae_coproduct_Main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Theorem 1.1 (L2453–2475) | `main_theorem`, `main_theorem_witnesses` |
| Section 2: Elementary differentials, population condition, and ODE derivation (L2512–2547) | `Ode.elemDiff`, `Ode.elemDiff_odeDeriv`, `Ode.elemDiff_mul_odeDeriv`, `Ode.elemDiff_novikovMul`, `Ode.fertility`, `Ode.IsPopulated`, `Ode.Populated`, `Ode.odeDeriv`, `Ode.NovikovAlg` |
| Section 2: Symmetry factors and inner product (L2549–2577) | `Ode.odeNorm`, `Ode.symFactor`, `Ode.forestBasis`, `Ode.forestExtSym`, `Ode.forestSym`, `Ode.pair`, `Ode.forestPair` |
| Section 3.1: Grafting product $\star_2$, conventions, and dual coproduct $\Delta$ (L2587–2600) | `Ode.tensorPair`, `Ode.starTwo`, `Ode.starTwoPair`, `Ode.starTwoPair_one`, `Ode.starTwoPair_populated` |
| Proposition 3.1 (ODE LOT coproduct formula, L2649–2707) | `Ode.lotCoprod`, `Ode.lotCoeff`, `Ode.tensorPair_lotCoprod_starTwoPair`, `Ode.lotCoprod_eq_of_forall_tensorPair_eq` |
| Example 3.2 (L2709–2762) | `Ode.lotCoprod_exOne` |
| Proposition 3.3 (Adjoint derivation $\bar{D}$, L2770–2794) | `Ode.odeDerivAdj`, `Ode.pair_odeDeriv_eq_pair_odeDerivAdj`, `Ode.odeDerivAdj_monomial_eq_sum_pderiv` |
| Example 3.4 (L2795–2808) | `Ode.odeDerivAdj_exBarD` |
| Theorem 3.5 (Adjoint ODE LOT coproduct formula, L2810–2833) | `Ode.lotCoprodAlt`, `Ode.lotCoprod_eq_lotCoprodAlt`, `Ode.tensorPair_lotCoprodAlt_starTwoPair` |
| Example 3.6 (L2834–2863) | `Ode.lotCoprodAlt_exOne` |
| Remark 3.7 (L2864–2866) | `Ode.odeDerivAdj_coeff_depends_on_target` |
| Section 3.4: Insertion product $\triangleright$, multiple insertion $\star_1$, and conventions (L2879–2896) | `Ode.insertProd`, `Ode.starOneTuple`, `Ode.starOne`, `Ode.pair_starOne_monomial` |
| Proposition 3.8 (ODE extraction-contraction coproduct, L2897–2974) | `Ode.ecCoprod`, `Ode.ecCoeffTuple`, `Ode.tensorPair_ecCoprod`, `Ode.ecCoprod_eq_of_tensorPair_eq` |
| Example 3.9 (L2976–3033) | `Ode.ecCoprod_exEC`, `example_EC_printed_unpopulated`, `example_EC_printed_rhs_ne` (see [Formalization Notes](#formalization-notes)) |
| Theorem 3.10 (Adjoint ODE extraction-contraction coproduct, L3057–3120) | `Ode.ecCoprodAlt`, `Ode.ecCoeffTupleAlt`, `Ode.ecCoprod_eq_ecCoprodAlt`, `Ode.tensorPair_ecCoprodAlt`, `Ode.ecCoprodAlt_eq_of_tensorPair_eq` |
| Remark 3.11 (L3121–3132) & adjoint evaluation of Example 3.9 (L3133) | `Ode.iterate_odeDerivAdj_eq_sum_populated`, `Ode.ecCoeffTupleAlt_ne_without_forestExtSym`, `Ode.ecCoprodAlt_exEC` |
| Section 4.1: Word-algebra commutation relations and SPDE population condition (L3185–3204) | `Spde.SpdeAlg`, `Spde.CanonWord`, `Spde.spdeBasis`, `Spde.spdeVar`, `Spde.spdeFertility`, `Spde.IsSpdePopulated` |
| Examples 4.1–4.2 (SPDE multi-index and population examples, L3205–3232) | `Spde.exMultiIndex_canonElem_witness`, `Spde.isSpdePopulated_exMultiIndex` |
| Section 4.2: SPDE derivations $D^{(\mathbf{n})}$, $\partial_i$, non-commutation, and SPDE forests (L3234–3255) | `Spde.spdeDeriv`, `Spde.spdePartial`, `Spde.spdeDeriv_spdePartial`, `Spde.spdePartialPow`, `Spde.SpdeForestVar`, `spdePartialSumPow_zero_ne` (see [Formalization Notes](#formalization-notes)) |
| Proposition 4.3 (Derivation action on canonical basis, L3268–3316) | `Spde.genN_mul_canonElem_eq_sum`, `Spde.spdeDeriv_spdeVar`, `Spde.spdeDeriv_monomial_eq_sum_elementaryShift` |
| Section 4.2: SPDE symmetry factors and inner product (L3319–3338) | `Spde.wordSym`, `Spde.spdeSym`, `Spde.spdeForestExtSym`, `Spde.spdeForestSym`, `Spde.spdePair`, `Spde.spdeForestPair` |
| Section 5.1: SPDE grafting product $\star_2$, conventions, and dual coproduct (L3347–3360) | `Spde.spdeTensorPair`, `Spde.spdeStarTwo`, `Spde.spdeStarTwoPair` |
| Proposition 5.1 (SPDE LOT coproduct formula, L3368–3430) | `Spde.spdeLotBox`, `Spde.spdeLotCoeff`, `Spde.spdeTensorPair_spdeLotBox_starTwoPair`, `Spde.spdeTensorPair_spdeLotBox_stabilize`, `Spde.spdeLotBox_eq_of_tensorPair_eq` |
| Proposition 5.2 (Adjoint SPDE derivations $\bar{\partial}^k$ and $\bar{D}^{(\mathbf{n})}$, L3432–3517) | `Spde.spdePartialAdjPow`, `Spde.spdeDerivAdj`, `Spde.spdePair_spdePartialPow_eq`, `Spde.spdePair_spdeDeriv_eq`, `Spde.spdePartialAdj_monomial_eq_sum_pderiv`, `Spde.spdeDerivAdj_monomial_eq_sum_pderiv`, `spdePair_derivOfTrees_wrong_fertility_eq_zero`, `spdeFertility_exSpde1_witnesses` (see [Formalization Notes](#formalization-notes)) |
| Theorem 5.3 (Adjoint SPDE LOT coproduct formula, L3519–3534) | `Spde.spdeLotBoxAlt`, `Spde.spdeLotBox_eq_spdeLotBoxAlt`, `Spde.spdeTensorPair_spdeLotBoxAlt_starTwoPair`, `Spde.spdeLotBoxAlt_eq_of_tensorPair_eq` |
| Example 5.4 (L3536–3625) | `Spde.spdeAdmissibleForests_exSpde1_partitions`, `Spde.spdeCoordB_exSpde1_remainders`, `Spde.exSpde1_partition4_comm`, `Spde.spdePartialAdjPow_exSpde1`, `Spde.spdeDerivAdj_exSpde1_two_zero`, `Spde.spdeDerivAdj_exSpde1_one_one`, `Spde.coeff_spdeDerivAdjFamilySeries_exSpde1`, `Spde.spdeLotBox_exSpde1_coeff_and_pairing`, `Spde.spdeLotBoxAlt_summand_exSpde1_two_zero_and_one_one`, `exSpde1_one_one_omitted_term_ne`, `exSpde1_z_ell_vs_z_b_ell` (see [Formalization Notes](#formalization-notes)) |
| Section 5.3: Space $\mathcal{M}_0$, SPDE insertion product $\blacktriangleright$, and multiple insertion $\star_1$ (L3628–3646) | `Spde.IsSpdeBaseZero`, `Spde.SpdeBaseZero`, `Spde.spdeInsertProd`, `Spde.spdeStarOne`, `squareFree_canonLength_ge_two_not_isSpdePopulated`, `exBaseZero_multiplicity_two` (see [Formalization Notes](#formalization-notes)) |
| Proposition 5.5 (SPDE extraction-contraction coproduct, L3647–3672) | `Spde.spdeEcBox`, `Spde.spdeEcCoeffTuple`, `Spde.tensorPair_spdeEcBox`, `Spde.spdeEcTensorPair_spdeEcBox_stabilize`, `Spde.spdeEcBox_eq_of_tensorPair_eq` |
| Theorem 5.6 (Adjoint SPDE extraction-contraction coproduct, L3674–3700) | `Spde.spdeEcBoxAlt`, `Spde.spdeEcCoeffTupleAlt`, `Spde.spdeEcBox_eq_spdeEcBoxAlt`, `Spde.tensorPair_spdeEcBoxAlt`, `Spde.spdeEcBoxAlt_eq_of_tensorPair_eq` |

## Formalization Notes

Formalization notes for Yvain Bruned and Yingtong Hou, *Multi-indices coproducts from ODEs to singular SPDEs* (`arXiv:2405.11314v2`, DOI `10.1090/tran/9411`, *Transactions of the American Mathematical Society*), based on the compiled source `Explicit_formulae_coproduct_Main.tex`.

Every discrepancy below is verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on the canonical multi-index carriers in [`Counterexamples.lean`](Papers/arxiv_2405_11314/Counterexamples.lean), alongside repaired formulations in the corresponding Section 3–5 modules.

### 1. Example 3.9: Printed Exponent $z_0^2 z_1$ vs. $z_0^2 z_2$

- **Location**: Section 3.4, Example 3.9 (`Explicit_formulae_coproduct_Main.tex:3030`, `arXiv:2405.11314v2`).
- **Discrepancy**: For the target populated multi-index $z^\beta = z_0^2 z_2$, the final unnumbered equation at line 3030 prints
  $$\Delta^{\!-} z^\beta = z_0^2 z_1 \otimes z_0 + 2 z_0 \odot z_0 z_1 \otimes z_0 z_1 + z_0 \odot z_0 \odot z_0 \otimes z_0^2 z_1,$$
  replacing $z_0^2 z_2$ by $z_0^2 z_1$ in the first and third terms. In lines 3013–3021 immediately preceding the display, Possibilities 1, 3, 4, and 5 give $z_0^2 z_2$. Moreover, $z_0^2 z_1$ has fertility $2(1 - 0) + 1(1 - 1) = 2 \neq 1$, so it is not populated.
- **Lean verification**:
  - `Papers.arxiv_2405_11314.example_EC_printed_unpopulated` proves `¬ Ode.IsPopulated (2 • Finsupp.single 0 1 + Finsupp.single 1 1)`.
  - `Papers.arxiv_2405_11314.example_EC_printed_rhs_ne` proves that lifting `Ode.ecCoprod z0sq_z2` to `MvPolynomial (ℕ →₀ ℕ) 𝕜 ⊗[𝕜] MvPolynomial ℕ 𝕜` does not equal the printed right-hand side, and shows that `Ode.ecCoprod z0sq_z2` pairs to `0` against `(z_0 ⊙ z_0 ⊙ z_0) ⊗ z_0^2 z_1` and to `12` against `(z_0 ⊙ z_0 ⊙ z_0) ⊗ z_0^2 z_2`.
- **Repaired formulation**: `Ode.ecCoprod_exEC` (`OdeEcCoproduct.lean`) and `Ode.ecCoprodAlt_exEC` (`MainResults.lean`) establish the exact identity with $z_0^2 z_2 \otimes z_0 + 2 (z_0 \odot z_0 z_1) \otimes z_0 z_1 + (z_0 \odot z_0 \odot z_0) \otimes z_0^2 z_2$.

### 2. Shorthand Operator $\partial^k$: Sum vs. Product

- **Location**: Section 4.2 (`Explicit_formulae_coproduct_Main.tex:3247`, `arXiv:2405.11314v2`; compare lines `3176`, `3286`, `3349`, `3440`, `3638`, `3694`).
- **Discrepancy**: Line 3247 writes the shorthand definition $\partial^k = \sum_{i=0}^d \partial_i^{k_i}$ as a sum over $i = 0, \dots, d$, whereas Section 4 (line 3176, which also has a minor upper-limit typo $n$ for $d$ in $\prod_{i=0}^n \partial_{x_i}^{k_i}$), Proposition 4.3 (line 3286), the Section 5.1 grafting formula for $\star_2$ (line 3349, which also prints $n$ for $r$ in the first product), Proposition 5.2 (line 3440), and Section 5.3 (lines 3638 and 3694) all use the product $\partial^k = \prod_{i=0}^d \partial_i^{k_i}$. Under the printed sum definition at $d = 1$ and $k = [0, 0]$, $\partial^{[0, 0]}$ evaluates to $2 \cdot \mathrm{id}$ rather than $\mathrm{id}$, and duality against $\bar{\partial}^k = \prod_{i=0}^d \bar{\partial}_i^{k_i}$ fails at $k = [1, 1]$.
- **Lean verification**:
  - `Papers.arxiv_2405_11314.spdePartialSumPow` defines the literal sum operator $\sum_{i=0}^d \partial_i^{k_i}$.
  - `Papers.arxiv_2405_11314.spdePartialSumPow_zero_ne` proves `spdePartialSumPow L R ![0, 0] (X x) = (2 : R) • X x ≠ X x = Spde.spdePartialPow L R ![0, 0] (X x)` over any nontrivial commutative ring `R`.
  - `Papers.arxiv_2405_11314.spdePartialSumPow_fails_duality` proves that at $d = 1$, $k = [1, 1]$, $p = z_{b_0}$, $q = z_{b_0^2 b_1}$, `spdePair (spdePartialSumPow ![1, 1] p) q = 0` whereas `spdePair p (Spde.spdePartialAdjPow ![1, 1] q) = 2`.
- **Repaired formulation**: `Spde.spdePartialPow` (`SpdeMultiIndex.lean`) defines $\prod_{i=0}^d \partial_i^{k_i}$ and satisfies exact duality `Spde.spdePair_spdePartialPow_eq` (`SpdeAdjoints.lean`) against `Spde.spdePartialAdjPow`.

### 3. Fertility Condition on $\hat{\beta}$ in SPDE Adjoint Formulas

- **Location**: Section 5.2 (Proposition 5.2 and the preceding adjoint pairing identity, `Explicit_formulae_coproduct_Main.tex:3436, 3453`, `arXiv:2405.11314v2`).
- **Discrepancy**: Line 3436 requires $[\hat{\beta}] = r + 1$ for $\langle \prod_{i=1}^r D^{(\mathbf{n}_i)} z^{\bar{\beta}}, z^{\hat{\beta}} \rangle$ with $\bar{\beta}$ populated ($[\bar{\beta}] = 1$), and line 3453 prints the corresponding typo $[\beta] = n + 1$ (standing for $[\hat{\beta}] = r + 1$). However, each derivation $D^{(\mathbf{n}_i)}$ preserves the number of variables minus $1$ per $\mathbf{n}$-letter (`Spde.spdeFertility_of_mem_support_spdeDeriv`), so applying $r$ such derivations to a populated multi-index produces terms of fertility $1 - r$, not $r + 1$. Consequently, when $r \ge 1$, every multi-index $\gamma$ satisfying $[\gamma] = r + 1$ is orthogonal to $\prod_{i=1}^r D^{(\mathbf{n}_i)} z^{\bar{\beta}}$.
- **Lean verification**:
  - `Papers.arxiv_2405_11314.spdePair_derivOfTrees_wrong_fertility_eq_zero` proves `Spde.spdePair (Spde.spdeDerivOfTrees L 𝕜 t (monomial βbar 1)) (monomial γ 1) = 0` whenever `t.degree ≠ 0`, `IsSpdePopulated βbar`, and `spdeFertility γ = t.degree + 1`.
  - `Papers.arxiv_2405_11314.spdeFertility_exSpde1_witnesses` exhibits explicit Example 5.4 pairings equal to `4 ≠ 0` at `r = 1` (`spdeFertility = 0 = 1 - 1 ≠ 2`) and `r = 2` (`spdeFertility = -1 = 1 - 2 ≠ 3`).
- **Repaired formulation**: `Spde.spdeFertility_of_mem_support_spdeDerivOfTrees`, `Spde.spdeFertility_of_mem_support_spdeForestDerivOp`, and `Spde.spdeFertility_of_mem_support_spdeDerivAdj` (`SpdeAdjoints.lean`) establish the exact fertility shift `1 - r`, while `Spde.spdePair_spdeDerivOfTrees_eq` and `Spde.spdePair_spdeForestDerivOp_eq` prove unconditional duality across all `MvPolynomial (L × CanonWord d) R`.

### 4. Example 5.4: Omitted $r = 0$ Sector in Table 1, Omitted $[0, 1]$ Term, and $z_\ell$ vs. $z_{b^\ell}$

- **Location**: Section 5.2, Example 5.4 (`Explicit_formulae_coproduct_Main.tex:3541–3558`, `3611–3614`, and `3622`, `arXiv:2405.11314v2`).
- **Discrepancy**: Three issues arise in Example 5.4:
  1. Table 1 (lines 3541–3558) lists only partitions with $r \ge 1$ (Partitions 1–5) and omits the $r = 0$, $k \neq 0$ pure spatial-derivative sector ($F = 0$, remainder $z^{\hat{\beta}_0} = z^\beta$, $0 \neq k \le [2, 1]$), even though Proposition 5.1, Proposition 5.2, and Theorem 5.3 include pure-$\partial^k$ terms $\frac{1}{k!} \partial^k \otimes \bar{\partial}^k z^\beta$ (for example, $k = [0, 1]$ yields the nonzero term $\partial^{[0, 1]} \otimes z_{b_0}^2 z_{[1, 0]} z_{[0, 1]^2}$).
  2. In the evaluation of $\bar{D}^{(\mathbf{n} + \ell)} (z_{b_0} z_{\mathbf{n}} z_{\mathbf{m}\mathbf{m}})$ where $\mathbf{n} = [1, 0]$ and $\mathbf{m} = [0, 1]$, lines 3611–3614 write
     $$\bar{D}^{(\mathbf{n} + \ell)} z_{b_0} z_{\mathbf{n}} z_{\mathbf{m}\mathbf{m}} = 2 z_{b_0}^2 z_{\mathbf{m}\mathbf{m}} + \sum_{\ell \neq [1,0]} \frac{1}{\ell!} z_\ell z_{b_0} z_{\mathbf{m}\mathbf{m}},$$
     and line 3622 prints the corresponding coproduct contribution with $z_\ell z_{b_0} z_{\mathbf{m}\mathbf{m}}$. Whenever $[0, 1] \le \mathbf{n} + \ell$ (starting at $\ell = [0, 1]$, where $\mathbf{n} + \ell = [1, 1]$), Proposition 5.2 also matches the letter $\mathbf{m} = [0, 1]$ inside $z_{\mathbf{m}\mathbf{m}}$, contributing an additional term $2 \partial^{[0, 1]} z_{b_0} D^{([1, 1])} \otimes z_{b_0 [0, 1]} z_{b_0} z_{[1, 0]}$ (and, more generally, $\frac{2}{(\ell + [1, 0] - [0, 1])!} z_{b^{\ell + [1,0] - [0,1]} [0,1]} z_{b_0} z_{[1,0]}$) omitted from lines 3611–3614 and 3622.
  3. The shifted variable obtained by replacing $\mathbf{n}$ with $u = \ell$ and $v = 0$ is $z_{b^\ell}$ (with $|b^\ell| = 0$, matching $z_{b_0}^2$ at $\ell = [1, 0]$ and $z_{b_1}$ at $\ell = [0, 1]$), whereas $z_\ell = z_{(0, \mathbf{n}_\ell)}$ has $|\ell| = 1$, making $z_\ell z_{b_0} z_{\mathbf{m}\mathbf{m}}$ unpopulated with fertility $0$ and formal-series coefficient $0$.
- **Lean verification**:
  - `Papers.arxiv_2405_11314.Spde.spdeLotBox_purePartial_witness` and `Papers.arxiv_2405_11314.Spde.spdeLotBox_exSpde1_purePartial_witness` (`SpdeLotExample.lean`) verify nonzero pure-$\partial^k$ ($r = 0$, $k \neq 0$) coproduct terms and full $\star_2$-duality, including the $k = [0, 1]$ term in Example 5.4 with coefficient `1`.
  - `Papers.arxiv_2405_11314.exSpde1_one_one_omitted_term_ne` proves that in `Spde.spdeDerivAdj Unit 𝕜 ![1, 1]` applied to $z_{b_0} z_{[1,0]} z_{[0,1]^2}$, the omitted monomial $z_{b_0 [0,1]} z_{b_0} z_{[1,0]}$ has coefficient `2 ≠ 0`, so the adjoint does not equal $z_{b_1} z_{b_0} z_{[0,1]^2}$.
  - `Papers.arxiv_2405_11314.exSpde1_z_ell_vs_z_b_ell` proves for every `l : Fin 2 → ℕ` that the corrected multi-index $z_{b^l} z_{b_0} z_{[0,1]^2}$ is populated with nonzero `MvPowerSeries` coefficient (`2` for $l = [1, 0]$, `1 / l!` otherwise), whereas the printed $z_l z_{b_0} z_{[0,1]^2}$ has fertility `0`, is unpopulated, and has coefficient `0`.
- **Repaired formulation**: `Spde.spdeAdmissibleForests`, `Spde.spdeLotBox`, and `Spde.spdeLotBoxAlt` (`SpdeLotCoproduct.lean`) sum over all nonzero admissible forests `f ≠ 0` (including the $r = 0$, $k \neq 0$ sector) and satisfy unconditional $\star_2$-duality; `Spde.spdeAdmissibleForests_exSpde1_partitions`, `Spde.spdeLotBox_exSpde1_coeff_and_pairing`, `Spde.spdeLotBoxAlt_summand_exSpde1_two_zero_and_one_one` (`SpdeLotExample.lean`), `Spde.spdeDerivAdj_exSpde1_one_one`, and `Spde.coeff_spdeDerivAdjFamilySeries_exSpde1` (`SpdeAdjoints.lean`) establish the complete partition classification ($F = 0$ plus Partitions 1–5), the exact two-term evaluation at $\mathbf{n} + [0, 1] = [1, 1]$, and the full corrected $z_{b^\ell}$ series expansion.

### 5. Space $\mathcal{M}_0$: Omitted Exponents $\alpha(0, w)$

- **Location**: Section 5.3, unnumbered display defining $\mathcal{M}_0$ (`Explicit_formulae_coproduct_Main.tex:3630`, `arXiv:2405.11314v2`).
- **Discrepancy**: Line 3630 prints
  $$z^\alpha := \prod_{w \in \mathcal{A}_c} z_{(0, w)},$$
  omitting the multiplicity exponents $\alpha(0, w)$ (as well as the population condition $[\alpha] = 1$). Without multiplicity exponents, $\alpha(x) \le 1$ would hold for every variable $x$, which forces $\alpha!$ (used in Proposition 5.5, line 3663) to be identically $1$ and prevents any square-free multi-index containing a word of $\mathbf{n}$-length $\ge 2$ from being populated.
- **Lean verification**:
  - `Papers.arxiv_2405_11314.squareFree_canonLength_ge_two_not_isSpdePopulated` proves that any square-free multi-index supported on $(0, (0, 0))$ and words of length $\ge 1$ that contains at least one word of length $\ge 2$ has `spdeFertility α ≤ 0` and cannot be populated.
  - `Papers.arxiv_2405_11314.exBaseZero_multiplicity_two` exhibits the populated base-zero multi-index $z_{(0, 0)}^2 z_{(0, [0]^2)}$, whose multiplicity at $(0, 0)$ is $2 \neq 1$ and whose factorial is $\alpha! = 2 \neq 1$.
- **Repaired formulation**: `Spde.IsSpdeBaseZero` and `Spde.SpdeBaseZero` (`SpdeBaseForests.lean`) define $\mathcal{M}_0$ as the subtype of populated SPDE multi-indices $z^\alpha = \prod_{w \in \mathcal{A}_c} z_{(0, w)}^{\alpha(0, w)}$ supported on variables with noise label $0$.
