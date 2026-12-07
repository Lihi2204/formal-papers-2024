# On the Complexity of the Conditional Independence Implication Problem With Bounded Cardinalities (`arXiv:2408.02550v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **On the Complexity of the Conditional Independence Implication Problem With Bounded Cardinalities** by Michał Makowski (`arXiv:2408.02550v1`, [https://arxiv.org/abs/2408.02550](https://arxiv.org/abs/2408.02550)).

## Overview

The conditional independence (CI) implication problem with bounded cardinalities asks whether a finite conjunction of discrete conditional independence statements
$$\bigwedge_{i=1}^m I(X_{A_i}; X_{B_i} \mid X_{C_i}) = 0 \implies I(X_{A_{m+1}}; X_{B_{m+1}} \mid X_{C_{m+1}}) = 0$$
holds for all jointly distributed discrete random variables $(X_1, \ldots, X_n)$ satisfying $\mathrm{card}(X_j) \le K_j$ for every $j \in \{1, \ldots, n\}$.

This formalization proves from first principles—without external axioms beyond the three standard Lean kernel axioms—that:
1. **Bounded CI Implication** (`Papers.arxiv_2408_02550.boundedCILang`) is $\mathrm{coNEXPTIME}$-hard (`Papers.arxiv_2408_02550.boundedCILang_isCoNEXPTIMEHard`).
2. **Constant-bounded CI Implication** (`Papers.arxiv_2408_02550.constantBoundedCILang` and `Papers.arxiv_2408_02550.constBoundedNoBoundsLang`, where all variables are binary, $K_j = 2$) is $\mathrm{coNEXPTIME}$-hard (`Papers.arxiv_2408_02550.constantBoundedCILang_isCoNEXPTIMEHard`, `Papers.arxiv_2408_02550.constBoundedNoBoundsLang_isCoNEXPTIMEHard`).
3. Both hardness results continue to hold when all CI triples $(A_i, B_i, C_i)$ are **pairwise disjoint** (`Papers.arxiv_2408_02550.disjointBoundedCILang_isCoNEXPTIMEHard`, `Papers.arxiv_2408_02550.disjointConstantBoundedCILang_isCoNEXPTIMEHard`, `Papers.arxiv_2408_02550.disjointConstBoundedNoBoundsLang_isCoNEXPTIMEHard`).

## Paper-to-Lean Correspondence

| Paper Reference (`ci-conexptime.tex`) | Mathematical Content | Lean 4 Declaration (`Papers.arxiv_2408_02550.*`) |
| --- | --- | --- |
| Section 2, Problem 1 | Bounded CI Implication | `BoundedCIInst`, `BoundedCIInst.Holds`, `boundedCILang`, `boundedCIInst_holds_iff_card_codomain` |
| Section 2, line 197 | Constant-bounded CI Implication ($K_j = 2$) | `constantBoundedCILang`, `ConstBoundedCIInst`, `constBoundedNoBoundsLang` |
| Section 2, Theorem 1 | $\mathrm{coNEXPTIME}$-hardness of all four CI implication variants | `thm_hard`, `boundedCILang_isCoNEXPTIMEHard`, `constantBoundedCILang_isCoNEXPTIMEHard`, `disjointBoundedCILang_isCoNEXPTIMEHard`, `disjointConstantBoundedCILang_isCoNEXPTIMEHard` |
| Section 2, lines 206–220 | Tiling systems, Wang tile characterization, periodic tilings | `TilingSystem`, `IsWangSystem`, `isWangSystem_iff_exists_wangTileSystem`, `IsValidTiling`, `IsPeriodicTiling` |
| Section 2, Problem 2 (Lewis & Papadimitriou Ex. 7.2.2) | Binary Bounded Tiling & $\mathrm{NEXPTIME}$-hardness | `BinaryBoundedTilingInst`, `binaryBoundedTilingLang`, `binaryBoundedTilingLang_isNEXPTIMEHard` |
| Section 2, Problem 3 & Section 3 | Periodic Bounded Tiling & reduction from Binary Bounded Tiling | `PeriodicBoundedTilingInst`, `periodicBoundedTilingLang`, `reduceBinaryToPeriodic`, `polyTimeManyOneReducible_binary_periodic` |
| Section 3 | Power-of-two Periodic Bounded Tiling & reduction | `PowTwoPeriodicTilingInst`, `powTwoPeriodicTilingLang`, `reduceBinaryToPowTwoPeriodic`, `polyTimeManyOneReducible_binary_powTwoPeriodic` |
| Section 4.1, Lemma 1 & `\pUnif` | $\mathrm{Triple}$ uniformity & equal support size; $\mathrm{Unif}$ | `predTriple`, `lemma_triple`, `predUnif`, `isUniformOnSupport_of_predUnif` |
| Section 4.1, Lemma 2 (`\pCycs`) | Disjoint simple cycles predicate | `predCycs`, `predCycs_sound`, `lemma_cycs_if`, `lemma_cycs_iff` |
| Section 4.2 | Torus grid predicates $\mathrm{Tori}$ and $\mathrm{Tori}'$ | `predTori`, `predTori'`, `predTori'_sound`, `predTori'_sat` |
| Section 4.3, Lemma 3 | Asymmetric 4-point distribution $\mathrm{Flip}$ | `predFlip`, `predFlip_sound`, `predFlip_lift` |
| Section 4.3, Lemmas 4–6 (`\label{cor:sat}`, `\pCol`, `\pCol'`) | Switch $\mathrm{Sw}$, satisfaction formula, polynomial-size $\mathrm{Col}' \iff \mathrm{Col}$ | `predSw`, `predSw_sound`, `predSw_lift`, `predSw_sat`, `cor_sat`, `predCol`, `predCol'`, `predCol'_iff_predCol`, `predCol'_sound`, `predCol'_lift` |
| Section 4.4, Lemmas 7–9 (`\label{lemma:cold1}`–`\label{lemma:cold3}`) | Edge/face cardinality constraints $\mathrm{Cold}$ & $\mathrm{Sat}_{\neq 1/2, \le 1/2, \le 3/4}$ | `predCold`, `predSatBase`, `lemma_cold1_iff`, `lemma_cold2_iff`, `lemma_cold3_iff` |
| Section 4.5, Lemma 10 | Oriented doubled torus $\mathrm{Otori}'$ | `predCtori'`, `predOtori'`, `predOtori'_sound` |
| Section 4.6, Lemma 11 | Tiled torus predicate $\mathrm{Ttori}'_{\mathcal{D}}$ | `predTtori'Body`, `predTtori'`, `predTtori'_only_if`, `predTtori'_sat`, `predTtori'_iff`, `predTtori'_iff_full_of_ge_two` |
| Section 4.7, Theorem 2 | Polynomial-time representation of Periodic Bounded Tiling as CI implication | `compileAEIP`, `compileAEIP_iff`, `reducePeriodicToCI`, `mem_periodicBoundedTilingLang_iff_not_holds_reducePeriodicToCI`, `computableInPolyTime_reducePeriodicToCI`, `thm_repr` |
| Section 5 | Constant-cardinality gadgets $\mathrm{Unif}_=, \mathrm{Prod}, \mathrm{Pow}_l, \mathrm{Gesqrt}, \mathrm{Le}, \mathrm{Unif}_k, \mathrm{Unif}'_k$ & binary bit-splitting reduction | `predUnifEq`, `predProd`, `predPow`, `predGesqrt`, `predLe`, `predUnifK`, `predUnifLeK`, `reducePowTwoToConstCI`, `mem_powTwoPeriodicTilingLang_iff_not_holds_reducePowTwoToConstCI`, `computableInPolyTime_reducePowTwoToConstCI` |
| Section 6, Theorem 3 & Lemmas 12–14 | Double Markov property, common part $\mathrm{Res}/\mathrm{Res3}/\mathrm{Eqres}$, polynomial-time reduction to disjoint CI (finite & $\mathbb{N} \cup \{\infty\}$ bounds) | `thm_disjoint`, `thm_disjoint_finite`, `double_markov_property`, `predRes_iff_exists_predResThree`, `predEqres_iff_condEntropyBits`, `lemma_xy_left`, `lemma_xy_right`, `reduceToDisjointCI`, `mem_boundedCILang_iff_reduceToDisjointCI`, `computableInPolyTime_reduceToDisjointCI`, `ExtBoundedCIInst`, `extBoundedCIInst_holds_iff_general`, `reduceExtToDisjointCI` |

## Module Structure

- `Papers/arxiv_2408_02550.lean`: Root umbrella module exporting `Papers.arxiv_2408_02550.Main`.
- `Papers/arxiv_2408_02550/Defs.lean`: Core definitions of tiling systems, bounded CI implication instances, joint discrete random variable tuples, base-2 Shannon entropy/CMI, complexity classes (`InNEXPTIME`, `InCoNEXPTIME`, `IsNEXPTIMEHard`, `IsCoNEXPTIMEHard`), and binary list encodings.
- `Papers/arxiv_2408_02550/EntropyTools.lean`: Base-2 Shannon entropy/CMI calculus, support uniformity, functional dependence characterizations, and the Csiszár–Körner double Markov property.
- `Papers/arxiv_2408_02550/BinaryCounter.lean`, `PeriodicBorder.lean`, `TilingReduction.lean`, `TilingReductionPoly.lean`: Rothemund–Winfree binary countdown tiling gadget, 5-tile periodic border gadget, reductions from `Binary Bounded Tiling` to `Periodic Bounded Tiling` and `Power-of-two Periodic Bounded Tiling`, and polynomial-time computability proofs.
- `Papers/arxiv_2408_02550/NexptimeTiling.lean`: Direct polynomial-time many-one reduction from arbitrary `InNEXPTIME` verifiers to `binaryBoundedTilingLang` via finite-stack micro-machine spacetime tilings.
- `Papers/arxiv_2408_02550/AEIPWitness.lean`, `AEIPWitnessLifts.lean`, `PredicatesBasic.lean`, `PredicatesFlip.lean`, `PredicatesFlipLift.lean`, `PredicatesLabels.lean`, `PredicatesLabelsSat.lean`, `PredicatesLabelsLift.lean`, `PredicatesCoupling.lean`, `PredicatesEdges.lean`, `PredicatesTori.lean`, `PredicatesOtori.lean`, `PredicatesTorusDefs.lean`, `PredicatesTorusFibers.lean`, `PredicatesTorusLift.lean`, `PredicatesTorus.lean`: Semantic AEIP hierarchy ($\mathrm{Triple}$, $\mathrm{Unif}$, $\mathrm{Unif}_=$, $\mathrm{Prod}$, $\mathrm{Pow}_l$, $\mathrm{Gesqrt}$, $\mathrm{Le}$, $\mathrm{Unif}_k$, $\mathrm{Unif}'_k$, $\mathrm{Cycs}$, $\mathrm{Flip}$, $\mathrm{Sw}$, $\mathrm{Col}$, $\mathrm{Col}'$, $\mathrm{Cold}$, $\mathrm{Sat}$, $\mathrm{Tori}$, $\mathrm{Tori}'$, $\mathrm{Ctori}'$, $\mathrm{Otori}'$, $\mathrm{Ttori}'$), soundness proofs, and constructive witness lifts.
- `Papers/arxiv_2408_02550/PredicatesCISlots.lean`, `PredicatesCIGadgetSound.lean`, `PredicatesCIDecoders.lean`, `PredicatesCISoundTori.lean`, `PredicatesCISound.lean`, `PredicatesCIWitnessBase.lean`, `PredicatesCIWitnessGadgets.lean`, `PredicatesCIWitnessRegs.lean`, `PredicatesCIWitnessSlots.lean`, `PredicatesCIWitnessClause.lean`, `PredicatesCIWitness.lean`, `PredicatesCIPolyCompiler.lean`, `PredicatesCIPoly.lean`, `PredicatesCIPolyPowTwo.lean`: Flat fixed-stride compiler `compileAEIP` (supporting both general bounds and binary bit-splitting), soundness, constructive witness completeness, 1D periodic tiling cycle-reachability handling, and polynomial-time computability.
- `Papers/arxiv_2408_02550/DisjointCI.lean`, `DisjointCIPoly.lean`: Polynomial-time many-one reduction to pairwise-disjoint CI implications (`thm:disjoint`).
- `Papers/arxiv_2408_02550/FaithfulnessToriCycs.lean`, `FaithfulnessCold.lean`, `FaithfulnessDisjoint.lean`: Case-1 counterexamples and sharp repairs for Section 4.6 ($\mathcal{D}_{21}$ and $m, n = 1$) and Section 4.1 ($\mathrm{Cycs}$), bidirectional equivalences for `lemma:cold1`–`lemma:cold3`, extended $\mathbb{N} \cup \{\infty\}$ disjoint CI reduction, and no-bounds constant-bounded encodings.
- `Papers/arxiv_2408_02550/Main.lean`: Headline theorems `thm_repr`, `thm_hard`, and `thm_disjoint`, carrier faithfulness equivalences, and non-vacuity witnesses.

## Formalization Notes

1. **Section 4.6 horizontal-seam set $\mathcal{D}_{21}$ (`ci-conexptime.tex:1054`, `arXiv:2408.02550v1`):**
   - In `ci-conexptime.tex:1054`, $\mathcal{D}_{21}$ is printed as $\{(4u+2, 4u+1, 4v, 4v+3) : (u, v) \in H\}$, which pairs the top corners $\{4u+1, 4u+2\}$ of tile $u$ with the bottom corners $\{4v, 4v+3\}$ of tile $v$ rather than the right corners $\{4u+2, 4u+3\}$ of $u$ with the left corners $\{4v, 4v+1\}$ of $v$ (cf. Figure `fig:conv1`).
   - Under the literal printed formula (`Papers.arxiv_2408_02550.predTtori'Literal`), the two-tile alternating system `Papers.arxiv_2408_02550.twoTileAlternatingSystem` admits a $2 \times 2$ periodic tiling (`twoTileAlternatingSystem_has_periodic_tiling`), yet fails the literal predicate (`Papers.arxiv_2408_02550.not_predTtori'Literal_twoTileAlternatingSystem`).
   - Replacing $\mathcal{D}_{21}$ by the horizontal-seam set $\{(4u+2, 4u+3, 4v, 4v+1) : (u, v) \in H\}$ (`inD21` and `inD21Quad` in `PredicatesTorusDefs.lean`) yields the sharp equivalence `Papers.arxiv_2408_02550.predTtori'_iff` and restores satisfiability on `twoTileAlternatingSystem` (`Papers.arxiv_2408_02550.predTtori'_twoTileAlternatingSystem`).

2. **Section 4.6 small-grid boundary cases $m = 1$ and $n = 1$ (`ci-conexptime.tex:1071-1087`, `arXiv:2408.02550v1`):**
   - Because `predCycs` enforces $\mathrm{card}(U) = 2$ with $I(X_1; U) = H(U \mid X_1, X_2) = 0$, every torus model of $\mathrm{Ttori}'_{\mathcal{D}}$ has underlying cycle lengths $K \ge 2$ and $L \ge 2$ (vertex grids of even size $2K \times 2L \ge 4 \times 4$).
   - Consequently, for the one-tile universal system `Papers.arxiv_2408_02550.oneTileUnivSystem`, a $1 \times 1$ periodic tiling exists (`Papers.arxiv_2408_02550.oneTileUnivSystem_mem_periodic`), whereas `Papers.arxiv_2408_02550.not_predTtori'_oneTileUnivSystem` proves $\neg\,\mathrm{predTtori}'\;\text{oneTileUnivSystem}\;1\;1$.
   - For all $m \ge 2$ and $n \ge 2$, doubling any $1 \times L$ or $K \times 1$ periodic tiling along its unit dimension yields a $2 \times L$ or $K \times 2$ periodic tiling, giving the sharp equivalence `Papers.arxiv_2408_02550.predTtori'_iff_full_of_ge_two`. In the full polynomial-time reductions `reducePeriodicToCI` and `reducePowTwoToConstCI` (`PredicatesCIPoly.lean`), the $m \le 1 \lor n \le 1$ cases are decided in polynomial time via bounded cycle reachability `hasOneDimPeriodicTiling` (`hasOneDimPeriodicTiling_eq_true_iff`, `computableInPolyTime_hasReachCycle`), yielding the unconditional equivalences `mem_periodicBoundedTilingLang_iff_not_holds_reducePeriodicToCI` and `mem_powTwoPeriodicTilingLang_iff_not_holds_reducePowTwoToConstCI`.

3. **Section 4.1 support uniformity in $\mathrm{Cycs}(X_1, X_2)$ (`ci-conexptime.tex:501-515`, `arXiv:2408.02550v1`):**
   - Beyond $X_1$ and $X_2$ having uniform marginals and a 2-regular characteristic bipartite support graph (`IsTwoRegularBipartiteSupport`), $\mathrm{Cycs}(X_1, X_2)$ implies that $(X_1, X_2)$ is jointly uniform on its support. `Papers.arxiv_2408_02550.cycs_nonuniform_edge_counterexample` constructs an explicit distribution on `Fin 6` with uniform marginals and $K_{2,2}$ support that violates joint support uniformity and falsifies $\mathrm{Cycs}$, and `Papers.arxiv_2408_02550.lemma_cycs_iff` establishes the exact bidirectional characterization.

4. **Section 5 $\mathrm{Gesqrt}$ witness modulus (`ci-conexptime.tex:1203`, `arXiv:2408.02550v1`):**
   - The constructive proof sketch in `ci-conexptime.tex:1203` writes $V = U_1 + U_2 \bmod l$ where the construction requires modulus $k$ ($V = U_1 + U_2 \bmod k$, with $k = |Y|$ and $l = |G| \le k^2$) so that $V \sim \mathrm{Unif}(\{0, \ldots, k-1\})$ and $(Z, V)$ functionally determines $U = (U_1, U_2)$. The formalization uses modulus $k$ in `PredicatesBasic.lean` and `PredicatesCoupling.lean`.

5. **0-based indexing in Section 4.3 and Section 4.6 (`ci-conexptime.tex:730-735, 1052-1058`, `arXiv:2408.02550v1`):**
   - Tile indices $t \in \mathrm{Fin}\;|D|$ and corner groups $g \in \{0, 1, 2, 3\}$ are 0-indexed as `4 * t + g : Fin (4 * D.numTiles)`, with the sign bit at `Fin.last (4 * D.numTiles)` (`= 4 * D.numTiles`) in `Fin (4 * D.numTiles + 1)`.

6. **Constant-bounded CI input encoding (`ci-conexptime.tex:197`, `arXiv:2408.02550v1`):**
   - `Constant-bounded CI Implication` is formalized both as the restriction of `BoundedCIInst` to `inst.IsConstantBounded` (`constantBoundedCILang`, `disjointConstantBoundedCILang` under both `encodeBoundedCIInst` and the bounds-free encoding `encodeConstBoundedCIInst`) and on the dedicated bounds-free structure `ConstBoundedCIInst` (`constBoundedNoBoundsLang`, `disjointConstBoundedNoBoundsLang` under `encodeConstBoundedCIInstRaw`).

## Source & Attribution

- **Title:** On the Complexity of the Conditional Independence Implication Problem With Bounded Cardinalities
- **Author:** Michał Makowski
- **Copyright:** Copyright (c) 2024 Michał Makowski
- **Source:** [https://arxiv.org/abs/2408.02550](https://arxiv.org/abs/2408.02550) (`arXiv:2408.02550v1`)
- **License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
- **Legal Code:** [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Warranty Disclaimer (§5):** The original work and this adapted formalization are provided "as-is" without warranties of any kind, express or implied, as set forth in Section 5 of the CC BY 4.0 license.
- **Adaptation Statement:** This directory contains an AI-authored Lean 4 formalization adapting the definitions, constructions, theorem statements, and proofs of `arXiv:2408.02550v1` into Lean 4.
- **Non-Endorsement:** No endorsement of this formalization by the original author is implied.
