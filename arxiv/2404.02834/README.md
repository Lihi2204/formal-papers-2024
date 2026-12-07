# Formalization of *Hodge numbers of hypergeometric data* (`arXiv:2404.02834`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records verified statement discrepancies observed in the compiled source `Hodge-arxiv.tex` of Ling Long and Yifan Yang, *Hodge numbers of hypergeometric data* (`arXiv:2404.02834`), together with compiling counterexamples on `GammaVec` in `Papers/arxiv-2404.02834/Examples.lean` and the corresponding amended formulations proved under standard Lean axioms.

### 1. Depth of $\mathbf{u}_1 = \mathbf{e}_n$ (`Hodge-arxiv.tex:517`, Section 4.2)

- **Printed statement**: "In particular when $\mu = 1$, $\mathbf{u}_1 = \mathbf{e}_n$. It has weight $1$ and depth $-L$."
- **Note**: Since $\mathbf{e}_n = [1, p_1, \dots, p_{r-1}, -q_1, \dots, -q_{s-1}]$ omits $-q_s = -1$, its depth is $-(q_1 + \dots + q_{s-1}) = -(L - 1)$, never $-L$.
- **Counterexample**: `Papers.arxiv_2404_02834.counterexample_depth_ceilVec_one` (`Examples.lean`), showing `depth (ceilVec γ 1) ≠ -(γ.natLength : ℤ)` for every `γ : GammaVec` (and concretely `-2 ≠ -3` on $\Gamma = [3, -1, -1, -1]$).
- **Formalization**: `depth_ceilVec_one` (`PrimitiveElements.lean`) proves `depth (ceilVec γ 1) = -((γ.natLength : ℤ) - 1)`.

### 2. Generator subscript in Lemma 2(3) (`Hodge-arxiv.tex:543`, Section 4.2, Lemma 2)

- **Printed statement**: "Assume $b_{i-1} < b_i$ and let $S_i = \{1 \le j \le s - 1 \mid b_i q_j \in \mathbb{Z}\}$, then $\mathbf{u}_{b_i} + \sum_{j \in S_i} \mathbf{e}_{r+j} \in \mathbf{u}_{b_{i-1}} + H$."
- **Note**: The generator with $+1$ in the $(r - 1 + j)$-th coordinate (corresponding to $-q_j$) is $\mathbf{e}_{r-1+j}$, matching lines 516, 546, and 562; shifting to $\mathbf{e}_{r+j}$ hits $\mathbf{e}_n$ when $j = s - 1$, introducing negative coordinates.
- **Counterexample**: `Papers.arxiv_2404_02834.counterexample_lem1_part3_index_shift` (`Examples.lean`) shows that for $\Gamma = [5, -2, -2, -1]$ at $b = 1/2$ ($b_0 = 0$, $S_1 = \{1, 2\}$), $\mathbf{u}_{1/2} + \mathbf{e}_2 + \mathbf{e}_3 \notin H$, whereas $\mathbf{u}_{1/2} + \mathbf{e}_1 + \mathbf{e}_2 \in H$.
- **Formalization**: `ceilVec_add_hitSum_sub_mem_subconeH` (`PrimitiveElements.lean`) proves the inclusion using $\mathbf{e}_{r-1+j}$ for $j \in S_i$.

### 3. Multiplicity formula $n_{\mu_i, \beta} = |S_i|$ at $\mu_i = 1$ (`Hodge-arxiv.tex:562`, Section 4.3)

- **Printed statement**: "For each $\mu_i \in \beta$, let $S_i = \{1 \le j \le s - 1 \mid \mu_i q_j \in \mathbb{Z}\}$ as in Lemma 2, let $n_{\mu_i, \beta} = |S_i|$."
- **Note**: For $\mu_i < 1$ we have $q_s = 1 \nmid \mu_i^{-1}$, so $n_{\mu_i, \beta} = |S_i|$; at $\mu_i = 1$, however, $q_s = 1$ contributes an additional copy of $1 \in \beta$, so $n_{1, \beta} = s$ while $|S_i| = s - 1$.
- **Counterexample**: `Papers.arxiv_2404_02834.counterexample_count_beta_ne_card_betaHitSet_one` (`Examples.lean`) proves `(betaMultiset γ.q).count 1 ≠ (betaHitSet γ 1).card` for every `γ : GammaVec` (concretely $3 \ne 2$ for $\Gamma = [3, -1, -1, -1]$).
- **Formalization**: `card_betaHitSet_of_lt_one` and `card_betaHitSet_one` (`PrimitiveElements.lean`) record $|S_b| = n_{b,\beta}$ for $b < 1$ and $|S_1| = s - 1 = n_{1,\beta} - 1$.

### 4. Index range in Proposition 2 (`Hodge-arxiv.tex:571-576`, Section 4.3, Proposition 2)

- **Printed statement**: "For each $0 \le i \le L$, $\mathrm{dep}(\mathbf{w}_i) = -i$, and $\{\mathrm{wt}(\mathbf{w}_i)\}_{i=1}^L = \{\Phi(i) \mid 1 \le i \le 2L,\ \mu_i \in \beta\}$."
- **Note**: Since $\mathrm{dep}(\mathbf{u}_1) = -(L - 1)$, the construction produces exactly $L$ vectors $\mathbf{w}_0, \dots, \mathbf{w}_{L-1}$ of depths $0, -1, \dots, -(L - 1)$ (agreeing with Proposition 4 and the worked examples `[4,4,2,-3,-6,-1]` and `[5,-2,-2,-1]`). No $\mathbf{w}_i$ has depth $-L$, and restricting to $1 \le i \le L - 1$ omits $\mathrm{wt}(\mathbf{w}_0) = 0 \in HT(HD)$ and leaves cardinality $L - 1 \ne L$.
- **Counterexample**: `Papers.arxiv_2404_02834.counterexample_prop_wt_Phi_index_range` (`Examples.lean`).
- **Formalization**: `depth_primApex` and `primApex_weights_eq_zigZagHodgeMultiset` (`ConePartition.lean`) establish $\mathrm{dep}(\mathbf{w}_k) = -k$ and the exact multiset equality over $0 \le k \le L - 1$.

### 5. Table entry for $\mathbf{u}_{5/6}$ in Section 4.3 Example (`Hodge-arxiv.tex:587`)

- **Printed entry**: For $\Gamma = [4, 4, 2, -3, -6, -1]$, the table prints $\mathbf{u}_{5/6} = [3, 3, 3, -2, -4]$.
- **Note**: By Equation (25), $\lceil (5/6)\cdot 4 \rceil = 4$ and $-\lfloor (5/6)\cdot 6 \rfloor = -5$, giving $\mathbf{u}_{5/6} = [3, 4, 4, -2, -5]$ (which matches $\mathbf{w}_7 = [3, 4, 4, -2, -5]$ printed in the next column of the same table).
- **Counterexample**: `Papers.arxiv_2404_02834.counterexample_table442361_five_sixths` (`Examples.lean`).
- **Formalization**: `ceilVec_gammaVec442361_values` and `primApex_gammaVec442361_values` (`Examples.lean`).

### 6. Number of cones in Proposition 3 (`Hodge-arxiv.tex:601-607`, Section 4.3, Proposition 3, and lines 617, 649–651)

- **Printed statement**: "For each $i \in [0, L]$ there is an integer $s(i) \in \{1, \dots, n\}$ such that $G = \bigsqcup_{i=0}^{L} (\mathbf{w}_i + C(\{\mathbf{e}_0, \dots, \check{\mathbf{e}}_{s(i)}, \dots, \mathbf{e}_n\}, \mathbb{Z}_{\ge 0}))$."
- **Note**: A disjoint partition of $G$ into $N$ translated simplicial cones forces $\sum_{m=0}^{n-1} H_{\Delta(HD)}(m) = N$, whereas the true sum is $L$, so no $L + 1$ translated simplicial cones can disjointly partition $G$.
- **Counterexample**: `Papers.arxiv_2404_02834.counterexample_no_simplicial_partition_natLength_add_one` (`Examples.lean`) proves that for every `γ : GammaVec`, no family of `γ.natLength + 1` translated simplicial cones with apexes in $G$ can disjointly partition $G$.
- **Formalization**: `existsUnique_partitionPiece`, `conePoints_eq_iUnion_partitionPiece`, and `pairwise_disjoint_partitionPiece` (`ConePartition.lean`) prove the exact disjoint partition over $0 \le k \le L - 1$.

### 7. Omitted $\mathbf{e}_0$ term in the linear relation (`Hodge-arxiv.tex:668`, Section 5, Equation (33))

- **Printed statement**: $p_1 \mathbf{e}_1 + \dots + p_{r-1} \mathbf{e}_{r-1} = p_r \mathbf{e}_r + \dots + p_n \mathbf{e}_n$ (after reassigning $p_{r-1+j} = q_j$ on line 662).
- **Note**: The term corresponding to $\mathbf{e}_0$ (with coefficient $p_r$ in the original indexing) is omitted on the left-hand side; when $r = 1$, the printed left-hand side is $0$ while the right-hand side is $\sum_{j=1}^s q_j \mathbf{e}_j \ne 0$.
- **Counterexample**: `Papers.arxiv_2404_02834.counterexample_eq_relation_missing_e0` (`Examples.lean`) on $\Gamma = [3, -1, -1, -1]$ shows $0 \ne \mathbf{e}_1 + \mathbf{e}_2 + \mathbf{e}_3$ while $3\mathbf{e}_0 = \mathbf{e}_1 + \mathbf{e}_2 + \mathbf{e}_3$.
- **Formalization**: `vertexVec_linear_relation` (`Defs.lean`) proves $p_r \mathbf{e}_0 + \sum_{i=1}^{r-1} p_i \mathbf{e}_i = \sum_{j=1}^s q_j \mathbf{e}_{r-1+j}$.

### 8. Exponent in intermediate step of Equation (37) (`Hodge-arxiv.tex:1043`, Section 5)

- **Printed step**: $\sum_{j=1}^{m(t)} \binom{m(t)}{j} (x - 1)^j = 1 + x + \dots + x^{m(t)-1}$.
- **Note**: $\sum_{j=1}^m \binom{m}{j} (x - 1)^j = x^m - 1$, whereas line 1040 has $(x - 1)^{|T'|-1}$, so the intended exponent in line 1043 is $(x - 1)^{j-1}$ (which evaluates to $(x^m - 1)/(x - 1) = 1 + x + \dots + x^{m-1}$, matching line 1044).
- **Counterexample**: `Papers.arxiv_2404_02834.counterexample_hodgePoly1_exponent` (`Examples.lean`) at $m = 2$.
- **Formalization**: `hodgePoly_eq_sum_sT` (`GeneratingFunction.lean`) proves Equation (37) using $(X - 1)^{|T'| - 1}$.

## Source & Attribution

- **Title**: *Hodge numbers of hypergeometric data*
- **Author(s)**: Ling Long, Yifan Yang
- **Copyright**: Copyright © 2024 Ling Long, Yifan Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.02834v1 (`arXiv:2404.02834v1`); arXiv math.NT
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This Lean 4 formalization covers the mathematical results of Ling Long and Yifan Yang, *Hodge numbers of hypergeometric data* (`arXiv:2404.02834`), under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.

All results proved in Sections 1–5 of `Hodge-arxiv.tex` are formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, including **both independent proofs** of the main theorem (Theorems 1–2, identifying the polyhedral Hodge multiplicities $H_{\Delta(HD)}(k)$ with the zig-zag diagram multiplicities $\#\{w \in HT(HD) \mid w = k\}$):

1. **Section 1 (Toric model and polyhedral setup)**: Hypergeometric gamma vectors $\Gamma = [p_1, \dots, p_r, -q_1, \dots, -q_s]$ (`GammaVec`), vertex vectors $\mathbf{e}_0, \dots, \mathbf{e}_n$ (`vertexVec`), linear relation (`vertexVec_linear_relation`), polyhedron $\Delta(HD)$ with no interior lattice points (`deltaPolyhedron_no_interior_lattice_point`), volume identity $\mathrm{Vol}(\Delta(HD)) \cdot n! = L(HD)$ (`volume_deltaPolyhedron_mul_factorial`), Laurent polynomials $f_{HD}(\lambda)$ and $x_0 f_{HD}(\lambda)$, torus zero-counting via additive character sums, and the Dwork zeta series.
2. **Section 2 (Zig-zag diagram and main statement)**: Multisets $\alpha, \beta$ (`alphaMultiset`, `betaMultiset`), multiplicity formula (`count_betaMultiset_of_lt_one`), sorted combined list with $\beta$-before-$\alpha$ tie-breaking (`combinedList`, `muVal`), zig-zag height $\Phi$ (`zigZagHeight`), Hodge-Tate multiset $HT(HD)$ (`zigZagHodgeMultiset`), reduced primitive datum $HD^{\mathrm{red}}$ with V-ditch decomposition (`zigZagHodgeMultiset_eq_reduced_add_ditches`), normalization, and worked examples (`[3,-1,-1,-1]`, `[4,4,2,-3,-6,-1]`, `[5,-2,-2,-1]`).
3. **Section 3 (Zig-zag diagrams and $p$-adic orders)**: First $p$-adic digit formula (`firstPadicDigit_neg_nat_div`), rising Pochhammer $p$-adic order (`padicValRat_ratPochhammer_eq_neg_floor`), Proposition 1 relating $\Phi_{HD}(i)$ to $\mathrm{ord}_p A_{HD}(k)$ (`taggedZigZagHeight_eq_padicValRat_hypergeomCoeff_add`), fractional-part multiplication identity (`fract_mul_natCast_eq_sum_Icc`), and Section 3 Lemma 1 (`padicValRat_hypergeomCoeff_gamma_mem`).
4. **Section 4 (Proof 1 via simplicial cone partition)**: Ceiling vectors $\mathbf{u}_\mu$ (`ceilVec`), Section 4 Lemmas 2 and 3, primitive apexes $\mathbf{w}_0, \dots, \mathbf{w}_{L-1}$ (`primApex`, repaired Proposition 2), disjoint simplicial cone partition of $G$ (`conePoints_eq_iUnion_partitionPiece`, `pairwise_disjoint_partitionPiece`, repaired Proposition 3), Chu–Vandermonde identity (`chu_vandermonde_alt_sum`), Proposition 4 (`hodgeMult_eq_card_primApex`), Proof 1 of Theorem 2 (`hodgeMult_eq_zigZagHodgeCount_proof1`), and vanishing $H_{\Delta(HD)}(k) = 0$ for $k \ge n$.
5. **Section 5 (Independent Proof 2 via generating functions)**: Subcone generating series $g(x; T)$ and $g(x)$, $S_+$/$S_-$ inclusion–exclusion identities (`coneGenSeries_eq_sum_SPlus`, `coneGenSeries_eq_sum_SMinus`), determinant lemma (`abs_det_vertexSubmatrix`), denominator lemma (`subconePoints_coeff_mul_denom_mem_int`), subcone polynomial identity $(1 - x)^{|T|} g(x; T) = f(x; T)$ (`subconeGenSeries_mul_one_sub_pow`), Hodge polynomial $f(x)$ (`hodgePoly`, `hodgePoly_eq_SMinus`, `coeff_hodgePoly_eq_hodgeMult`), alternative expression (`hodgePoly_eq_sum_sT`, `fracWeightInt_eq_card_SPlus_SMinus`), Proof 2 of Theorem 2 (`hodgeMult_eq_zigZagHodgeCount_proof2`, importing neither `PrimitiveElements` nor `ConePartition` and using no declarations from `PadicOrder`), and all Section 4–5 worked examples.

**Scope note**: Expository background references in the Introduction to external literature results not proved in the paper (Dwork rationality, the Adolphson–Sperber degree theorem, Blache's proof of Wan's Newton–Hodge coincidence conjecture, and the LMFDB modular-form identification of $Z_p(f_{HD}(2); T)$ via $a_p(f_{54.2.a.b})$ in the second Introduction example) are not formalized; the concrete Laurent model, volume formula, exponential sums, Dwork zeta definition, and Hodge numbers $\{0, 1, 2\}$ for $\Gamma = [3, -1, -1, -1]$ are formalized directly. Minor statement discrepancies in the preprint (e.g., the $0 \le i \le L$ index range in Propositions 2–3) are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2404.02834.lean` | Umbrella export of all 12 modules |
| `Papers/arxiv-2404.02834/Defs.lean` | `GammaVec`, canonical instances, `vertexVec`, determinant lemma, `deltaPolyhedron`, `coneDelta`, `conePoints`, `subconeH`, `depth`, `weight`, `coneWeightCount`, `hodgeMult` |
| `Papers/arxiv-2404.02834/ToricModel.lean` | `volume_deltaPolyhedron_mul_factorial`, `fHDLaurent`, `x0FHDLaurent`, `expSumExt`, `dworkZeta`, character-sum point count |
| `Papers/arxiv-2404.02834/ZigZag.lean` | `unitFractions`, `alphaMultiset`, `betaMultiset`, `combinedList`, `muVal`, `zigZagHeight`, `zigZagHodgeMultiset`, `zigZagHodgeCount` |
| `Papers/arxiv-2404.02834/PadicOrder.lean` | `firstPadicDigit`, rising Pochhammer valuation, `hypergeomCoeff`, Proposition 1, fractional-part identity, Section 3 Lemma 1 |
| `Papers/arxiv-2404.02834/ZigZagWeights.lean` | `fracWeight`, `fracWeightInt`, block decompositions, height bounds, bridge to `PadicOrder` |
| `Papers/arxiv-2404.02834/ZigZagReduced.lean` | `reducedAlpha`, `reducedBeta`, V-ditch decomposition, `normalizeMultiset`, Section 2/4 zig-zag examples |
| `Papers/arxiv-2404.02834/PrimitiveElements.lean` | `ceilVec`, `isPrimitive`, `betaHitSet`, Section 4 Lemmas 2–3 |
| `Papers/arxiv-2404.02834/ConePartition.lean` | `primApex`, `omittedIndex`, repaired Propositions 2–3, Chu–Vandermonde, Proposition 4, Proof 1 (`hodgeMult_eq_zigZagHodgeCount_proof1`) |
| `Papers/arxiv-2404.02834/SubconeSeries.lean` | `indexSPlus`, `indexSMinus`, `subconeT`, `subconeGenSeries`, `coneGenSeries`, inclusion–exclusion lemma, Section 5 Lemma 3 |
| `Papers/arxiv-2404.02834/SubconePoly.lean` | `subconePoly`, `isTPrimitive`, Section 5 Lemma 4 |
| `Papers/arxiv-2404.02834/GeneratingFunction.lean` | `hodgePoly`, `sTSet`, Equations (36), (37), (39), Proof 2 (`hodgeMult_eq_zigZagHodgeCount_proof2`) |
| `Papers/arxiv-2404.02834/Examples.lean` | Worked examples (Sections 4–5) and compiling counterexamples for `## Formalization Notes` |

## Building

```bash
lake build
```
