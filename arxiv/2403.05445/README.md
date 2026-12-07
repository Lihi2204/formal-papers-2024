# Formalization of *The minimum distance of a parameterized code over an even cycle* (`arXiv:2403.05445`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record minor formula and inequality discrepancies noticed while formalizing `main.tex` (`arXiv:2403.05445`, dated 2024-03-08). Each item cites the exact source location, gives a compiling Lean counterexample on genuine objects satisfying the paper's standing assumptions ($q > 2$), and identifies the corresponding repaired Lean theorem.

### 1. Exponent in Equation (1) (`eq: length`, `main.tex:138–148`)

- **Compiled source statement**: In Section 1 (`main.tex:136–148`), the authors define $b_0(G)$ as the number of connected components of $G$ and $\gamma$ as the number of non-bipartite connected components, and then write the three-branch formula for $m = \lvert X\rvert$:
  $$m = \lvert X\rvert = \deg S / I(X) = \begin{cases} \frac{1}{2^{\gamma-1}} (q - 1)^{n - m + \gamma - 1} & \text{if } \gamma \ge 1 \text{ and } q \text{ is odd}, \\ (q - 1)^{n - m + \gamma - 1} & \text{if } \gamma \ge 1 \text{ and } q \text{ is even}, \\ (q - 1)^{n - m - 1} & \text{if } \gamma = 0. \end{cases}$$
- **Note**: In all three branches, the exponent uses $m$ (which denotes $\lvert X\rvert$ on the left-hand side) in place of $b_0(G)$ (defined on line 136 and used implicitly on line 221 for $G = \mathcal{C}_{2k}$, where $n = 2k$, $b_0 = 1$, $\gamma = 0$, and $m = (q - 1)^{2k - 2}$).
- **Counterexample**: Let $G = \mathcal{C}_4$ (`SimpleGraph.cycleGraph 4`) over $\mathbb{F}_3$ (`ZMod 3`), which satisfies the standing assumption $q = 3 > 2$, $n = 4$, $b_0(G) = 1$, $\gamma = 0$, and $m = \lvert X_G\rvert = 4$. The literal expression $(q - 1)^{n - m - 1}$ evaluates to $(3 - 1)^{4 - 4 - 1} = 1/2 \neq 4 = m$, whereas $(q - 1)^{n - b_0(G) - 1} = (3 - 1)^{4 - 1 - 1} = 4 = m$. (Similarly, for $G = \mathcal{C}_3$ over $\mathbb{F}_3$, $n = 3$, $b_0 = 1$, $\gamma = 1$, and $m = 4$, so the odd-$q$, $\gamma \ge 1$ literal expression evaluates to $\frac{1}{2^0}(3 - 1)^{3 - 4 + 1 - 1} = 1/2 \neq 4$.)
- **Lean formalization**:
  - Compiling counterexample: `Papers.arxiv_2403_05445.erratum_eq_length_cycleGraph_four_zmod_three` in [MainTheorem.lean](Papers/arxiv_2403_05445/MainTheorem.lean).
  - Repaired general cardinality formulas (all three branches with $n - b_0(G)$): `InformationTheory.natCard_graphToricSubset_of_nonBipartiteCount_eq_zero`, `InformationTheory.natCard_graphToricSubset_of_even`, and `InformationTheory.natCard_graphToricSubset_eq_div_of_odd` in [ParameterizedCode.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Coding/ParameterizedCode.lean), specialized to even cycles in `Papers.arxiv_2403_05445.natCard_graphToricSubset_cycleGraph_even` ([EvenCycleSetup.lean](Papers/arxiv_2403_05445/EvenCycleSetup.lean)).

### 2. Strict Inequality `k > 5` in the Positivity Characterization of `\Delta(k, q)` (`main.tex:490`)

- **Compiled source statement**: In the proof of Theorem 3.1 (`main.tex:486–490`), setting $\Delta(k, q) = (q - 1)^{2k - 2} - q^k (q - 2)$, the text states:
  $$\Delta(k, q) > 0 \iff (k > 5 \text{ and } q > 2) \text{ or } (k = 4 \text{ and } q > 3).$$
- **Note**: The condition $k > 5$ should be $k \ge 5$, matching both the statement of Theorem 3.1 (`main.tex:281`) and the remaining proof steps (`main.tex:507, 519`).
- **Counterexample**: At $k = 5$ and $q = 3$ (satisfying $2k \ge 4$ and $q > 2$), $\Delta(5, 3) = (3 - 1)^{10 - 2} - 3^5 (3 - 2) = 256 - 243 = 13 > 0$, while $(5 > 5 \land 3 > 2) \lor (5 = 4 \land 3 > 3)$ is false.
- **Lean formalization**:
  - Compiling counterexample: `Papers.arxiv_2403_05445.erratum_delta_k_eq_five_zmod_three` in [MainTheorem.lean](Papers/arxiv_2403_05445/MainTheorem.lean).
  - Repaired characterization (`0 < evenCycleDelta k q ↔ (k = 4 ∧ 3 < q) ∨ 5 ≤ k` for `2 ≤ k` and `2 < q`): `Papers.arxiv_2403_05445.evenCycleDelta_pos_iff` in [MainTheorem.lean](Papers/arxiv_2403_05445/MainTheorem.lean).

## Source & Attribution

- **Title**: *The minimum distance of a parameterized code over an even cycle*
- **Author(s)**: Eduardo Camps-Moreno, Jorge Neves, Eliseo Sarmiento
- **Copyright**: Copyright © 2024 Eduardo Camps-Moreno, Jorge Neves, Eliseo Sarmiento (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.05445 (`arXiv:2403.05445v2`); arXiv math.AC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This project formalizes `main.tex` (`arXiv:2403.05445`, dated 2024-03-08) in Lean 4 (`v4.36.0`) with standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

All mathematical definitions, main propositions, lemmas, the main minimum-distance theorem, and the $\mathcal{C}_4$ example from Sections 1–3 of the paper are formalized on genuine canonical objects from `Mathlib` and `TauCeti` (projective spaces `ℙ`, homogeneous multivariate polynomials `MvPolynomial.homogeneousSubmodule`, `TauCeti.LinearCode`, `Set.hammingMinDist`, and `SimpleGraph.cycleGraph`). Two minor formula slips in the source preprint are recorded with compiling counterexamples and amended statements in `## Formalization Notes`. Expository literature citations in Section 1 to prior external papers (`[DuReTR01]`, `[GR08]`, `[NeVP23]`, `[GRH03]`, `[Ne20]`, `[Ne23]`, `[SVPV11]`) and the Castelnuovo–Mumford regularity survey are treated as background context rather than paper theorems; note in particular that our proof of $\dim_{\mathbb{F}} C = 2k$ for $q > 2$ (`finrank_evenCycleCode`) is self-contained and does not require the external theorem `[NeVPVi15, Theorem 5.9]`.

## Module Structure & Source Correspondence

| Source section / label | Mathematical content | Lean declarations & file |
|:--- |:--- |:--- |
| §1 (`def: the set of points`, `def: the codes`, invariance, `eq: length`, Hilbert dimension) | Projective torus $\mathbb{T}^\iota$, graph toric subset $X_G$, evaluation code $C_X(d)$, monomial/permutation invariance, $(S/I(X))_d \cong C_X(d)$, cardinality of $X_G$ | `InformationTheory.projectiveTorus`, `InformationTheory.graphToricSubset`, `InformationTheory.projEvalCode`, `InformationTheory.isMonomialEquivalent_projEvalCode_relabel`, `InformationTheory.finrank_projEvalCode_eq_finrank_quotientPiece`, `InformationTheory.natCard_graphToricSubset_of_nonBipartiteCount_eq_zero`, `_of_even`, `_eq_div_of_odd` in [ParameterizedCode.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Coding/ParameterizedCode.lean) |
| §2.1 (`eq: the set`) | Even-cycle toric subset $X \subseteq \mathbb{P}^{2k-1}$ ($2 \le k$), identification with `SimpleGraph.cycleGraph (2 * k)`, $\lvert X\rvert = (q - 1)^{2k - 2}$ | `evenCyclePoint`, `evenCycleToricSet`, `evenCycleToricSet_eq_map_graphToricSubset`, `natCard_graphToricSubset_cycleGraph_even`, `natCard_evenCycleToricSet` in [EvenCycleSetup.lean](Papers/arxiv_2403_05445/EvenCycleSetup.lean) |
| §2.2 | Order-$1$ parameterized code $C = C_X(1)$, $I(X)_1 = 0$, $\dim_{\mathbb{F}} C = 2k$ for $q > 2$ | `evenCycleCode`, `projEvalLinearMap_evenCycleToricSet_injective`, `projectiveVanishingIdeal_evenCycleToricSet_inf_degree_one`, `finrank_evenCycleCode`, `finrank_graphToricSubset_cycleGraph_even_code` in [EvenCycleSetup.lean](Papers/arxiv_2403_05445/EvenCycleSetup.lean) |
| §2.3 (`lemma: zeros affine`) | Affine torus zero count $\mathbf{z}(f_1, \dots, f_\ell)$, pullback $f = F(x_1x_2,\dots,x_{2k}x_1)$, $\lvert Z(F) \cap X\rvert (q - 1)^2 = \mathbf{z}(f)$ | `torusZeroCount`, `evenCyclePullback`, `card_zeroSet_evenCycleToricSet`, `card_zeroSet_evenCycleToricSet_eq_div`, `hammingNorm_projEvalLinearMap_evenCycleToricSet` in [EvenCycleSetup.lean](Papers/arxiv_2403_05445/EvenCycleSetup.lean) |
| §3 (`prop: zeros of incomplete linear form`) | Upper bound $\lvert Z(F) \cap X\rvert \le (q - 1)^{2k - 3}$ for incomplete nonzero linear forms and equality at $t_0 - t_1$ | `torusZeroCount_incompleteLinearForm_le`, `card_zeroSet_incompleteLinearForm_le`, `card_zeroSet_X_zero_sub_X_one` in [ZeroCounts.lean](Papers/arxiv_2403_05445/ZeroCounts.lean) |
| §3 (`lemma: zeros of path`) | Exact torus zero count along a path of length $r$ ($2 \le r \le 2k$) | `pathPoly`, `pathPolyAmbient`, `torusZeroCount_pathPoly_mul_card`, `torusZeroCount_pathPoly_eq` in [ZeroCounts.lean](Papers/arxiv_2403_05445/ZeroCounts.lean) |
| §3 (`prop: zeros of a complete linear form`) | Sharp bound $\lvert Z(F) \cap X\rvert \le \frac{(q-1)^{2k-1} + q^k(q-2) + 1}{q(q-1)}$ for complete linear forms and equality characterization | `completeLinearNumer_dvd`, `torusZeroCount_completeLinearForm_le_and_eq_iff`, `card_zeroSet_completeLinearForm_le_and_eq_iff` in [ZeroCounts.lean](Papers/arxiv_2403_05445/ZeroCounts.lean) |
| §3 (`thm: the result`) | Comparison $\Delta(k, q) > 0 \iff (k = 4 \land q > 3) \lor k \ge 5$, minimum distance of $C$ over $\mathcal{C}_{2k}$ for $q > 2$ | `evenCycleDelta`, `evenCycleDelta_pos_iff`, `hammingMinDist_evenCycleCode_of_large`, `hammingMinDist_evenCycleCode_of_small`, `hammingMinDist_evenCycleCode`, `hammingMinDist_graphToricSubset_cycleGraph_even` in [MainTheorem.lean](Papers/arxiv_2403_05445/MainTheorem.lean) |
| §3 ($\mathcal{C}_4$ example) | For $G = \mathcal{C}_4$ ($k = 2$) and $q > 2$, minimum distance $(q - 2)^2$ | `hammingMinDist_evenCycleCode_two` in [MainTheorem.lean](Papers/arxiv_2403_05445/MainTheorem.lean) |
| Witnesses & Formalization notes | Non-vacuity witnesses over $\mathbb{F}_3$ and $\mathbb{F}_4$ (`GaloisField 2 2`), plus counterexamples to literal slips | `evenCycleCode_witness_*`, `graphToricSubset_witness_cycleGraph_eight_zmod_three`, `erratum_*` in [MainTheorem.lean](Papers/arxiv_2403_05445/MainTheorem.lean) |

All paper-specific definitions, lemmas, and theorems live inside `namespace Papers.arxiv_2403_05445`, while reusable projective toric code infrastructure lives in `InformationTheory` inside [ParameterizedCode.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Coding/ParameterizedCode.lean).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2403_05445'
lake exe axioms --module 'Papers.arxiv_2403_05445'
```
