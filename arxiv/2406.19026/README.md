# Completely Decomposable Rank-Metric Codes (`arXiv:2406.19026`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Paolo Santonastaso, *"Completely decomposable rank-metric codes"*, *Linear Algebra and its Applications* (2025), DOI `10.1016/j.laa.2025.07.037`, `arXiv:2406.19026` (`mainnew2.tex`; staged `NOTICE` omits a `vN` suffix).

**Verification scope**: All compiled definitions, constructions, lemmas, propositions, theorems, corollaries, and concrete examples in `mainnew2.tex` are formalized under strictly **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms. Six local statement discrepancies in the compiled source (missing nondegeneracy, block-length, $e \ge 2$, $k \ge 2$, or $t < e$ hypotheses and one exponent typo) are documented under `## Formalization Notes` below, witnessed by explicit finite-field counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2406_19026/ErrataCounterexamples.lean), and paired with full proofs of the sharp repaired statements.

## Source & Attribution

- **Title**: *Completely decomposable rank-metric codes*
- **Author(s)**: Paolo Santonastaso
- **Copyright**: Copyright © 2025 Paolo Santonastaso (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.19026 (`arXiv:2406.19026v1`, no `vN` version suffix recorded in `NOTICE`); DOI: https://doi.org/10.1016/j.laa.2025.07.037; Linear Algebra and its Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Carriers and Shared Infrastructure

Every declaration inside `Papers/arxiv_2406_19026/` lives strictly inside `namespace Papers.arxiv_2406_19026` and builds directly on canonical types and theorems from `Mathlib`, `TauCeti`, and `PaperLib`:

- **Linear codes and generator matrices**: `TauCeti.LinearCode E (Fin n)`, `Matrix.generatedBy`, `TauCeti.LinearCode.IsGeneratorMatrix`, `Submodule.euclideanDual` (`TauCeti.InformationTheory.Coding.Matrix`, `TauCeti.InformationTheory.Coding.EuclideanDual`).
- **Subspace products, trace bilinear forms, Euler trace duality, and finite subfield lattices**: `Submodule.subspaceMul` (`PaperLib.Algebra.Star.SubspaceQuantale`), `LinearMap.traceComposeSesqForm`, `LinearMap.dotProductBilinForm` (`PaperLib.LinearAlgebra.LinearSet.TraceDuality`), `PaperLib.FieldTheory.Minpoly.EulerTrace`, `PaperLib.FieldTheory.Finite.SubfieldLattice`, `IntermediateField.frobeniusPow`, `TauCeti.FieldTheory.Finite.FrobeniusFixed`, `GaloisField.algEquivGaloisField`, `AdjoinRoot.powerBasis'`, `AdjoinRoot.modByMonicHom`.

## Module Map

| File | Mathematical scope |
| :--- | :--- |
| [`../arxiv-2406.19026.lean`](Papers/arxiv_2406_19026/) | Root export re-exporting all 19 submodules |
| [`Defs.lean`](Papers/arxiv_2406_19026/Defs.lean) | Core definitions (`traceDual`, `traceDualOne`, `leftMulSubspace`, `rankWeight`, `rankMinDist`, `IsMRDCode`, `IsRankSystem`, `IsGeometricDual`, `piDirectSum`, `IsCompletelyDecomposableType`, `shortenedBlockCode`, `puncturedBlockCode`, `geomProgCode`) and `@[simp]` APIs |
| [`DualSubspaces.lean`](Papers/arxiv_2406_19026/DualSubspaces.lean) | Trace-dual identities (`prop:weightdual`, `prop:dualwithdual`, `prop:duallambdasubfield`, `prop:dualcomplement`) and product-splitting equations (`eq:productsplitted`, `eq:productsplittedperp`) |
| [`SubspaceProduct.lean`](Papers/arxiv_2406_19026/SubspaceProduct.lean) | Linear Cauchy–Davenport inequality (`teo:bachocserrazemor`), hyperplane product characterization (`lem:gencriticalm-1`), and geometric-progression factor classification (`teo:bachocserrazemorclass` Part 2) |
| [`BachocSerraZemorDescent.lean`](Papers/arxiv_2406_19026/BachocSerraZemorDescent.lean) | Descent and coprime base-extension irreducibility helpers for Bachoc–Serra–Zémor |
| [`BachocSerraZemorExtension.lean`](Papers/arxiv_2406_19026/BachocSerraZemorExtension.lean) | Root-adjunction extension `ExtF`, Frobenius action, and Galois descent to `F`-subspaces |
| [`BachocSerraZemor.lean`](Papers/arxiv_2406_19026/BachocSerraZemor.lean) | Full proof of `teo:bachocserrazemorclass` Part 1 (critical pairs in prime-degree extensions are twisted geometric progressions) |
| [`RankCodesGeometry.lean`](Papers/arxiv_2406_19026/RankCodesGeometry.lean) | Rank weight, Delsarte Singleton-like bound (`eq:boundgen`), support/nondegeneracy, `th:connection`, `eq:distancedesign`, `rk: changebasissystem`, and `eq:relationweightdual` |
| [`DirectSumDecomp.lean`](Papers/arxiv_2406_19026/DirectSumDecomp.lean) | 1-dim MRD equivalence (`lem:MRDnondegen`), `th:characterization1dim`, nondegeneracy, associated product systems (`rk:systemassociatedtype`), uniqueness of type, minimal codewords (`prop:descriptionminimal`), and `IsGeometricDual` existence/closure |
| [`WeightDistribution.lean`](Papers/arxiv_2406_19026/WeightDistribution.lean) | Weight lower bound (`prop:boundweightcompl`), `eq:singletoncompletely`, non-MRD property, shortened/punctured block codes, `lm:numberpointsweightcomplementary`, `th:numberpointsweightcomplementary`, and `cor:boundminimumnonprime` |
| [`ExtremalConstructions.lean`](Papers/arxiv_2406_19026/ExtremalConstructions.lean) | Tower trace-duality and lower-bound tightness construction in $m = 2e$ (`2 ≤ e`) with concrete witness in `GaloisField 3 4` |
| [`HyperplaneConstructions.lean`](Papers/arxiv_2406_19026/HyperplaneConstructions.lean) | Subfield-hyperplane upper-bound tightness (`prop:constrlowernotprime`), stabilizer criterion (`lem:powergeneralized`), and block-equivalence transport |
| [`NotPrimeExtremalClass.lean`](Papers/arxiv_2406_19026/NotPrimeExtremalClass.lean) | Classification of maximum minimum-weight codes in general (non-prime) extensions (`th:charminimumweightnotprime`, `cor:charmaximumminimnotprime`) |
| [`PrimeWeightExtremals.lean`](Papers/arxiv_2406_19026/PrimeWeightExtremals.lean) | Prime-extension upper bound (`cor:boundminimumprime`), equality condition (`rk:equalityweightminimum`), classification (`th:charshortnedpunct`, `cor:maximumnumeberprime`), and mixed-block `prop:numberminimumweight` with concrete witness |
| [`RankMacWilliams.lean`](Papers/arxiv_2406_19026/RankMacWilliams.lean) | First three power-moment Rank MacWilliams identities (`r = 0, 1, 2`) in division-free polynomial form |
| [`BitFieldCompute.lean`](Papers/arxiv_2406_19026/BitFieldCompute.lean) | Computable bitmask arithmetic in `AdjoinRoot (X^m + X + 1)`, irreducibility test, `xorRank`, and `GaloisField 2 m` isomorphism transport |
| [`BitWeightCount.lean`](Papers/arxiv_2406_19026/BitWeightCount.lean) | Exact computable 3-block primal weight-count reduction and 2-block dual weight symmetry |
| [`BitDualWeightCount.lean`](Papers/arxiv_2406_19026/BitDualWeightCount.lean) | Ray-based computable `B_2(C⊥)` formula for 3-block binary codes of block length `3` |
| [`WeightDistExamples.lean`](Papers/arxiv_2406_19026/WeightDistExamples.lean) | Concrete weight-distribution separation theorems `example_one_weightDistribution` (`[6, 3, 2]` over `ZMod 2`) and `example_two_weightDistribution` (`[9, 3, 3]` over `ZMod 2`) |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2406_19026/ErrataCounterexamples.lean) | Explicit compiling counterexamples for the six source statement discrepancies |

## Source-to-Lean Correspondence

| Compiled source (`mainnew2.tex`) | Formalized declaration(s) in `Papers.arxiv_2406_19026` |
| :--- | :--- |
| §2.1, `prop:weightdual` (L222–226) | `finrank_inf_orthogonalBilin_traceCompose_add`, `finrank_traceDual_inf_orthogonalBilin_add_of_finite` |
| §2.1, `prop:dualwithdual` (L246–248) | `traceDualOne_geomProgSubspace`, `traceDualOne_geomProgSubspace_of_algebra_adjoin_eq_top` |
| §2.1, `prop:duallambdasubfield` (L255–300) | `traceDualOne_geomProgSubspace_subfield` |
| §2.1, `prop:dualcomplement` (L304–323) | `traceDual_piProdSubmodule` |
| §2.2, `eq:productsplitted`, `eq:productsplittedperp` (L330–341) | `subspaceMul_eq_iSup_leftMulSubspace`, `traceDualOne_subspaceMul_eq_iInf_leftMulSubspace` |
| §2.2, `teo:bachocserrazemor` (L344–348) | `finrank_subspaceMul_ge_add_sub_one` |
| §2.2, `teo:bachocserrazemorclass` (L354–368) | `bachocSerraZemor_criticalPair_part1`, `exists_eq_leftMulSubspace_geomProgSubspace_of_critical_pair` |
| §2.2, `lem:gencriticalm-1` (L372–386) | `exists_eq_leftMulSubspace_traceDualOne_of_finrank_subspaceMul_eq_sub_one_of_isSeparable` |
| §2.3, `eq:boundgen` (L398–405) | `delsarte_singleton_bound` |
| §2.4, `th:connection` / `eq:relweight`, `eq:distancedesign` (L443–457) | `rankWeight_vecMul_eq_finrank_sub`, `rankWeight_vecMul_eq_length_sub_of_nondegenerate`, `rankMinDist_eq_length_sub_sSup_hyperplane` |
| §2.4, `rk: changebasissystem`, `eq:relationweightdual` (L462–484) | `areRankCodeEquiv_iff_areSystemEquiv`, `rankWeight_eq_iff_inf_vecOrth_and_traceDual` |
| §3, `lem:MRDnondegen` (L504–515) | `isMRDCode_one_iff_isNondegenerateCode` |
| §3, `th:characterization1dim` (L534–593) | `isCompletelyDecomposableType_tfae`, `isCompletelyDecomposableType_iff_basis_weights_of_nondegenerate` |
| §3, nondegeneracy, `rk:systemassociatedtype`, type uniqueness (L605–676) | `isNondegenerateCode_of_isCompletelyDecomposableType`, `exists_generatorMatrix_systemOfMatrix_pi`, `type_eq_of_areRankCodeEquiv` |
| §3, `prop:descriptionminimal` (L684–701) | `isRankMinimalCodeword_blockEmbed`, `isRankMinimalCodeword_two_block`, `not_isRankMinimalCode_of_add_le_finrank` |
| §3, geometric dual closure (L721–752) | `IsGeometricDual`, `isCompletelyDecomposableType_geometricDual`, `exists_isGeometricDual_of_isCompletelyDecomposableType`, `exists_isGeometricDual_rank_one` |
| §4, `prop:boundweightcompl`, `eq:singletoncompletely`, non-MRD Prop (L784–813) | `rankMinDist_eq_last_of_isCompletelyDecomposableType`, `delsarte_singleton_bound_of_isCompletelyDecomposableType`, `not_isMRDCode_of_isCompletelyDecomposableType` |
| §4.1, shortening/puncturing, `lm:numberpointsweightcomplementary` (L823–914) | `finrank_shortenedBlockCode`, `rankMinDist_shortenedBlockCode`, `isCompletelyDecomposableType_puncturedBlockCode`, `mem_shortenedBlockCode_sdiff_rankWeight_eq_iff` |
| §4.1, `th:numberpointsweightcomplementary`, `cor:boundminimumnonprime` (L920–998) | `codeWeightCount_min_of_isCompletelyDecomposableType`, `codeWeightCount_min_bounds` |
| §4.2, lower-bound tightness (L1004–1019) | `lowerBoundTightness_codeWeightCount_min`, `exists_lowerBoundTightness_witness_galoisField_three_four` |
| §4.2, `prop:constrlowernotprime`, `lem:powergeneralized` (L1022–1055) | `upperBoundTightness_subfieldHyperplane`, `intermediateField_adjoin_le_subspaceStab` |
| §4.2, `th:charminimumweightnotprime`, `cor:charmaximumminimnotprime` (L1069–1144) | `char_max_minWeight_not_prime`, `char_max_minWeight_equal_blocks` |
| §4.2, `cor:boundminimumprime`, `rk:equalityweightminimum` (L1148–1179) | `codeWeightCount_min_bounds_of_prime`, `eq_prime_upper_bound_iff_finrank_subspaceMul_eq_sub_one` |
| §4.2, `th:charshortnedpunct`, `cor:maximumnumeberprime` (L1185–1251) | `finrank_subspaceMul_traceDualOne_self_eq_sub_one_of_prime`, `char_max_minWeight_prime`, `char_max_minWeight_equal_blocks_prime` |
| §4.2, `prop:numberminimumweight` (L1261–1286) | `codeWeightCount_min_geomProgCode`, `codeWeightCount_min_geomProgCode_uniform`, `exists_mixedBlock_geomProgCode_witness_galoisField_two_six` |
| §4.2, Examples 1 and 2 (L1301–1334) | `example_one_weightDistribution`, `example_two_weightDistribution` |

## Formalization Notes

Six local, repairable omissions or typographical issues in the compiled source (`mainnew2.tex`, `arXiv:2406.19026`; staged `NOTICE` omits a `vN` suffix) were identified during formalization. Each item is accompanied by a compiling counterexample theorem in [`ErrataCounterexamples.lean`](Papers/arxiv_2406_19026/ErrataCounterexamples.lean) proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical finite-field carriers, together with a full proof of the sharp repaired statement:

1. **Nondegeneracy hypothesis in `th:connection` / `eq:relweight` and `eq:distancedesign` (`mainnew2.tex:443–457`, `arXiv:2406.19026`)**:
   - *Source statement*: Asserts for an arbitrary $[n, k, d]_{q^m/q}$ code $\mathcal{C}$ with generator matrix $G$ and $\mathbb{F}_q$-column span $U \subseteq \mathbb{F}_{q^m}^k$ that $\mathrm{w}(\mathbf{x} G) = n - \dim_{\mathbb{F}_q}(U \cap \mathbf{x}^\perp)$ and $d = n - \max\{\dim_{\mathbb{F}_q}(U \cap H) \mid H \text{ an }\mathbb{F}_{q^m}\text{-hyperplane}\}$, without requiring $\mathcal{C}$ to be nondegenerate ($\dim_{\mathbb{F}_q} U = n$).
   - *Counterexample*: `Papers.arxiv_2406_19026.counterexample_th_connection_degenerate` ([`ErrataCounterexamples.lean`](Papers/arxiv_2406_19026/ErrataCounterexamples.lean#L73)) exhibits the degenerate $[2, 1, 1]$ code over $\mathbb{F}_2$ in $\mathbb{F}_{2^2}$ generated by $G = \begin{pmatrix} 1 & 0 \end{pmatrix}$ and $\mathbf{x} = (1)$, where $\mathrm{w}(\mathbf{x} G) = 1 \neq 2 - \dim_{\mathbb{F}_2}(U \cap \mathbf{x}^\perp) = 2$ and $d = 1 \neq 2$.
   - *Repair*: Unconditionally, $n$ is replaced by $\dim_{\mathbb{F}_q} U$ (`Papers.arxiv_2406_19026.rankWeight_vecMul_eq_finrank_sub` in [`RankCodesGeometry.lean`](Papers/arxiv_2406_19026/RankCodesGeometry.lean)); under `IsNondegenerateCode F C`, both `eq:relweight` (`Papers.arxiv_2406_19026.rankWeight_vecMul_eq_length_sub_of_nondegenerate`) and `eq:distancedesign` (`Papers.arxiv_2406_19026.rankMinDist_eq_length_sub_sSup_hyperplane`) hold verbatim.

2. **Nondegeneracy hypothesis in `th:characterization1dim` item `(3)` (`mainnew2.tex:534–556`, `arXiv:2406.19026`)**:
   - *Source statement*: Asserts the equivalence of `(1)`–`(4)` for an arbitrary $[n, k]_{q^m/q}$ code $\mathcal{C}$, where item `(3)` asks only for an $\mathbb{F}_{q^m}$-basis $\{\mathbf{c}_1, \dots, \mathbf{c}_k\}$ with $n = \sum_{i=1}^k n_i$ and $n_i = \mathrm{w}(\mathbf{c}_i)$. Conditions `(1)`, `(2)`, and `(4)` require $\mathcal{C}$ to be nondegenerate, whereas `(3)` does not (the proof at `mainnew2.tex:573` applies `eq:relweight` without assuming nondegeneracy).
   - *Counterexample*: `Papers.arxiv_2406_19026.counterexample_th_characterization1dim_part3` ([`ErrataCounterexamples.lean`](Papers/arxiv_2406_19026/ErrataCounterexamples.lean#L154)) constructs the degenerate $[3, 2]$ code over $\mathbb{F}_2$ in $\mathbb{F}_{2^3}$ spanned by $(1, \alpha, 0)$ and $(1, 0, 0)$ ($\alpha \in \mathbb{F}_8 \setminus \mathbb{F}_2$), which admits a basis of weights $(2, 1)$ summing to $3$ yet is not completely decomposable of type $(2, 1)$ because all codewords vanish in the last coordinate.
   - *Repair*: `Papers.arxiv_2406_19026.isCompletelyDecomposableType_tfae` ([`DirectSumDecomp.lean`](Papers/arxiv_2406_19026/DirectSumDecomp.lean#L303)) and `Papers.arxiv_2406_19026.isCompletelyDecomposableType_iff_basis_weights_of_nondegenerate` ([`DirectSumDecomp.lean`](Papers/arxiv_2406_19026/DirectSumDecomp.lean#L395)) prove `(1) ↔ (2) ↔ (4) ↔ (IsNondegenerateCode F C ∧ (3))`.

3. **Minimal codewords when block lengths exceed $[E : F]$ (`prop:descriptionminimal`, `mainnew2.tex:684–701`, `arXiv:2406.19026`)**:
   - *Source statement*: States that every completely decomposable $[n, k]_{q^m/q}$ code with $k \ge 2$ is non-minimal and that its minimal codewords are solely the nonzero single-block scalar multiples. When $n_i + n_j > m$, distinct block $\mathbb{F}_q$-supports can intersect nontrivially, so two-block combinations can have support strictly smaller than the direct sum of their individual block supports and need not lie above any single-block codeword.
   - *Counterexample*: `Papers.arxiv_2406_19026.counterexample_prop_descriptionminimal` ([`ErrataCounterexamples.lean`](Papers/arxiv_2406_19026/ErrataCounterexamples.lean#L282)) exhibits the completely decomposable $[4, 2]$ code $\mathcal{C} = \langle (1, \alpha) \rangle_{\mathbb{F}_8} \oplus \langle (1, \alpha) \rangle_{\mathbb{F}_8}$ over $\mathbb{F}_2$ in $\mathbb{F}_{2^3}$ ($\alpha \in \mathbb{F}_8 \setminus \mathbb{F}_2$, $n_1 + n_2 = 4 > 3$), proving that $\mathcal{C}$ is minimal (`IsRankMinimalCode`) and that $(1, \alpha, 1, \alpha)$ is a minimal codeword not supported in a single block.
   - *Repair*: `Papers.arxiv_2406_19026.isRankMinimalCodeword_two_block` ([`DirectSumDecomp.lean`](Papers/arxiv_2406_19026/DirectSumDecomp.lean#L655)) characterizes minimal two-block codewords by nontrivial $\mathbb{F}_q$-span intersection, and `Papers.arxiv_2406_19026.not_isRankMinimalCode_of_add_le_finrank` ([`DirectSumDecomp.lean`](Papers/arxiv_2406_19026/DirectSumDecomp.lean#L753)) proves non-minimality under the sharp condition $\exists i_0 \neq i_1,\; n_{i_0} + n_{i_1} \le [E : F]$.

4. **Condition $e \ge 2$ in the lower-bound tightness construction (`mainnew2.tex:1004–1015`, `arXiv:2406.19026`)**:
   - *Source statement*: For $m = 2e$ and $\mu_1, \dots, \mu_k \in \mathbb{F}_{q^e}$ ($k \le q - 1$) satisfying $\mathrm{N}_{q^e/q}(\mu_i) \neq \mathrm{N}_{q^e/q}(\mu_j)$ and $\mathrm{N}_{q^e/q}(\mu_i \mu_j \xi^{q^e + 1}) \neq 1$ for $i \neq j$ ($\xi \in \mathbb{F}_{q^m} \setminus \mathbb{F}_{q^e}$), asserts without requiring $e \ge 2$ that the resulting code has $(q^m - 1)k$ codewords of minimum weight $e$. When $e = 1$, $U_i^{\perp^*} U_h$ has dimension $1 = m - 1$ rather than $m = 2$, yielding $(q^2 - 1)\frac{q^k - 1}{q - 1} > (q^2 - 1)k$ minimum-weight codewords for $k \ge 2$.
   - *Counterexample*: `Papers.arxiv_2406_19026.counterexample_lowerBoundTightness_e_one` ([`ErrataCounterexamples.lean`](Papers/arxiv_2406_19026/ErrataCounterexamples.lean#L436)) checks $q = 3, e = 1, m = 2, k = 2 \le q - 1$ ($\xi \in \mathbb{F}_9 \setminus \mathbb{F}_3$ with $\xi^4 = 1$, $\lambda = 1$, $\mu_1 = 1, \mu_2 = 2$): all stated norm hypotheses hold, yet $A_1(\mathcal{C}) = 32 \neq (3^2 - 1) \cdot 2 = 16$.
   - *Repair*: `Papers.arxiv_2406_19026.lowerBoundTightness_codeWeightCount_min` ([`ExtremalConstructions.lean`](Papers/arxiv_2406_19026/ExtremalConstructions.lean#L502)) proves the construction under `2 ≤ e`, paired with the concrete witness `Papers.arxiv_2406_19026.exists_lowerBoundTightness_witness_galoisField_three_four` ([`ExtremalConstructions.lean`](Papers/arxiv_2406_19026/ExtremalConstructions.lean#L575)) at $q = 3, e = 2, m = 4, k = 2$.

5. **Hypothesis $k \ge 2$ and numerator exponent in `cor:charmaximumminimnotprime` (`mainnew2.tex:1122–1132`, `arXiv:2406.19026`)**:
   - *Source statement*: Assumes $n_1 = \dots = n_k$ and $A_{n_k}(\mathcal{C}) = (q^m - 1)\frac{q^{(\ell+1)(m-n_k)}-1}{q^{m-n_k}-1}$, omitting `k ≥ 2` (inherited from `th:charminimumweightnotprime`, where $\ell \in \{1, \dots, k - 1\}$) and printing $(\ell + 1)(m - n_k)$ instead of $k(m - n_k)$ in the exponent.
   - *Counterexample*: `Papers.arxiv_2406_19026.counterexample_cor_charmaximumminimnotprime` ([`ErrataCounterexamples.lean`](Papers/arxiv_2406_19026/ErrataCounterexamples.lean#L636)) takes $k = 1, q = 2, m = 4, \mathbf{n} = (1)$ ($\ell = 0$): $\mathcal{C} = \langle (1) \rangle_{\mathbb{F}_{16}}$ satisfies $A_1(\mathcal{C}) = 15 = (2^4 - 1)\frac{2^{1 \cdot 3} - 1}{2^3 - 1}$, yet no $r > 1, e \ge 1$ satisfies $4 = r e$ and $1 = (r - 1)e$.
   - *Repair*: `Papers.arxiv_2406_19026.char_max_minWeight_equal_blocks` ([`NotPrimeExtremalClass.lean`](Papers/arxiv_2406_19026/NotPrimeExtremalClass.lean#L633)) proves the characterization under `2 ≤ k` with exponent `k * (m - n_k)`.

6. **Condition $t < e$ when $1 < e < m$ in `prop:numberminimumweight` and Example 1 (`mainnew2.tex:1261–1286, 1308`, `arXiv:2406.19026`)**:
   - *Source statement*: Allows any $e \ge t := n_{k-\ell} = \dots = n_k$ with $e \mid m$ and claims $A_{n_k}(\mathcal{C}) = (q^m - 1)\frac{q^{\ell+1} - 1}{q - 1}$ independently of $\lambda$; similarly, Example 1 (`mainnew2.tex:1308`) states "$A_2(\mathcal{C}_\lambda) = 441$ for any $\lambda \in \mathbb{F}_{2^6}$". When $1 < e < m$ and $t = e$, $U_{\lambda,e,e} = \mathbb{F}_{q^e}$ has $U_{\lambda,e,e}^{\perp^*} = \ker(\mathrm{Tr}_{q^m/q^e})$, so $U_{\lambda,e,e}^{\perp^*} U_{\lambda,e,e} = \ker(\mathrm{Tr}_{q^m/q^e})$ has dimension $m - e$ rather than $m - 1$, yielding $j_{i,h} = e$ and $A_e(\mathcal{C}) = (q^m - 1)\frac{q^{(\ell+1)e} - 1}{q^e - 1}$.
   - *Counterexample*: `Papers.arxiv_2406_19026.counterexample_prop_numberminimumweight` ([`ErrataCounterexamples.lean`](Papers/arxiv_2406_19026/ErrataCounterexamples.lean#L722)) takes $q = 2, m = 6, e = 2 \mid 6, k = 3, \mathbf{n} = (2, 2, 2)$, and $\lambda \in \mathbb{F}_4 \setminus \mathbb{F}_2 \subset \mathbb{F}_{64}$, proving $A_2(\mathcal{C}) = 1323 \neq 441$.
   - *Repair*: `Papers.arxiv_2406_19026.codeWeightCount_min_geomProgCode` ([`PrimeWeightExtremals.lean`](Papers/arxiv_2406_19026/PrimeWeightExtremals.lean#L843)) proves `prop:numberminimumweight` under `1 < e → e < m → t < e`.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2406_19026'
```
