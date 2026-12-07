# Generalizations of wreath product identities via Garsia-Gessel bijections (`arXiv:2408.13941v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Tingyao Xiong, *"Generalizations of wreath product identities via Garsia-Gessel bijections"* (`arXiv:2408.13941v1`).

## Formalization Notes

The items below document two statement discrepancies identified in the compiled LaTeX source of Tingyao Xiong, *"Generalizations of wreath product identities via Garsia-Gessel bijections"* (`arXiv:2408.13941v1`, `main.tex`), together with formal Lean 4 counterexamples and amended statements.

### 1. Missing $i = 0$ boundary condition in Definition 4.1 and Example 4.2

- **Source location**: `main.tex`, Section 4, Definition 4.1 (lines 606–613) and Example 4.2 (lines 620–626).
- **Note**: Definition 4.1 defines $\mathfrak{B}(r, n)$ as the set of pairs $\left[\begin{smallmatrix} g \\ f \end{smallmatrix}\right] \in \mathscr{P}_n \times \mathbb{N}_0^{r, n}$ satisfying the column-wise condition for each $i \in [n - 1]$: either $g_i < g_{i + 1}$, or $g_i = g_{i + 1}$ and $f_i^{cf_i} \le_{\mathcal{O}} f_{i + 1}^{cf_{i + 1}}$ under the Adin–Roichman ordering $\mathcal{O}$, without imposing the $i = 0$ boundary condition $g_1 = 0 \implies cf_1 = 0$ (anchored at $g_0 = 0$, analogous to $\lambda_0 = 0$ in Definition 3.7). Without this boundary condition:
  1. For $r = 2, n = 1$, the pair $g = (0) \in \mathscr{P}_1$ and $f = (1^1) \in \mathbb{N}_0^{2, 1}$ vacuously satisfies Definition 4.1 (since $[n - 1] = \emptyset$), yet $\gamma_{\mathcal{O}}(f) = (1^1)$ has $\gamma_{\mathcal{O}}(f)^{-1}(1) = 1^1 <_{\mathcal{O}} 0$, so $0 \in \mathrm{Des}_{\mathcal{O}}(\gamma_{\mathcal{O}}(f)^{-1})$ while $g_0 = g_1 = 0$, violating $\gamma_{\mathcal{O}}(f)^{-1}$-compatibility in Lemma 4.3(2).
  2. The first array in Example 4.2 (`main.tex`, line 623),
     $$\left[\begin{array}{cccc} 0 & 1 & 1 & 1 \\ 2^1 & 2^2 & 2^2 & 3^1 \end{array}\right] \in \mathscr{P}_4 \times \mathbb{N}_0^{3, 4},$$
     has $g_1 = 0$ and $f_1^{cf_1} = 2^1$ ($cf_1 = 1 > 0$), so $\gamma_{\mathcal{O}}(f) = (2^2, 3^2, 1^1, 4^1)$ has $\gamma_{\mathcal{O}}(f)^{-1}(1) = 3^1 <_{\mathcal{O}} 0$, giving $0 \in \mathrm{Des}_{\mathcal{O}}(\gamma_{\mathcal{O}}(f)^{-1})$ with $g_0 = g_1 = 0$, again violating Lemma 4.3(2) (and lying outside the image of $\Phi^{-1}$ in Theorem 4.4, where $g_1 = 0$ forces $0 \notin \mathrm{Des}_{\mathcal{O}}(\gamma^{-1})$ and hence $cf_1 = d_1 = 0$).
- **Lean counterexamples**:
  - `Papers.arxiv_2408_13941.rawBipartite_r2_n1_counterexample` (`Papers/arxiv_2408_13941/BipartiteBijection.lean`) exhibits $g = (0), f = (1^1)$ at $r = 2, n = 1$ satisfying `IsRawColoredBipartite 2 1 g f` while failing `g.IsCompatible (arLinearOrder 2 1) (toColoredPerm (arLinearOrder 2 1) f).symInv`.
  - `Papers.arxiv_2408_13941.example_4_2_first_array_not_inv_compatible` (`Papers/arxiv_2408_13941/BipartiteBijection.lean`) proves the same failure for the first array of Example 4.2 at $r = 3, n = 4$.
- **Amended formalization**: `IsColoredBipartite` and `ColoredBipartite r n` (`Papers/arxiv_2408_13941/BipartiteBijection.lean`) augment Definition 4.1 with the $i = 0$ boundary condition $n > 0 \land g_1 = 0 \implies cf_1 = 0$, under which Lemma 4.3 (`IsColoredBipartite.isCompatible_toPartition`, `IsColoredBipartite.isCompatible_symInv_top`) and Theorem 4.4 (`secondBijection`) hold unconditionally for all $r \ge 1, n \ge 0$.

### 2. Color index range $m \in \{0, \dots, r - 1\}$ at $i = 0$ or $j = 0$ in Theorem 4.5 / Eq. (4.1)

- **Source location**: `main.tex`, Section 4, Theorem 4.5 / Eq. (4.1) (lines 693–700) and the bounded column-multiset identity in its proof (lines 707–709).
- **Note**: In Theorem 4.5 / Eq. (4.1) (`main.tex`, line 697) and line 708, the inner product over color indices $m$ is written as $\prod_{i \le k_1} \prod_{j \le k_2} \prod_{m = 0}^{r - 1} (1 - u q_1^{-i} q_2^{-j} a^m b^m)^{-1}$ without restricting $m = 0$ when $j = 0$ or $i = 0$. By Definition 3.1, value $0 \in \mathbb{N}_0^{r, n}$ always carries color $0$ ($0^c = 0$), and by the $i = 0$ boundary condition of $\mathfrak{B}(r, n)$, $g_1 = 0 \implies cf_1 = 0$. Consequently, a valid column $\binom{i}{j^m}$ can have $m > 0$ only when both $i > 0$ and $j > 0$. Allowing $m > 0$ at $j = 0$ or $i = 0$ introduces extraneous factors: for $r = 2, n = 1, k_1 = k_2 = 0$, the unrestricted product $\prod_{m = 0}^1 (1 - u (ab)^m)^{-1} = (1 - u)^{-1}(1 - uab)^{-1}$ has $[u^1]$ coefficient $1 + ab \ne 1$, whereas $\mathfrak{B}(2, 1)$ has a unique element $\left[\begin{smallmatrix} 0 \\ 0 \end{smallmatrix}\right]$ with $\max(g) \le 0, \max(f) \le 0$ and the left-hand side of Theorem 4.5 at $r = 2, n = 1$ evaluates at $t_1^0 t_2^0$ to $1$.
- **Lean counterexample**: `Papers.arxiv_2408_13941.literal_tx_r2_n1_counterexample` (`Papers/arxiv_2408_13941/SixVariate.lean`) proves that at $r = 2, n = 1, k_1 = k_2 = 0$, the unrestricted $[u^1]$ coefficient equals $1 + a b \ne 1$, whereas the anchored column-set product over `BipartiteCol 2 0 0` equals $1$.
- **Amended formalization**: `BipartiteCol r k₁ k₂` (`Papers/arxiv_2408_13941/BipartiteBijection.lean`) restricts valid columns $\binom{i}{j^m}$ ($0 \le i \le k_1$, $0 \le j \le k_2$, $0 \le m < r$) by $j = 0 \implies m = 0$ and $i = 0 \implies m = 0$, yielding the exact six-variate generating function identity `six_variate_identity` and its $r = 1$ Garsia–Gessel specialization `six_variate_identity_one` (`Papers/arxiv_2408_13941/SixVariate.lean`).

## Source & Attribution

- **Title**: *Generalizations of wreath product identities via Garsia-Gessel bijections*
- **Author(s)**: Tingyao Xiong
- **Copyright**: Copyright © 2024 Tingyao Xiong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.13941 (`arXiv:2408.13941v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, lemmas, propositions, theorems, remarks, and numerical examples across Sections 1–4 of `arXiv:2408.13941v1` under standard Lean axioms:

1. **Colored permutations and positive-dominant orderings** (`ColoredPerm.lean`): 1-based classical permutation statistics, the colored entry alphabet $\mathfrak{C}(r, n)$ (`ColoredEntry r n`), the wreath product $\mathfrak{G}(r, n) = \mathbb{Z}_r \wr S_n$ (`ColoredPerm r n`) with symbolic inverse (`symInv`) and color weight (`colWeight`), positive-dominant total orderings (`IsPositiveDominant`, including Adin–Roichman `arLinearOrder` and Biagioli–Zeng `bzLinearOrder`), permutation statistics (`descentSet`, `des`, `maj`, `inv`, `len`, `subsetInv`), and rank-preserving subset reordering (`reorderSubset`, `reorderPosColors`).
2. **First Garsia–Gessel bijection and fiber generating series** (`FirstBijection.lean`): colored sequences $\mathbb{N}_0^{r, n}$ (`ColoredSeq r n`), sorted colored permutations (`toColoredPerm`), length-$n$ partitions $\mathscr{P}_n$ (`PartitionLen n`), $\gamma$-compatibility (`PartitionLen.IsCompatible`), the first bijection `firstBijection` onto $\mathfrak{G}(r, n) \times \mathscr{P}_n$ for any positive-dominant ordering, and the bivariate fiber generating series identity `fiberSeries_mul_prod_one_sub`.
3. **Block decomposition, composition polynomials, and the four-variate identity** (`BlockBijection.lean`, `FourVariate.lean`): sequence inversion statistic `seqInv`, weak compositions `CompList n`, composition-restricted colored sequences `seqOfComp`, the block-form subset `GammaBlockSet` and bijection `blockBijection`, Gaussian $p$-multinomial coefficients `qMultinomial`, order-invariant factorization `compGenPoly_eq_prod_mul_qMultinomial`, generalized $(r, a, p)$-analogues (`genQInt`, `genQFactorial`, `genQExp`), the four-variate generating function identity `four_variate_identity` over any positive-dominant ordering, and its $r = 1$ Garsia–Gessel specialization `four_variate_identity_one`.
4. **Colored bipartite partitions, second bijection, and the six-variate identity** (`BipartiteBijection.lean`, `SixVariate.lean`): literal Definition 4.1 (`IsRawColoredBipartite`) and $i = 0$-anchored colored bipartite partitions (`IsColoredBipartite`, `ColoredBipartite r n`), compatibility lemmas, the second bijection `secondBijection` under the Adin–Roichman ordering, the bounded column-multiset generating identities (`boundedBipartite_gen_poly`, `boundedBipartite_gen_poly_six`), the repaired six-variate generating function identity `six_variate_identity`, and its $r = 1$ specialization `six_variate_identity_one`.

Two statement discrepancies in compiled Section 4 (`arXiv:2408.13941v1`)—the missing $i = 0$ boundary condition $g_1 = 0 \implies cf_1 = 0$ in Definition 4.1 and the unrestricted color-index range at $i = 0$ or $j = 0$ in Theorem 4.5 / Eq. (4.1)—are documented with formal counterexamples and amended theorems in `## Formalization Notes`.

## Module Map

| Source Section (`arXiv:2408.13941v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (Definitions 1.1, 1.2) & Section 2 (Definition 2.1–Example 2.14) | `Papers/arxiv_2408_13941/ColoredPerm.lean` | `ColoredNat`, `ColoredEntry`, `ColoredPerm`, `ColoredPerm.symInv`, `ColoredPerm.colWeight`, `IsPositiveDominant`, `arLinearOrder`, `bzLinearOrder`, `descentSet`, `des`, `maj`, `inv`, `len`, `subsetInv`, `orderRank`, `reorderSubset`, `reorderPosColors` |
| Section 3 (Definition 3.1–Lemma 3.11) | `Papers/arxiv_2408_13941/FirstBijection.lean` | `ColoredSeq`, `toColoredPerm`, `PartitionLen`, `PartitionLen.IsCompatible`, `PartitionLen.actColoredPerm`, `ColoredSeq.toPartition`, `firstBijection`, `maxVal_firstBijection`, `weight_firstBijection`, `fiberSeries`, `fiberSeries_mul_prod_one_sub` |
| Section 3 (Definition 3.12–Example 3.15) | `Papers/arxiv_2408_13941/BlockBijection.lean` | `seqInv`, `CompList`, `seqOfComp`, `GammaBlockSet`, `blockBijection`, `qMultinomial`, `qMultinomial_pascal_right`, `qMultinomial_pascal_left` |
| Section 3 (Lemma 3.16–Example 3.17) | `Papers/arxiv_2408_13941/CompGenPoly.lean` | `compGenPoly`, `reorderBlockEquiv`, `compGenPoly_eq_bz`, `compGenPoly_eq_prod_mul_qMultinomial`, `example_3_16_witness` |
| Section 3 (Definition 3.18, Theorem 3.19) | `Papers/arxiv_2408_13941/FourVariate.lean` | `genQInt`, `genQFactorial`, `genQExp`, `four_variate_identity_field`, `four_variate_identity`, `four_variate_identity_one` |
| Section 4 (Definition 4.1–Theorem 4.4) | `Papers/arxiv_2408_13941/BipartiteBijection.lean` | `colWeight_symInv`, `IsRawColoredBipartite`, `rawBipartite_r2_n1_counterexample`, `example_4_2_first_array_not_inv_compatible`, `IsColoredBipartite`, `ColoredBipartite`, `IsColoredBipartite.isCompatible_toPartition`, `IsColoredBipartite.isCompatible_symInv_top`, `secondBijection`, `BipartiteCol`, `boundedBipartiteEquivMultiplicity` |
| Section 4 (Theorem 4.5 / Eq. (4.1), Remark 4.6) | `Papers/arxiv_2408_13941/SixVariate.lean` | `boundedBipartite_gen_poly`, `boundedBipartite_gen_poly_six`, `literal_tx_r2_n1_counterexample`, `bipartiteGenSeries`, `boundedBipartiteGenSeries`, `six_variate_identity`, `six_variate_identity_one`, `remark_4_6_witness` |
| Top-level export | `Papers/arxiv_2408_13941.lean` | Re-exports all seven modules under `namespace Papers.arxiv_2408_13941` |
