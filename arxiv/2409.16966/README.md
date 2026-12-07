# Combinatorial Interpretation of the Schlesinger–Zudilin Stuffle Product (`arXiv:2409.16966v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Benjamin Brindle, *"Combinatorial interpretation of the Schlesinger–Zudilin stuffle product"* (`arXiv:2409.16966v2`, *Journal of Combinatorial Theory, Series A*, 2026).

## Formalization Notes

The notes below record statement and display discrepancies found during the formalization of Benjamin Brindle, *"Combinatorial interpretation of the Schlesinger–Zudilin stuffle product"*, `arXiv:2409.16966v2` (`Brindle_Rev2_Paper.tex`), together with compiling Lean counterexamples under all standing hypotheses of the paper.

### 1. Example 1.10: Preimage Multiplicity (`4` vs `6`)

- **Compiled location**: `Brindle_Rev2_Paper.tex`, lines 686–720 (Example 1.10, `arXiv:2409.16966v2`).
- **Paper statement**: For $W_1 = u_1 u_0 u_1 u_0$, $W_2 = u_2 u_0^2$, $W = u_3 u_0^2 u_1 u_0$, and the marked partition $\widehat{p}$ of shape `(8,8,8,8,8,3,3,3)` with 1-indexed row markings `{2,3,5,8}` and column markings `{1,3,5,6,8}`, the text states $m_{W_1, W_2; W} = 4$, displays four pairs $(\widehat{p}_1, \widehat{p}_2) \in \mathcal{MP}_{W_1} \times \mathcal{MP}_{W_2}$ satisfying $\Phi(\widehat{p}_1, \widehat{p}_2) = \widehat{p}$, and concludes $m_{W_1, W_2; \widehat{p}} = 4 = m_{W_1, W_2; W}$.
- **Note**: Both the algebraic stuffle multiplicity $m_{W_1, W_2; W}$ and the marked-partition multiplicity $m_{W_1, W_2; \widehat{p}}$ equal `6`, not `4`:
  1. Expanding $(u_1 u_0 u_1 u_0) \ast (u_2 u_0^2)$ produces coefficient `6` on $u_3 u_0^2 u_1 u_0$.
  2. In the displayed list of pairs $(\widehat{p}_1, \widehat{p}_2)$ with shapes `(8,8,3,3,3)` / `(8,8,8)` and 1-indexed row markings `{2,5}` / `{1,3}`, all valid column-marking pairs satisfy $C_1 \cup C_2 = \{1,3,5,6,8\}$, $\{3,8\} \subseteq C_1$, $|C_1 \cap \{1,2,3\}| = 2$, $|C_1 \cap \{4,\dots,8\}| = 2$, $8 \in C_2$, and $|C_2| = 3$. Hence $C_1 \in \{\{1,3,5,8\}, \{1,3,6,8\}\}$, and for each choice there are `3` valid completions for $C_2$ (rather than `2`), because column `3` ($\mathrm{sm}(\widehat{p})$) may also be marked in $\widehat{p}_2$. The paper omits the two valid pairs:
     - $C_1 = \{1,3,5,8\}$, $C_2 = \{3,6,8\}$,
     - $C_1 = \{1,3,6,8\}$, $C_2 = \{3,5,8\}$.
  Theorem 1.9 holds unconditionally for this example with $m_{W_1, W_2; \widehat{p}} = 6 = m_{W_1, W_2; W}$.
- **Compiling Lean witnesses**:
  - `Papers.arxiv_2409_16966.example_1_10_partitionStuffleMult` (`Papers/arxiv_2409_16966/Examples.lean`), proving `partitionStuffleMult w₁ w₂ p = 6` by exact exhaustion of all `6` pairs in the preimage fiber.
  - `Papers.arxiv_2409_16966.stuffleMult_u1u0u1u0_u2u0u0_u3u0u0u1u0` (`Papers/arxiv_2409_16966/StuffleRecursion.lean`), proving `stuffleMult w₁ w₂ w = 6`.
  - `Papers.arxiv_2409_16966.example_1_10_agreement` (`Papers/arxiv_2409_16966/Examples.lean`), jointly checking admissibility of $W_1, W_2, W$, membership $\widehat{p} \in \mathcal{MP}_W$, and equality $6 = 6$.

### 2. Theorem 1.9 Proof Summary Display: Omitted $-\varepsilon$ Typo

- **Compiled location**: `Brindle_Rev2_Paper.tex`, line 1033 (conclusion display in the proof of Theorem 1.9, `arXiv:2409.16966v2`).
- **Paper statement**: In the summary display combining equations (3.1)–(3.3), the second sum prints $m_{W_1' u_{j_1} u_0^{n_1 - j}, W_2'; W'}$ (writing $u_0^{n_1 - j}$ instead of $u_0^{n_1 - j - \varepsilon}$).
- **Note**: Both Proposition 2.3(iv) (line 792) and equation (3.2) (line 979) correctly carry $u_0^{n_1 - j - \varepsilon}$; dropping $-\varepsilon$ in the summary display is a typographical omission. For the nonempty admissible words $W_1 = u_1 u_0$ ($W_1' = \mathbf{1}, j_1 = 1, n_1 = 1$), $W_2 = u_2$ ($W_2' = \mathbf{1}, j_2 = 2, n_2 = 0$), and $W = u_1 u_2$ ($W' = u_1, j_3 = 2, n_3 = 0$), the true multiplicity $m_{W_1, W_2; W}$ (and the corrected sum with $n_1 - j - \varepsilon$) equals `1`, whereas evaluating the literal line-1033 display with $u_0^{n_1 - j}$ produces `0`.
- **Compiling Lean witness**:
  - `Papers.arxiv_2409_16966.proof_display_line1033_counterexample` (`Papers/arxiv_2409_16966/Examples.lean`).

## Source & Attribution

- **Title**: *Combinatorial interpretation of the Schlesinger–Zudilin stuffle product*
- **Author(s)**: Benjamin Brindle
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2409.16966 (`arXiv:2409.16966`, formalized from `arXiv:2409.16966v2`); DOI: https://doi.org/10.1016/j.jcta.2025.106103; Journal of Combinatorial Theory, Series A
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** Conjecture 1.1 (Bachmann's stuffle–duality conjecture) and Bachmann's positive-index spanning conjecture (Remark 3.4, citing Bachmann 2019, Conjecture 4.3) are defined as named `Prop` predicates (`SchlesingerZudilin.BachmannStuffleDualityConjecture` and `SchlesingerZudilin.BachmannPositiveSpanConjecture`). Conditional consequences (`MainTheorem.bachmannStuffleDuality_combinatorial_generators` and `StuffleHomomorphism.szQuotEquivOfBachmann`) take `BachmannStuffleDualityConjecture` as an explicit hypothesis, and `MainTheorem.bachmannPositiveSpanConjecture_iff_markedPartitions` characterizes `BachmannPositiveSpanConjecture` in terms of marked partitions.

## Module & Result Map

### Foundational Schlesinger–Zudilin Library (`PaperLib/NumberTheory/SchlesingerZudilin/`)

- `PaperLib/NumberTheory/SchlesingerZudilin/Algebra.lean`: word monoid `SZWord`, concatenation algebra `SZWordAlgebra`, recursive stuffle product `szStuffle`, commutativity and associativity (`SZStuffleAlgebra`), admissible words `IsAdmissibleSZWord`, block bijection `szBlockEquiv`, right-block peeling `szSnoc` / `admissibleInit` / `admissibleLastPos` / `admissibleTrailingZeros`, admissible subalgebra `AdmissibleSZAlgebra`, and duality involution `szDualWord` / `szDualAlg` (including low-weight values and explicit non-multiplicativity witness).
- `PaperLib/NumberTheory/SchlesingerZudilin/Series.lean`: Lambert factors `qGeomFactor`, strictly decreasing positive chains `StrictDecChain`, formal summability of $\zeta_q^{\mathrm{SZ}}(W)$ in `PowerSeries ℚ`, finite partition-block coefficient formula `szCoeffNat` / `szPsi`, and Zhao's duality invariance theorem (`szZetaLinear_szDualAlg`, `szPsi_szDualAlg`).
- `PaperLib/NumberTheory/SchlesingerZudilin/StuffleHomomorphism.lean`: flat chain equivalence, truncated chain multiplicativity, the Hoffman–Ihara homomorphism `szZetaAlgHom`, stuffle–duality ideal `szStuffleDualityIdeal` (with `u2_sub_u1u0_mem_ker_szZetaAlgHom`), `BachmannStuffleDualityConjecture`, `IsPositiveSZWord`, and `BachmannPositiveSpanConjecture`.

### Paper Formalization (`Papers/arxiv_2409_16966/` and `Papers/arxiv_2409_16966.lean`)

All declarations live in `namespace Papers.arxiv_2409_16966`:

- [MarkedPartitions.lean](Papers/arxiv_2409_16966/MarkedPartitions.lean): Corner rows (`isCornerRow`), distinct row and column markings (`IsDistinctRowMarking`, `IsDistinctColMarking`), `MarkedPartition` (backed by `YoungDiagram` and `TauCeti.shapePartition`), conjugation (`conjugateMarkedPartition`), `HorizontalBlock`, and `markedPartitionBlocksEquiv` (Definition 1.3).
- [MarkedPartitionType.lean](Papers/arxiv_2409_16966/MarkedPartitionType.lean): Word type `mpType`, conjugation-duality compatibility (`rowMarkType_conjugate`, `colMarkType_conjugate`, `mpType_conjugate`), type fibers `markedPartitionsOfType` (Definition 1.3), and the block-counting cardinality formula `card_markedPartitionsOfType_size`.
- [StuffleRecursion.lean](Papers/arxiv_2409_16966/StuffleRecursion.lean): Right-letter stuffle recursion (`stuffle_mul_szLetter`, Proposition 2.1), right-block recursion (`stuffle_szSnoc`, Lemma 2.2), multiplicity recursions (`stuffleMult_empty_left`, `stuffleMult_empty_right`, `stuffleMult_empty_target`, `stuffleMult_szSnoc`, `stuffleMult_admissible_ne_one`, Proposition 2.3), collapsed `intBinom` recursions (`stuffleMult_admissible_ne_one_eq_intBinom_sum`), and `stuffleMult_u1u0u1u0_u2u0u0_u3u0u0u1u0` (`= 6`).
- [MarkedPartitionPhi.lean](Papers/arxiv_2409_16966/MarkedPartitionPhi.lean): Block-merging pairing `phi` ($\Phi$, Definition 1.5), associativity/symmetry/non-commutativity (`phi_assoc`, `phi_diagram_comm`, `phi_colMarks_comm`, `phi_noncomm_witness`, Remark 1.6), partition stuffle multiplicity `partitionStuffleMult` (Definition 1.8), and minimal-block peeling `smPart`, `minColMarks`, `dropMinBlock`, `minBlock`, `eraseColMarks` (Definition 3.1, Remark 3.3).
- [PartitionBridge.lean](Papers/arxiv_2409_16966/PartitionBridge.lean): Proposition 1.4 (`szPsi_eq_card_markedPartitionsOfType_size`) and block-insertion / column-deletion bridges (`glueEqualWidthBlocks_inj_of_card`, `exists_glueEqualWidthBlocks_of_card`, `appendBlockToMP`, `addMinColMarks`).
- [CaseStrictBijections.lean](Papers/arxiv_2409_16966/CaseStrictBijections.lean): Minimal-block peeling bijections for $\mathrm{sm}(\widehat{p}_1) < \mathrm{sm}(\widehat{p}_2)$ (`card_preimage_lt`, equation (3.1)) and $\mathrm{sm}(\widehat{p}_2) < \mathrm{sm}(\widehat{p}_1)$ (`card_preimage_gt`, equation (3.2)).
- [MainTheorem.lean](Papers/arxiv_2409_16966/MainTheorem.lean): Equal minimal-part case (`card_preimage_eq`, equation (3.3)), Theorem 1.9 (`partitionStuffleMult_eq_stuffleMult`, `partitionStuffleMult_eq_of_mpType_eq`), Remark 3.4 series multiplication (`szZetaAlgHom_mul_eq_sum_partitionStuffleMult`), combinatorial ideal generators under Bachmann's conjecture (`bachmannStuffleDuality_combinatorial_generators`), and characterizations of positive-index words (`isPositiveSZWord_mpType_iff`, `bachmannPositiveSpanConjecture_iff_markedPartitions`).
- [Examples.lean](Papers/arxiv_2409_16966/Examples.lean): Worked examples (`example_1_2_mpType`, `example_1_7_phi`, `example_3_2_decomp`), Example 1.10 counterexamples/agreement (`example_1_10_partitionStuffleMult`, `example_1_10_agreement`), and line-1033 display witness (`proof_display_line1033_counterexample`).
