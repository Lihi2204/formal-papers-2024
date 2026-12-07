# On Axial Algebras with $3$ Eigenvalues (`arXiv:2410.02034`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Vsevolod A. Afanasev, *"On axial algebras with $3$ eigenvalues"* (`arXiv:2410.02034`, DOI [`10.1016/j.jalgebra.2026.06.008`](https://doi.org/10.1016/j.jalgebra.2026.06.008), Journal of Algebra, 2026; compiled source `Updated3EignForArxiv.tex`), proving all compiled definitions, lemmas, propositions, corollaries, and theorems across Sections 1–3 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero megatheorem axioms.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.arxiv_2410_02034.Conjecture1` (`AxialAlgebra.ThreeEigenFourGeneratedDimConjecture`, Section 3 Conjecture 1, `Updated3EignForArxiv.tex:709`) is defined strictly as a `Prop` and never asserted as an axiom; in characteristic $2$, the four-generated finite-dimensionality bound `≤ 4 ≤ 81` is proved unconditionally in `Papers.arxiv_2410_02034.conjecture_1_char_two`.

## Module Structure

### Reusable `PaperLib` Foundations
- `PaperLib.Algebra.NonAssociative.Axial.ThreeEigenvalue` (`PaperLib/Algebra/NonAssociative/Axial/ThreeEigenvalue.lean`):
  - Three-eigenvalue $\mathbb{Z}/2\mathbb{Z}$-graded fusion law $\mathcal{J}(\alpha, \beta)$ (`AxialAlgebra.threeEigenFusionLaw`), Jordan-type embedding (`isPrimitiveAxis_threeEigen_of_jordan`), three-part decomposition and Miyamoto involution formulas (`threeEigen_decomp_unique`, `eq_axisProj_add_eigenProj_threeEigen`, `mul_eq_axisProj_add_eigenProj_threeEigen`, `miyamoto_eq_axisProj_add_sub_eigenProj_threeEigen`, `mul_mul_threeEigen`, `miyamoto_threeEigen_eq`, `mul_eq_miyamoto_threeEigen`), general Miyamoto closure and word-span stabilization (`MiyamotoClosure`, `miyamotoIterates`, `miyamotoClosure_eq_iUnion_miyamotoIterates`, `miyamotoWordSpan`, `span_miyamotoClosure_eq_miyamotoWordSpan_of_succ_eq`), symmetric axis projections (`HasSymmetricAxisProj`), baric axial algebras (`IsBaricAxialAlgebra`), and `ThreeEigenFourGeneratedDimConjecture`.

### `Papers.arxiv_2410_02034` Modules
- `Papers.arxiv_2410_02034` (`Papers/arxiv_2410_02034.lean`): Top-level re-export umbrella.
- `Papers.arxiv_2410_02034.Defs` (`Papers/arxiv_2410_02034/Defs.lean`): Canonical recalls and definitions (`FusionLawIn`, `JFusion`, `IsAxisIn`, `IsPrimitiveAxisIn`, `IsAxialAlg`, `IsPrimitiveAxialAlg`, `miyamotoInv`, `IsFrobenius`, `StarCondition`, `IsBaricAxial`, `IsFlatAxial`, `epsCoeff`, `threeGenT`, `threeGenT1Paper`, `threeGenT1`, `Conjecture1`).
- `Papers.arxiv_2410_02034.TwoGeneratedSpan` (`Papers/arxiv_2410_02034/TwoGeneratedSpan.lean`): Proposition 1 and Corollary 1, plus `axisProj_eq_of_linearIndependent_three`.
- `Papers.arxiv_2410_02034.TwoGeneratedDimReduction` (`Papers/arxiv_2410_02034/TwoGeneratedDimReduction.lean`): Arbitrary-generating-set 2-dimensional reduction for asymmetric products (`two_dim_alg_of_mul_ab_eq`, `eigenspace_eq_bot_of_mul_ab_eq`, `rel_of_mul_ab_eq`).
- `Papers.arxiv_2410_02034.TwoGeneratedProp2` (`Papers/arxiv_2410_02034/TwoGeneratedProp2.lean`): Proposition 2 literal disproof (`prop_2_literal_false`), sharp symmetric repair (`prop_2_repaired`), mutual exclusiveness (`prop_2_mutually_exclusive`), and witnesses for all three branches.
- `Papers.arxiv_2410_02034.FrobeniusForm` (`Papers/arxiv_2410_02034/FrobeniusForm.lean`): Proposition 3 span by primitive axes and unique normalized Frobenius form (`prop_3_span_primitive_axes`, `prop_3_unique_frobenius_form`, `prop_3_unique_nonzero_frobenius_form`, `frobeniusForm`) over arbitrary fields including $\mathrm{char}\, K = 2$.
- `Papers.arxiv_2410_02034.TwoDimModels` (`Papers/arxiv_2410_02034/TwoDimModels.lean`): Explicit 2-dimensional converse families `TwoDimAlphaAlg` and `TwoDimBetaAlg`, exact characterization `twoDimAlphaAlg_starCondition_iff` of $(\star)$, and `prop_4_converse_alpha` / `prop_4_converse_beta`.
- `Papers.arxiv_2410_02034.TwoDimClassification` (`Papers/arxiv_2410_02034/TwoDimClassification.lean`): Proposition 4 classification (`prop_4_two_dim_classification`) and Corollary 2 (`cor_2_alpha_square`, `cor_2_witness`).
- `Papers.arxiv_2410_02034.BaricAndFlat` (`Papers/arxiv_2410_02034/BaricAndFlat.lean`): Proposition 5 (`prop_5_baric_iff`), `sq_eigenProj_alpha_identity`, and literal disproofs, sharp repairs, and 2-dimensional witnesses for Proposition 6 and Corollary 3.
- `Papers.arxiv_2410_02034.AssociatorSeress` (`Papers/arxiv_2410_02034/AssociatorSeress.lean`): Lemma 1 (`lemma_1_frobenius_eigenProj_alpha`, `lemma_1_frobenius_eigenProj_beta`); Lemma 2 literal disproof, sharp repair, span corollary, and witness; and Statement 1 (Seress Identity) literal disproof, automatic $(\star)$ at $\alpha = 0$ (`starCondition_of_alpha_zero`), sharp `seress_iff`, and witness.
- `Papers.arxiv_2410_02034.ThreeGeneratedSpan` (`Papers/arxiv_2410_02034/ThreeGeneratedSpan.lean`): Proposition 7, Lemma 3, Miyamoto rewriting identities, Theorem\* Part 1 (`three_gen_span_miyamoto`), Corollary 4 (`cor_4_span_mul`), `three_gen_finrank_le_nine`, and `conjecture_1_char_two`.
- `Papers.arxiv_2410_02034.ThreeGeneratedGram` (`Papers/arxiv_2410_02034/ThreeGeneratedGram.lean`): Lemma 4, complete exact 9×9 Gram matrix for Proposition 8 / Table 2 (`prop_8_gram_matrix`, `prop_8_gram_matrix_symm`, `prop_8_gram_entry_ab_bac`, `prop_8_gram_entry_bac_cab`), literal disproofs of the two broken Table 2 entries (`prop_8_table2_ab_bac_literal_false`, `prop_8_table2_bac_cab_literal_false`), and `prop_8_witness`.
- `Papers.arxiv_2410_02034.ThreeGeneratedEigenspaces` (`Papers/arxiv_2410_02034/ThreeGeneratedEigenspaces.lean`): Corollary 5, all 8 displayed products (`three_gen_mul_a_*`), literal disproofs (`prop_9_literal_false`, `theorem_star_literal_false`), char-$2$ sharpness (`prop_9_char_two_sharpness`), sharp repaired `prop_9_eigenspace_alpha`, `prop_9_eigenspace_beta`, `theorem_star_repaired`, and 3-dimensional witness `theorem_star_witness`.

## Statement Mapping

| Paper Item | Location (`Updated3EignForArxiv.tex`) | Lean 4 Declaration(s) in `Papers.arxiv_2410_02034` |
|---|---|---|
| Definition 1 (Fusion law) | L55–57 | `FusionLawIn` (`AxialAlgebra.FusionLaw`; symmetric $\star$, WLOG for commutative algebras) |
| Defs 2–4, Table 1 ($\mathcal{J}(\alpha,\beta)$) | L61–109 | `JFusion`, `IsAxisIn`, `IsPrimitiveAxisIn`, `IsAxialAlg`, `IsPrimitiveAxialAlg`, `miyamotoInv` |
| Proposition 1 | L115–118 | `prop_1_span_mul`, `prop_1_span_miyamoto`, `prop_1_eigenspace_alpha`, `prop_1_eigenspace_beta` |
| Definition 5 (Frobenius form) | L157–160 | `IsFrobenius`, `isFrobenius_def`, `isFrobenius_iff` |
| Proposition 2 | L164–172 | `prop_2_literal_false`, `prop_2_repaired`, `prop_2_mutually_exclusive`, `prop_2_witness_*` |
| Notation $(\star)$ | L216–218 | `StarCondition` |
| Corollary 1 | L223–229 | `cor_1_mul_self_mem_span`, `cor_1_det_identity`, `cor_1_xvals` |
| Proposition 3 | L245–251 | `prop_3_span_primitive_axes`, `prop_3_unique_frobenius_form`, `prop_3_unique_nonzero_frobenius_form`, `frobeniusForm` |
| Proposition 4 | L282–289 | `prop_4_two_dim_classification`, `TwoDimAlphaAlg`, `TwoDimBetaAlg`, `twoDimAlphaAlg_starCondition_iff`, `prop_4_converse_alpha`, `prop_4_converse_beta` |
| Corollary 2 | L295–297 | `cor_2_alpha_square`, `cor_2_witness` |
| Proposition 5 | L310–312 | `prop_5_baric_iff` |
| Proposition 6 | L343–351 | `prop_6_literal_false`, `prop_6_repaired`, `prop_6_witness` |
| Corollary 3 | L355–358 | `cor_3_literal_false`, `cor_3_repaired`, `cor_3_witness` |
| Lemma 1 | L368–374 | `lemma_1_frobenius_eigenProj_alpha`, `lemma_1_frobenius_eigenProj_beta` |
| Lemma 2 | L402–407 | `lemma_2_literal_false`, `lemma_2_repaired`, `lemma_2_assoc_span_cor`, `lemma_2_witness` |
| Statement 1 (Seress Identity) | L452–455 | `seress_literal_false`, `starCondition_of_alpha_zero`, `seress_of_alpha_zero`, `alpha_zero_of_seress`, `seress_iff`, `seress_witness` |
| Theorem\* (Part 1: 9-element span) | L484–486 | `three_gen_span_miyamoto`, `three_gen_finrank_le_nine` |
| Theorem\* (Part 2: eigenspaces) & Prop 9 | L487–495, L689–696 | `theorem_star_literal_false`, `prop_9_literal_false`, `prop_9_char_two_sharpness`, `prop_9_eigenspace_alpha`, `prop_9_eigenspace_beta`, `theorem_star_repaired`, `theorem_star_witness`, `three_gen_mul_a_*` |
| Proposition 7 | L507–509 | `prop_7_span_of_wordSpan_succ_eq` |
| Lemma 3 | L539–544 | `lemma_3_miyamoto_conj_equiv`, `lemma_3_miyamoto_conj_miyamoto` |
| Corollary 4 | L586–589 | `cor_4_span_mul` |
| Corollary 5 | L591–593 | `cor_5_span_pseudocomp` |
| Lemma 4 | L602–605 | `lemma_4_frobenius_miyamoto_selfAdj` |
| Proposition 8 (Table 2 Gram matrix) | L611–652 | `prop_8_gram_matrix`, `prop_8_gram_matrix_symm`, `prop_8_gram_entry_ab_bac`, `prop_8_gram_entry_bac_cab`, `prop_8_table2_ab_bac_literal_false`, `prop_8_table2_bac_cab_literal_false`, `prop_8_witness` |
| Conjecture 1 ($\dim A \le 81$) | L709–711 | `Conjecture1` (`Prop` binder), `conjecture_1_char_two` |

## Formalization Notes

During formalization of `arXiv:2410.02034` (`Updated3EignForArxiv.tex`), six localized discrepancies were observed in the literal printed statements and formally resolved alongside standard-Lean-axiom counterexamples and sharp repairs:

1. **Proposition 2 (`Updated3EignForArxiv.tex:169`)**: Alternative `(ii)` literally states only $A_\alpha(a) = A_\beta(b) = 0$ and $ab = \alpha a + \beta b$, whereas the proof (`Updated3EignForArxiv.tex:204`) also obtains the swapped case $A_\beta(a) = A_\alpha(b) = 0$ and $ab = \alpha b + \beta a$ (still with $2\alpha\beta = -(\beta - 1)$). `prop_2_literal_false` refutes the un-symmetrized alternative on the $2$-dimensional algebra `TwoGenEx` ($\alpha = -3/2$, $\beta = -1/2$), and `prop_2_repaired` proves the symmetrized classification. Note also that the $2$-dimensional converse model `TwoDimAlphaAlg K α β` satisfies `StarCondition` if and only if $(1 + 2\alpha)\beta \ne 1$ (`twoDimAlphaAlg_starCondition_iff`).
2. **Proposition 6 (`Updated3EignForArxiv.tex:343`) and Corollary 3 (`Updated3EignForArxiv.tex:355`)**: Both statements tacitly assume that $A$ contains at least two distinct primitive axes (corresponding to the $2$-generated subalgebras $\langle\langle a, b \rangle\rangle$ in the proof). On a $1$-dimensional algebra $A = \mathbb{Q}$ generated by $\{1\}$ with $\alpha = 2, \beta = 3$, both baric and flat conditions hold without satisfying the eigenvalue restrictions (`prop_6_literal_false`, `cor_3_literal_false`). Adding the sharp hypothesis `∃ a b : A, IsPrimitiveAxis ... a ∧ IsPrimitiveAxis ... b ∧ a ≠ b` repairs both (`prop_6_repaired`, `cor_3_repaired`).
3. **Lemma 2 (`Updated3EignForArxiv.tex:405`)**: The printed coefficient of $a$ has two algebraic slips: (a) $(1 - 3\alpha - 2\beta - 4\alpha\beta)\gamma\varepsilon$ has $-4\alpha\beta$ in place of $+4\alpha\beta$ (`Updated3EignForArxiv.tex:437`), and (b) $(\alpha - 2\beta + 1)\Psi(\beta)$ omits a factor of $\alpha$ arising from $(a, d_\alpha f_\alpha) = (a d_\alpha, f_\alpha) = \alpha \Psi(\beta)$ (`Updated3EignForArxiv.tex:445`). `lemma_2_literal_false` refutes the printed identity on `TwoDimBetaAlg ℚ 2 (-1)` with $a = \mathrm{axisA}$ and $d = f = \mathrm{axisB}$, while `lemma_2_repaired` proves the exact identity and `lemma_2_assoc_span_cor` confirms that Corollary 5 (`cor_5_span_pseudocomp`) remains true unchanged.
4. **Statement 1 — Seress Identity (`Updated3EignForArxiv.tex:452`)**: The forward equivalence $(a(xy) = (ax)y \text{ for all } y \in A_1(a) + A_\alpha(a),\, x \in A) \Rightarrow \alpha = 0$ fails when $A_\alpha(a) = 0$ (refuted on `TwoDimBetaAlg ℚ 2 (-1)` with $a = \mathrm{axisA}$ in `seress_literal_false`, matching `Updated3EignForArxiv.tex:458`, which chooses $0 \ne y \in A_\alpha(a)$). Moreover, while the reverse direction uses the Frobenius form (`Updated3EignForArxiv.tex:469`), Proposition 2 implies that every primitive $\mathcal{J}(0, \beta)$-axial algebra automatically satisfies $(\star)$ (`starCondition_of_alpha_zero`), validating `seress_of_alpha_zero` and the repaired equivalence `seress_iff` under $A_\alpha(a) \ne 0$.
5. **Theorem\* and Proposition 9 (`Updated3EignForArxiv.tex:484, 689`)**: The printed formula `threeGenT1Paper` (`Updated3EignForArxiv.tex:492, 694`) for $t_1$ has a $-1/2$ sign/factor error on its three $\alpha$-terms (`+ α^2 (...) + 2αδγ + 2αβ(...)` in place of `- 2α^2 (...) - 4αδγ - 4αβ(...)`), refuted on `TwoDimAlphaAlg ℚ (1/2) 3` with $a = \mathrm{axisA}$, $b = \mathrm{axisB}$, and $c = \langle 1/2, 1/2 \rangle$ (`prop_9_literal_false`, `theorem_star_literal_false`). Furthermore, the eigenspace generator descriptions require $\mathrm{char}\, \mathbb{F} \ne 2$ (`prop_9_char_two_sharpness` on `Fin 3 → GaloisField 2 2`). Under `[NeZero (2 : K)]` and repaired `threeGenT1`, `prop_9_eigenspace_alpha`, `prop_9_eigenspace_beta`, and `theorem_star_repaired` hold in full generality.
6. **Proposition 8 — Table 2 Gram Matrix (`Updated3EignForArxiv.tex:632, 642`)**: While $43$ of the $45$ upper-triangular entries of Table 2 are exact over arbitrary fields (including characteristic $2$), two entries have sign/factor slips:
   - Entry `(3, 7)` for $([a]b, [b, a]c)$ (`Updated3EignForArxiv.tex:632–634`) prints $-\varepsilon_{a,b}^2(\omega - \varepsilon_{a,b}(\theta - \gamma))$ instead of $+\varepsilon_{a,b}^2(\omega - \varepsilon_{a,b}(\theta - \gamma))$ (refuted in `prop_8_table2_ab_bac_literal_false` on `TwoDimAlphaAlg ℚ (1/2) 3`).
   - Entry `(7, 8)` for $([b, a]c, [c, a]b)$ (`Updated3EignForArxiv.tex:642–647`) drops the outer factor $\varepsilon_{a,b}$ from the last three terms, writes $([a]c, c) - \theta$ in place of $([a]c, [b]a) - ([a]c, [b]c)$, and writes `b[c]` for `[b]c` (refuted in `prop_8_table2_bac_cab_literal_false` on `Matsuo3C ℚ (-1)`).
   `prop_8_gram_matrix` and `prop_8_gram_entry_ab_bac` / `prop_8_gram_entry_bac_cab` prove the complete corrected $9 \times 9$ Gram matrix.
   (In addition, prose-only worked product derivations in `Updated3EignForArxiv.tex:664, 671–683` — outside the numbered statements — have minor arithmetic slips, while all eight product identities at `Updated3EignForArxiv.tex:699–703` are exact and verified in `three_gen_mul_a_*`.)

## Source & Attribution

- **Title**: *On axial algebras with $3$ eigenvalues*
- **Author(s)**: Vsevolod A. Afanasev
- **Copyright**: Copyright © 2026 Vsevolod A. Afanasev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.02034 (`arXiv:2410.02034v2`); DOI: https://doi.org/10.1016/j.jalgebra.2026.06.008; Elsevier Mathematics Journals
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
