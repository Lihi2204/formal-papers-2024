# Formalization of `arXiv:2407.15104v3`: Lifted Linear Codes and Their Support Designs

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Cunsheng Ding, Zhonghua Sun, and Qianqian Yan, *The Support Designs of Several Families of Lifted Linear Codes* (`arXiv:2407.15104v3`).

Every compiled definition, construction, lemma, proposition, theorem, corollary, and numerical example in `main.tex`—together with an unconditional proof of the paper's Conjecture 35 on $\lambda_m$ in Section 5 (`threeDesign_liftedReedMuller_one_gf_four_lambda`)—is formalized with zero `sorry`s strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms. Five minor statement and typographical discrepancies in the source manuscript (`arXiv:2407.15104v3`) are logged in [Formalization Notes](#formalization-notes) alongside verified counterexamples and adjusted formulations so that all downstream results hold. (The seven `open` research questions in `main.tex`—Open Problems 11, 12, 23, 27, 30, 33, and 37—pose open problems rather than mathematical claims.)

## Formalization Notes

### Statement Notes and Formalization Notes (`arXiv:2407.15104v3`)

All formal statements below refer to the compiled LaTeX source `main.tex` (`arXiv:2407.15104v3`, Cunsheng Ding, Zhonghua Sun, Qianqian Yan, *The Support Designs of Several Families of Lifted Linear Codes*). Every counterexample and amended theorem is verified with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Dual Assmus–Mattson lower bound (Theorem 1, `main.tex:299–300`)

* **Compiled statement**: The second bullet of Theorem 1 states that $\mathbb{D}_i(\mathcal{C}^\perp)$ is a $t$-design whenever $A_i^\perp \neq 0$ and $d^\perp \leq i \leq \min\{v - t, w^\perp\}$, omitting the condition $t \leq i$.
* **Discrepancy and counterexample**: When $d^\perp < t$, an index $i$ with $d^\perp \leq i < t$ satisfies all stated inequalities, yet a $t$-$(v, i, \lambda)$ design cannot have block size $i < t$. Specifically, for the $[6, 1, 6]_2$ binary repetition code $\mathcal{C} = \mathrm{span}_{\mathbb{F}_2}(\mathbf{1})$ at $t = 3$ and $i = 2$, we have $1 \leq t < d = 6$, $s = 1 \leq d - t = 3$ (only weight $2$ occurs below $v - t = 3$), $d^\perp = 2 \leq \min\{3, w^\perp\}$, and $A_2^\perp = 15 \neq 0$, yet $\mathbb{D}_2(\mathcal{C}^\perp)$ is not a $3$-design. Verified in `Papers.arxiv_2407_15104.assmusMattson_dual_missing_le_counterexample` (`LiftedCode.lean`).
* **Formalization**: Adding the guard $t \leq i$ makes the dual statement true (`Papers.arxiv_2407_15104.supportBlocks_euclideanDual_isTDesign_of_assmusMattson`), and without assuming $t \leq i$, the blockwise-complement incidence structure $\mathbb{D}_i(\mathcal{C}^\perp)^{\mathrm{c}}$ of block size $v - i \geq t$ unconditionally forms a $t$-design (`Papers.arxiv_2407_15104.supportBlocks_euclideanDual_complBlocks_isTDesign_of_assmusMattson`).

### 2. Binary exception to Hamming vs. PRM equality (Theorem 13, `main.tex:706–709`)

* **Compiled statement**: Theorem 13 states without excluding $q = 2$ that every Simplex code is $\mathrm{PRM}(q, m, 1)$ and every Hamming code $\mathcal{H}_{(q,m)}$ is $\mathrm{PRM}(q, m, (m - 1)(q - 1) - 1)$, citing Theorem 8 in its proof.
* **Discrepancy and counterexample**: Theorem 8 requires $(q - 1) \nmid h$, which fails for $q = 2$ since $q - 1 = 1 \mid 1$. At $(q, m) = (2, 3)$ ($n = m - 1 = 2$), $\mathcal{H}_{(2,3)}$ has parameters $[7, 4, 3]_2$, whereas $\mathrm{PRM}(2, 3, 1)$ (`ProjectiveReedMuller.code (ZMod 2) 2 1`) has dimension $3$; indeed, for every $h \in \mathbb{N}$, `ProjectiveReedMuller.code (ZMod 2) 2 h` has dimension $1$, $3$, $6$, or $7 \neq 4$ and cannot be monomially equivalent to $\mathcal{H}_{(2,3)}$. Verified in `Papers.arxiv_2407_15104.thm_july191_binary_counterexample` (`SimplexHamming.lean`).
* **Formalization**: For $q \geq 3$ and $m = n + 1 \geq 2$ (`1 ≤ n`), $\mathcal{H}_{(q,m)}$ is monomially equivalent to `ProjectiveReedMuller.code F n (n * (q - 1) - 1)` (and literally equal to `ProjectiveReedMuller.codeWith F n (n * (q - 1) - 1) Projectivization.rep`) (`Papers.arxiv_2407_15104.projectiveHammingCode_isMonomialEquivalent_prmCode` and `projectiveHammingCode_eq_codeWith_prmCode`). For all $q \geq 2$ and $n \geq 1$, $\mathcal{H}_{(q,m)} = \mathrm{PRM}(q, m, 1)^\perp$ (`projectiveHammingCode_eq_euclideanDual_codeWith_one`), and specifically for $q = 2$, $\mathcal{H}_{(q,m)} = \mathrm{span}(\mathbf{1}) \sqcup C_{n, n - 1}^2$ (`projectiveHammingCode_eq_sup_span_one_code_of_card_eq_two`). Note that downstream Theorem 15 still holds for all $q \geq 2$ (`pglPermSubgroup_le_aut_projectiveHammingCode` and `projectiveHammingCode_supportBlocks_isTDesign_two`), since $\mathcal{S}_{(q,m)} = \mathrm{PRM}(q, m, 1)$ (`ProjectiveReedMuller.codeWith_one_rep_eq_simplexCode`) passes $\mathrm{PGL}_m(\mathbb{F}_q)$ monomial invariance directly to its dual $\mathcal{H}_{(q,m)}$.

### 3. Missing $m \geq 3$ guard for ternary weight-$4$ designs (`main.tex:748`)

* **Compiled statement**: Under the section-wide hypothesis $m \geq 2$, line 748 states that $\mathbb{D}_4(\mathcal{H}_{(3,m)})$ is a $2$-$\bigl((3^m - 1)/2, 4, \lambda_m\bigr)$ design for some $\lambda_m$.
* **Discrepancy and counterexample**: At $m = 2$, $\mathcal{H}_{(3,2)}$ is a $[4, 2, 3]_3$ code whose weight distribution has $A_4(\mathcal{H}_{(3,2)}) = 0$, so its weight-$4$ support family is empty and cannot form a $2$-design. Verified in `Papers.arxiv_2407_15104.ternaryProjectiveHammingCode_weightFour_m_two_counterexample` (`SimplexHamming.lean`).
* **Formalization**: For all $m \geq 3$, a weight-$4$ codeword exists and Assmus–Mattson yields the stated $2$-design (`Papers.arxiv_2407_15104.ternaryProjectiveHammingCode_weightFour_isTDesign_two`).

### 4. Typographical comma in binary Hamming weight enumerator in Example 26 (`main.tex:927`)

* **Compiled statement**: In Example 26, the displayed weight enumerator of $\mathcal{H}_{(2,4)}$ prints `+ 9, 280z^9 +`.
* **Discrepancy and counterexample**: The weight-$9$ coefficient is $A_9(\mathcal{H}_{(2,4)}) = 280$ (matching self-complementary symmetry $A_9 = A_6 = 280$), not $9280$ or $9$. Verified in `Papers.arxiv_2407_15104.binaryHammingCode_four_weight9_erratum` and `weightPolynomial_binaryHammingCode_four` (`HammingExamples.lean`).

### 5. Design parameter $\lambda_i$ for complete designs in Example 26 (`main.tex:958`)

* **Compiled statement**: In Example 26, the final bullet states that $\mathbb{D}_i(\mathcal{H}_{(2,4)}(2 \mid 2^2))$ is a $2$-$(15, i, \binom{15}{i})$ design (a complete design) for each $9 \leq i \leq 15$.
* **Discrepancy and counterexample**: The block family $\mathcal{B}_i$ is indeed the complete family of all $\binom{15}{i}$ $i$-subsets (`Papers.arxiv_2407_15104.supportBlocks_liftedHamming_ge_nine`), so $b_i = \binom{15}{i}$, whereas the $2$-design index $\lambda_i$ (the number of blocks containing a given pair of coordinates) equals $\binom{15 - 2}{i - 2} = \binom{13}{i - 2}$. For every $9 \leq i \leq 14$, $\binom{13}{i - 2} \neq \binom{15}{i}$, so $\mathbb{D}_i(\mathcal{H}_{(2,4)}(2 \mid 2^2))$ is a $2$-$(15, i, \binom{13}{i - 2})$ design and not a $2$-$(15, i, \binom{15}{i})$ design (at $i = 15$, both binomial coefficients equal $1$). Verified in `Papers.arxiv_2407_15104.liftedHammingCode_two_four_two_completeDesign_erratum` (`LiftedHammingExamples.lean`).

## Source & Attribution

- **Title**: *The Support Designs of Several Families of Lifted Linear Codes*
- **Author(s)**: Cunsheng Ding, Zhonghua Sun, Qianqian Yan
- **Copyright**: Copyright © 2024 Cunsheng Ding, Zhonghua Sun, Qianqian Yan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.15104 (`arXiv:2407.15104v3`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Canonical Carriers

* **Canonical carriers**: Linear codes, scalar extensions (`TauCeti.LinearCode.extendScalars`), subfield subcodes (`TauCeti.LinearCode.subfieldSubcode`), codeword embeddings (`TauCeti.LinearCode.embedCodeword`), projective codes (`TauCeti.LinearCode.IsProjective`), duals, generator/parity-check matrices, Hamming weights/enumerators, monomial/permutation/semilinear automorphisms, Simplex/projective Hamming codes, Reed–Muller codes, MacWilliams identities, $t$-designs, and Gaussian binomials/rank counts are expressed directly on shared `Mathlib`, `TauCeti`, and `PaperLib` types (including `PaperLib.InformationTheory.Coding.{SubfieldSubcode,ResidualGriesmer}`).
* **Non-vacuity**: Concrete benchmarks instantiate the main constructions over `GaloisField 2 2`, `GaloisField 3 3`, and `ZMod 2` / `ZMod 3` (including `liftedPrmCode_two_three_one_gf_four_benchmark`, `hkm_fin_three_gf_four_check`, and `liftedSimplex_fin_three_gf_four_benchmark`).

## Module Map

### Paper Formalization (`Papers.arxiv_2407_15104`)

| Module | Sections / Items Covered |
|:--- |:--- |
| `Papers/arxiv-2407.15104.lean` | Root module re-exporting all six paper modules |
| `Papers/arxiv-2407.15104/LiftedCode.lean` | §§1–2: lifted codes (`TauCeti.LinearCode.extendScalars`), subfield subcodes (`TauCeti.LinearCode.subfieldSubcode`), projective codes (`TauCeti.LinearCode.IsProjective`), Assmus–Mattson (Theorem 1), automorphism & lifted code $t$-designs (Theorems 2–3), fundamental theorems (Theorems 4–5), and the Helleseth–Kløve–Mykkeltveit weight enumerator formula (Theorem 6: `hkmSubspaceCount`, `weightDistribution_liftedCode_eq_hkm`, `weightPolynomial_liftedCode_eq_hkm`, `hkm_fin_three_gf_four_check`) |
| `Papers/arxiv-2407.15104/SimplexHamming.lean` | §§3–4.1: PRM parameters (Theorem 7), duality (Theorem 8), Berger's $\mathrm{PGL}_m$ inclusion (Lemma 9), lifted PRM $2$-designs (Theorem 10: `liftedPrmCode_supportBlocks_isTDesign_two`, `liftedPrmCode_supportBlocks_isTDesign_two_of_two_le`, `liftedPrmCodeWith_supportBlocks_isTDesign_two`, `liftedPrmCode_two_three_one_gf_four_benchmark`, plus `ℓ = 1` specialization `prmCode_supportBlocks_isTDesign_two`), trace/matrix/$[n,n-m,3]_q$ Hamming & Simplex characterizations, PRM relation (Theorem 13 + `(2,3)` counterexample & binary repairs), Hamming weight distribution (Lemma 14), and $2$-designs (Theorem 15 + Assmus–Mattson `w = 3, 4` designs) |
| `Papers/arxiv-2407.15104/LiftedSimplexHamming.lean` | §4.2 (general + Examples 21–22): lifted Simplex/Hamming parameters (Theorem 16), rank-count weight distributions (Theorem 17), two-weight & three-weight corollaries (Corollaries 18–19), $2$-designs with closed-form $\lambda_r$ & subspace correspondence (Theorem 20), Examples 21–22, and lifted Hamming MacWilliams identity & $2$-designs (Theorems 24–25) |
| `Papers/arxiv-2407.15104/HammingExamples.lean` | §4.2 (Example 26, part 1): $[15, 11, 3]_2$ binary Hamming code $\mathcal{H}_{(2,4)}$ weight polynomial, all eleven support $2$-designs, $A_9 = 280$ formalization note check, and $[15, 11, 3]_4$ lifted Hamming weight polynomial & weights $w \le 5$ |
| `Papers/arxiv-2407.15104/LiftedHammingExamples.lean` | §4.2 (Example 26, part 2): affine hyperplane characterization of support blocks for $w \ge 6$, exact block counts (`#B_6 = 2485`, `#B_7 = 5475`, `#B_8 = 6315`, complete for $9 \le w \le 15$), all thirteen support $2$-designs, and $\lambda_i = \binom{13}{i - 2}$ formalization note check |
| `Papers/arxiv-2407.15104/LiftedReedMuller.lean` | §5: lifted binary Reed–Muller parameters & duality (Theorem 28, `main.tex:982–995`), $\mathrm{AGL}_m(\mathbb{F}_2)$ $3$-transitivity & support $3$-designs (Theorem 29), $\mathrm{RM}_2(1, m)(2 \mid 2^\ell)$ weight distribution & $3$-designs (Theorem 31; Corollary 32), three-weight $\mathbb{F}_4$ corollary (Corollary 34), unconditional proof of Conjecture 35 on $\lambda_m$, Example 36 ($m = 4$, $[16, 5, 8]_4$), and $\mathrm{RM}_2(m - 2, m)(2 \mid 2^\ell)$ MacWilliams weight enumerator (Theorem 38) |

### Supporting Library Modules Added (`PaperLib`)

* `PaperLib.InformationTheory.Coding.SupportDesign` — Hamming supports, support block families, $t$-homogeneous / $t$-transitive automorphism group $t$-design theorems, and coordinate-permutation / monomial / semilinear automorphism subgroups.
* `PaperLib.InformationTheory.Coding.AssmusMattson` — Assmus–Mattson bound, primal and dual Assmus–Mattson $t$-design theorems (both block-complement and `t ≤ i` amended forms), and `[6, 1, 6]_2` sharpness witness.
* `PaperLib.InformationTheory.Coding.ReedMuller.{ProjectiveAction,ProjectiveDimension,ProjectiveDistance}` — projective Reed–Muller representative bridges (`codeWith`), inclusion–exclusion dimension for `ProjectiveReedMuller.code`, Sørensen minimum Hamming distance, and $\mathrm{PGL}_m(\mathbb{F}_q)$ $2$-design theorems.

## Statement Notes Summary

Five local mathematical and typographical discrepancies in `main.tex` (`arXiv:2407.15104v3`) are documented in full in [Formalization Notes](#formalization-notes):

1. Missing $t \leq i$ guard in the dual Assmus–Mattson claim (Theorem 1, `main.tex:299–300`; counterexample `assmusMattson_dual_missing_le_counterexample`, repaired in `supportBlocks_euclideanDual_isTDesign_of_assmusMattson`).
2. Binary exception $q = 2$ to Hamming vs. PRM code equivalence (Theorem 13, `main.tex:706–709`; counterexample `thm_july191_binary_counterexample`, sharp binary characterization `projectiveHammingCode_eq_sup_span_one_code_of_card_eq_two`).
3. Missing $m \geq 3$ guard on the weight-$4$ ternary Hamming $2$-design (`main.tex:748`; counterexample `ternaryProjectiveHammingCode_weightFour_m_two_counterexample` at $m = 2$, proved for $m \geq 3$ in `ternaryProjectiveHammingCode_weightFour_isTDesign_two`).
4. Typographical `+ 9, 280z^9 +` in the $\mathcal{H}_{(2,4)}$ weight enumerator in Example 26 (`main.tex:927`; verified $A_9 = 280$ in `binaryHammingCode_four_weight9_erratum`).
5. Complete $2$-$(15, i, \lambda_i)$ design parameter $\lambda_i = \binom{13}{i - 2}$ rather than $\binom{15}{i}$ for $9 \leq i \leq 14$ in Example 26 (`main.tex:958`; verified in `liftedHammingCode_two_four_two_completeDesign_erratum`).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2407_15104'
```
