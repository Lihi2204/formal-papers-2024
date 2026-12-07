# Formalization of `arXiv:2403.16284`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *New results on non-disjoint and classical strong external difference families*
- **Author(s)**: Sophie Huczynska, Sophie Hume
- **Copyright**: Copyright © 2024 Sophie Huczynska, Sophie Hume (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.16284v1 (`arXiv:2403.16284v1`); arXiv math.CO (2024-03-24)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of every definition,
construction, example, lemma, proposition, theorem, and corollary in Huczynska and Hume
(`arXiv:2403.16284`, `2024-03-24`, `main.tex`). All declarations in
`Papers/arxiv-2403.16284/` live inside `namespace Papers.arxiv_2403_16284` and are verified
**under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external
megatheorems and zero open-conjecture axioms.

The statement discrepancies in Corollary parts (iii)–(iv) (`main.tex:846-848`) are explicitly
disproved by finite counterexamples under standard Lean axioms and proved in their sharp
corrected forms (`m = 2` in arbitrary groups and arbitrary `m` in finite abelian groups); see
[Formalization Notes](#formalization-notes).

## Shared Mathematical Foundations (`PaperLib`)

General, paper-independent external difference definitions and structural/character-collapse
theorems sit in two reusable modules built on `Mathlib` and `TauCeti`:

- [`PaperLib.Combinatorics.DifferenceSet.StrongExternal`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/DifferenceSet/StrongExternal.lean):
  multiplicative and additive (`@[to_additive]`) `Finset` definitions and inclusion arrows for
  classical and non-disjoint `SEDF`, `PSEDF`, `GEDF`, `GSEDF`, `GPSEDF`, and `SCEDF`, structural
  equivalences (`Proposition 2.7` / `Proposition 2.13`), the circular `2`-SEDF characterization
  (`Theorem 2.21`), and abelian nonexistence of classical `SCEDF`/`PSEDF` for `m ≥ 3`
  (`Theorem 2.22`).
- [`PaperLib.Combinatorics.DifferenceSet.MultisetExternal`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/DifferenceSet/MultisetExternal.lean):
  `Multiset.mulDiffCount` / `Multiset.addDiffCount` API, `Multiset` definitions and lifts for
  `MGPSEDF` and `MGSEDF`, two-block complement-union reductions (`Theorem 2.23`), and `AddChar`
  character collapse of non-disjoint abelian `MGSEDF`/`GSEDF` to `MGPSEDF`/`GPSEDF`.

## Module Map (`Papers/arxiv-2403.16284/`)

- [`Papers/arxiv-2403.16284.lean`](Papers/arxiv_2403_16284/): root umbrella module exporting all
  nine sections.
- [`Basic.lean`](Papers/arxiv_2403_16284/Basic.lean): Section 1 Figure 1 (`fig:SEDFdiagram`) and Section 2.1 definitions,
  inclusions, `Propositions 2.7, 2.12, and 2.13`, `Theorems 2.21–2.23` (`SCEDF` characterization,
  abelian nonexistence, and complement-union reductions), and explicit `ZMod 9`, `ZMod 10`,
  `ZMod 12`, `ZMod 13`, and `ZMod 30` examples (`Examples 2.3, 2.8, 2.14, 2.15, 2.17, and 2.19`).
- [`Structural.lean`](Papers/arxiv_2403_16284/Structural.lean): Section 2.2 transformations (`Theorem 2.24`,
  `thm:combinations`), coset lifting along quotients `G ⧸ H` (`Theorem 2.25`, `thm:cosets`), and
  the sequence/set/multiset correspondences (`sequenceset`, `BinSeqSets`, `thm:multi_seq`).
- [`SequenceConstructions.lean`](Papers/arxiv_2403_16284/SequenceConstructions.lean): Section 3 block-periodic sequence
  constructions (`GPSEDFblock`, parameter-friendly corollaries, `generalPSEDF`, Huczynska–Ng
  constructions, prime-power `cor:powers`, and multiset block construction `thm_mgpsedf_block`).
- [`ModularConstructions.lean`](Papers/arxiv_2403_16284/ModularConstructions.lean): Section 3 modular two-set construction
  (`modularGPSEDF2`), enumeration corollary (`a.choose k₂ ^ b * b.choose k₁`), `ZMod 20` full
  cyclic order example, coprime modular construction (`ModCoprime`), and `ZMod 15` example.
- [`GroupConstructions.lean`](Papers/arxiv_2403_16284/GroupConstructions.lean): Section 4 general subgroup product lemma
  (`lem:GroupTheory`, `cor:coprime`), non-disjoint GPSEDFs from subgroups (`thm:groups`,
  `cor:groups`), projective plane spreads in `ZMod p × ZMod p`, dihedral groups `DihedralGroup n`,
  and non-abelian `DihedralGroup 4` and `QuaternionGroup 2` constructions.
- [`DivisorConstructions.lean`](Papers/arxiv_2403_16284/DivisorConstructions.lean): Section 4 divisor difference lemma
  (`lem:gcd`), chunk-size algorithm (`def:alg`, `thm:AlgGps`), three-set specialization (`thm:3sets`,
  `ex:3sets` in `ZMod 24`), and subgroup-partition classical GEDFs/EDFs that fail to be strong.
- [`DirectProducts.lean`](Papers/arxiv_2403_16284/DirectProducts.lean): Section 5 direct-product PSEDF, GPSEDF, and MGPSEDF
  theorems, Klein four-group `K₄ × K₄` example, `κ`-fold direct products, and the
  counterexamples and sharp repairs for Corollary parts (iii)–(iv).
- [`ClassicalSEDF.lean`](Papers/arxiv_2403_16284/ClassicalSEDF.lean): Section 6 sequence-based construction of classical
  `(h₁h₂h₃h₄ + 1, 2; h₁h₃, h₂h₄; 1, 1)`-GSEDFs (`thm_classical_gsedf`) via a mixed-radix
  bijection, recovering Lu–Niu–Cao (`k₁k₂ + 1`) and Huczynska–Jefferson–Nepšinská (`4a² + 1`)
  constructions and the general balanced `SEDF` corollary.
- [`Applications.lean`](Papers/arxiv_2403_16284/Applications.lean): Section 7 communications and cryptography applications:
  constant-weight OOCs and Johnson-bound optimality (`prop:optimalOOC`), variable-weight OOCs
  (`thm:VW`, prime-product and `v = 30` examples), shift-invariant protocol sequences and a
  self-contained Fourier/cyclotomic/ultrametric proof of Zhang–Shum–Wong (`thm:duty`),
  `cor:powers`(i) complete shift invariance, `ZMod 30` example, and two-set classical vs.
  arbitrary-size non-disjoint SCEDF constructions.

## Formalization Notes

- **Convention for $\mathbb{N}$**: In `main.tex:359` the authors write $(x_i, y_i \in \mathbb{N} \cup
  \{0\})$, showing that $\mathbb{N} = \{1, 2, 3, \dots\}$ throughout the paper. Because Lean's
  `ℕ` includes `0`, positivity hypotheses (`1 ≤ h`, `1 ≤ a`, `1 ≤ k`, etc.) are stated explicitly in
  each Lean theorem.
- **Section 8 (`Conclusion`, `main.tex:1065-1111`)**: Tables 1 and 2 in Section 8 are summary
  indices referencing results proved in Sections 2–6; every listed result is formalized in the
  corresponding module above.
- **Section 5 Discrepancies**: See below for the disproofs and sharp repairs of
  Corollary parts (iii) and (iv) (`main.tex:846-848`).

Source: Sophie Huczynska and Sophie Hume, *"New results on non-disjoint and classical strong
external difference families"* (`arXiv:2403.16284`, 2024-03-24, `main.tex`).

### 1. Direct Products of Non-Disjoint GSEDFs and MGSEDFs (Corollary, parts (iii) and (iv), `main.tex:846-848`)

### Claimed statement in `main.tex:846-848`

- **Part (iii)** (`main.tex:846`): If $A$ and $B$ are a non-disjoint $(n_a, m; k_{a_1}, \dots,
  k_{a_m}; \lambda_1, \dots, \lambda_m)$-GSEDF in $G_a$ and a non-disjoint $(n_b, m; k_{b_1}, \dots,
  k_{b_m}; \mu_1, \dots, \mu_m)$-GSEDF in $G_b$, then $L = \{A_i \times B_i : 1 \le i \le m\}$ is
  claimed to be a non-disjoint $(n_a n_b, m; k_{a_1} k_{b_1}, \dots, k_{a_m} k_{b_m}; \lambda_1 \mu_1,
  \dots, \lambda_m \mu_m)$-GSEDF in $G_a \times G_b$.
- **Part (iv)** (`main.tex:847`): If $A$ and $B$ are a non-disjoint $(n_a, m; k_{a_1}, \dots,
  k_{a_m})$-MGSEDF and a non-disjoint $(n_b, m; k_{b_1}, \dots, k_{b_m})$-MGSEDF, then $L$ is
  claimed to be a non-disjoint $(n_a n_b, m; k_{a_1} k_{b_1}, \dots, k_{a_m} k_{b_m})$-MGSEDF in
  $G_a \times G_b$, and it is stated that if the $\lambda$-matrices of $A$ and $B$ are $[a_{ij}]$
  and $[b_{ij}]$, then the $\lambda$-matrix of $L$ is $[a_{ij} b_{ij}]$.

### Discrepancies under the paper's definitions

1. **Incorrect parameter formula $\lambda_i \mu_i$ in part (iii) when $m \ge 3$**: Even when $A$ and
   $B$ are abelian GPSEDFs (so every $\Delta(A_i, A_j)$ and $\Delta(B_i, B_j)$ is uniform with
   multiplicities $a_{ij}$ and $b_{ij}$), the external difference multiset of $L_i = A_i \times B_i$
   against $L_j$ pairs $(A_i, A_j)$ with $(B_i, B_j)$ at the *same* index $j \ne i$. Consequently,
   for every $(g, h) \in G_a \times G_b$,
   $$\sum_{j \ne i} \mu_{\Delta(L_i, L_j)}(g, h) = \sum_{j \ne i} a_{ij} b_{ij}$$
   rather than $\lambda_i \mu_i = \bigl(\sum_{j \ne i} a_{ij}\bigr)\bigl(\sum_{j \ne i} b_{ij}\bigr)$.
   On the Klein four-group $K_4 = \mathbb{Z}_2 \times \mathbb{Z}_2$ (`m = 3`), taking $A = B$ to be
   the three 2-element subgroups gives a non-disjoint $(4, 3; 2, 2, 2; 2, 2, 2)$-GSEDF whose
   product square in $K_4 \times K_4$ is a non-disjoint $(16, 3; 4, 4, 4; 2, 2, 2)$-GSEDF and not
   a $(16, 3; 4, 4, 4; 4, 4, 4)$-GSEDF ($\nu_i = 2 \ne 4 = \lambda_i \mu_i$).
2. **Failure of uniformity in non-abelian groups for $m \ge 3$ (both parts (iii) and (iv))**: In
   non-abelian groups, a non-disjoint GSEDF or MGSEDF need not be a GPSEDF or MGPSEDF, and the sum
   $\sum_{j \ne i} \mu_{\Delta(A_i, A_j)}(g) \, \mu_{\Delta(B_i, B_j)}(h)$ need not be independent of
   $(g, h) \in G_a \times G_b$. On $S_3$ ($n = 6$, $m = 4$) with $s = (0\,1)$, $t = (0\,1\,2)$, and
   $H = \{1, s\}$, the family $F = (H, H, H t, H t)$ is a non-disjoint $(6, 4; 2, 2, 2, 2; 2, 2, 2,
   2)$-GSEDF, yet $\{F_i \times F_i\}$ fails to be a non-disjoint GSEDF in $S_3 \times S_3$ for any
   parameter vector $\nu$ (for $i = 0$, the external difference count is $4$ at $(1, 1)$ and $0$ at
   $(1, t)$). Lifting and shifting by multiples of $G$ gives four pairwise distinct multisets
   $M = (H, H + G, Ht + 2G, Ht + 3G)$ forming a non-disjoint $(6, 4; 2, 8, 14, 20; 14, 48, 70,
   80)$-MGSEDF whose product squares in $S_3 \times S_3$ fail to be a non-disjoint MGSEDF for any
   $\nu$ (for $i = 0$, the count is $68$ at $(1, 1)$ and $70$ at $(1, t)$).
3. **Omitted $\nu$-parameters and $\lambda$-matrix reference in part (iv)**: Part (iv) omits the
   $\lambda_i$ and $\nu_i$ parameters of MGSEDFs and attributes $\lambda$-matrices $[a_{ij}]$ to
   MGSEDFs, whereas pairwise $\lambda$-matrices are only defined for MGPSEDFs (already covered in
   part (ii)).

### Formalized disproofs and sharp repairs (`Papers/arxiv-2403.16284/DirectProducts.lean`)

All four counterexamples are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- `Papers.arxiv_2403_16284.cor_direct_prod_gsedf_param_false_on_k4`: $K_4 \times K_4$ parameter
  mismatch ($\nu_i = 2 \ne 4 = \lambda_i \mu_i$) for GSEDFs.
- `Papers.arxiv_2403_16284.cor_direct_prod_mgsedf_param_false_on_k4`: multiset $K_4 \times K_4$
  parameter mismatch.
- `Papers.arxiv_2403_16284.cor_direct_prod_gsedf_nonabelian_counterexample`: non-abelian
  $S_3 \times S_3$ uniformity counterexample for GSEDFs.
- `Papers.arxiv_2403_16284.cor_direct_prod_mgsedf_nonabelian_counterexample`: non-abelian
  $S_3 \times S_3$ uniformity counterexample for four pairwise distinct multisets.

Two sharp repairs cover every valid regime of parts (iii) and (iv):

- **Two-set arbitrary groups (`m = 2`)**: When $m = 2$, each $i$ has a unique $j \ne i$, so parts
  (iii) and (iv) hold in arbitrary (possibly non-abelian) finite groups with $\nu_i = \lambda_i
  \mu_i$: `Papers.arxiv_2403_16284.cor_mul_direct_prod_gsedf_two_set`,
  `Papers.arxiv_2403_16284.cor_direct_prod_gsedf_two_set`,
  `Papers.arxiv_2403_16284.cor_mul_direct_prod_mgsedf_two_set`, and
  `Papers.arxiv_2403_16284.cor_direct_prod_mgsedf_two_set`.
- **Finite abelian groups (arbitrary `m`)**: By character orthogonality
  (`Multiset.IsMulNonDisjointMGSEDF.isMulNonDisjointMGPSEDF_of_commGroup`,
  `Multiset.IsNonDisjointMGSEDF.isNonDisjointMGPSEDF_of_addCommGroup`,
  `Finset.IsMulNonDisjointGSEDF.isMulNonDisjointGPSEDF_of_commGroup`, and
  `Finset.IsNonDisjointGSEDF.isNonDisjointGPSEDF_of_addCommGroup` in
  `PaperLib.Combinatorics.DifferenceSet.MultisetExternal`), every non-disjoint GSEDF or MGSEDF
  in a finite abelian group collapses to a non-disjoint GPSEDF or MGPSEDF, so the direct product is
  a non-disjoint GPSEDF/MGPSEDF and hence a non-disjoint GSEDF/MGSEDF with repaired parameters
  $\nu_i = \sum_{j \ne i} \frac{k_{a_i} k_{a_j}}{n_a} \frac{k_{b_i} k_{b_j}}{n_b}$:
  `Papers.arxiv_2403_16284.cor_direct_prod_gsedf_commGroup`,
  `Papers.arxiv_2403_16284.cor_direct_prod_gsedf_addCommGroup`,
  `Papers.arxiv_2403_16284.cor_direct_prod_mgsedf_commGroup`, and
  `Papers.arxiv_2403_16284.cor_direct_prod_mgsedf_addCommGroup`.
