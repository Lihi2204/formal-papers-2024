# Twisted conjugacy growth series of virtually abelian groups

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alex Evetts and Maarten Lathouwers, *Twisted conjugacy growth series of virtually abelian groups* (`arXiv:2410.18753v2`, DOI `10.1112/blms.70165`).

## Source & Attribution

- **Title**: *Twisted conjugacy growth series of virtually abelian groups*
- **Author(s)**: Alex Evetts, Maarten Lathouwers
- **Copyright**: Copyright © 2025 Alex Evetts, Maarten Lathouwers (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.18753 (`arXiv:2410.18753v2`); DOI: https://doi.org/10.1112/blms.70165; *Bulletin of the London Mathematical Society* (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

Every definition, lemma, proposition, and theorem in `main.tex` (Sections 1–4, including both headline theorems Theorem A and Theorem B together with their effective computability statements) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Two local discrepancies in `main.tex` were identified, formally refuted on concrete groups under standard Lean axioms, and repaired so that all downstream results and both main theorems hold verbatim (see [Formalization Notes](#formalization-notes)):
1. **Proposition 3.19 (Section 3, `main.tex:391-398`)**: requires pairwise disjointness across distinct tuples in $V$ (counterexample on $\mathbb{Z}$ in `Papers.arxiv_2410_18753.counterexample_prop_constructing_language`).
2. **Proof of Theorem A (Section 4, `main.tex:653-656`)**: permutation-only deduplication on $R$ does not remove duplicate $D$-tuples within a single $C(\bm{\pi})$ when $\bm{\pi}$ has a nontrivial stabilizer under the right $G/\mathbb{Z}^n$-action (counterexample on $D_\infty$ in `Papers.arxiv_2410_18753.counterexample_thm_mainthm_R0_uniqueness`); repaired by lexicographic canonicalization of both pattern tuples and stabilizer orbits.

## Module Map

### Paper Modules (`Papers/arxiv_2410_18753/`)
- [`Papers/arxiv_2410_18753.lean`](Papers/arxiv_2410_18753/) — Umbrella module re-exporting all six paper modules.
- [`Papers/arxiv_2410_18753/Basic.lean`](Papers/arxiv_2410_18753/Basic.lean) — Weighted growth functions and series (Definition 2.1), fully characteristic free abelian finite-index subgroups (Remark 2.10), subgroup-transversal normal forms and computable presentations (Definitions 2.11–2.12), and Section 4 algebraic twisted-conjugacy lemmas (Definition 4.1, Notation 4.2, Lemmas 4.3–4.5).
- [`Papers/arxiv_2410_18753/Patterns.lean`](Papers/arxiv_2410_18753/Patterns.lean) — Extended weighted generating sets (Definition 3.1, Remark 3.2), pigeonhole subproduct lemma (Lemma 3.3), patterns and patterned words (Definition 3.4), and geodesic patterned word existence (Proposition 3.5).
- [`Papers/arxiv_2410_18753/CosetReps.lean`](Papers/arxiv_2410_18753/CosetReps.lean) — Matrix-vector evaluation formulas (Proposition 3.10, Notation 3.11), coset equivalence criteria (Proposition 3.12), partial orders and minimal/unique geodesic coset representatives (Definitions 3.13 & 3.15, Remark 3.14, Proposition 3.16, Theorem 3.6), and product coordinate maps $\phi_{\bm{\pi}}$ (Definition 3.18).
- [`Papers/arxiv_2410_18753/MinimalReps.lean`](Papers/arxiv_2410_18753/MinimalReps.lean) — Repaired constructive minimal-representative language theorem and counterexample (Proposition 3.19), permissible pattern tuples and $C(\bm{\pi})$ (Definition 4.6, Lemma 4.7), and effective polyhedrality of $\phi_{\bm{\pi}}(C(\bm{\pi}))$ (Lemma 4.8).
- [`Papers/arxiv_2410_18753/TwistedConjugacy.lean`](Papers/arxiv_2410_18753/TwistedConjugacy.lean) — Right $G/\mathbb{Z}^n$-action on pattern/word tuples, lexicographic canonicalization $R_{\mathrm{can}}$ and $C_{\mathrm{can}}(\bm{\pi})$, Theorem A (`twistedConjGrowthSeries_isNRational` and computable `twistedConjGrowthNRational`), and the $D_\infty$ counterexample (`counterexample_thm_mainthm_R0_uniqueness`).
- [`Papers/arxiv_2410_18753/RelativeGrowth.lean`](Papers/arxiv_2410_18753/RelativeGrowth.lean) — Rational subsets (Definition 4.9), product-DFA Parikh polyhedrality and computable relative growth series (Proposition 4.10), and Theorem B (`relativeGrowthSeries_twistedConjClass_isNRational` and computable `twistedConjClassGrowthNRational`).

### Reusable Upstream Library Modules (`PaperLib/`)
- `PaperLib.RingTheory.PowerSeries.NRational` — $\mathbb{N}$-rational power series (`PowerSeries.IsNRational`), computable syntax (`PowerSeries.NRationalExpr`), and explicit rational polynomial pairs (`NRationalExpr.toPolyPair`).
- `PaperLib.Combinatorics.LatticePolytope.PolyhedralSet` — Polyhedral subsets of $\mathbb{Z}^k$, computable descriptions (`PolyhedralSet.Desc`), Boolean/affine closure, and Cooper quantifier elimination.
- `PaperLib.Combinatorics.LatticePolytope.SimplicialCone` — Constructive half-open simplicial cone subdivision of rational polyhedral cones.
- `PaperLib.Combinatorics.LatticePolytope.PolyhedralGrowth` — Unambiguous linear-set decompositions of polyhedral sets and computable $\mathbb{N}$-rational weighted/$\ell_1$ growth series (Benson's theorem and Proposition 2.9).
- `PaperLib.Computability.Automata.ParikhExt` — Constructive Parikh's theorem via Kirchhoff flows (`DFA.parikhPolyhedralDesc`, `DFA.evalSumPolyhedralDesc`).
- `PaperLib.GroupTheory.FixedSubgroup.Lang` — Canonical twisted conjugacy equivalence relation and classes (`MonoidHom.twistedConj`, `MonoidHom.IsTwistedConj`, `MonoidHom.TwistedConjClasses`).
- `PaperLib.NumberTheory.ArithmeticInterpretability.BaumslagSolitar` — Canonical `Group.IsVirtuallyAbelian` predicate.

## Result Correspondence

All paper declarations live in `namespace Papers.arxiv_2410_18753`.

| Source Item (`main.tex`) | Lean Declaration(s) |
| --- | --- |
| Theorem A (`main.tex:57-59`, `644-646`) | `twistedConjGrowthSeries_isNRational`, `VirtuallyAbelianPresentation.twistedConjGrowthNRational`, `Realizes.eval_twistedConjGrowthNRational`, `Realizes.toPolyPair_twistedConjGrowthNRational` |
| Theorem B (`main.tex:62-64`, `678-680`) | `relativeGrowthSeries_twistedConjClass_isNRational`, `VirtuallyAbelianPresentation.twistedConjClassGrowthNRational`, `eval_twistedConjClassGrowthNRational`, `toPolyPair_twistedConjClassGrowthNRational_spec` |
| Definition 2.1 (`main.tex:78-90`) | `wordEval`, `wordWeight`, `elemWeight`, `subsetWeight`, `classWeight`, `standardGrowth`, `twistedConjGrowth`, `relativeGrowth`, `standardGrowthSeries`, `twistedConjGrowthSeries`, `relativeGrowthSeries` |
| Definitions 2.2–2.4 & Prop. 2.5 (`main.tex:99-132`) | `PolyhedralSet.IsPolyhedral`, `PolyhedralSet.Desc`, `PolyhedralSet.Desc.{union,inter,compl,prod,preimage,image}` |
| Theorem 2.6, Defs. 2.7–2.8 & Prop. 2.9 (`main.tex:134-155`) | `PowerSeries.IsNRational`, `PowerSeries.NRationalExpr`, `PolyhedralSet.Desc.{weightedBallNRational,l1GrowthNRational}`, `PolyhedralSet.IsPolyhedral.isNRational_l1GrowthSeries` |
| Remark 2.10 (`main.tex:159-161`) | `IsFullyCharacteristic`, `exists_fullyCharacteristic_freeAbelian_finiteIndex` |
| Definitions 2.11–2.12 (`main.tex:164-178`) | `SubgroupTransversal`, `NormalFormWord`, `VirtuallyAbelianPresentation`, `Realizes`, `Describes`, `exists_presentation` |
| Definition 3.1 & Remark 3.2 (`main.tex:186-200`) | `VirtuallyAbelianPresentation.extGenList`, `Realizes.extGenFinset`, `Realizes.elemWeight_extGenFinset_eq` |
| Lemma 3.3 (`main.tex:202-209`) | `exists_subprod_mem_of_length_ge_index` |
| Definition 3.4 & Prop. 3.5 (`main.tex:211-228`) | `VirtuallyAbelianPresentation.{allPatterns,patternedWordList,evalPatternedWord,weightPatternedWord}`, `exists_geodesic_patternedWord` |
| Theorem 3.6 (`main.tex:231-233`) | `VirtuallyAbelianPresentation.{uniqueCosetDesc,uniqueCosetSet}`, `Realizes.weightPatternedWord_eq_subsetWeight_of_mem_uniqueCosetSet`, `Realizes.existsUnique_uniqueCosetSet` |
| Proposition 3.10 & Notation 3.11 (`main.tex:253-300`) | `VirtuallyAbelianPresentation.{wordMatrixA,wordVecB,weightVecA,weightConstB}`, `Realizes.{evalPatternedWord_eq,evalNF_conj_evalPatternedWord}` |
| Proposition 3.12 (`main.tex:302-312`) | `VirtuallyAbelianPresentation.sameCosetCoords`, `Realizes.sameCoset_iff` |
| Definitions 3.13 & 3.15, Remark 3.14 & Prop. 3.16 (`main.tex:314-335`) | `VirtuallyAbelianPresentation.{wordLexLt,cosetWordLe,minCosetSet,minCosetDesc,isPolyhedral_minCosetSet}` |
| Definition 3.18 (`main.tex:387-390`) | `VirtuallyAbelianPresentation.{productPatternDim,productPhiEquiv,productPhi}` |
| Proposition 3.19 (`main.tex:391-401`, repaired) | `counterexample_prop_constructing_language`, `VirtuallyAbelianPresentation.{constructingLanguageSet,constructingLanguageNRational,existsUnique_mem_constructingLanguageSet,eval_constructingLanguageNRational_eq_languageBallSeries}` |
| Definition 4.1 & Notation 4.2 (`main.tex:410-422`) | `twistedSubgroup`, `twistedConjSet` |
| Lemmas 4.3–4.5 (`main.tex:424-474`) | `twistedConj_eq_iUnion_twistedConjSet`, `twistedConjSet_coset_eq_twistedSubgroup_coset`, `mem_twistedConjSet_coset_iff`, `twistedConjSet_eq_of_mem_twistedConjSet_subgroup` |
| Definition 4.6 (`main.tex:477-482`) | `VirtuallyAbelianPresentation.{IsPermissible,permissibleTuples,tupleCSet}` |
| Lemma 4.7 (`main.tex:484-507`) | `Realizes.{tupleCSet_same_twistedConjClass,classWeight_of_mem_tupleCSet,exists_tupleCSet_of_elem}` |
| Lemma 4.8 (`main.tex:509-641`) | `VirtuallyAbelianPresentation.{tupleCDesc,toSet_tupleCDesc,isPolyhedral_tupleCSet}` |
| Proof of Theorem A canonicalization (`main.tex:653-659`, repaired) | `counterexample_thm_mainthm_R0_uniqueness`, `VirtuallyAbelianPresentation.{canonicalPermissibleTuples,canonicalTupleCDesc,canonicalTupleCSet}`, `Realizes.existsUnique_canonicalTupleCSet` |
| Definition 4.9 (`main.tex:666-668`) | `IsRationalSubset`, `RationalSubsetDesc` |
| Proposition 4.10 (`main.tex:672-674`) | `RationalSubsetDesc.{cosetCoordsDesc,growthNRational,eval_growthNRational}`, `relativeGrowthSeries_isNRational_of_isRationalSubset` |

## Formalization Notes

Source: Alex Evetts and Maarten Lathouwers, *Twisted conjugacy growth series of virtually abelian groups*, `arXiv:2410.18753v2` (DOI `10.1112/blms.70165`), `main.tex`.

Both items below are local repairable discrepancies: each is refuted on a concrete virtually abelian group under standard Lean axioms, and repaired sharply so that all downstream results and both main theorems (Theorem A and Theorem B) hold verbatim.

### 1. Missing Pairwise-Disjointness Hypothesis in Proposition 3.19 (Section 3)

- **Location**: `main.tex:391-398` (`arXiv:2410.18753v2`).
- **Source claim**: For any $d$-tuple of patterns $\bm{\pi} = (\pi_1, \dots, \pi_d) \in P^d$ and any set $V \subset W^{\pi_1} \times \cdots \times W^{\pi_d}$ such that $\phi_{\bm{\pi}}(V)$ is polyhedral, there exists a language $L_V \subset S^*$ such that for each $(v_1, \dots, v_d) \in V$, $L_V$ contains **exactly one** of the words $v_i$, satisfying $\omega(v_i) \le \omega(v_j)$ for $1 \le j \le d$, and $L_V$ has explicitly computable $\mathbb{N}$-rational growth series.
- **Discrepancy and formal counterexample**: Without assuming that distinct tuples in $V$ have disjoint sets of coordinate words, the literal claim fails. Take $G = \mathbb{Z}$ (`Multiplicative ℤ`) with $\Sigma = \{1, -1\}$, unit weights $\omega \equiv 1$, $\bm{\pi} = (\varepsilon, \varepsilon)$, and the 3-element set $V = \{(a, b), (b, c), (c, a)\} \subset W^\varepsilon \times W^\varepsilon$ formed from three distinct equal-weight patterned words $a, b, c \in W^\varepsilon$. Then $\phi_{(\varepsilon,\varepsilon)}(V)$ is finite and hence polyhedral, yet any subset $L_V$ contains $0, 1, 2,$ or $3$ elements of $\{a, b, c\}$, so at least one of the three pairs meets $L_V$ in $0$ or $2$ words rather than exactly one. Formally proved under standard Lean axioms in `Papers.arxiv_2410_18753.counterexample_prop_constructing_language` ([`MinimalReps.lean`](Papers/arxiv_2410_18753/MinimalReps.lean)).
- **Sharp repair**: Add the pairwise-disjointness hypothesis across distinct tuples in $V$: for all distinct $v, v' \in V$ and all $i, j \in \{1, \dots, d\}$, $v_i \ne v'_j$. Under this hypothesis, partitioning $V$ by the smallest index $i$ achieving minimal weight and projecting each slice onto coordinate $i$ yields a disjoint union of polyhedral languages $L_V$ satisfying both conclusions verbatim (`Papers.arxiv_2410_18753.VirtuallyAbelianPresentation.existsUnique_mem_constructingLanguageSet` and `eval_constructingLanguageNRational_eq_languageBallSeries`). In the application to Theorem A, distinct canonical tuples represent distinct twisted conjugacy classes, so their coordinate words evaluate to elements in disjoint classes and automatically satisfy this hypothesis (`Papers.arxiv_2410_18753.Realizes.canonicalTupleCSet_pairwise_disjoint`).

### 2. Non-Uniqueness of $D$-Tuples in $C(\bm{\pi})$ in the Proof of Theorem A (Section 4)

- **Location**: `main.tex:653-656` (`arXiv:2410.18753v2`).
- **Source claim**: In the proof of Theorem A, the paper reduces the set $R$ of permissible $D$-tuples of patterns to a subset $R_0 \subset R$ containing no two permutations of one another, and asserts that for every $\varphi$-twisted conjugacy class $[g]_\varphi$ there is a unique $\bm{\pi} \in R_0$ and a unique $D$-tuple $(w^{(1)}, \dots, w^{(D)}) \in C(\bm{\pi})$ representing $[g]_\varphi$.
- **Discrepancy and formal counterexample**: Two distinct issues arise in this deduplication step:
  1. Even for a single fixed $\bm{\pi} \in R_0$, when $\bm{\pi}$ has a nontrivial stabilizer under the right $G/\mathbb{Z}^n$-action on transversal indices, distinct elements of $C(\bm{\pi})$ can represent the same twisted conjugacy class. Concretely, in the infinite dihedral group $G = D_\infty$ (`DihedralGroup 0`) with fully characteristic index-$4$ subgroup $N = \langle r(2) \rangle \cong \mathbb{Z}$, transversal $\{r(0), r(1), sr(0), sr(1)\}$, $\varphi = \mathrm{id}$, and symmetric generating set $S = \{r(1), r(-1), sr(0), r(2), r(-2)\}$ of unit weight, the all-empty tuple $\bm{\pi} = (\varepsilon, \varepsilon, \varepsilon, \varepsilon)$ is permissible and $C(\bm{\pi})$ contains two distinct $4$-tuples whose first entries represent $r(2)$ and $r(-2)$, both belonging to the same conjugacy class $[r(2)]_{\mathrm{id}}$. Formally proved under standard Lean axioms in `Papers.arxiv_2410_18753.counterexample_thm_mainthm_R0_uniqueness` ([`TwistedConjugacy.lean`](Papers/arxiv_2410_18753/TwistedConjugacy.lean)).
  2. Changing the representative $g \in [g]_\varphi$ permutes the pattern tuple $\bm{\pi}$ specifically by the right multiplication action of $G/\mathbb{Z}^n$ on the transversal indices $\{1, \dots, D\}$ (a subgroup of $S_D$ of order $D$), rather than by arbitrary permutations in $S_D$.
- **Sharp repair**: Retain one lexicographically minimal pattern tuple per right $G/\mathbb{Z}^n$-orbit in $R$ (`canonicalPermissibleTuples`, $R_{\mathrm{can}}$), and for each $\bm{\pi} \in R_{\mathrm{can}}$ intersect $C(\bm{\pi})$ with the finite family of linear lexicographic inequalities $\phi_{\bm{\pi}}(\bm{w}) \le_{\mathrm{lex}} \phi_{\bm{\pi}}(\bm{w} \circ \sigma_k)$ over the stabilizer $\{k \in G/\mathbb{Z}^n : \bm{\pi} \circ \sigma_k = \bm{\pi}\}$ (`canonicalTupleCDesc`, `canonicalTupleCSet`, $C_{\mathrm{can}}(\bm{\pi})$). Each stabilizer constraint is an effectively constructible polyhedral set via coordinate-permutation matrices, and $\bigsqcup_{\bm{\pi} \in R_{\mathrm{can}}} C_{\mathrm{can}}(\bm{\pi})$ is in exact weight-preserving bijection with the set of $\varphi$-twisted conjugacy classes (`Realizes.existsUnique_canonicalTupleCSet`), proving Theorem A verbatim (`twistedConjGrowthSeries_isNRational`, `Realizes.eval_twistedConjGrowthNRational`).
