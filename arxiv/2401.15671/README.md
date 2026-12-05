# Formalization of arXiv:2401.15671 — *The Regular Element Property in Constructive Mathematics*

## Formalization Notes

- **Nonzero-entry precondition in Corollary 1 (`Ideal.exists_isIndependent_reflTransGen_orthogonalPrec`)**:
  The formalization adds the explicit precondition `hα_nz : ∀ v ∈ α, v ≠ 0` to `Ideal.exists_isIndependent_reflTransGen_orthogonalPrec` (and to `Ideal.exists_orthogonalPrec_isNonDecreasing_of_not_isIndependent`). As proved in `Ideal.not_exists_isIndependent_reflTransGen_int_zero`, the singleton list `[(0 : ℤ)]` is `IsNonDecreasing` yet has no `OrthogonalPrec`-successors (since `(0 : ℤ)^⊥ = ⊤`) and is not `IsIndependent`. Thus `hα_nz` makes explicit an implicit nonzero-entry assumption in the source paper without weakening the intended statement.
- **Nontriviality assumption in Lemma 3 (`Ideal.buildAvoidingElem`, `Ideal.exists_mem_ne_zero_mul_ne_zero_of_isIndependent`)**:
  The formalization makes explicit the constructive nontriviality assumption `[Nontrivial R]` alongside the ambient `IsRegularIdeal I` hypothesis from the sentence immediately preceding Lemma 3. In the zero ring `ZMod 1`, the unit ideal `⊤ : Ideal (ZMod 1)` is vacuously regular (`IsRegularIdeal ⊤`) while containing no nonzero element `a ≠ 0`. In the main constructive algorithm and theorem (`Ideal.regularElementConstructive` and `Ideal.exists_isRegular_mem_of_span_constructive`), the subsingleton ring case `(1 : R) = 0` is handled separately by returning `0`.

## Source & Attribution

- **Title**: *The Regular Element Property in Constructive Mathematics*
- **Author**: Thierry Coquand (Computer Science Department, University of Gothenburg)
- **Copyright**: Copyright © 2024 Thierry Coquand (retained by the author under CC BY 4.0; no separate copyright line appears in `main.tex`)
- **Source**: [arXiv:2401.15671v1](https://arxiv.org/abs/2401.15671v1) (`arXiv math.AC`, publication date `2024-01-28`; compiled TeX staged at `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided without warranties, as set forth in Section 5 of CC BY 4.0 (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2401.15671.lean`, `Papers/arxiv-2401.15671/*.lean`), and `README.md` constitute an AI-generated formalization adapted from the source preprint, translating its definitions, statements, and proofs into Lean 4. No endorsement by or affiliation with the original author is implied.

## Scope & Foundations

- **Root umbrella**: `Papers/arxiv-2401.15671.lean` (`Papers.arxiv_2401_15671`)
- **Imported libraries**: `Mathlib`, `TauCeti.RingTheory.Coherent.Basic`, and `PaperLib.RingTheory.Coherent.Descent`
- **Axiom & Completeness Status**: Formalizes all mathematical statements and proofs in Sections 1–2 of `main.tex` (up to `\end{document}`) with `0` `sorry`s under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`). No open-conjecture hypotheses or external axiomatized pillars are assumed. Note that in Lean's type-theoretic foundation `Submodule.FG` lives in `Prop`, so `Ideal.regularElementConstructive` extracts finite ideal generators via `Classical.choice`, whereas `Ideal.buildAvoidingElem` is computable and the Section 2 proofs (`Constructive.lean`) rely directly on `Ring.IsStronglyDiscrete` decidability and `Relation.ForwardWF` / `Acc` open induction without importing the classical Zorn/prime-ideal argument of Section 1 (`ClassicalProof.lean`).

## Mathematical Overview

1. **Core Definitions, Orderings & Strongly Discrete Rings (`Defs.lean`)**:
   - Defines forward accessibility and forward well-foundedness (`Relation.ForwardAcc`, `Relation.ForwardWF`), orthogonal ideals $v^\perp$ (`Ideal.orthogonalIdeal := Submodule.torsionBy R R v`) and their finite-generation properties over coherent rings (`TauCeti.IsCoherentRing`), maximal orthogonal ideals (`Ideal.IsMaximalOrthogonalIdeal`), independent and non-decreasing lists (`Ideal.IsIndependentIdeals`, `Ideal.IsIndependent`, `Ideal.IsNonDecreasing`), and regular ideals (`Ideal.IsRegularIdeal`, characterized as `I.annihilator = ⊥`).
   - Defines the prefix-improvement relation $\prec$ (`Ideal.OrthogonalPrec`) and lexicographic ordering $<$ (`Ideal.OrthogonalLexLt`), proving equivalence between inductive and 1-indexed formulations and transitivity/prefix compatibility.
   - Introduces `Ring.IsStronglyDiscrete` (decidable membership in finitely generated ideals, yielding constructive equality and decidable ideal inclusion) with concrete instances for fields, `ℤ`, `ZMod n`, and binary products `R × S`, verifying simultaneous inhabitation of coherence, strong discreteness, and ascending-chain well-foundedness on `ℤ × ZMod 6`, `ℤ × ℤ`, `ℤ × ZMod 4`, and `ℚ × ℚ × ℚ`.

2. **Section 1 — Classical Proof (`ClassicalProof.lean`)**:
   - Proves that pairwise incomparable prime ideals are independent (`Ideal.isIndependentIdeals_of_pairwise_not_le_of_isPrime`), that every maximal orthogonal ideal is prime (`Ideal.IsMaximalOrthogonalIdeal.isPrime`), and that distinct maximal orthogonal ideals are incomparable and independent.
   - Proves span containment of orthogonal intersections (`Ideal.iInf_orthogonalIdeal_le_of_mem_span`, `Ideal.not_isIndependent_snoc_of_mem_span`), existence and finiteness of maximal orthogonal ideals in any Noetherian commutative ring (`Ideal.exists_isMaximalOrthogonalIdeal_ge`, `Ideal.finite_isMaximalOrthogonalIdeal`), and extraction of splitting elements $u_k$ (`Ideal.exists_all_maximalOrthogonal_splitting`).
   - Deduces Kaplansky's Regular Element Property (`Ideal.exists_isRegular_mem_of_isNoetherianRing_of_span`, `Ideal.exists_isRegular_mem_of_isNoetherianRing`, and `Ideal.isRegularIdeal_iff_exists_isRegular_mem_of_isNoetherianRing`) alongside concrete witnesses on `ℤ × ℤ`, `ℤ × ZMod 6`, and `ZMod 4`.

3. **Section 2 — Constructive Algorithm & Open Induction (`Constructive.lean`)**:
   - Proves Lemma 1 (`wf1`, `Ideal.forwardWF_orthogonalPrec`) by nested induction on $v^\perp$ and list length, and proves its independent-list corollary (`Ideal.exists_isIndependent_reflTransGen_orthogonalPrec`) constructively via minimal dependent-index subsets and `Ring.IsStronglyDiscrete` decidability.
   - Proves Lemma 2 (`wf2`, `Ideal.forwardWF_orthogonalLexLt_independent`) via point-free open induction on the subtree $M$, matching the paper's `ID₂`-style induction on $\alpha \to \alpha v$ and $v^\perp$.
   - Formalizes Lemma 3 (`ind`, `Ideal.buildAvoidingElem` and `Ideal.exists_mem_ne_zero_mul_ne_zero_of_isIndependent`), the recursive regular-element algorithm (`Ideal.regularElementConstructive`), and the constructive Regular Element Property (`Ideal.exists_isRegular_mem_of_span_constructive`, `Ideal.exists_isRegular_mem_of_fg_constructive`), accompanied by intended-domain witnesses on `ℤ × ℤ`, `ℤ × ZMod 6`, `ℤ × ZMod 4`, and `ℚ × ℚ × ℚ`.

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, incomparable primes & maximal orthogonal ideals (lines 279–291) | `Defs.lean`, `ClassicalProof.lean` | `Ideal.orthogonalIdeal`, `Ideal.IsMaximalOrthogonalIdeal`, `Ideal.isIndependentIdeals_of_pairwise_not_le_of_isPrime`, `Ideal.IsMaximalOrthogonalIdeal.isPrime`, `Ideal.isIndependentIdeals_of_isMaximalOrthogonalIdeal` |
| Sec. 1, finiteness & splitting elements (lines 293–298) | `ClassicalProof.lean` | `Ideal.iInf_orthogonalIdeal_le_of_mem_span`, `Ideal.not_isIndependent_snoc_of_mem_span`, `Ideal.exists_isMaximalOrthogonalIdeal_ge`, `Ideal.finite_isMaximalOrthogonalIdeal`, `Ideal.exists_all_maximalOrthogonal_splitting` |
| Sec. 1, Regular Element Property (lines 302–305) | `ClassicalProof.lean` | `Ideal.exists_isRegular_mem_of_isNoetherianRing_of_span`, `Ideal.exists_isRegular_mem_of_isNoetherianRing`, `Ideal.isRegularIdeal_iff_exists_isRegular_mem_of_isNoetherianRing` |
| Sec. 2, $S$-accessibility, coherence, strong discreteness, $\prec$, independence (lines 317–337) | `Defs.lean` | `Relation.ForwardAcc`, `Relation.ForwardWF`, `Ideal.orthogonalIdeal_fg`, `Ideal.OrthogonalPrec`, `Ideal.IsIndependent`, `Ideal.IsNonDecreasing`, `Ring.IsStronglyDiscrete` |
| Sec. 2, Lemma 1 (`wf1`) & Corollary (lines 341–358) | `Constructive.lean` | `Ideal.forwardWF_orthogonalPrec`, `Ideal.exists_orthogonalPrec_isNonDecreasing_of_not_isIndependent`, `Ideal.exists_isIndependent_reflTransGen_orthogonalPrec`, `Ideal.not_exists_isIndependent_reflTransGen_int_zero` |
| Sec. 2, lexicographic $<$ & Lemma 2 (`wf2`) (lines 360–412) | `Defs.lean`, `Constructive.lean` | `Ideal.OrthogonalLexLt`, `Ideal.forwardWF_orthogonalLexLt_independent` |
| Sec. 2, Lemma 3 (`ind`) (lines 415–421) | `Constructive.lean` | `Ideal.buildAvoidingElem`, `Ideal.exists_mem_ne_zero_mul_ne_zero_of_isIndependent` |
| Sec. 2, Constructive algorithm & theorem (lines 425–436) | `Constructive.lean` | `Ideal.regularElementConstructive`, `Ideal.exists_isRegular_mem_of_span_constructive`, `Ideal.exists_isRegular_mem_of_fg_constructive` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| [`Papers/arxiv-2401.15671/Defs.lean`](Papers/arxiv_2401_15671/Defs.lean) | 1,115 |
| [`Papers/arxiv-2401.15671/ClassicalProof.lean`](Papers/arxiv_2401_15671/ClassicalProof.lean) | 500 |
| [`Papers/arxiv-2401.15671/Constructive.lean`](Papers/arxiv_2401_15671/Constructive.lean) | 1,092 |
| [`Papers/arxiv-2401.15671.lean`](Papers/arxiv_2401_15671/) | 69 |
| **Total (`Papers/arxiv-2401.15671*`)** | **2,776** |
