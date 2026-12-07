# d-Operators in Banach Lattices

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *d-Operators in Banach Lattices* (`arXiv:2401.08792`) by Eduard Emelyanov, Nazife Erkurşun-Özcan, and Svetlana Gorokhova.

## Formalization Notes

The following discrepancies were identified in `main.tex` (`arXiv:2401.08792`, revision `2024-09-27`) during formalization:

1. **Section 2.1 (AM-spaces with a strong order unit, `main.tex` lines 220–221)**
   - **Source statement**: The text states that if $E$ is lattice isomorphic to an $\mathrm{AM}$-space with a strong order unit, then $\mathrm{d\text{-}o}(E, F) = \mathrm{L}(E, F)$ for every Banach lattice $F$.
   - **Note**: While every bounded subset of $E$ is order bounded (`isOrderBoundedSet_of_isBounded_of_strongOrderUnit` in `Papers/arxiv_2401_08792/Characterizations.lean`), an arbitrary bounded linear operator $T : E \to F$ into a Banach lattice $F$ lacking a strong order unit need not map order-bounded (or disjoint bounded) subsets of $E$ into order-bounded subsets of $F$.
   - **Formal counterexample and repair**: Taking $E = c$ (`SequenceSpace.ConvergentSeq ℝ`, an $\mathrm{AM}$-space with strong order unit `SequenceSpace.cConstOne ℝ`), $F = c_0$ (`C₀(ℕ, ℝ)`), and the continuous projection $T : c \to c_0$, $(Tx)_k = x_k - \lim_{n \to \infty} x_n$ (`SequenceSpace.cToC0CLM ℝ`), the disjoint bounded family $(e_k)_{k \in \mathbb{N}}$ in $c$ maps to $(e_k)_{k \in \mathbb{N}}$ in $c_0$, which is not order bounded in $c_0$ (`not_isDOrderBounded_cToC0CLM` in `Papers/arxiv_2401_08792/SequenceExamples.lean`). The equality $\mathrm{d\text{-}o}(E, F) = \mathrm{L}(E, F)$ holds whenever $F$ also admits a strong order unit (`isDOrderBounded_of_strongOrderUnit_codomain` in `Papers/arxiv_2401_08792/Characterizations.lean`), and every positive operator $T \in \mathrm{L}_+(E, F)$ from a normed Riesz space with a strong order unit is $\mathrm{d}$-order bounded (`isDOrderBounded_of_strongOrderUnit_of_pos`).

2. **Section 2.2, Example 1 (`main.tex` line 251)**
   - **Source statement**: For $1 \le p < \infty$, the natural embedding $T : L^\infty[0, 1] \to L^p[0, 1]$, and distinct Rademacher functions $r_n, r_m$ ($n \ne m$) on $[0, 1]$, the text writes $\|T(r_n^+) - T(r_m^+)\|_p = 2^{-2/p}$.
   - **Note**: On $[0, 1]$, the positive parts $r_n^+, r_m^+ \in \{0, 1\}$ take distinct values on a union of dyadic intervals of total Lebesgue measure $1/2$ (rather than $1/4$) and agree elsewhere. Hence
     $$\|T(r_n^+) - T(r_m^+)\|_p = \left(\int_0^1 |r_n^+(t) - r_m^+(t)|^p \, dt\right)^{1/p} = \left(\frac{1}{2}\right)^{1/p} = 2^{-1/p}.$$
     Because $2^{-1/p} > 0$ for every $1 \le p < \infty$, the sequence $(T(r_n^+))_{n \in \mathbb{N}}$ still has no $L^p$-convergent subsequence, so the non-compactness of $T$ remains valid.
   - **Formalization**: `norm_lpInftyToLp_rademacherPos_sub` in `Papers/arxiv_2401_08792/FunctionExamples.lean` establishes $\|T(r_m^+) - T(r_n^+)\|_p = 2^{-1/p}$ for all $1 \le p < \infty$ and $m \ne n$, and `not_isCompactOperator_lpInftyToLp` deduces that $T$ is not compact.

## Source & Attribution

- **Title**: *d-Operators in Banach Lattices*
- **Author(s)**: Eduard Emelyanov, Nazife Erkurşun-Özcan, Svetlana Gorokhova
- **Copyright**: Copyright © 2024 Eduard Emelyanov, Nazife Erkurşun-Özcan, Svetlana Gorokhova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.08792 (`arXiv:2401.08792v4`); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, lemmas, theorems, corollaries, remarks, and examples in `main.tex` (`arXiv:2401.08792`, revision `2024-09-27`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Two minor statement discrepancies in the source preprint (in Section 2.1 on $\mathrm{AM}$-spaces with a strong order unit and in Section 2.2 Example 1 on the $L^p$ distance between positive parts of Rademacher functions) are documented with formal counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

- [`Papers.arxiv_2401_08792`](Papers/arxiv_2401_08792/): Top-level umbrella re-exporting all modules in the formalization.
- [`Papers.arxiv_2401_08792.Defs`](Papers/arxiv_2401_08792/Defs.lean): Pairwise disjoint sets (`IsPairwiseDisjoint`, `IsDisjointBounded`, `IsDisjointSeq`), uniform convergence (`TendstoUniformlyZeroOn`), (almost) limited and (almost) Dunford–Pettis sets (Definition 1), symmetric closed convex hull stability, bidual transfer, and reflexive characterizations.
- [`Papers.arxiv_2401_08792.EnvelopingNorm`](Papers/arxiv_2401_08792/EnvelopingNorm.lean): Enveloping space (`EnvelopingSpace`), enveloping norm (`envelopingNorm`), and Banach completeness of regular operator spans (Proposition 1).
- [`Papers.arxiv_2401_08792.GrothendieckLemma`](Papers/arxiv_2401_08792/GrothendieckLemma.lean): Coincidence of limited and relatively compact sets in separable Banach spaces and Grothendieck's approximation lemma (Lemma 1).
- [`Papers.arxiv_2401_08792.KreinTheorem`](Papers/arxiv_2401_08792/KreinTheorem.lean): Operations on relatively weakly compact sets and Krein's theorem on closed convex hulls (`isCompact_closure_toWeakSpace_convexHull`, `isCompact_closure_toWeakSpace_convexHull_symm`).
- [`Papers.arxiv_2401_08792.ClassicalOperators`](Papers/arxiv_2401_08792/ClassicalOperators.lean): Classical (almost) limited and (almost) Andrews operators (Definition 2) and adjoint/reflexive characterizations (Remark 1(a)–(b)).
- [`Papers.arxiv_2401_08792.Characterizations`](Papers/arxiv_2401_08792/Characterizations.lean): `d`-order bounded, `d`-semi-compact, `d`-compact, `d`-weakly compact, `d`-limited, and `d`-Andrews operators (Definitions 3–7), finite-dimensionality criterion (`isDCompact_id_iff_finiteDimensional`), M-weakly compact implication, and 4-way sequential/countable equivalences (Propositions 2, 4, 5).
- [`Papers.arxiv_2401_08792.ClosednessAndDuality`](Papers/arxiv_2401_08792/ClosednessAndDuality.lean): 4-way equivalence for `d`-weakly compact operators (Proposition 3), operator-norm closedness and enveloping Banach spaces (Theorems 1 & 4 and Corollaries 1 & 2), KB-space dual characterization (Theorem 2), and KB-dual domination (Theorem 3).
- [`Papers.arxiv_2401_08792.AlmostDomination`](Papers/arxiv_2401_08792/AlmostDomination.lean): Dual sequential lattice continuity (`HasSeqWeakStarContinuousLatticeOps`, `HasSeqWeakContinuousLatticeOps`), property `(d)` (`HasPropertyD`), and domination theorems for `d`-limited, `d`-Andrews, `d`-almost limited, and `d`-almost Andrews operators (Theorems 5, 6, 7).
- [`Papers.arxiv_2401_08792.SequenceExamples`](Papers/arxiv_2401_08792/SequenceExamples.lean): Pointwise Banach lattice structure on `ConvergentSeq ℝ` (`c`), Phillips's lemma (`phillips_lemma`), Schur's property of `ℓ¹`, `I_{c₀}` (Remark 1(c) and Section 2.5), `ℓ_ω^∞(Γ)` for uncountable `Γ` (`CountablySupportedBoundedFun`), and the Section 2.1 AM-space remark counterexample (`not_isDOrderBounded_cToC0CLM`).
- [`Papers.arxiv_2401_08792.SequenceOperatorExamples`](Papers/arxiv_2401_08792/SequenceOperatorExamples.lean): Sequence-space operator examples and domination counterexamples (`c₀ → ℓ^∞`, `I_{ℓ²}`, `S, T : ℓ¹ → c`, and failure of property `(d)` on `c`; Examples 4, 5, 7, 8).
- [`Papers.arxiv_2401_08792.FunctionExamples`](Papers/arxiv_2401_08792/FunctionExamples.lean): Rademacher functions on `[0, 1]`, function-space examples (`L^∞[0, 1] → L^p[0, 1]` and `C[0, 1] → c`; Examples 1, 2, 3, 6), and the Example 1 Rademacher $L^p$ distance calculation (`norm_lpInftyToLp_rademacherPos_sub`).
