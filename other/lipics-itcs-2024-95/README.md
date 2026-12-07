# Stretching Demi-Bits and Nondeterministic-Secure Pseudorandomness

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.ITCS.2024.95`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Iddo Tzameret and Lu-Ming Zhang, *"Stretching Demi-Bits and Nondeterministic-Secure Pseudorandomness"* (LIPIcs ITCS 2024, Article 95, `doi:10.4230/LIPIcs.ITCS.2024.95`).

All proofs compile with zero `sorry` under standard Lean axioms on top of canonical `Mathlib` and `Cslib` / `CslibFrontier` Boolean circuit, complexity class, proof system, GGM, and time-bounded Kolmogorov complexity carriers. All declarations live strictly inside `namespace Papers.lipics_itcs_2024_95`.

## Source & Attribution

- **Title**: *Stretching Demi-Bits and Nondeterministic-Secure Pseudorandomness*
- **Author(s)**: Iddo Tzameret, Lu-Ming Zhang
- **Copyright**: Copyright © Iddo Tzameret, Lu-Ming Zhang (retained under CC BY 4.0).
- **Source**: `lipics-itcs-2024-95`; DOI: https://doi.org/10.4230/LIPIcs.ITCS.2024.95; LIPIcs ITCS 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- [`Papers/lipics_itcs_2024_95/Defs.lean`](Papers/lipics_itcs_2024_95/Defs.lean) — Uniform probability and averaging lemmas, nondeterministic circuits (`NondetCircuit`), natural properties (`IsNaturalProperty`, `IsUsefulAgainst`), `P/poly` and uniform polynomial-time generators (`PolyCircuitGenerator`, `IsUniformPolyTimeGenerator`), standard/super-/demi-hardness (`stdHardness`, `superHardness`, `demiHardness`), super-bits and demi-bits (`IsSuperBit`, `IsDemiBit`, `IsSuperPolyDemiBit`, `IsIOSuperBit`, `IsIODemiBit`), Conjectures 14, 17, 21, `superHardness_le_demiHardness`, `IsSuperBit.isDemiBit`, and `nonvacuity_polyCircuitGenerator`.
- [`Papers/lipics_itcs_2024_95/IOLemma.lean`](Papers/lipics_itcs_2024_95/IOLemma.lean) — Section 3.6 prefix-padding construction (`ioToEverywhere`) and Lemma 23 for both super-bits (`lemma23_superBit`, `lemma23_exists_superBit`) and demi-bits (`lemma23_demiBit`, `lemma23_exists_demiBit`), plus `nonvacuity_ioToEverywhere`.
- [`Papers/lipics_itcs_2024_95/DemiBitStretch.lean`](Papers/lipics_itcs_2024_95/DemiBitStretch.lean) — Section 4 Demi-Bit Stretching Algorithm 24 (`stretchBlockCount`, `demiStretchEvalGen`, `demiStretchEval`, `demiStretch`), the finite-length nondeterministic hybrid reduction (`breaksDemi_of_breaksDemi_demiStretchEval`), Theorem 25 (`theorem25_demiBitStretch`), and its super-polynomial analogue (`isSuperPolyDemiBit_demiStretchEval`).
- [`Papers/lipics_itcs_2024_95/SuperBitBarrier.lean`](Papers/lipics_itcs_2024_95/SuperBitBarrier.lean) — Section 3.2 randomized and oracle circuits (`RandomizedCircuit`, `OracleCircuit`), `NtildePQPoly`, iterated super-bit length-doubling (`superBitDouble`), GGM nondeterministic hybrid security, and Rudich's natural-proof barrier (Theorems 5 and 18: `theorem5_rudich_barrier`, `theorem18_rudich_barrier`).
- [`Papers/lipics_itcs_2024_95/ProofComplexityGen.lean`](Papers/lipics_itcs_2024_95/ProofComplexityGen.lean) — Tseitin CNF encoding of `r ∈ Im(C)` (`generatorImageCNF`, `generatorImageCNF_satisfiable_iff`, `generatorImageCNF_mem_UNSAT_iff`), the Section 2.1.3 Corollary on stretching proof complexity generators (`corollary_2_1_3_proof_complexity_generator`), and `nonvacuity_generatorImageCNF`.
- [`Papers/lipics_itcs_2024_95/NPPolyBridge.lean`](Papers/lipics_itcs_2024_95/NPPolyBridge.lean) — Equivalence between `Cslib.Complexity.NPPoly` and polynomial-size nondeterministic circuits (`mem_NPPoly_iff_isNondetCircuitLang`), hitting set generators against `NP/poly` (`IsHSGAgainstNPPoly`), Proposition 26 (`proposition26_hsg_iff_demiBit`, `proposition26_exists_hsg_iff_exists_demiBit`), and uniform polynomial-time square-root demi-bit stretching (`demiStretchHalfEval`, `demiStretchHalf_eq`, `isUniformPolyTimeGenerator_demiStretchHalf`, `isSuperPolyDemiBit_demiStretchHalf`, `isHSGAgainstNPPoly_demiStretchHalf`).
- [`Papers/lipics_itcs_2024_95/KolmogorovAvgCase.lean`](Papers/lipics_itcs_2024_95/KolmogorovAvgCase.lean) — Definition 6 (`KTimeLang`, `KPolyLang`), Definition 27 (`ZeroErrorNPPolyMachine`, `IsZeroErrorEasyLiteral`, `IsZeroErrorEasyOnAll`, `IsZeroErrorNoSideEasy`, `IsZeroErrorNoSideHard`), explicit standard-Lean-axioms counterexamples to the literal wording of Definition 27 and Theorem 28 (`counterexample_literal_def27_sparse`, `counterexample_kpoly_const_easy_literal`, `counterexample_kpoly_const_easy_onAll`, `refutation_literal_theorem28`), and the sharp repair of Theorem 28 (`theorem28_sharp_repair`, `theorem28_sharp_repair_iff_ioDemiBit`, `theorem28_sharp_repair_forall_const`).

## Paper-to-Lean Coverage

| Source item (`paper.md`) | Lean declaration (`Papers.lipics_itcs_2024_95.*`) | Module |
|---|---|---|
| Definitions 1, 2, 15, 16 (super-hardness, super-bits) | `BreaksSuper`, `superHardness`, `IsSuperBit` | `Defs.lean` |
| Definitions 3, 4, 19, 20 (demi-hardness, demi-bits) | `BreaksDemi`, `demiHardness`, `IsDemiBit`, `IsSuperPolyDemiBit` | `Defs.lean` |
| Section 1.1 / 3.5 observations (`H_nh ≤ H_dh`, super-bits ⇒ demi-bits) | `superHardness_le_demiHardness`, `IsSuperBit.isDemiBit` | `Defs.lean` |
| Theorems 5 and 18 (`[25]`, `N\tilde{P}/qpoly` barrier) | `NtildePQPoly`, `theorem5_rudich_barrier`, `theorem18_rudich_barrier` | `SuperBitBarrier.lean` |
| Definition 6 (`K^t[s]`, `K^{poly}[s]`) | `KTimeLang`, `KPolyLang` | `KolmogorovAvgCase.lean` |
| Section 2.1.3 Corollary (proof complexity generators) | `generatorImageCNF`, `corollary_2_1_3_proof_complexity_generator` | `ProofComplexityGen.lean` |
| Definitions 7, 8, 9 (randomized, nondet, oracle circuits) | `RandomizedCircuit`, `NondetCircuit`, `OracleCircuit` | `Defs.lean`, `SuperBitBarrier.lean` |
| Definitions 10–13, Conjectures 14, 17, 21 | `IsNaturalProperty`, `IsUsefulAgainst`, `PolyCircuitGenerator`, `stdHardness`, `IsStrongPRG`, `StrongPRGConjecture`, `SuperBitConjecture`, `DemiBitConjecture` | `Defs.lean` |
| Definition 22, Lemma 23 (i.o. to everywhere) | `IsIOSuperBit`, `IsIODemiBit`, `ioToEverywhere`, `lemma23_superBit`, `lemma23_demiBit` | `Defs.lean`, `IOLemma.lean` |
| Algorithm 24 & Theorem 25 (stretching demi-bits) | `demiStretch`, `breaksDemi_of_breaksDemi_demiStretchEval`, `theorem25_demiBitStretch` | `DemiBitStretch.lean` |
| Proposition 26 (`[26]`, HSG ↔ demi-bit against `NP/poly`) | `mem_NPPoly_iff_isNondetCircuitLang`, `IsHSGAgainstNPPoly`, `proposition26_hsg_iff_demiBit`, `proposition26_exists_hsg_iff_exists_demiBit` | `NPPolyBridge.lean` |
| Definition 27 & Theorem 28 (average-case `K^{poly}`) | `ZeroErrorNPPolyMachine`, `counterexample_*`, `refutation_literal_theorem28`, `theorem28_sharp_repair`, `theorem28_sharp_repair_iff_ioDemiBit`, `theorem28_sharp_repair_forall_const` | `KolmogorovAvgCase.lean` |

*Scope note on Sections 2.2–2.3*: In this ITCS 2024 extended abstract (`paper.md:230`), the unpredictability sandwich (Section 2.2, Figure 1) and super-core characterizations (Section 2.3) are presented only as informal overview statements whose formal definitions and proofs are explicitly deferred to the separate full version `[30]`. Every numbered definition, conjecture, algorithm, lemma, proposition, theorem, and corollary developed in the ITCS 2024 proceedings paper is formalized here.

## Conditional Hypotheses

The open pseudorandomness conjectures from the paper are formalized strictly as explicit `: Prop` predicates (never as kernel axioms):

- `Papers.lipics_itcs_2024_95.StrongPRGConjecture` (Conjecture 14, `paper.md:301`): existence of a strong pseudorandom generator.
- `Papers.lipics_itcs_2024_95.SuperBitConjecture` (Conjecture 17, `paper.md:327`): existence of a `1`-super-bit, taken as an explicit `: Prop` hypothesis in `Papers.lipics_itcs_2024_95.theorem5_rudich_barrier` and `Papers.lipics_itcs_2024_95.theorem18_rudich_barrier` (`paper.md:95, 331`).
- `Papers.lipics_itcs_2024_95.DemiBitConjecture` (Conjecture 21, `paper.md:352`): existence of a `1`-demi-bit (shown implied by `SuperBitConjecture` in `Papers.lipics_itcs_2024_95.superBitConjecture_imp_demiBitConjecture`).

## Formalization Notes

During formalization of Section 4.1 (`lipics-itcs-2024-95/paper.md:523–536`), three interrelated precision issues surfaced in the literal statement of Definition 27 and Theorem 28; we formalize concrete counterexamples to the literal formulations alongside the sharp repair matching the paper's intended proof:

1. **Support typo in Definition 27(vi) (`paper.md:523` vs. `530`)**: Item (vi) of Definition 27 asks that the `NP/poly` machine answer `Yes` or `No` on "at least $2^n / n^c$ of strings in $L \cap \{0,1\}^n$". For sparse Kolmogorov languages such as $L = \mathrm{K}^{\mathrm{poly}}[n - \lfloor \sqrt{n} \rfloor]$, counting short descriptions shows $|L \cap \{0,1\}^n| < 2^{n - \lfloor \sqrt{n} \rfloor + 1} < 2^n / n^c$ for all large $n$, so $L$ becomes unconditionally hard under literal Definition 27(vi) (`Papers.lipics_itcs_2024_95.counterexample_literal_def27_sparse`). By contrast, the proof of Theorem 28 (`paper.md:530, 536`) counts answers over all of $\{0,1\}^n$.
2. **`Yes`-only witness loophole for $\mathrm{K}^{\mathrm{poly}}[n - O(1)]$ (`paper.md:523, 530`)**: Even after changing $L \cap \{0,1\}^n$ to $\{0,1\}^n$ in Definition 27(vi), allowing a zero-error `NP/poly` machine to satisfy the density condition purely via `Yes` answers makes $\mathrm{K}^{\mathrm{poly}}[n - c]$ unconditionally zero-error average-case easy for every fixed constant $c \in \mathbb{N}$: an `NP` verifier can guess a description of length $\le n - c$, simulate the universal machine for a fixed polynomial time $n^r$, output `Yes` on a match (covering $2^m \ge 2^n / (n + 1)^2$ zero-padded strings from seed length $m \approx n - \log_2 n$), and output `Don't-Know` otherwise (`Papers.lipics_itcs_2024_95.counterexample_kpoly_const_easy_literal`, `Papers.lipics_itcs_2024_95.counterexample_kpoly_const_easy_onAll`). Combined with item 1, this refutes the literal equivalence of Theorem 28 under Definition 27(vi) (`Papers.lipics_itcs_2024_95.refutation_literal_theorem28`). In the proof (`paper.md:530, 536`), both directions actually use `No`-side certification (an `NP/poly` machine that never errs and answers `No` on at least $2^n / (n + 1)^c$ strings of $\{0,1\}^n$).
3. **Fixed polynomial time bound and infinitely-often regime (`paper.md:136, 529–536`)**: Definition 6 defines $\mathrm{K}^{\mathrm{poly}}[s(n)] = \bigcup_{c \in \mathbb{N}} \mathrm{K}^{n^c}[s(n)]$, whereas the $(\Longrightarrow)$ proof (`paper.md:534`) constructs a hitting set generator $H$ by running the universal machine for a single fixed polynomial time $n^k$ (which only covers $\mathrm{K}^{n^k}$, not the unbounded union $\bigcup_c \mathrm{K}^{n^c}$), and $(\Longleftarrow)$ (`paper.md:530, 532`) evaluates $\mathrm{K}^{n^r}[s(n) + O(1)]$ for fixed $r$ and notes that zero-error easiness requires density for all sufficiently large $n$ (so hardness corresponds to infinitely-often super-polynomial demi-bits / HSGs). Replacing `Yes`-or-`No` coverage by `No`-side coverage (`IsZeroErrorNoSideHard`) and quantifying over fixed polynomial time bounds $\mathrm{K}^{n^k}$ yields the sharp, unconditionally proved equivalence `Papers.lipics_itcs_2024_95.theorem28_sharp_repair` (together with its characterization via uniform polynomial-time infinitely-often super-polynomial `1`-demi-bits, `Papers.lipics_itcs_2024_95.theorem28_sharp_repair_iff_ioDemiBit`, and its universal-constant / $\mathrm{K}^{\mathrm{poly}}$-RHS corollary `Papers.lipics_itcs_2024_95.theorem28_sharp_repair_forall_const`).
