# Completeness of Finitely Weighted Kleene Algebra With Tests (`arXiv:2407.07570`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Igor Sedlár, *Completeness of Finitely Weighted Kleene Algebra With Tests*
(`arXiv:2407.07570`; published in *Logic, Language, Information, and Computation (WoLLIC 2024)*,
LNCS 14672, pp. 210–224, Springer, 2024).

Every compiled definition, lemma, theorem, corollary, claim, and example in
`main.tex` is formalized in `namespace Papers.arxiv_2407_07570`
and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), including
a full self-contained proof of Ésik and Kuich's (2001) completeness theorem for finitely weighted
Kleene algebras (`thm:EK`) and two repairs documented with compiling counterexamples in
[Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Completeness of Finitely Weighted Kleene Algebra With Tests*
- **Author(s)**: Igor Sedlár
- **Copyright**: Copyright © 2024 Igor Sedlár (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.07570 (`arXiv:2407.07570v1`); DOI: https://doi.org/10.1007/978-3-031-62687-6_14
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2407_07570.lean` | Root umbrella re-exporting all submodules |
| `Papers/arxiv_2407_07570/Semiring.lean` | `CopoSemiring`, `CopiSemiring`, `copoStar`, `finSup`, Section 2 examples (`BoolSemiring`, `FinTropical`, `FinLukasiewicz`, `TruncThree`, `IdemThree`) |
| `Papers/arxiv_2407_07570/KleeneSAlgebra.lean` | `KleeneSAlgebra`, `KleeneSAlgebraWithTests`, `KAExp`, `TestExp`, `KATExp`, `KAValid`, `KATValid`, BNF translation, Examples 3–4 |
| `Papers/arxiv_2407_07570/FormalPowerSeries.lean` | `FPS`, `RationalSeries`, `stdLang`, `stdLangRat`, `truncThree_counterexample_non_idem` |
| `Papers/arxiv_2407_07570/MatrixKleene.lean` | `KMatrix` Kleene algebra and Kleene `S`-algebra instances with block-matrix star laws |
| `Papers/arxiv_2407_07570/WeightedAutomata.lean` | Unconditional proof of Ésik–Kuich completeness (`thm:EK`, `coro:EK`) via weighted automata, determinization, minimization, and Kozen bisimulation |
| `Papers/arxiv_2407_07570/GuardedStrings.lean` | `Atom`, Boolean partitions of unity, `GuardedString`, partial fusion product `⋄`, word injectivity |
| `Papers/arxiv_2407_07570/GuardedSeries.lean` | `GuardedSeries`, `RationalGuardedSeries`, Lemma 1 (`lem:Lan-sound`), `stdGuardedLang`, `liftGuarded` |
| `Papers/arxiv_2407_07570/GuardedSums.lean` | `GuardedExpr`, `GuardedSum`, repaired guarded-sum operations, Lemma 4 (`lem:guardedsums`), `idemThree_star_counterexample` |
| `Papers/arxiv_2407_07570/ProperGuardedSums.lean` | Definition 11 (`IsProper`) and Lemma 5 (`lem:proper`) |
| `Papers/arxiv_2407_07570/LanguageCompleteness.lean` | Definition 9 (`hat`), Lemma 2 (`lem:hat`), Theorem 2 (`thm:Lan`), Corollary 2 (`coro:Lan`), uncoalesced Definition 8 counterexamples |
| `Papers/arxiv_2407_07570/RelationalCompleteness.lean` | `Mat`, Lemma 3 (`lem:Rel`), Definition 10 (`WeightedTransitionSystem`), Cayley claims, Theorem 3 (`thm:Rel`), non-vacuity witnesses |

## Main Results

All declarations live in `namespace Papers.arxiv_2407_07570`.

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Section 2 (`main.tex:100`, copo-/copi-semirings) | `CopoSemiring`, `CopiSemiring`, `copoStar`, `CopiSemiring.add_idem` |
| Example 1 (`main.tex:104-106`, Boolean semiring) | `BoolSemiring` |
| Example 2 (`main.tex:124-126`, finite tropical & Łukasiewicz semirings, nilpotency) | `FinTropical`, `FinTropical.nilpotent`, `FinLukasiewicz`, `FinLukasiewicz.nilpotent` |
| Definition 1 (`main.tex:144-150`, Kleene `S`-algebra) | `KleeneSAlgebra`, `embedScalar_copoStar`, `one_sact_star_eq` |
| Definition 2 (`main.tex:158-161`, `(Σ, S)`-expressions) | `KAExp`, `evalKA`, `KAValid` |
| Theorem 1 (`thm:EK`, `main.tex:165-167`, Ésik–Kuich completeness) | `esik_kuich_completeness`, `esik_kuich_completeness_of_copi` |
| Corollary 1 (`coro:EK`, `main.tex:171-173`, `KA(S)` language completeness) | `esik_kuich_stdLang_completeness`, `esik_kuich_stdLang_completeness_of_copi` |
| Definition 3 (`main.tex:182-184`, Kleene `S`-algebra with tests) | `KleeneSAlgebraWithTests`, `testBooleanAlgebra`, `KleeneSAlgebra.toWithTests` |
| Definition 4 (`main.tex:187-192`, `Φ`-tests and `(Σ, Φ, S)`-expressions) | `TestExp`, `KATExp`, `evalTest`, `evalKAT`, `KATValid` |
| Example 3 (`main.tex:210-217`, Ski Rental Problem) | `wpSkip`, `wpIte`, `wpWhile`, `skiRentalExp`, `evalKAT_skiRentalExp` |
| Example 4 (`main.tex:219-221`, probabilistic choice) | `probChoiceExp`, `evalKA_probChoiceExp` |
| Section 4.1 (`main.tex:230-245`, atoms & guarded strings) | `Atom`, `GuardedString`, `GuardedString.fusion`, `GuardedString.toWord_injective` |
| Definition 5 (`main.tex:246-257`, guarded formal power series) | `GuardedSeries`, `RationalGuardedSeries` |
| Lemma 1 (`lem:Lan-sound`, `main.tex:262-264`, soundness of `S^{rat}⟨⟨Σ_Φ*⟩⟩`) | `GuardedSeries.kleeneSAlgebraWithTestsOfIdem`, `RationalGuardedSeries.kleeneSAlgebraWithTestsOfIdem`, `RationalGuardedSeries.instKleeneSAlgebraWithTestsOfCopi` |
| Definition 6 (`main.tex:267-286`, standard guarded language `𝒢`) | `stdGuardedLang`, `stdGuardedLangRat`, `RationalGuardedSeriesValid` |
| Definition 7 (`def:guarded-sum`, `main.tex:299-313`, guarded expressions & sums) | `GuardedExpr`, `GuardedSum`, `GuardedExpr.fusion` |
| Definition 8 (`def:guarded-sum-operations`, `main.tex:315-335`, guarded-sum operations) | `gOne`, `gZero`, `gAdd`, `gMul`, `gSact`, `gStarSingle`, `coalescedLoopExpr`, `gStar` |
| Definition 9 (`def:hat`, `main.tex:338-353`, translation `ê`) | `hatBNF`, `hat` |
| Lemma 2 (`lem:hat`, `main.tex:355-362`, soundness & properness of `ê`) | `evalKAT_hat_eq`, `hat_katValid`, `hat_stdLang_eq_liftGuarded_stdGuardedLang`, `hat_stdLang_eq_stdGuardedLang` |
| Theorem 2 (`thm:Lan`, `main.tex:367-370`, language completeness for `KAT(S)`) | `language_completeness` |
| Corollary 2 (`coro:Lan`, `main.tex:390-393`, `𝒢`-completeness for `KAT(S)`) | `evalKAT_eq_of_stdGuardedLang_eq`, `stdGuardedLang_completeness` |
| Definition 10 (`main.tex:402-406`, `S`-transition system) | `Mat`, `WeightedTransitionSystem`, `WeightedTransitionSystem.eval` |
| Lemma 3 (`lem:Rel`, `main.tex:418-420`, soundness of `Mat(Q, S)`) | `Mat.kleeneSAlgebraWithTestsOfIdem`, `Mat.instKleeneSAlgebraWithTestsOfCopi` |
| Theorem 3 (`thm:Rel`, `main.tex:426-429`, relational completeness for `KAT(S)`) | `relational_completeness` |
| Claim (`main.tex:438-440`, Cayley homomorphism) | `cay`, `cay_injective`, `cayleySystem`, `cay_stdGuardedLang_eq_cayleySystem_eval` |
| Lemma 4 (`lem:guardedsums`, `main.tex:589-598`, `KAT(S)`-equivalence of guarded-sum ops) | `guardedSum_eval_gOne`, `guardedSum_eval_gZero`, `guardedSum_eval_gAdd`, `guardedSum_eval_gSact`, `guardedSum_eval_gMul`, `guardedSum_eval_gStarSingle`, `guardedSum_eval_gStar` |
| Definition 11 (`main.tex:647-649`, proper guarded expressions & sums) | `GuardedExpr.IsProper`, `GuardedSum.IsProper`, `GuardedSum.IsProper.stdLang_eq` |
| Lemma 5 (`lem:proper`, `main.tex:651-653`, closure of proper guarded sums) | `isProper_gOne`, `isProper_gZero`, `isProper_gAdd`, `isProper_gSact`, `isProper_gMul`, `isProper_gStarSingle`, `isProper_coalescedLoopExpr`, `isProper_gStar` |
| Appendix A.2 Claim (`main.tex:689-691`, `n`-step path weights) | `Mat.pathWeight`, `Mat.powMat_entry_eq_finSup_pathWeight`, `stdGuardedLang_pow_eq_finSup_pathWeight` |

## Formalization Notes

1. **Additive idempotence in Theorem 1, Corollary 1, Lemma 1, and Lemma 3 (`main.tex:137, 165, 172, 260, 418`, `arXiv:2407.07570`)**:
   In `main.tex:135-150` (Definition 1), Kleene `S`-algebras are defined on top of additively
   idempotent Kleene algebras (`x + x = x`), so every model of `KA(S)` satisfies `1 + 1 ≈ 1`.
   However, a general finite copo-semiring `S` need not be additively idempotent. For instance,
   the 3-element truncated semiring `TruncThree` (`{0, 1, 2}` with truncated addition and
   multiplication) is a finite copo-semiring satisfying `1 + 1 ≠ 1`
   (`Papers.arxiv_2407_07570.TruncThree.one_add_one_ne_one`), so neither `FPS Unit TruncThree`
   nor `Mat Unit TruncThree` is additively idempotent, as verified by the compiling counterexamples
   `Papers.arxiv_2407_07570.truncThree_counterexample_non_idem` and
   `Papers.arxiv_2407_07570.truncThree_mat_counterexample_non_idem`. (In Ésik and Kuich (2001),
   Park `S`-semialgebras do not impose `x + x = x` unless `S` itself is idempotent.) Adding the
   sharp hypothesis `hidem : ∀ a : S, a + a = a` repairs Theorem 1 (`thm:EK`), Corollary 1
   (`coro:EK`), Lemma 1 (`lem:Lan-sound`), and Lemma 3 (`lem:Rel`). For the paper's main KAT
   completeness theorems (Theorems 2 and 3 and Corollary 2), `S` is a finite copi-semiring, where
   integrality (`a ≤ 1`) automatically implies additive idempotence (`CopiSemiring.add_idem`), so
   no extra hypothesis is needed on Theorems 2 and 3 or Corollary 2.

2. **Coalesced loop expression in Definition 8 (`main.tex:332`, `arXiv:2407.07570`)**:
   In the inductive clause for `(e + g)^{[*]}` of Definition 8 (`def:guarded-sum-operations`,
   `main.tex:332`), the paper defines
   `f = (head(g) · body(g) · e^{[*]} · head(g)) ⊙ weight(g)` by syntactic concatenation. Because
   `body(g)` ends with `tail(g)` while `e^{[*]}` begins with an atom (and ends with an atom
   preceding the trailing `head(g)`), raw concatenation produces adjacent atoms in `ℒ(f)` and in
   `ℒ((e + g)^{[*]})`, yielding non-guarded strings in the regular language interpretation `ℒ`
   that do not belong to `𝒢`. On the Boolean copi-semiring `BoolSemiring` with `α = Unit` and
   `Φ = Bool`, the compiling counterexamples
   `Papers.arxiv_2407_07570.literal_gStar_not_proper` and
   `Papers.arxiv_2407_07570.literal_hat_not_proper` show that this literal definition fails
   Lemma 5 (`lem:proper`, `main.tex:651-653`) and Lemma 2(2) (`lem:hat-2`, `main.tex:359`).
   Repairing the inductive step by forming the guarded-sum product `[g] [·] e^{[*]} [·] [head(g) ⊙ 1]`
   and coalescing its extended summands into a single guarded expression `coalescedLoopExpr` (while
   handling `0 ⊙ 1` and `G ⊙ s` directly) restores Lemma 4 (`lem:guardedsums`), Lemma 5
   (`lem:proper`), Lemma 2 (`lem:hat`), and therefore Theorem 2, Corollary 2, and Theorem 3 for all
   finite copi-semirings `S` and all finite alphabets `α, Φ`.

3. **Sharpness of integrality (`main.tex:606`, `arXiv:2407.07570`)**:
   In Appendix A.1 (`main.tex:606`), Sedlár remarks that integrality (`s ≤ 1`) appears necessary for
   `(G ⊙ s)∗ ≡ 1` in Lemma 4.5. The compiling witness
   `Papers.arxiv_2407_07570.idemThree_star_counterexample` on the 3-element idempotent
   non-integral copo-semiring `IdemThree` (`Papers.arxiv_2407_07570.IdemThree.not_top_le_one`)
   confirms this sharpness: `(1 ⊙ top)∗ ≠ 1` in `FPS Unit IdemThree`.

4. **Notation clarifications (`main.tex:405, 407, 416, 675`, `arXiv:2407.07570`)**:
   Following `main.tex:407, 416`, `WeightedTransitionSystem.sat` represents `{0, 1}`-valued
   diagonal test matrices (via `Φ → Q → Bool` embedded into `Mat.diagTest`), with complementation
   on the diagonal (`Mat.testCompl`). In Appendix A.2 (`main.tex:675`), the condition written
   `w = v ⋄ u` is a minor typographical swap for `v = w ⋄ u` (matching `main.tex:434, 677`).

## Non-Vacuity Witnesses

Non-degenerate intended-domain witnesses in `Papers/arxiv_2407_07570/RelationalCompleteness.lean`
verify joint satisfiability of the hypotheses of all main theorems on concrete multi-element finite
copi-semirings (beyond the Boolean semiring):

- `Papers.arxiv_2407_07570.witness_esik_kuich_finLukasiewicz`: witnesses Theorem 1 (`thm:EK`) and
  Corollary 1 (`coro:EK`) on the 3-element finite Łukasiewicz copi-semiring `FinLukasiewicz 2`
  (which has genuine zero divisors, `1/2 * 1/2 = 0`).
- `Papers.arxiv_2407_07570.witness_language_and_relational_finTropical`: witnesses Theorem 2
  (`thm:Lan`), Corollary 2 (`coro:Lan`), and Theorem 3 (`thm:Rel`) on the 3-element finite tropical
  copi-semiring `FinTropical 2` with a concrete non-trivial valid KAT identity and a concrete
  invalid KAT equation separated by `stdGuardedLang` and by a `WeightedTransitionSystem`.
- `Papers.arxiv_2407_07570.witness_skiRental_nontrivial`: witnesses Example 3 (`skiRentalExp`) on
  `FinTropical 2`, confirming non-zero evaluation on the 0-day empty-loop atom
  `GuardedString.ofAtom G₀`.
