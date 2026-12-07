# Winning Strategies for the Synchronization Game on Subclasses of Finite Automata

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Henning Fernau, Carolina Haase, Stefan Hoffmann, and Mikhail Volkov, *Winning Strategies for the Synchronization Game on Subclasses of Finite Automata* (`arXiv:2409.06971v1`, DOI `10.4204/EPTCS.407.6`).

All definitions, lemmas, theorems, corollaries, examples, and supporting algebraic results in the compiled paper are formalized in `namespace Papers.arxiv_2409_06971` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms. Complete DFAs without initial or final states are modeled directly on the upstream `Cslib.FLTS` carrier (`Cslib.Foundations.Semantics.FLTS.{Basic,SyncTrace,Prod}`), using `Cslib.FLTS.mtr`, `Cslib.FLTS.IsSyncTrace`, `Cslib.FLTS.HasSyncTrace`, and `Cslib.FLTS.prod`.

## Source & Attribution

- **Title**: *Winning Strategies for the Synchronization Game on Subclasses of Finite Automata*
- **Author(s)**: Henning Fernau, Carolina Haase, Stefan Hoffmann, Mikhail Volkov
- **Copyright**: Copyright © 2024 Henning Fernau, Carolina Haase, Stefan Hoffmann, Mikhail Volkov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.06971 (`arXiv:2409.06971v1`); DOI: https://doi.org/10.4204/EPTCS.407.6
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2409_06971.lean`: top-level export module for `Papers.arxiv_2409_06971`.
- `Papers/arxiv_2409_06971/Semigroup.lean`: two-sided semigroup ideals, kernel (`semigroupKernel`), positive and idempotent powers (`posPow`, `idempotentPow`), $m$-nilpotency over the kernel (`IsNilpotentOverKernelAt`, `IsNilpotentOverKernel`), Green's relations (`GreenR`, `GreenL`, `GreenD`, `GreenJ`), finite stability, $\mathfrak{J} = \mathfrak{D}$ for finite semigroups, Green's Theorem 6 (`isRegularElem_of_greenD`), and the class $\mathbf{DS}$ (`IsDS`).
- `Papers/arxiv_2409_06971/DSDecomp.lean`: semilattices (`IsSemilattice`), semilattice decompositions (`SemilatticeDecomp`, Definition 2), Lemma 2 (`exists_semilatticeDecomp_of_isDS`) with its converse (`isDS_iff_exists_semilatticeDecomp`) and equational characterization (`isDS_iff_pseudoidentity`), Lemma 3 (`regularDClass_mul_eq_left_of_isRTrivial`, `isDS_of_isRTrivial`), and commutative semigroups in $\mathbf{DS}$ (`isDS_of_commSemigroup`).
- `Papers/arxiv_2409_06971/Automata.lean`: right-acting transformations in `(Function.End Q)ᵐᵒᵖ`, transition monoids (Definition 1, `transitionMonoid`) and transition semigroups (`transitionSemigroup`), Lemma 1 (`hasSyncTrace_iff_semigroupKernel_const`), DS-automata (`IsDSAutomaton`), and the two-player synchronization game (`playWord`, `AliceWinningStrategy`, `BobWinningStrategy`, `IsAAutomaton`) with its token-set semantics (`tokensAfter`).
- `Papers/arxiv_2409_06971/MainTheorem.lean`: semilattice partial order (`semilatticeLE`), least component ideal and kernel equality (`subtype_val_image_semigroupKernel_component_least_eq`), Theorem 1 (`isAAutomaton_of_isDSAutomaton`, `exists_winningStrategy_of_isDSAutomaton`), and the 3-state counterexample of Section 3 (`section3Example`, `bobWinningStrategy_section3Example`).
- `Papers/arxiv_2409_06971/Corollaries.lean`: Section 4.1 results for definite DFAs (Definition 3, `IsWeaklyKDefinite`, `IsKDefinite`, `IsDefinite`, `isDefinite_iff_forall_aliceWinningStrategy`, `isDSAutomaton_of_isDefinite`, `isAAutomaton_of_isDefinite`, plus the formalization note counterexample and transition-semigroup repair), commutative DFAs (`IsCommutativeAutomaton`, `isDSAutomaton_of_isCommutativeAutomaton`, `isAAutomaton_of_isCommutativeAutomaton`, `aliceWinningStrategy_oblivious_of_isCommutativeAutomaton`), and weakly acyclic DFAs (`Reachable`, `IsWeaklyAcyclic`, `isRTrivial_transitionMonoid_of_isWeaklyAcyclic`, `isDSAutomaton_of_isWeaklyAcyclic`, `isAAutomaton_of_isWeaklyAcyclic`).
- `Papers/arxiv_2409_06971/Pseudovariety.lean`: pseudovarieties of finite semigroups (`IsPseudovariety`), proof that $\mathbf{DS}$ is a pseudovariety (`isPseudovariety_isDS`), the 5-element Brandt semigroup $B_2$ (`brandtB2`) and 6-element monoid $B_2^1$ (`brandtB2One`) inside `Matrix (Fin 2) (Fin 2) ℕ`, and the minimal-obstruction theorem (`brandtB2_mem_of_not_subset_isDS`, corresponding to Almeida Exercise 8.1.6 / Margolis Theorem 3).
- `Papers/arxiv_2409_06971/Discussion.lean`: non-monoid-invariance of A-automata (`addResetLetter`, `transitionMonoid_addResetLetter`, `isAAutomaton_addResetLetter`, `exists_same_transitionMonoid_aAutomaton_and_not`), closure of A-automata under subautomata (`isAAutomaton_subautomaton`), homomorphic images (`isAAutomaton_of_surjective_hom`), binary and finite direct products (`isAAutomaton_prod`, `isAAutomaton_pi`), the minimal automaton $\mathscr{M}$ of $(ab)^*$ (`minimalAutomatonABStar`, `minimalAutomatonABStar_accepts_eq_kstar`, `transitionMonoid_minimalAutomatonABStar_mulEquiv_brandtB2One`, `not_isDSAutomaton_minimalAutomatonABStar`, `isAAutomaton_minimalAutomatonABStar`), the $n$-state Černý automata $\mathcal{C}_n$ (`cernyAutomaton`, `cernyAutomaton_isSyncTrace_cernyResetWord`, `exists_bobWinningStrategy_cernyAutomaton`, `not_isAAutomaton_cernyAutomaton`), formal `Prop` statements of Question 1 (`Question1Pseudovariety`) and Question 2 (`Question2ResetLength`), and joint non-vacuity witness `theorem1_nondegenerate_witness`.

## Statement Correspondence

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2409_06971.*`) |
| :--- | :--- |
| Definition 1 (`def:transmonoid`, L107–110) | `transitionMonoid` |
| Monoid invariance of synchronization (L114) | `hasSyncTrace_iff_of_transitionMonoid_eq` |
| Lemma 1 (`lem:kernel`, L119–122) & Eq. (1) | `hasSyncTrace_iff_semigroupKernel_const`, `mul_const_eq` |
| Green's relations & Green's Theorem 6 (L136–144) | `GreenR`, `GreenL`, `GreenD`, `IsRegularElem`, `isRegularElem_of_greenD`, `IsDS` |
| Definition 2 (`def:semilattice`, L149–157) | `IsSemilattice`, `SemilatticeDecomp` |
| Lemma 2 (`lem:ds`, L162–165) | `exists_semilatticeDecomp_of_isDS`, `isDS_iff_exists_semilatticeDecomp` |
| Section 3 token-set game & 3-state example (L170–231) | `playWord`, `tokensAfter`, `section3Example`, `bobWinningStrategy_section3Example`, `not_isAAutomaton_section3Example` |
| Theorem 1 (`thm:main`, L235–238) | `isAAutomaton_of_isDSAutomaton`, `exists_winningStrategy_of_isDSAutomaton` |
| Definition 3 (`def:definite`, L259–262) | `IsWeaklyKDefinite`, `IsKDefinite`, `IsDefinite` |
| Section 4.1 Definite DFAs (L264–266) | `isDefinite_iff_forall_aliceWinningStrategy`, `isDSAutomaton_of_isDefinite`, `isAAutomaton_of_isDefinite`, `transitionSemigroup_isNilpotentOverKernel_of_isWeaklyKDefinite` |
| Section 4.1 Commutative DFAs (L268–271) | `IsCommutativeAutomaton`, `isDS_of_commSemigroup`, `isDSAutomaton_of_isCommutativeAutomaton`, `isAAutomaton_of_isCommutativeAutomaton`, `aliceWinningStrategy_oblivious_of_isCommutativeAutomaton` |
| Section 4.1 Weakly acyclic DFAs & Lemma 3 (`lem:rtrivial`, L272–285) | `IsWeaklyAcyclic`, `isRTrivial_transitionMonoid_of_isWeaklyAcyclic`, `regularDClass_mul_eq_left_of_isRTrivial`, `isDS_of_isRTrivial`, `isDSAutomaton_of_isWeaklyAcyclic`, `isAAutomaton_of_isWeaklyAcyclic` |
| Section 4.2 Non-monoid-invariance (L291) | `addResetLetter`, `transitionMonoid_addResetLetter`, `isAAutomaton_addResetLetter`, `exists_same_transitionMonoid_aAutomaton_and_not` |
| Section 4.2 Closure of A-automata & $\mathbf{DS}$ pseudovariety (L295) | `isAAutomaton_subautomaton`, `isAAutomaton_of_surjective_hom`, `isAAutomaton_prod`, `isAAutomaton_pi`, `IsPseudovariety`, `isPseudovariety_isDS` |
| Question 1 (`que:pseudo`, L297–300) | `Question1Pseudovariety` |
| Section 4.2 Brandt $B_2$, $B_2^1$, minimal automaton $\mathscr{M}$, Almeida Ex. 8.1.6 (L302–338) | `brandtB2`, `brandtB2One`, `not_isDS_brandtB2`, `brandtB2_mem_of_not_subset_isDS`, `minimalAutomatonABStar`, `minimalAutomatonABStar_accepts_eq_kstar`, `transitionMonoid_minimalAutomatonABStar_mulEquiv_brandtB2One`, `not_isDSAutomaton_minimalAutomatonABStar`, `isAAutomaton_minimalAutomatonABStar` |
| Question 2 (`que:length`, L340–343) | `Question2ResetLength`, `exists_isSyncTrace_length_eq_iff_le` |
| Section 4.2 Černý automata remark (L345) | `cernyAutomaton`, `cernyResetWord_length`, `cernyAutomaton_isSyncTrace_cernyResetWord`, `exists_bobWinningStrategy_cernyAutomaton`, `not_isAAutomaton_cernyAutomaton` |

## Formalization Notes

- **Transition monoid vs. transition semigroup of a definite DFA (`main.tex:266`, `arXiv:2409.06971v1`)**: In Section 4.1 (`main.tex:266`), the discussion remarks that *"The transition monoid of a definite DFA is nilpotent over its kernel"* (citing Zalcstein [Zal72, Theorem 3]) before concluding that every definite DFA is a DS-automaton. Under Definition 1 (`def:transmonoid`, `main.tex:107-110`), the transition monoid $T(\mathscr{A})$ always contains the identity transformation $\mathrm{id}_Q$. Whenever $|Q| \ge 2$ and $\mathscr{A}$ is $k$-definite with $k \ge 1$, the kernel $\mathrm{Ker}\, T(\mathscr{A})$ consists of constant transformations (Lemma 1), so $\mathrm{id}_Q \notin \mathrm{Ker}\, T(\mathscr{A})$ and $\mathrm{id}_Q^m = \mathrm{id}_Q \notin \mathrm{Ker}\, T(\mathscr{A})$ for every positive integer $m$. This is witnessed under standard Lean axioms by `Papers.arxiv_2409_06971.definite_transitionMonoid_not_nilpotentOverKernel_counterexample` on the 2-state, 1-letter 1-definite DFA `definiteCounterexample`. The corresponding algebraic statement from [Zal72, Theorem 3] holds for the *transition semigroup* $S(\mathscr{A})$ (transformations of nonempty words), proved in `Papers.arxiv_2409_06971.transitionSemigroup_isNilpotentOverKernel_of_isWeaklyKDefinite`. Moreover, the transition monoid $T(\mathscr{A})$ itself still lies in $\mathbf{DS}$ (`Papers.arxiv_2409_06971.isDSAutomaton_of_isDefinite`), so the corollary that every definite DFA is a DS-automaton and hence an A-automaton (`Papers.arxiv_2409_06971.isAAutomaton_of_isDefinite`) holds in full.
