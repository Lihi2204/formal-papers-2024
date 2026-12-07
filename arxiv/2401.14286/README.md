# Equivalence of Applicative Functors and Multifunctors (`arXiv:2401.14286`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Andreas Abel, *Equivalence of Applicative Functors and Multifunctors* (`arXiv:2401.14286`), proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Equivalence of Applicative Functors and Multifunctors*
- **Author(s)**: Andreas Abel
- **Copyright**: Copyright © 2024 Andreas Abel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.14286 (`arXiv:2401.14286v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, algebraic laws, intermediate lemmas, and main results of `main.tex`, universe-polymorphically for arbitrary type constructors `F : Type u → Type v`:

- **`Papers/arxiv_2401_14286/GeneralizedComp.lean`**: Snoc-list argument-type telescopes (`SnocList`), curried $n$-ary function types (`Fun`, `FunF`), heterogeneous argument vectors (`ArgVec`), currying equivalences (`funAppendEquiv`, `funFEquivArgVecFun`, `funEquivArgVecFun`), curried evaluation (`eval`), codomain post-composition (`funMap`), and generalized function composition $f \circ^k_n g$ (`comp`) together with its defining equation `eval_comp` and low-arity specializations.
- **`Papers/arxiv_2401_14286/Multifunctor.lean`**: The `Multifunctor` and `LawfulMultifunctor` typeclasses, curried and low-arity lifting operations (`liftACurried`, `liftA0`, `liftA1`, `liftA2`, `liftA3`), derived functoriality and pure-computation laws (including the iterated pure law), all eight truncated $n \le 2$ laws from Section 1, McBride and Paterson's `McBrideApplicative` presentation (proved equivalent to Lean's canonical `{ inst : Applicative F // @LawfulApplicative F inst }`), and the `TruncatedMultifunctor` presentation.
- **`Papers/arxiv_2401_14286/Equivalence.lean`**: Section 2.1 (derivation of the four applicative laws and `LawfulApplicative` from `LawfulMultifunctor`), Section 2.2 (recursive `applicativeLiftA`, Frame Lemma, Composition for $n = 0$, Composition for $k = 0$, Composition Theorem, and arbitrary-$m$ composition law), interdefinability of idiomatic application and `liftA2`, round-trip identities in both directions, canonical bijections (`lawfulApplicativeEquivLawfulMultifunctor`, `mcBrideApplicativeEquivLawfulMultifunctor`, `truncatedMultifunctorEquivLawfulMultifunctor`), and concrete non-degenerate intended-domain witnesses (`List`, `Option`, `Except E`).
- **`Papers/arxiv_2401_14286.lean`**: Root umbrella module re-exporting all submodules.

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2401_14286.*`) |
| :--- | :--- |
| §1 McBride–Paterson `Applicative` laws (`main.tex:91–138`) | `McBrideApplicative`, `mcBrideApplicativeEquivLawfulApplicative` |
| §1 Functoriality derived from `Applicative` (`main.tex:140–153`) | `McBrideApplicative.fmap`, `McBrideApplicative.fmap_id`, `McBrideApplicative.fmap_comp` |
| §1 Interdefinability of `⊛` and `liftA2` (`main.tex:162–171`) | `applicative_liftA2_eq`, `applicative_seq_eq_liftA2` |
| §1 Truncated $n \le 2$ laws (`main.tex:187–213`) | `LawfulMultifunctor.liftA1_liftA0` – `LawfulMultifunctor.liftA2_liftA2_right`, `TruncatedMultifunctor`, `truncatedMultifunctorEquivLawfulMultifunctor` |
| §2 Generalized composition $f \circ^k_n g$ (`main.tex:217–230`) | `comp`, `eval_comp`, `comp_unary_eq`, `eval_comp_zero_right`, `comp_zero_zero` |
| §2 Multifunctors & laws (`main.tex:235–262`) | `Multifunctor`, `LawfulMultifunctor`, `liftACurried`, `LawfulMultifunctor.liftA1_id_eq`, `LawfulMultifunctor.liftA_comp_curried` |
| §2 Functor & pure consequences (`main.tex:269–286`) | `LawfulMultifunctor.liftA1_comp`, `LawfulMultifunctor.liftA_comp_pure`, `LawfulMultifunctor.liftA_cons_pure`, `LawfulMultifunctor.liftA_iterated_pure` |
| §2.1 Multifunctors are applicative (`main.tex:288–380`) | `multifunctorAp`, `multifunctor_identity`, `multifunctor_composition`, `multifunctor_homomorphism`, `multifunctor_interchange`, `Multifunctor.toMcBrideApplicative`, `Multifunctor.toApplicative`, `Multifunctor.toLawfulApplicative` |
| §2.2 Recursive `liftA` & identity (`main.tex:382–392`) | `applicativeLiftA`, `Applicative.toMultifunctor`, `applicativeLiftA_id` |
| Lemma (Frame, `main.tex:395–402`) | `frame` |
| Lemma (Composition for $n=0$, `main.tex:411–451`) | `comp_zero_left`, `comp_zero_left_comp` |
| Corollary (Composition for $k=0$, `main.tex:453–482`) | `comp_zero_right` |
| Theorem (Composition, `main.tex:485–530`) | `comp_liftA` |
| §2.2 Full multifunctor laws & equivalence (`main.tex:404–409`) | `applicativeLiftA_comp`, `Applicative.toLawfulMultifunctor`, `toApplicative_toMultifunctor`, `toMultifunctor_toApplicative`, `lawfulApplicativeEquivLawfulMultifunctor`, `mcBrideApplicativeEquivLawfulMultifunctor` |
| Non-degenerate intended-domain witnesses | `instMultifunctorList`, `instLawfulMultifunctorList`, `instMultifunctorOption`, `instMultifunctorExcept`, `listMultifunctor_liftA3_witness`, `listMultifunctor_noncommutative_witness`, `list_truncatedMultifunctor_nonempty` |
