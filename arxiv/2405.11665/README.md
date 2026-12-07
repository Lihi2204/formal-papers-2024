# Revisiting Baer Elements (`arXiv:2405.11665v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Amartya Goswami and Themba Dube, *Revisiting Baer
elements* (`arXiv:2405.11665v1`, published in *Int. Electron. J. Algebra*, 37 (2025), pp. 201–219;
compiled LaTeX source `main.tex`).

## Formalization Notes

All references below are to the compiled text of `main.tex`
(`arXiv:2405.11665v1`, published in *Int. Electron. J. Algebra*, 37 (2025), pp. 201–219), strictly
between `\begin{document}` and `\end{document}` (lines 63–775). Every counterexample satisfies
all standing hypotheses of Section 2 (lines 150–151): a reduced, compactly generated
multiplicative lattice in which `⊤` is compact and binary products of compact elements are
compact.

1. **Theorem 3.13 (Section 3, lines 390–402) — compact vs. arbitrary test elements in
   `IsZElement`**:
   - *Source statement*: "In a multiplicative lattice $L$, every Baer element is a $z$-element if
     and only if $L$ is semisimple."
   - *Discrepancy*: The proof deduces $a^\perp \le b^\perp$ for arbitrary $a, b \in L$ satisfying
     $\mathsf{m}_b \le \mathsf{m}_a$, and then applies $x \in \mathfrak{B}(L)$ to infer $b \le x$
     from $a \le x$. However, the characterization of Baer elements via $u^\perp \le v^\perp$
     (Proposition 3.2, lines 237–239) holds for **compact** elements $u, v \in \mathfrak{C}(L)$,
     not for arbitrary non-compact elements $a, b \in L$.
   - *Counterexample (`Counterexamples.lean`)*: On the topological frame
     `OfFrame (TopologicalSpace.Opens BaerPt)` (where `BaerPt = ℕ ∪ {η, ∞}` has every subset of
     `ℕ` open, cofinite-in-`ℕ` neighborhoods at `η`, and neighborhoods of `∞` containing `η`
     and cofinite in `ℕ`), all standing assumptions hold (`instIsCompactlyGeneratedMulOpensBaerPt`)
     and the lattice is semisimple (`isSemisimple_opensBaerPt`). Nevertheless, `natOpens`
     (`Set.range BaerPt.nat`) is a non-compact Baer element (`isBaer_natOpens`) that fails
     `IsZElement` (`not_isZElement_natOpens`), witnessed by `etaOpens` and `natOpens` sharing the
     same maximal elements above them.
   - *Sharp formalization (`BaerElements.lean`)*:
     - `forall_isBaer_imp_isCompactZElement_iff_isSemisimple`: every Baer element is a *compact*
       $z$-element (`IsCompactZElement`, restricting test elements $a, b$ to compact elements) if
       and only if $L$ is semisimple.
     - `isSemisimple_of_forall_isBaer_imp_isZElement`: necessity holds for uncompactified
       `IsZElement`.
     - `IsBaer.isZElement_of_isSemisimple_of_all_compact`: sufficiency holds for uncompactified
       `IsZElement` whenever every element is compact (in particular, for finite lattices).

2. **Corollary 3.14 (Section 3, lines 404–406) — missing semisimplicity and compactness
   hypotheses**:
   - *Source statement*: "In an algebraic frame, every $d$-element is a $z$-element."
   - *Discrepancy*: An algebraic frame need not be semisimple, and even when it is semisimple, a
     non-compact $d$-element need not satisfy uncompactified `IsZElement` (Item 1).
   - *Counterexample (`Counterexamples.lean`)*: `OfFrame (Fin 3)` is a finite algebraic frame
     satisfying all standing assumptions that is not semisimple (`not_isSemisimple_ofFrame_fin3`),
     and `⊥` is a $d$-element (Baer element) that fails both `IsCompactZElement`
     (`not_isCompactZElement_bot_fin3`) and `IsZElement` (`not_isZElement_bot_fin3`).
   - *Sharp formalization (`BaerElements.lean`)*:
     `algebraicFrame_baer_imp_isCompactZElement_of_isSemisimple` proves that in any semisimple
     algebraic frame, every $d$-element is a compact $z$-element.

3. **Theorem 3.16 (Section 3, lines 414–421) — top element `1 = ⊤` in domains**:
   - *Source statement*: "A multiplicative lattice $L$ is a domain if and only if $L$ has no
     non-zero Baer element."
   - *Discrepancy*: Proposition 3.1(5) (line 221) explicitly states that both $0$ and $1$ are Baer
     elements. In the proof of Theorem 3.16, the forward argument writes "Let us suppose that $a$
     is a Baer element in a domain $L$. This implies $a^{\perp\perp} = 0$", which does not hold
     for $a = 1 = \top$ in any nontrivial domain.
   - *Counterexample (`Counterexamples.lean`)*: `OfFrame Bool` is a domain satisfying all standing
     assumptions (`isDomain_ofFrame_bool`), yet `⊤` is a Baer element with `⊤ ≠ ⊥` and
     `ann (ann ⊤) ≠ ⊥` (`top_isBaer_and_ne_bot_bool`).
   - *Sharp formalization (`BaerElements.lean`)*: `isDomain_iff_baer_eq_bot_or_top` ($L$ is a
     domain iff every Baer element is `⊥` or `⊤`) and `isDomain_iff_no_proper_nonzero_baer` ($L$
     has no *proper* nonzero Baer element).

4. **Proposition 4.2(3) (Section 4, lines 471–472) and Proposition 4.7 (Section 4, lines 574–580,
   second claim) — `baerClosure a = ⊤ → a = ⊤` and multiplicative nuclei**:
   - *Source statements*: "$\mathfrak{c}(a) = 1$ if and only if $a = 1$" (lines 471–472) and
     "Every Baer closure on a multiplicative lattice is a nucleus and a multiplicative nucleus"
     (lines 575–576).
   - *Discrepancy*: While $\mathfrak{c}(1) = 1$ always holds and $\mathfrak{c}$ is always a
     Simmons nucleus (`baerNucleus`, `isSimmonsNucleus_baerClosure`), a proper element $a < 1$
     need not lie below any proper Baer element, so $\mathfrak{c}(a) = 1$ can occur for $a < 1$,
     preventing $\mathfrak{c}$ from being a multiplicative nucleus.
   - *Counterexample (`Counterexamples.lean`)*: In `OfFrame (Fin 3)`, the middle element `⟨1⟩`
     satisfies `⟨1⟩ ≠ ⊤` yet `baerClosure ⟨1⟩ = ⊤` (`baerClosure_mid_fin3`), so `baerClosure`
     fails `IsMultiplicativeNucleus` (`not_isMultiplicativeNucleus_baerClosure_fin3`).
   - *Sharp formalization (`BaerClosures.lean`)*: `baerClosure_top`,
     `forall_baerClosure_eq_top_iff_all_isMaximal_isBaer`, and
     `isMultiplicativeNucleus_baerClosure_iff` establish that $\mathfrak{c}(a) = \top \iff a = \top$
     (equivalently, $\mathfrak{c}$ is a multiplicative nucleus) if and only if every maximal
     element of $L$ is a Baer element. (Note that the subsequent Theorem 4.10 on line 602,
     "$\mathfrak{B}(L)$ is a compact frame", remains unconditionally true and is proved directly in
     `BaerElem.isCompactElement_top` without assuming $\mathfrak{c}$ is a multiplicative nucleus.)

5. **Proposition 4.11 (Section 4, lines 607–617) — maximal Baer elements vs. maximal elements**:
   - *Source statement*: "A Baer element $m$ in $L$ is maximal if and only if $m$ is maximal among
     all Baer elements in $L$."
   - *Discrepancy*: Even reading "maximal among all Baer elements" as maximal among *proper* Baer
     elements, the proof at line 613 invokes $\mathfrak{c}(a) < \mathfrak{c}(1) = 1$ for
     $m < a < 1$ from Proposition 4.2(3). When $\mathfrak{c}(a) = 1$ for some $a < 1$, a maximal
     proper Baer element $m$ need not be maximal in $L$. (The immediately following Corollary 4.12
     on line 622, "Every maximal Baer element in a multiplicative lattice is prime", remains
     unconditionally true and is proved in `isPrime_of_maximal_isBaer_proper`.)
   - *Counterexample (`Counterexamples.lean`)*: In `OfFrame (Fin 3)`, the only Baer elements are
     `⊥` and `⊤`, so `⊥` is maximal among proper Baer elements (`maximal_isBaer_bot_fin3`), yet
     `⊥ < ⟨1⟩ < ⊤`, so `⊥` is not maximal in `OfFrame (Fin 3)` (`not_isMaximal_bot_fin3`).
   - *Sharp formalization (`BaerClosures.lean`)*: `maximal_isBaer_of_isMaximal` (the "only if"
     direction) and `isMaximal_iff_maximal_isBaer_of_baerClosure_eq_top` (equivalence under
     `∀ a, baerClosure a = ⊤ → a = ⊤`, i.e., every maximal element is Baer).

6. **Quantic-nucleus definition (Section 4, lines 556–559) and Theorem 4.9 surjective-homomorphism
   converse (Section 4, lines 591–596)**:
   - *Source statements*: Lines 556–559 define a quantic nucleus via the equality
     $\phi(ab) = \phi(a)\phi(b)$ (citing `[NR88, p. 218]`, where the defining condition is the
     lax inequality $\phi(a)\phi(b) \le \phi(ab)$). Lines 591–596 (Theorem 4.9) state: "If
     $\mathfrak{c}$ is a quantic nucleus, then $\mathfrak{B}(L)$ is a multiplicative lattice via
     $a \odot b = \mathfrak{c}(ab)$; and $\mathfrak{c} \colon L \to \mathfrak{B}(L)$ is a
     multiplicative lattice homomorphism. Moreover, every surjective multiplicative lattice
     homomorphism arises (up to isomorphism) in this manner."
   - *Discrepancy*:
     (a) If "in this manner" refers to the Baer closure $\mathfrak{c} \colon L \to \mathfrak{B}(L)$,
         the identity `MulLatticeHom.id (OfFrame (Fin 3))` does not factor isomorphically through
         `BaerElem (OfFrame (Fin 3))`, which has only 2 elements (`baerElem_fin3_not_equiv`).
     (b) Even reading "in this manner" as arising from *some* closure $j$ on $L$:
         - Under the paper's equality $\phi(ab) = \phi(a)\phi(b)$ (`IsQuanticNucleus`), a
           surjective arbitrary-join-preserving `MulLatticeHom` need not arise from any
           `IsQuanticNucleus`.
         - Under the paper's definition of multiplicative lattice homomorphism (line 122,
           preserving binary joins, binary meets, and multiplication, rather than arbitrary joins),
           a surjective `MulLatticeHom` need not preserve arbitrary joins and hence cannot factor
           through any closure quotient preserving arbitrary suprema.
   - *Counterexamples (`Counterexamples.lean`)*:
     - `FourChain` (the 4-element reduced chain $0 < 1 < 2 < 3$ with $2^2 = 2 \cdot 1 = 1^2 = 1$)
       admits a surjective `sSup`-preserving `MulLatticeHom` `fourToThreeHom` onto
       `OfFrame (Fin 3)` (`fourToThreeHom_surjective`, `fourToThreeHom_sSup`), yet its canonical
       induced closure fails `IsQuanticNucleus` (`canonical_closure_not_strictQuanticNucleus`) and
       no `IsQuanticNucleus` on `FourChain` yields a quotient multiplicatively isomorphic to
       `OfFrame (Fin 3)` (`not_exists_strictQuanticNucleus_fourToThree`).
     - `ultrafilterHom : OfFrame (Opens BaerPt) → OfFrame Bool` is a surjective `MulLatticeHom`
       (`ultrafilterHom_surjective`) that fails to preserve `sSup`
       (`not_sSup_preserving_ultrafilterHom`).
   - *Sharp formalization (`BaerClosures.lean`)*: `BaerElem` carries a genuine multiplicative
     lattice and compact frame structure with surjective homomorphism `baerClosureHom`, and
     `surjective_completeMulLatticeHom_factorization` proves the Niefield–Rosenthal
     representation (`[NR88, Theorem 2.1]`) under arbitrary-join preservation and lax quantic
     nuclei (`IsLaxQuanticNucleus`, $j(a)j(b) \le j(ab)$).

7. **Proposition 4.13(1) (Section 4, lines 627–630) — `IsProper p` in the Baer-prime test**:
   - *Source statement*: "A Baer element $p$ in $L$ is prime if and only if, whenever $x, y \in
     \mathfrak{B}(L)$ and $xy \le p$, we have either $x \le p$ or $y \le p$."
   - *Discrepancy*: By definition in Section 2 (line 158), a prime element must be *proper*
     ($p < 1 = \top$). However, $p = 1 = \top$ is always a Baer element (Proposition 3.1(5)) and
     satisfies the test "$x, y \in \mathfrak{B}(L),\; xy \le \top \implies x \le \top \text{ or }
     y \le \top$" vacuously, while failing to be prime.
   - *Sharp formalization (`BaerClosures.lean`)*: `isPrime_iff_baer_of_isBaer` adds the explicit
     hypothesis `hp_proper : IsProper p`, and `isPrime_iff_isProper_and_baer_of_isBaer` states
     `IsPrime p ↔ IsProper p ∧ ∀ x y, IsBaer x → IsBaer y → x * y ≤ p → x ≤ p ∨ y ≤ p`. Both
     parts of Proposition 4.13 (`isPrime_iff_baer_of_isBaer`, `isSemiprime_iff_baer_of_isBaer`)
     are also proved without requiring $L$ to be $B$-multiplicative.

## Source & Attribution

- **Title**: *Revisiting Baer elements*
- **Authors**: Amartya Goswami, Themba Dube
- **Copyright**: Copyright © 2024 the author(s), retained under CC BY 4.0
- **Source**: [https://arxiv.org/abs/2405.11665v1](https://arxiv.org/abs/2405.11665v1) (`arXiv:2405.11665v1`;
  published in *Int. Electron. J. Algebra*, 37 (2025), pp. 201–219)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this formalization are provided as-is without
  warranties of any kind (see Section 5 of CC BY 4.0 at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules
  (`Papers/arxiv_2405_11665/*.lean`)
  and companion documentation (`README.md`) are an AI-generated Lean 4 formalization
  adapted from the source preprint: mathematical definitions, statements, and proofs have been
  translated and mechanized in Lean 4, with sharp hypotheses and counterexamples documented where
  the compiled text has statement discrepancies. No endorsement by or affiliation with the original
  authors or copyright holders is implied.

## Scope & Module Structure

- **Modules and namespace**: Four leaf modules under
  [`Papers/arxiv_2405_11665/`](Papers/arxiv_2405_11665/) (all public declarations in
  `namespace Papers.arxiv_2405_11665`).
- **Axioms and completeness**: Every declaration is proved under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`), with **zero** `sorry`s, **zero** custom axioms,
  and **zero** unproved conjecture assumptions.
- **Foundational multiplicative-lattice library**: Reuses `PaperLib.Order.MultiplicativeLattice`
  for commutative unital quantales (`IsIntegral`, `IsReduced`, `IsCompactlyGeneratedMul`,
  `residual`, `ann`, `Annihilator`, spectral predicates, `radical`, `jacobsonRadical`,
  `MulLatticeHom`, and `OfFrame`).
- **Statement discrepancies**: Seven items in `## Formalization Notes` document compiled statement
  discrepancies in `arXiv:2405.11665v1` (Section 3 Theorem 3.13, Corollary 3.14, and Theorem 3.16;
  Section 4 Proposition 4.2(3), Proposition 4.7, Theorem 4.9, Proposition 4.11, and
  Proposition 4.13(1)), which are proved in sharp amended form and witnessed by compiling
  counterexamples in [`Counterexamples.lean`](Papers/arxiv_2405_11665/Counterexamples.lean).
- **Strengthened generalizations**: Proposition 4.13 (lines 627–634 of `main.tex`) is proved
  without requiring the lattice to be $B$-multiplicative (`isPrime_iff_baer_of_isBaer`,
  `isSemiprime_iff_baer_of_isBaer`), and Theorem 4.10 (line 602) that $\mathfrak{B}(L)$ is a
  compact frame is proved unconditionally without assuming $\mathfrak{c}$ is a multiplicative
  nucleus.

| Module | Source section (`main.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`Preliminaries.lean`](Papers/arxiv_2405_11665/Preliminaries.lean) | Section 2 (Preliminaries, lines 119–197) | `mul_le_left_paper`, `mul_le_inf_paper`, `mul_bot_paper`, `mul_le_mul_right_paper`, `mul_le_mul_paper`, `exists_isMaximal_le_paper`, `radical_eq_sInf_isPrime_paper`, `radical_eq_sInf_isMinimalPrimeOver_paper`, `ann_anti_paper`, `le_ann_ann_paper`, `ann_ann_ann_paper`, `ann_ann_mul_eq_inf_paper`, `ann_mul_le_ann_mul_paper`, `annihilatorSet_eq_range_ann_ann` |
| [`BaerElements.lean`](Papers/arxiv_2405_11665/BaerElements.lean) | Section 3 (Baer elements, lines 200–449) | `IsBaer`, `baerSet`, `isBaer_iff_ann_eq`, `IsBaer.isRadical`, `IsBaer.isMinimalPrimeOver_isBaer`, `IsBaer.eq_sInf_prime_baer`, `isBaer_bot`, `isBaer_top`, `isBaer_iInf`, `isBaer_iff_ann_le`, `isBaer_iff_eq_sSup_ann_ann`, `isBaer_tfae`, `isBaer_of_isBaer_iInf_coprime`, `IsBMultiplicative`, `isBaer_mul_iff_isBMultiplicative`, `IsBaer.residual`, `isBaer_ann`, `isBaer_residual_examples`, `IsStrongHom`, `twoToThreeHom`, `isStrongHom_twoToThreeHom`, `isBaer_of_map_isBaer`, `IsZElement`, `IsCompactZElement`, `isZElement_tfae`, `forall_isBaer_imp_isCompactZElement_iff_isSemisimple`, `algebraicFrame_baer_imp_isCompactZElement_of_isSemisimple`, `isDomain_iff_baer_eq_bot_or_top`, `isDomain_iff_no_proper_nonzero_baer`, `isBaer_or_isBaer_of_inf_prime`, `isBaer_and_isBaer_of_incomparable_primes`, `isBaer_and_isBaer_of_not_le_maximal`, `isBaer_or_maximal_baer_below_isPrime` |
| [`BaerClosures.lean`](Papers/arxiv_2405_11665/BaerClosures.lean) | Section 4 (Baer closures and their applications, lines 452–656) | `baerClosure`, `baerClosure_isLeast_isBaer`, `baerClosure_eq_self_iff`, `baerClosure_top`, `forall_baerClosure_eq_top_iff_all_isMaximal_isBaer`, `baerClosure_bot`, `baerClosure_mono`, `baerClosure_baerClosure`, `radical_le_baerClosure`, `baerClosure_radical`, `baerClosure_pow`, `sup_baerClosure_le_baerClosure_sup`, `baerClosure_sup_baerClosure`, `baerClosure_mul_eq_inf`, `baerClosure_mul_of_isBMultiplicative`, `baer_sup_tfae`, `IsQuanticNucleus`, `IsLaxQuanticNucleus`, `IsSimmonsNucleus`, `IsMultiplicativeNucleus`, `isQuanticNucleus_baerClosure_of_isBMultiplicative`, `baerNucleus`, `isMultiplicativeNucleus_baerClosure_iff`, `baerClosure_mul_identities`, `BaerElem`, `baerClosureHom`, `BaerElem.instOrderFrame`, `BaerElem.isCompactElement_top`, `LaxNucleusFixed`, `surjective_completeMulLatticeHom_factorization`, `maximal_isBaer_of_isMaximal`, `isMaximal_iff_maximal_isBaer_of_baerClosure_eq_top`, `isPrime_of_maximal_isBaer_proper`, `isPrime_iff_baer_of_isBaer`, `isPrime_iff_isProper_and_baer_of_isBaer`, `isSemiprime_iff_baer_of_isBaer`, `isMeetIrreducible_iff_baer_of_isBaer` |
| [`Counterexamples.lean`](Papers/arxiv_2405_11665/Counterexamples.lean) | Discrepancy witnesses (`## Formalization Notes`) | `not_isCompactZElement_bot_fin3`, `baerClosure_mid_fin3`, `not_isMultiplicativeNucleus_baerClosure_fin3`, `maximal_isBaer_bot_fin3`, `not_isMaximal_bot_fin3`, `baerElem_fin3_not_equiv`, `top_isBaer_and_ne_bot_bool`, `BaerPt`, `instIsCompactlyGeneratedMulOpensBaerPt`, `isSemisimple_opensBaerPt`, `natOpens`, `isBaer_natOpens`, `not_isZElement_natOpens`, `ultrafilterHom`, `not_sSup_preserving_ultrafilterHom`, `FourChain`, `fourToThreeHom`, `canonical_closure_not_strictQuanticNucleus`, `not_exists_strictQuanticNucleus_fourToThree` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib
lake exe axioms --module Papers.arxiv_2405_11665.Counterexamples
```
