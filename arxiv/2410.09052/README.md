# On $z$-ideals and $z$-closure operations of semirings, I

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Amartya Goswami's paper *"On $z$-ideals and $z$-closure operations of semirings, I"* (`arXiv:2410.09052`).

## Formalization Notes

The notes below record statement discrepancies identified in the compiled LaTeX source (`zisr.tex`, `arXiv:2410.09052`) during formalization, together with their verified Lean 4 counterexamples and amended statements. All line numbers refer to the compiled body of `zisr.tex` prior to `\end{document}`.

---

### 1. Prime-Zero Ideals and Minimal Primes in $\mathcal{C}(X, \mathbb{I})$ (Examples 3.9(2))

- **Source location**: Section 3, Examples 3.9(2), `zisr.tex` lines 236–240.
- **Source statement**: For every topological space $X$ and prime ideal $\mathfrak{p}$ of $\mathcal{C}(X, \mathbb{I})$, where $\mathbb{I} = ([0, 1], \vee, \cdot)$ is equipped with pointwise addition $\vee = \max$ and multiplication $\cdot$, the ideal $\mathcal{O}_{\mathfrak{p}} := \{ f \in \mathcal{C}(X, \mathbb{I}) \mid fg = 0 \text{ for some } g \in \mathcal{C}(X, \mathbb{I}) \setminus \mathfrak{p} \}$ is a $z$-ideal of $\mathcal{C}(X, \mathbb{I})$, and every minimal prime ideal of $\mathcal{C}(X, \mathbb{I})$ is a $z$-ideal.
- **Note**: Under the maximal-ideal intersection definition of a $z$-ideal (Definition 3.1: $x \in \mathfrak{z} \implies \bigcap \{ \mathfrak{m} \in \mathrm{Max}(S) \mid x \in \mathfrak{m} \} \subseteq \mathfrak{z}$), the unique maximal ideal of $\mathbb{I}$ is $[0, 1)$ rather than $\{0\}$. Consequently, maximal ideals of $\mathcal{C}(X, \mathbb{I})$ correspond to points where $f(x) < 1$ rather than $f(x) = 0$. Taking $X$ to be the one-point space and $\mathfrak{p} = (0)$, the semiring $\mathcal{C}(\mathrm{Unit}, \mathbb{I}) \cong \mathbb{I}$ has unique maximal ideal $\mathfrak{m} = \{ f \mid f(()) < 1 \}$, so $\mathcal{O}_{(0)} = (0) \subsetneq \mathfrak{m}$ fails to be a $z$-ideal (and similarly, for the two-point discrete space $X = \mathrm{Bool}$, the minimal prime ideal $\{ f \mid f(\mathrm{false}) = 0 \}$ fails to be a $z$-ideal).
- **Lean counterexample & resolution**:
  - Counterexample: [`unitIntervalPrimeZeroIdeal_not_isZIdeal_unit`](Papers/arxiv_2410_09052/ZIdeals.lean) exhibits `P = ⊥` in `C(Unit, UnitIntervalSemiring)` as a prime ideal whose `unitIntervalPrimeZeroIdeal P` is not a $z$-ideal.
  - Resolution: In $\mathcal{C}(X, \mathbb{I})$, `unitIntervalPrimeZeroIdeal P` is closed under zero-set containment ([`unitIntervalPrimeZeroIdeal_zeroSet_closed`](Papers/arxiv_2410_09052/ZIdeals.lean)). Over the real field $\mathbb{R}$, where maximal point-evaluation ideals are kernels $\{ f \mid f(x) = 0 \}$, [`continuousMap_primeZeroIdeal_isZIdeal`](Papers/arxiv_2410_09052/ZIdeals.lean) proves that $\mathcal{O}_P$ is a $z$-ideal of $C(X, \mathbb{R})$ for every topological space $X$ and prime ideal $P$.

---

### 2. Minimal Prime Ideals of Arbitrary Semirings (Examples 3.9(4))

- **Source location**: Section 3, Examples 3.9(4), `zisr.tex` line 243.
- **Source statement**: The minimal prime ideals of a semiring $S$ are $z$-ideals (citing Proposition 3.6).
- **Note**: Proposition 3.6 states that every prime ideal minimal over a *$z$-ideal* $\mathfrak{a}$ is a $z$-ideal. Minimal prime ideals of $S$ are minimal prime ideals over $(0)$, so applying Proposition 3.6 requires $(0)$ to be a $z$-ideal of $S$.
- **Lean counterexample & resolution**:
  - Counterexample: [`localizationAtTwo_bot_minimalPrime_not_isZIdeal`](Papers/arxiv_2410_09052/ZIdeals.lean) proves that in the local integral domain $S = \mathbb{Z}_{(2)}$, the zero ideal `(⊥ : Ideal S)` is a minimal prime ideal that is not a $z$-ideal.
  - Resolution: Assuming `(⊥ : Ideal S).IsZIdeal` ([`minimalPrime_isZIdeal_of_bot_isZIdeal`](Papers/arxiv_2410_09052/ZIdeals.lean)) — or assuming `IsSemisimple S` ([`minimalPrime_isZIdeal_of_isSemisimple`](Papers/arxiv_2410_09052/ZIdeals.lean)) — ensures every minimal prime ideal of $S$ is a $z$-ideal.

---

### 3. Nonempty Index Families in Additive Closure of $z$-Ideals (Proposition 3.15(3)–(4))

- **Source location**: Section 3, Proposition 3.15(3)–(4), `zisr.tex` lines 366–377.
- **Source statement**: Equivalence of (1) binary sum closure of $z$-ideals, (2) $\mathrm{c}\ell_z(\mathfrak{a} + \mathfrak{b}) = \mathrm{c}\ell_z(\mathfrak{a}) + \mathrm{c}\ell_z(\mathfrak{b})$, (3) $\sum_{i \in \Lambda} \mathfrak{a}_i \in \mathrm{Id}_z(S)$ for any family $\{\mathfrak{a}_i\}_{i \in \Lambda} \subseteq \mathrm{Id}_z(S)$, and (4) $\mathrm{c}\ell_z\bigl(\sum_{i \in \Lambda} \mathfrak{a}_i\bigr) = \sum_{i \in \Lambda} \mathrm{c}\ell_z(\mathfrak{a}_i)$ for any family $\{\mathfrak{a}_i\}_{i \in \Lambda} \subseteq \mathrm{Id}(S)$.
- **Note**: When $\Lambda = \emptyset$, the empty sum of ideals is $(0)$, so items (3) and (4) force $(0) \in \mathrm{Id}_z(S)$. In $S = \mathbb{Z}_{(2)}$, the only $z$-ideals are $(2)$ and $S$, so binary sums of $z$-ideals are $z$-ideals and $\mathrm{c}\ell_z(\mathfrak{a} + \mathfrak{b}) = \mathrm{c}\ell_z(\mathfrak{a}) + \mathrm{c}\ell_z(\mathfrak{b})$ holds, whereas $(0) \notin \mathrm{Id}_z(S)$.
- **Lean counterexample & resolution**:
  - Counterexample: [`localizationAtTwo_empty_iSup_not_isZIdeal`](Papers/arxiv_2410_09052/ZIdeals.lean) verifies that in $\mathbb{Z}_{(2)}$, binary sums of $z$-ideals are $z$-ideals while the empty indexed sum over `Empty` is not a $z$-ideal.
  - Resolution: Assuming `[Nonempty ι]` in items (3) and (4) restores the four-way equivalence ([`zIdeal_add_closed_tfae`](Papers/arxiv_2410_09052/ZIdeals.lean)).

---

### 4. Subtractivity in the Prime Avoidance Lemma (Proposition 4.7)

- **Source location**: Section 4, Proposition 4.7 (Prime Avoidance Lemma), `zisr.tex` lines 450–455.
- **Source statement**: Let $\mathfrak{a}$ be a (nonempty) subset of a semiring $S$ closed under addition and multiplication, and let $\mathfrak{p}_1, \dots, \mathfrak{p}_n$ be $z$-ideals of $S$ such that $\mathfrak{p}_3, \dots, \mathfrak{p}_n$ are $z$-prime. If $\mathfrak{a} \nsubseteq \mathfrak{p}_j$ for all $1 \le j \le n$, then there exists $x \in \mathfrak{a}$ such that $x \notin \mathfrak{p}_j$ for all $1 \le j \le n$.
- **Note**: The standard induction step (forming sums such as $x_1 + x_2$ or $y + x_1 \cdots x_{n-1}$) relies on subtractivity ($u + v \in \mathfrak{p}_j$ and $v \in \mathfrak{p}_j \implies u \in \mathfrak{p}_j$). In a commutative semiring, $z$-ideals (even $z$-maximal ideals) need not be subtractive.
- **Lean counterexample & resolution**:
  - Counterexample: [`exists_counterexample_zPrime_avoidance_without_isSubtractive`](Papers/arxiv_2410_09052/DistinguishedZIdeals.lean) constructs $S = T \times T$ for the $4$-element commutative semiring $T = \{0, 1, \varepsilon, 1+\varepsilon\}$ with join addition and $\varepsilon^2 = \varepsilon(1+\varepsilon) = \varepsilon$, $(1+\varepsilon)^2 = 1+\varepsilon$. For the unique maximal ideal $\mathfrak{m} = \{0, \varepsilon, 1+\varepsilon\}$ of $T$, the ideals $\mathfrak{p}_0 = \mathfrak{m} \times T$ and $\mathfrak{p}_1 = T \times \mathfrak{m}$ are $z$-maximal (hence $z$-prime), and $A = ((T \setminus \{0\}) \times (T \setminus \{0\})) \setminus \{(1, 1)\}$ is nonempty and closed under addition and multiplication with $A \nsubseteq \mathfrak{p}_0$ and $A \nsubseteq \mathfrak{p}_1$, yet $A \subseteq \mathfrak{p}_0 \cup \mathfrak{p}_1$.
  - Resolution: Assuming `Ideal.IsSubtractive` ([`zPrime_avoidance_of_isSubtractive`](Papers/arxiv_2410_09052/DistinguishedZIdeals.lean)) — or working over a commutative ring, where every ideal is subtractive ([`zPrime_avoidance_of_commRing`](Papers/arxiv_2410_09052/DistinguishedZIdeals.lean)) — repairs the lemma.

---

### 5. Properness of the Unit Ideal in $z$-Semiprime vs $z$-Radical Ideals (Theorem 4.16 and Corollary 4.17)

- **Source location**: Section 4, Theorem 4.16 and Corollary 4.17, `zisr.tex` lines 553–572.
- **Source statement**: For any $z$-ideal $\mathfrak{a}$ of a bzi-semiring $S$, $\mathfrak{a}$ is $z$-semiprime if and only if $\mathfrak{a}$ is an intersection of $z$-prime ideals of $S$ if and only if $\mathfrak{a}$ is $z$-radical; moreover, for any ideal $\mathfrak{a}$ of $S$, $\sqrt[z]{\mathfrak{a}}$ is the smallest $z$-semiprime ideal of $S$ containing $\mathfrak{a}$.
- **Note**: By Definition 4.8, every $z$-semiprime ideal is proper ($\mathfrak{a} \neq S$). However, the unit ideal $\mathfrak{a} = S$ is a $z$-ideal whose $z$-radical is the empty intersection $\sqrt[z]{S} = S$, so $S$ is $z$-radical and an intersection of $z$-prime ideals without being $z$-semiprime; similarly, $\sqrt[z]{S} = S$ is not a $z$-semiprime ideal containing $S$.
- **Lean counterexample & resolution**:
  - Counterexample: [`exists_isZIdeal_isZRadical_not_isZSemiprime`](Papers/arxiv_2410_09052/DistinguishedZIdeals.lean) shows that `⊤` is a $z$-ideal and a $z$-radical ideal that is not $z$-semiprime.
  - Resolution: Adding the properness hypothesis `A ≠ ⊤` repairs both the three-way characterization ([`isZSemiprime_tfae`](Papers/arxiv_2410_09052/DistinguishedZIdeals.lean), [`isZSemiprime_iff_ne_top_and_isZRadical`](Papers/arxiv_2410_09052/DistinguishedZIdeals.lean)) and the minimality of the $z$-radical ([`zRadical_isLeast_isZSemiprime`](Papers/arxiv_2410_09052/DistinguishedZIdeals.lean)).

---

### 6. Elementwise Characterization of $z$-Strong Irreducibility (Proposition 4.20)

- **Source location**: Section 4, Proposition 4.20, `zisr.tex` lines 601–604.
- **Source statement**: An ideal $\mathfrak{a}$ of a semiring $S$ is $z$-strongly irreducible if and only if $\mathrm{c}\ell_z(\langle x \rangle) \cap \mathrm{c}\ell_z(\langle y \rangle) \subseteq \mathfrak{a}$ implies $x \in \mathfrak{a}$ or $y \in \mathfrak{a}$ for all $x, y \in S$.
- **Note**: In the converse direction, the source proof begins by supposing *"that $\mathfrak{a}$ is a $z$-ideal that is not $z$-strongly irreducible."* For an arbitrary ideal $\mathfrak{a}$ that is not assumed to be a $z$-ideal, the elementwise condition can hold while $\mathfrak{a}$ fails to be a $z$-ideal (and hence fails to be $z$-strongly irreducible).
- **Lean counterexample & resolution**:
  - Counterexample: [`not_isZStronglyIrreducible_span_four_int`](Papers/arxiv_2410_09052/IrreducibleAndNoetherian.lean) proves that in $S = \mathbb{Z}$, the ideal $4\mathbb{Z}$ satisfies $\mathrm{c}\ell_z(\langle x \rangle) \cap \mathrm{c}\ell_z(\langle y \rangle) \subseteq 4\mathbb{Z} \implies x \in 4\mathbb{Z} \text{ or } y \in 4\mathbb{Z}$ for all $x, y \in \mathbb{Z}$ (since $\mathrm{c}\ell_z(\langle x \rangle)$ is radical, any nonzero $x = 2^a u, y = 2^b v$ with $u, v$ odd have $2uv$ in both $z$-closures but outside $4\mathbb{Z}$), yet $4\mathbb{Z}$ is not a $z$-ideal and therefore not $z$-strongly irreducible.
  - Resolution: Assuming `I.IsZIdeal` ([`isZStronglyIrreducible_iff_zClosure_span_inf`](Papers/arxiv_2410_09052/IrreducibleAndNoetherian.lean)) or conjoining `I.IsZIdeal` on the right-hand side ([`isZStronglyIrreducible_iff_isZIdeal_and_zClosure_span_inf`](Papers/arxiv_2410_09052/IrreducibleAndNoetherian.lean)) repairs the equivalence.

---

### 7. Converse of the Arithmetical Semiring Characterization (Theorem 4.26)

- **Source location**: Section 4, Theorem 4.26, `zisr.tex` lines 673–679.
- **Source statement**: In an arithmetical semiring $S$, a $z$-ideal of $S$ is $z$-irreducible if and only if it is $z$-strongly irreducible. Conversely, if every $z$-irreducible ideal of $S$ is $z$-strongly irreducible, then $S$ is arithmetical.
- **Note**: The proof of the converse invokes Iséki's theorem (that a semiring is arithmetical if every *irreducible* ideal is strongly irreducible) via Proposition 4.19 (which identifies $z$-irreducible and $z$-strongly irreducible ideals with irreducible and strongly irreducible *$z$-ideals*). When $S$ has non-$z$ irreducible ideals, all $z$-ideals can be $z$-strongly irreducible without $S$ being arithmetical.
- **Lean counterexample & resolution**:
  - Counterexample: [`exists_not_isArithmetical_forall_isZIrreducible_isZStronglyIrreducible`](Papers/arxiv_2410_09052/IrreducibleAndNoetherian.lean) constructs the local commutative ring $S = \mathbb{Q}[X, Y]/(X^2, XY, Y^2)$, whose only $z$-ideals are $\mathfrak{m} = (X, Y)$ and $S$ (both $z$-strongly irreducible), so every $z$-irreducible ideal is $z$-strongly irreducible, yet $(X + Y) \cap ((X) + (Y)) = (X + Y) \neq 0 = ((X + Y) \cap (X)) + ((X + Y) \cap (Y))$, so $S$ is not arithmetical.
  - Resolution: Assuming in addition that every irreducible ideal of $S$ is a $z$-ideal repairs the converse ([`isArithmetical_of_forall_isIrreducible_isZIdeal_isZIrreducible`](Papers/arxiv_2410_09052/IrreducibleAndNoetherian.lean), [`isArithmetical_of_forall_isZIrreducible_isZStronglyIrreducible`](Papers/arxiv_2410_09052/IrreducibleAndNoetherian.lean)).

## Source & Attribution

- **Title**: *On $z$-ideals and $z$-closure operations of semirings, I*
- **Author(s)**: Amartya Goswami
- **Copyright**: Copyright © 2024 Amartya Goswami (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.09052 (`arXiv:2410.09052v1`); Quaest. Math., 48(3), (2025), pp. 395-415
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, and examples from Sections 2–4 of the compiled source (`arXiv:2410.09052`, `zisr.tex`) **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- Several results stated in the preprint under the bzi-semiring hypothesis (propositions characterizing $z$-prime and $z$-semiprime ideals, existence of minimal $z$-primes, multiplicative submonoid separation, and the $z$-semiprime / $z$-radical equivalence) hold unconditionally for all commutative semirings; both the unconditional theorems and their bzi-semiring specializations are provided.
- Seven statements in the preprint require additional hypotheses or domain qualifications as stated; for each one, a Lean counterexample on genuine carriers is verified alongside the amended theorem. See `## Formalization Notes` for exact details.

## Modules

- [`Papers/arxiv_2410_09052.lean`](Papers/arxiv_2410_09052/): Root umbrella module exporting the entire formalization.
- [`Preliminaries.lean`](Papers/arxiv_2410_09052/Preliminaries.lean): Section 2 — ideal products (`mul_le_inf`), arithmetical semirings (`IsArithmetical`) and Iséki's Zorn criterion (`isArithmetical_of_forall_irreducible_stronglyIrreducible`), semiprime ideals (`IsSemiprime`), prime-intersection radical representation (`radical_eq_sInf_prime`), Jacobson radical (`jacobsonRadical`), and semisimple semirings (`IsSemisimple`).
- [`ZIdeals.lean`](Papers/arxiv_2410_09052/ZIdeals.lean): Section 3 — maximal-ideal containment characterizations (`maxIdealsContaining`, `isZIdeal_iff_maxIdealsContaining_eq`, `isZIdeal_iff_maxIdealsContaining_subset`), intersection and Jacobson-radical closure, multiplicative separation and minimal primes over $z$-ideals (`isZIdeal_of_mem_minimalPrimes`), bzi-semirings (`mul_isZIdeal_iff_basicZIdeal_idempotent`), unit-interval and continuous-function examples (`UnitIntervalSemiring`, `unitIntervalPrimeZeroIdeal`, `continuousMap_primeZeroIdeal_isZIdeal`), semisimple and minimal-prime examples, colon stability (`colon_isZIdeal`, `colon_operations_isZIdeal`), the sixteen $z$-closure properties (`zClosure_isLeast` through `zClosure_mul_of_isBZISemiring`), additive closure equivalences (`zIdeal_add_closed_tfae`), and counterexamples.
- [`DistinguishedZIdeals.lean`](Papers/arxiv_2410_09052/DistinguishedZIdeals.lean): Section 4 (Part 1) — $z$-maximal ideals (`exists_le_isZMaximal`, `isZMaximal_iff_isMaximal`), $z$-prime ideals and minimal $z$-primes (`isZPrime_iff_isPrime_and_isZIdeal`, `exists_minimal_isZPrime`), repaired Prime Avoidance (`zPrime_avoidance_of_isSubtractive`, `zPrime_avoidance_of_commRing`), $z$-semiprime ideals and $z$-radicals (`isZSemiprime_iff_isSemiprime_and_isZIdeal`, `zRadical_idem`, `zRadical_mul_eq_zRadical_inf`, `isZSemiprime_tfae`, `zRadical_isLeast_isZSemiprime`), and counterexamples.
- [`IrreducibleAndNoetherian.lean`](Papers/arxiv_2410_09052/IrreducibleAndNoetherian.lean): Section 4 (Part 2) — $z$-irreducible and $z$-strongly irreducible ideals (`IsZIrreducible`, `IsZStronglyIrreducible`, $z$-closure equivalences, repaired elementwise characterization, `sInf_isZIrreducible_eq`), $z$-prime equivalence (`isZPrime_iff_isZSemiprime_and_isZStronglyIrreducible`), minimal $z$-strongly irreducible containment (`exists_minimal_isZStronglyIrreducible_le`), total-ordering criterion on $\mathrm{Id}_z(S)$ (`forall_isZIdeal_isZStronglyIrreducible_iff_linear`), arithmetical semiring characterizations (`isZIrreducible_iff_isZStronglyIrreducible_of_isArithmetical`, repaired converse `isArithmetical_of_forall_isIrreducible_isZIdeal_isZIrreducible`, `forall_isStronglyIrreducible_isZIdeal_iff_forall_isZIdeal`), $z$-Noetherian semirings (`IsZNoetherian`, `exists_finset_isZIrreducible_inf_of_isZNoetherian`, `finite_minimal_isZPrime_of_isZNoetherian`), and counterexamples.
- [`NonVacuity.lean`](Papers/arxiv_2410_09052/NonVacuity.lean): Intended-domain joint consistency and separation witnesses on `ℚ × ℚ`, `UnitIntervalSemiring × UnitIntervalSemiring`, and `ℤ`.
