# Formalization of `arXiv:2407.17612`: *New Topologies Derived from the Old One via Ideals*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record eight statement discrepancies observed while formalizing the compiled source
`main.tex` (lines 1–1120 up to `\end{document}`, `arXiv:2407.17612v1`,
*New topologies derived from the old one via ideals* / *Topologies derived from the old one via
ideals*, F. Y. Issaka and M. Özkoç). Each entry below cites the exact compiled location, supplies a
compiling Lean 4 counterexample satisfying all standing assumptions of the paper, and points to the
amended theorem.

1. **Bottom ideal in the pairwise-equality characterization of minimal ideals (Section 3,
   Theorem 3.8, lines 217–219)**:
   - *Source statement*: A proper ideal $\mathcal{I}$ on $X$ is minimal if and only if $A = B$ for
     all $A, B \in \mathcal{I} \setminus \{\emptyset\}$.
   - *Discrepancy*: The definition of minimal ideal (Definition 3.7, lines 214–216) explicitly
     requires $\mathcal{I} \neq \{\emptyset\}$, whereas Theorem 3.8 omits
     $\mathcal{I} \neq \{\emptyset\}$. For the bottom ideal $\mathcal{I} = \{\emptyset\}$, the
     condition on nonempty members holds vacuously, even though $\{\emptyset\}$ is proper on any
     nonempty set $X$ and is not minimal.
   - *Counterexample & repair*: [`exists_isProper_forall_eq_not_isMinimal`](Papers/arxiv_2407_17612/MaximalMinimal.lean)
     constructs the bottom ideal $\bot = \{\emptyset\}$ on $\mathbb{R}$, which is proper and
     satisfies the pairwise-equality condition while failing `IsMinimal`;
     [`isMinimal_iff_ne_bot_and_forall_eq`](Papers/arxiv_2407_17612/MaximalMinimal.lean) adds the missing hypothesis
     `I ≠ ⊥`.

2. **One-point space in the duality between $\mathcal{I}(A)$ minimal and $\mathcal{I}_\epsilon(A)$
   maximal (Section 3, Theorem 3.10, lines 245–247)**:
   - *Source statement*: For any nonempty set $X$ and $A \subseteq X$, $\mathcal{I}(A)$ is minimal
     if and only if $\mathcal{I}_\epsilon(A)$ is maximal.
   - *Discrepancy*: When $|X| = 1$ and $A = X$, $\mathcal{I}_\epsilon(X) = \{\emptyset\}$ is maximal
     (as every subset of $X$ is either $\emptyset$ or $X$, whose complement is $\emptyset$), whereas
     $\mathcal{I}(X) = 2^X$ is not proper and therefore cannot be minimal.
   - *Counterexample & repair*:
     [`exists_nonempty_complPrincipal_isMaximal_not_isMinimal_principal`](Papers/arxiv_2407_17612/MaximalMinimal.lean)
     exhibits $X = \mathrm{Unit}$ and $A = \mathrm{Set.univ}$;
     [`isMinimal_principal_iff_isMaximal_complPrincipal_of_ne_univ`](Papers/arxiv_2407_17612/MaximalMinimal.lean) repairs
     the equivalence under `A ≠ Set.univ`, and
     [`isMinimal_principal_iff_isMaximal_complPrincipal`](Papers/arxiv_2407_17612/MaximalMinimal.lean) repairs it for all
     $A \subseteq X$ under `[Nontrivial X]`.

3. **Infinite sets in the singleton complement-principal characterization of maximal ideals
   (Section 3, Corollary 3.11, lines 285–287)**:
   - *Source statement*: A proper ideal $\mathcal{I}$ on $X$ is maximal if and only if there exists
     a singleton $A \subseteq X$ such that $\mathcal{I} = \mathcal{I}_\epsilon(A)$.
   - *Discrepancy*: On any infinite set $X$, the ideal $\mathcal{I}_f$ of finite subsets is proper
     and extends to a maximal (non-principal) ideal $\mathcal{I}$ by Krull's theorem. Since every
     singleton belongs to $\mathcal{I}_f \subseteq \mathcal{I}$, whereas $\{x\} \notin
     \mathcal{I}_\epsilon(\{x\})$, such an ideal $\mathcal{I}$ cannot equal
     $\mathcal{I}_\epsilon(A)$ for any singleton $A$.
   - *Counterexample & repair*:
     [`exists_infinite_isMaximal_ne_complPrincipal_singleton`](Papers/arxiv_2407_17612/MaximalMinimal.lean) exhibits a
     maximal ideal on $\mathbb{N}$ extending `Order.Ideal.finite ℕ` that is not of the form
     `complPrincipal A` for any singleton $A$;
     [`isMaximal_iff_exists_singleton_complPrincipal`](Papers/arxiv_2407_17612/MaximalMinimal.lean) proves the full
     equivalence under `[Finite X]`,
     [`isMaximal_and_principal_iff_exists_singleton_complPrincipal`](Papers/arxiv_2407_17612/MaximalMinimal.lean)
     characterizes singleton complement-principal ideals on arbitrary types $X$ as maximal
     principal ideals, while
     [`isMaximal_of_eq_complPrincipal_singleton`](Papers/arxiv_2407_17612/MaximalMinimal.lean) retains the unconditional
     backward implication.

4. **Set inclusion and ambient-set membership in the three-point ideal-quotient example (Section 4,
   Example 4.5, lines 388–396)**:
   - *Source statement*: With $X = \{a, b, c\}$, $\mathcal{I} = \{\emptyset, \{a\}\}$,
     $\mathcal{J} = \{\{a\}, \{a, c\}\}$, and $\mathcal{J}' = \{\{a\}, \{a, b\}, \{a, c\}\}$, item
     $(a)$ writes $(\mathcal{I} : \mathcal{J}') \subseteq (\mathcal{I} : \mathcal{J})$ with
     $\mathcal{J} \nsubseteq \mathcal{J}'$, and item $(b)$ writes $(\mathcal{I}: \mathcal{J}') =
     \mathcal{I}$ with $X \notin \mathcal{J}$.
   - *Discrepancy*: With $\mathcal{J}' = \{\{a\}, \{a, b\}, \{a, c\}\}$, every element of
     $\mathcal{J} = \{\{a\}, \{a, c\}\}$ belongs to $\mathcal{J}'$, so $\mathcal{J} \subseteq
     \mathcal{J}'$ holds rather than failing. Furthermore, part $(b)$ relates $(\mathcal{I}:
     \mathcal{J}') = \mathcal{I}$ to the converse of Theorem 4.3(d), which asks for $X
     \notin \mathcal{J}'$ (which also holds here, in addition to $X \notin \mathcal{J}$). Removing
     $\{a\}$ from $\mathcal{J}'$ to take $\mathcal{J}' = \{\{a, b\}, \{a, c\}\}$ preserves
     $(\mathcal{I} : \mathcal{J}') = \mathcal{I}$ while simultaneously making $\mathcal{J}
     \nsubseteq \mathcal{J}'$ and $X \notin \mathcal{J}'$.
   - *Counterexample & repair*: [`example_idealQuotient_paper_subset_true`](Papers/arxiv_2407_17612/QuotientAnnihilator.lean)
     verifies $\mathcal{J} \subseteq \mathcal{J}'$ for the original $\mathcal{J}'$, and
     [`example_idealQuotient_nonreversible`](Papers/arxiv_2407_17612/QuotientAnnihilator.lean) verifies all claimed
     non-reversibility properties for the corrected $\mathcal{J}' = \{\{a, b\}, \{a, c\}\}$ on
     `Fin 3`.

5. **Double annihilator of a non-faithful ideal (Section 5, Theorem 5.8, lines 522–524)**:
   - *Source statement*: If $\mathcal{I}$ is not a faithful ideal on $X$, then
     $\mathrm{Ann}(\mathrm{Ann}(\mathcal{I})) = \mathcal{I}$.
   - *Discrepancy*: For any family $\mathcal{J} \subseteq 2^X$,
     $\mathrm{Ann}(\mathrm{Ann}(\mathcal{J})) = \mathcal{I}(\bigcup \mathcal{J})$ is always the
     principal ideal generated by $\bigcup \mathcal{J}$. Thus $\mathrm{Ann}(\mathrm{Ann}(\mathcal{I}))
     = \mathcal{I}$ holds if and only if $\bigcup \mathcal{I} \in \mathcal{I}$ (equivalently,
     $\mathcal{I}$ is principal), which always holds on finite $X$ but can fail on infinite $X$ even
     when $\mathcal{I}$ is proper and non-faithful. In the paper's proof, taking $T = \bigcap \{A
     \setminus I \mid I \cap A \neq \emptyset\}$ omits nonemptiness of $T$ (e.g., when $A$ is a
     union of finite members of $\mathcal{I}$).
   - *Counterexample & repair*:
     [`exists_not_isFaithful_annihilator_annihilator_ne`](Papers/arxiv_2407_17612/QuotientAnnihilator.lean) constructs the
     proper non-faithful ideal $\mathcal{I}(\{0\}^c) \sqcap \mathcal{I}_f$ on $\mathbb{N}$, for
     which $\mathrm{Ann}(\mathrm{Ann}(\mathcal{I})) = \mathcal{I}(\{0\}^c) \neq \mathcal{I}$.
     [`annihilator_annihilator_eq_principal_sUnion`](Papers/arxiv_2407_17612/QuotientAnnihilator.lean) proves the exact
     identity $\mathrm{Ann}(\mathrm{Ann}(\mathcal{J})) = \mathcal{I}(\bigcup \mathcal{J})$,
     [`annihilator_annihilator_eq_self_iff`](Papers/arxiv_2407_17612/QuotientAnnihilator.lean) characterizes equality with
     $\mathcal{I}$ by $\bigcup \mathcal{I} \in \mathcal{I}$, and
     [`annihilator_annihilator_eq_self_of_finite`](Papers/arxiv_2407_17612/QuotientAnnihilator.lean) recovers the result for
     all ideals on finite $X$.

6. **Properness hypothesis in the minimal-ideal / maximal-annihilator equivalence (Section 5,
   Corollary 5.10, lines 575–577)**:
   - *Source statement*: An ideal $\mathcal{I}$ on $X$ is minimal if and only if
     $\mathrm{Ann}(\mathcal{I})$ is maximal on $X$.
   - *Discrepancy*: On a one-element set $X = \{*\}$, the improper ideal $\mathcal{I} = 2^X$ has
     $\mathrm{Ann}(2^X) = \{\emptyset\}$, which is maximal, while $2^X$ is not proper and hence not
     minimal. (On any set with at least two points, $\mathrm{Ann}(2^X) = \{\emptyset\}$ is not
     maximal.)
   - *Counterexample & repair*:
     [`exists_nonempty_isMaximal_annihilator_not_isMinimal`](Papers/arxiv_2407_17612/QuotientAnnihilator.lean) exhibits
     $X = \mathrm{Unit}$ and $\mathcal{I} = \top$;
     [`isMinimal_iff_isMaximal_annihilator_of_isProper`](Papers/arxiv_2407_17612/QuotientAnnihilator.lean) repairs the
     equivalence under `I.IsProper`, and
     [`isMinimal_iff_isMaximal_annihilator`](Papers/arxiv_2407_17612/QuotientAnnihilator.lean) repairs it unconditionally
     under `[Nontrivial X]`.

7. **Argument order in annihilator difference invariance of the sharp operator (Section 6,
   Theorem 6.3, line 646, part $(g)$)**:
   - *Source statement*: If $A \in \mathrm{Ann}(\mathcal{I})$, then $(A \cup B)^\sharp = B^\sharp =
     (A \setminus B)^\sharp$.
   - *Discrepancy*: Because $A^\sharp(\mathcal{I}, \tau) = A^*(\mathrm{Ann}(\mathcal{I}), \tau)$,
     standard ideal invariance for the local function gives $(B \setminus A)^\sharp = B^\sharp$ when
     $A \in \mathrm{Ann}(\mathcal{I})$, rather than $(A \setminus B)^\sharp = B^\sharp$. When $A
     \in \mathrm{Ann}(\mathcal{I})$, one always has $A \setminus B \in \mathrm{Ann}(\mathcal{I})$
     and hence $(A \setminus B)^\sharp = \emptyset$, regardless of $B^\sharp$.
   - *Counterexample & repair*:
     [`exists_mem_annihilator_sharpFunction_sdiff_ne`](Papers/arxiv_2407_17612/SharpTopology.lean) takes Euclidean
     $\mathbb{R}$, $\mathcal{I} = \mathcal{I}(\{0\})$, $A = \{1\} \in \mathrm{Ann}(\mathcal{I})$,
     and $B = \{0\}$, giving $(A \setminus B)^\sharp = \emptyset \neq \{0\} = B^\sharp$;
     [`sharpFunction_sdiff_of_mem_annihilator`](Papers/arxiv_2407_17612/SharpTopology.lean) proves the true identity
     $(B \setminus A)^\sharp = B^\sharp$.

8. **Complement condition in the interior identity for $\Psi$ (Section 6, Corollary 6.16, lines
   836–844, part $(b)$ at line 843)**:
   - *Source statement*: If $A \in \mathrm{Ann}(\mathcal{I})$, then $\Psi(A) = \mathrm{int}(A)$.
   - *Discrepancy*: By definition $\Psi(A) = X \setminus (X \setminus A)^*$, so Corollary 6.5(b)
     applied to $X \setminus A$ yields $\Psi(A) = \mathrm{int}(A)$ under the hypothesis
     $X \setminus A \in \mathrm{Ann}(\mathcal{I})$ (matching part $(a)$'s condition $X
     \setminus A \in \mathcal{I}$ for $\Psi^\sharp(A) = \mathrm{int}(A)$), rather than $A \in
     \mathrm{Ann}(\mathcal{I})$.
   - *Counterexample & repair*: [`exists_mem_annihilator_psiOp_ne_interior`](Papers/arxiv_2407_17612/SharpTopology.lean)
     takes Euclidean $\mathbb{R}$, $\mathcal{I} = \mathcal{I}(\{0\})$, and $A = \{0\}^c \in
     \mathrm{Ann}(\mathcal{I})$, giving $\Psi(A) = \mathbb{R} \neq \{0\}^c = \mathrm{int}(A)$;
     [`psiOp_eq_interior_of_compl_mem_annihilator`](Papers/arxiv_2407_17612/SharpTopology.lean) proves $\Psi(A) =
     \mathrm{int}(A)$ under $A^c \in \mathrm{Ann}(\mathcal{I})$.

## Source & Attribution

- **Title**: *Topologies derived from the old one via ideals* (preprint body title: *New topologies
  derived from the old one via ideals*)
- **Author(s)**: Faical Yacine Issaka, Murad Özkoç
- **Copyright**: Copyright © 2024 Faical Yacine Issaka, Murad Özkoç (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.17612 (`arXiv:2407.17612v1`, submitted 2024-07-24); arXiv
  math.GN (2024), `main.tex`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2407_17612/*.lean`)
  and the companion `README.md` are an AI-generated mathematical formalization adapted from the
  source preprint. No endorsement by or affiliation with the original authors or copyright holders
  is implied.

## Scope & Foundations

This directory formalizes the compiled mathematical content of `arXiv:2407.17612`
(`main.tex`, lines 1–1120 up to `\end{document}`) in Lean 4
(`v4.36.0`, `module` system) under `namespace Papers.arxiv_2407_17612`, proved in Lean with
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero
`megatheorem` axioms, and zero open-conjecture hypotheses:

- **Preliminaries, Maximal Ideals, and Minimal Ideals (Sections 2–3)**: the Natkaniec
  $\Psi$-operator $\Psi_{(\tau, \mathcal{I})}(A) = (A^c)^*{}^c$, Hayashi–Samuel ideal topological
  spaces, intersection-union identities for local functions and ideal topologies,
  complement-principal ideals $\mathcal{I}_\epsilon(A) = \{B \subseteq X \mid B \cap A = \emptyset\}
  = \mathcal{I}(A^c)$, prime and complement characterizations of maximal ideals, the dichotomy and
  $T_0$ separation theorem for $\tau^*(\mathcal{I})$, order-atom and cardinality-$2$ / singleton
  characterizations of minimal ideals, duality between minimal principal ideals and maximal
  complement-principal ideals, and the finite-carrier and principal-ideal classifications of
  maximal ideals.
- **Ideal Quotients and Annihilators (Sections 4–5)**: the ideal quotient $(\mathcal{I}:
  \mathcal{J})$, basic order/antitonicity/infimum identities, finite non-reversibility witnesses on
  a three-element set, maximal-ideal characterizations via ideal quotients, annihilators
  $\mathrm{Ann}(\mathcal{J}) = (\bot : \mathcal{J})$ and singleton annihilators $\mathrm{Ann}_A$,
  faithful set families, faithfulness of topologies and finite-subset ideals, the general double
  annihilator formula $\mathrm{Ann}(\mathrm{Ann}(\mathcal{J})) = \mathcal{I}(\bigcup
  \mathcal{J})$, duality between minimal ideals and maximal annihilators, and the Hayashi–Samuel
  characterization of dense sets.
- **Sharp Operator and Sharp Topology (Section 6)**: the sharp operator $A^\sharp(\mathcal{I},
  \tau)$, its identification $A^\sharp(\mathcal{I}, \tau) = A^*(\mathrm{Ann}(\mathcal{I}), \tau)$,
  monotonicity, closedness, finite-union additivity, annihilator invariance, closure partition
  $A^\sharp \cup A^* = \overline{A}$, the Kuratowski closure operator $\mathrm{cl}^\sharp(A) = A
  \cup A^\sharp$, the sharp topology $\tau^\sharp(\mathcal{I}) = \tau^*(\mathrm{Ann}(\mathcal{I}))
  \le \tau$, a three-point independence witness between $\tau^*(\mathcal{I})$ and
  $\tau^\sharp(\mathcal{I})$, the dual sharp operator $\Psi^\sharp(A) = (A^c)^\sharp{}^c$, the
  open-set decomposition $\tau = \tau^*(\mathcal{I}) \cap \tau^\sharp(\mathcal{I})$, and
  consequences for minimal and maximal ideals.
- **Continuity Decomposition and Applications (Sections 7–8)**: $*$-continuity and
  $\sharp$-continuity, equivalence with continuity for $\tau^*(\mathcal{I})$ and
  $\tau^\sharp(\mathcal{I})$, counterexamples on $\mathbb{R}$ showing that neither implication
  reverses, decomposition of continuity into $*$- and $\sharp$-continuity, density of $\mathbb{Q}$
  in Euclidean $\mathbb{R}$ via $\mathrm{Ann}_{\mathbb{Q}}$, Hausdorff preservation under
  $\tau^\sharp(\mathcal{I})$, Hausdorff topologies on $\mathbb{R}$ in which $\mathbb{Q}$ is dense
  while the irrationals are not dense or in which $\mathbb{Q}$ is clopen, and disconnectedness of
  $(X, \tau^\sharp(\mathcal{I}(F)))$ for nonempty proper closed $F \subseteq X$ (instantiated on
  $\mathbb{R}$ with $F = \mathbb{N}$).

Eight statement discrepancies in the compiled preprint require explicit scope conditions or
index/complement corrections and are formalized with compiling counterexamples on genuine carriers
in `## Formalization Notes`.

## Module Mapping

| Source Section (`main.tex`) | Mathematical Content | Lean Module |
|:--- |:--- |:--- |
| §2–3 (lines 97–287) | $\Psi$-operator, Hayashi–Samuel spaces, ideal infimum laws, $\mathcal{I}_\epsilon(A)$, maximal and minimal ideal characterizations, $T_0$ separation for $\tau^*$, minimal–maximal duality, finite-set maximal classification | [`MaximalMinimal.lean`](Papers/arxiv_2407_17612/MaximalMinimal.lean) |
| §4–5 (lines 289–603) | Ideal quotient $(\mathcal{I} : \mathcal{J})$, finite quotient examples, annihilator $\mathrm{Ann}(\mathcal{J})$, faithful families, $\mathcal{I}_f$, $\mathrm{Ann}(\mathrm{Ann}(\mathcal{J})) = \mathcal{I}(\bigcup \mathcal{J})$, minimal–annihilator duality, density criterion | [`QuotientAnnihilator.lean`](Papers/arxiv_2407_17612/QuotientAnnihilator.lean) |
| §6 (lines 605–927) | Sharp operator $A^\sharp$, $A^\sharp = A^*(\mathrm{Ann}(\mathcal{I}))$, $A^\sharp \cup A^* = \overline{A}$, Kuratowski closure $\mathrm{cl}^\sharp$, sharp topology $\tau^\sharp$, $\Psi^\sharp$, $\tau = \tau^* \cap \tau^\sharp$, minimal/maximal consequences | [`SharpTopology.lean`](Papers/arxiv_2407_17612/SharpTopology.lean) |
| §7–8 (lines 931–1038) | $*$- and $\sharp$-continuity, continuity decomposition, $\mathbb{R}$ counterexamples, density of $\mathbb{Q}$, Hausdorff preservation, Hausdorff spaces on $\mathbb{R}$ with $\mathbb{Q}$ clopen / irrationals non-dense / $\mathcal{I}(\mathbb{N})$ disconnected | [`ContinuityApplications.lean`](Papers/arxiv_2407_17612/ContinuityApplications.lean) |

## Verification

```bash
lake build
lake exe runLinter --no-build Papers.arxiv_2407_17612.MaximalMinimal \
  Papers.arxiv_2407_17612.QuotientAnnihilator Papers.arxiv_2407_17612.SharpTopology \
  Papers.arxiv_2407_17612.ContinuityApplications
lake exe module-system Papers.arxiv_2407_17612.MaximalMinimal \
  Papers.arxiv_2407_17612.QuotientAnnihilator Papers.arxiv_2407_17612.SharpTopology \
  Papers.arxiv_2407_17612.ContinuityApplications
lake exe axioms --module Papers.arxiv_2407_17612.ContinuityApplications
```
