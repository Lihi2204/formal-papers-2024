# On $z$-Elements of Multiplicative Lattices (`arXiv:2405.11670v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record four statement discrepancies identified during formalization of the
compiled source `main.tex` (`arXiv:2405.11670v1`, submitted 2024-05-19, revised 2025-04-29, by
Themba Dube and Amartya Goswami). Every discrepancy is accompanied by a compiling counterexample on
concrete multiplicative lattices satisfying all standing assumptions of Section 3 (compactly
generated multiplicative lattice with $\top$ compact and compact elements closed under finite
products) and a proved amended statement.

---

### 1. Minimal Prime Elements Above a $z$-Element (Section 3, Lemma 3.2(6), `main.tex:216`)

#### Note

Section 3 (`main.tex:174`) defines an element $x \in L$ to be a *$z$-element* if for all
$a, b \in L$, $\mathcal{M}_a^L = \mathcal{M}_b^L$ and $b \le x$ imply $a \le x$; Lemma
3.2(2) (`main.tex:208`) establishes the equivalence
$x \in \mathcal{Z}(L) \iff \mathsf{m}_x = x$ (so every $z$-element under this definition is a meet
of maximal elements). Under this definition, Lemma 3.2(6) (`main.tex:216`)—stating that every
prime element $p$ minimal above a $z$-element $x$ belongs to $\mathcal{Z}(L)$—does not hold in
general.

Additionally, in the proof of Theorem 3.8 (`main.tex:283`), Zorn's lemma is applied to the poset
$S = \{x \in \mathcal{Z}(L) \mid x \le p\}$, which need not be closed under joins of ascending
chains under the $\mathsf{m}_x = x$ definition (so $S$ can fail to have maximal elements). Note
that the statement of Theorem 3.8 itself ("either $p \in \mathcal{Z}(L)$ or the maximal
$z$-elements below $p$ are prime $z$-elements") remains true unconditionally and is proved
directly in `Papers.arxiv_2405_11670.isZElement_or_maximal_z_below_isPrime`.

#### Counterexample (`Papers/arxiv_2405_11670/Errata.lean`)

Let $\mathrm{ConvRatSeq} \subseteq \mathbb{Q}^{\mathbb{N}}$ be the commutative ring of convergent
rational sequences (`Papers.arxiv_2405_11670.ConvRatSeq`), and let $L = \mathrm{Ideal}(\mathrm{ConvRatSeq})$.
Then $L$ is a semisimple, compactly generated multiplicative lattice with $\top$ compact and
compact elements closed under finite products, and $\bot \in \mathcal{Z}(L)$. In
`Papers.arxiv_2405_11670.ConvRatSeq.erratum_lemma3_2_6_counterexample`, we construct a minimal prime
ideal $P$ over $\bot$ whose unique containing maximal ideal is
$M_\infty = \{f \mid \lim f = 0\}$, so $\mathsf{m}_P = M_\infty \supsetneq P$ (separated by
$n \mapsto (n + 1)^{-1}$) and thus $P \notin \mathcal{Z}(L)$. The same theorem verifies that
$\{x \in \mathcal{Z}(L) \mid x \le P\}$ has no maximal element.

#### Amended Statement (`Papers/arxiv_2405_11670/ZElements.lean`)

When the defining condition of a $z$-element is restricted to compact elements $a, b \in L$
(`Papers.arxiv_2405_11670.IsCompactZElement`, matching Mason's ring-theoretic definition of
$z$-ideals), both results hold in full generality:
- `Papers.arxiv_2405_11670.isCompactZElement_of_isMinimalPrimeOver`: every minimal prime element
  above a compact $z$-element is a compact $z$-element.
- `Papers.arxiv_2405_11670.isCompactZElement_or_maximal_below_isPrime`: in a semisimple
  compact-product-generated multiplicative lattice, for every prime $p$, either $p$ is a compact
  $z$-element or maximal compact $z$-elements below $p$ exist and are all prime compact
  $z$-elements.

---

### 2. Preimages and Kernels of Multiplicative Lattice Homomorphisms (Section 3, Propositions 3.11 and 3.12, `main.tex:315–337`)

#### Note

At `main.tex:315`, a multiplicative lattice homomorphism $\phi \colon L \to L'$ is defined only to
preserve $\le$, binary joins, and binary meets, while Propositions 3.11 and 3.12
(`main.tex:317–337`) treat $\phi^{-1}(y)$ simultaneously as a set-theoretic fiber
("every element of $\phi^{-1}(j)$ is a $z$-element", $\mathcal{K}(\phi) = \phi^{-1}(0) \subseteq \mathcal{Z}(L)$)
and as a single element of $L$ satisfying the Galois adjunction $\phi(a) \le m \iff a \le \phi^{-1}(m)$
(`main.tex:324`). Furthermore, Proposition 3.11 fixes $j \in \mathcal{Z}(L')$ outside the
bi-implication, and Proposition 3.12 uses an inclusion $\phi^{-1}(\bigwedge_i a_i) \subseteq \phi^{-1}(a_i)$
(`main.tex:336`) that fails for set-theoretic fibers.

#### Counterexample (`Papers/arxiv_2405_11670/Errata.lean`)

In `Papers.arxiv_2405_11670.erratum_prop3_11_and_3_12_counterexample`, take the finite frames
$L = \mathrm{OfFrame}(\mathrm{Fin}\,3)$ and $L' = \mathrm{OfFrame}(\mathrm{Bool} \times \mathrm{Bool})$,
and the complete quantale/frame homomorphism `collapseHom` sending $0 \mapsto (\bot,\bot)$ and
$1, 2 \mapsto (\top,\top)$ (which preserves arbitrary joins, binary meets, multiplication, and
$\top$). Every maximal element $m \in \mathcal{M}(L') = \{(\top,\bot), (\bot,\top)\}$ has
$\phi^{-1}(m) = \emptyset \subseteq \mathcal{Z}(L)$ and $(\top,\bot) \wedge (\bot,\top) = \bot$,
yet $0 \in \phi^{-1}(\bot)$ is not a $z$-element of $L$ (since $\mathcal{Z}(L) = \{1, 2\}$).

#### Amended Statements (`Papers/arxiv_2405_11670/ZElements.lean`)

For a quantale homomorphism $\phi \colon L \to L'$ (`MultiplicativeLattice.QuantaleHom`) with
canonical right adjoint $\phi_*(y) = \bigvee \{x \in L \mid \phi(x) \le y\}$:
- `Papers.arxiv_2405_11670.rightAdjoint_isZElement_iff`:
  $(\forall j \in \mathcal{Z}(L'),\; \phi_*(j) \in \mathcal{Z}(L)) \iff
   (\forall m \in \mathcal{M}(L'),\; \phi_*(m) \in \mathcal{Z}(L))$.
- `Papers.arxiv_2405_11670.rightAdjoint_bot_isZElement_of_iInf_eq_bot`: if
  $\bigwedge_{i \in I} a_i = \bot$ and $\phi_*(a_i) \in \mathcal{Z}(L)$ for all $i \in I$, then
  $\phi_*(\bot) \in \mathcal{Z}(L)$.
- `Papers.arxiv_2405_11670.kernel_subset_isZElement_of_iInf_eq_bot`: for nonempty $I$, if
  $\bigwedge_{i \in I} a_i = \bot$ and $\{x \in L \mid \phi(x) \le a_i\} \subseteq \mathcal{Z}(L)$
  for all $i \in I$, then $\phi^{-1}(\bot) \subseteq \mathcal{Z}(L)$.

---

### 3. Binary vs. Arbitrary Join Closure of $\mathcal{Z}(L)$ (Section 4, Proposition 4.6, `main.tex:459–474`)

#### Note

Proposition 4.6 (`main.tex:459–470`) asserts that closure of $\mathcal{Z}(L)$ under
binary joins (1) is equivalent to closure of $\mathcal{Z}(L)$ under arbitrary joins (3). The proof
of (1) $\Rightarrow$ (3) at `main.tex:473` infers from $b \le \bigvee_{i \in I} a_i$ that
$b \le \bigvee_{j \in J} a_j$ for a finite subset $J \subseteq I$ using compact generation of $L$;
however, this step requires $b$ to be compact, not an arbitrary element of $L$. While
(1) $\Leftrightarrow$ (2) and (3) $\Leftrightarrow$ (4) hold unconditionally, (1) $\Rightarrow$ (3)
fails under the paper's `IsZElement` definition even for countable nonempty ascending chains in
ideal lattices of commutative rings.

#### Counterexample (`Papers/arxiv_2405_11670/Errata.lean`)

In `Papers.arxiv_2405_11670.ConvRatSeq.erratum_prop4_2_counterexample`, on
$L = \mathrm{Ideal}(\mathrm{ConvRatSeq})$, every binary join of $z$-elements is a $z$-element
(`isZElement_sup_ideal_convRatSeq`), yet the strictly ascending chain of $z$-elements
$a_k = \bigwedge_{n \ge k} M_n$ ($k \in \mathbb{N}$) has join
$\bigvee_{k \in \mathbb{N}} a_k = \{f \mid f \text{ finitely supported}\} \subsetneq M_\infty =
\mathsf{m}_{\bigvee_k a_k}$, which is not a $z$-element.

#### Amended Statements (`Papers/arxiv_2405_11670/ZClosure.lean`)

- `Papers.arxiv_2405_11670.isZElement_sup_iff_zClosure_sup`: unconditional (1) $\Leftrightarrow$ (2).
- `Papers.arxiv_2405_11670.isZElement_sSup_iff_zClosure_sSup`: unconditional (3) $\Leftrightarrow$ (4).
- `Papers.arxiv_2405_11670.isCompactZElement_sSup_of_sup_closed`: for compact $z$-elements
  (`IsCompactZElement`), binary-join closure implies closure under all nonempty arbitrary joins.

---

### 4. Surjective Multiplicative Lattice Homomorphisms and Quantic Nuclei (Subsection 4.1, Theorem 4.9, `main.tex:517–522`)

#### Note

Theorem 4.9 (`main.tex:517–522`) adapts Niefield–Rosenthal [NR88, Theorem 2.1] to the $z$-closure
operator $\mathrm{c}\ell \colon L \to \mathcal{Z}(L)$, stating: "If $\mathrm{c}\ell$ is a quantic
nucleus, then $\mathcal{Z}(L)$ is a multiplicative lattice via $a \odot b = \mathrm{c}\ell(ab)$;
and $\mathrm{c}\ell \colon L \to \mathcal{Z}(L)$ is a multiplicative lattice homomorphism.
Moreover, every surjective multiplicative lattice homomorphism arises (up to isomorphism) in this
manner." Read literally with $\mathrm{c}\ell$ fixed, not every surjective multiplicative lattice
homomorphism arises from $\mathrm{c}\ell$: it arises from an *arbitrary* quantic nucleus
$j = \phi_* \circ \phi$ on $L$ (as in [NR88, Theorem 2.1]), where "multiplicative lattice
homomorphism" means a quantale homomorphism preserving arbitrary joins, multiplication, and
$\top$.

#### Counterexample (`Papers/arxiv_2405_11670/Errata.lean`)

In `Papers.arxiv_2405_11670.erratum_thm4_5_literal_counterexample`, the identity homomorphism on
`OfFrame (Fin 3)` is a surjective multiplicative lattice homomorphism, while
`ZElements (OfFrame (Fin 3))` has cardinality $2 \neq 3 = |\mathrm{OfFrame}(\mathrm{Fin}\,3)|$,
so `OfFrame (Fin 3)` is not isomorphic to `ZElements (OfFrame (Fin 3))`.

#### Amended Statements (`PaperLib/Order/MultiplicativeLattice/QuanticNucleus.lean` & `Papers/arxiv_2405_11670/ZClosure.lean`)

- `MultiplicativeLattice.QuanticNucleus.Fixed.instIsIntegral`,
  `Papers.arxiv_2405_11670.ZElements.zClosureHom`, and
  `Papers.arxiv_2405_11670.ZElements.zClosureHom_surjective` establish the first part for
  $\mathrm{c}\ell \colon L \to \mathcal{Z}(L)$.
- `MultiplicativeLattice.QuanticNucleus.ofSurjectiveHom`,
  `MultiplicativeLattice.QuanticNucleus.fixedIsoOfSurjective`, and
  `MultiplicativeLattice.QuanticNucleus.fixedIsoOfSurjective_comp_toFixedHom` establish the full
  Niefield–Rosenthal factorization for every surjective quantale homomorphism $\phi \colon L \to L'$
  via the induced quantic nucleus $j_\phi = \phi_* \circ \phi$.

## Source & Attribution

- **Title**: *On $z$-elements of multiplicative lattices*
- **Authors**: Themba Dube, Amartya Goswami
- **Copyright**: Copyright © 2024 Themba Dube and Amartya Goswami (retained by the authors under
  the license below)
- **Source**: <https://arxiv.org/abs/2405.11670> (`arXiv:2405.11670v1`, submitted 2024-05-19,
  revised 2025-04-29; published in *Algebra Universalis* 86(4), 2025, pp. 1–23)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work is licensed as-is and without warranties of any
  kind (see Section 5 of the CC BY 4.0 legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules, and `README.md` are
  an AI-generated formalization adapted from the source preprint, translating its definitions,
  statements, and proofs into Lean 4 (with formalizations of statement discrepancies and repaired
  formulations documented in `## Formalization Notes`). No endorsement by or affiliation with the original
  authors or copyright holders is implied.

## Scope

This formalization covers all formalizable compiled definitions, lemmas, propositions, theorems,
and corollaries in Sections 2–5 of `main.tex` (`arXiv:2405.11670v1`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s
and zero external axiom pillars.

Four compiled-source statement discrepancies are documented in `## Formalization Notes`, each
accompanied by a compiling counterexample on genuine multiplicative lattices (`Ideal ConvRatSeq`,
`OfFrame (Fin 3)`, `OfFrame (Bool × Bool)`) satisfying all standing hypotheses of the paper,
together with proved amended formulations.

## Section-to-Module Mapping

| Paper Section | Content | Lean Module(s) |
|:--- |:--- |:--- |
| Section 2 | Multiplicative lattices, basic multiplication laws (Lemma 2.1), maximal and prime elements (Lemma 2.2), radicals, ideal lattices, von Neumann regular multiplicative lattices, and quantic nuclei | `PaperLib.Order.MultiplicativeLattice.Basic`, `PaperLib.Order.MultiplicativeLattice.Noether`, `PaperLib.Order.MultiplicativeLattice.Regular`, `PaperLib.Order.MultiplicativeLattice.QuanticNucleus` |
| Section 3 | $\mathcal{M}_a$, $\mathsf{m}_a$, $z$-elements, Lemma 3.2, residuals (Proposition 3.4, Corollary 3.5) and annihilators (Corollary 3.6), quasi-local $pz$-lattices (Proposition 3.7), maximal $z$-elements below a prime (Theorem 3.8), $szi$-characterization (Theorem 3.9, Corollary 3.10), homomorphism right adjoints (Propositions 3.11–3.12), and regular multiplicative lattices (Theorem 3.13) | `Papers.arxiv_2405_11670.ZElements` |
| Section 4 & Subsection 4.1 | $z$-closure operator $\mathrm{c}\ell$, Proposition 4.4 (13 properties), join closure (Proposition 4.6), $pz$-characterization (Proposition 4.7), quantic nucleus identities (Proposition 4.8), multiplicative lattice and compact frame structure on $\mathcal{Z}(L)$ (Theorems 4.9–4.10) | `Papers.arxiv_2405_11670.ZClosure` |
| Section 5 | $z$-strongly irreducible and $z$-irreducible elements (Lemma 5.1, Proposition 5.2), minimal $z$-strongly irreducible elements (Proposition 5.3), total order criterion (Proposition 5.4), finite $z$-irreducible decomposition in $z$-Noetherian lattices (Theorem 5.5), $z$-prime (Proposition 5.6), minimal $z$-primes (Propositions 5.7–5.8), $z$-semiprime (Propositions 5.9–5.10), and $z$-primary (Proposition 5.11) elements | `Papers.arxiv_2405_11670.ZStarElements` |
| Witnesses & Counterexamples | Concrete intended-domain witnesses (`Ideal ℤ`, `OfFrame (Fin 3)`, `OfFrame (Bool × Bool)`) and compiling counterexamples for the statement discrepancies in `## Formalization Notes` | `Papers.arxiv_2405_11670.Errata` |

## Verification

```bash
lake build
lake exe axioms --module Papers.arxiv_2405_11670.ZElements \
  --module Papers.arxiv_2405_11670.ZClosure \
  --module Papers.arxiv_2405_11670.ZStarElements \
  --module Papers.arxiv_2405_11670.Errata
```
