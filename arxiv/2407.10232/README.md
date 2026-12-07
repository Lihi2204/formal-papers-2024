# Rings Whose Non-Invertible Elements are Weakly Nil-Clean (`arXiv:2407.10232v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peter Danchev, Arash Javan, Omid Hasanzadeh, and Ahmad Moussavi, *"Rings
Whose Non-Invertible Elements are Weakly Nil-Clean"*, `arXiv:2407.10232v1`, verified under standard
Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`).

## Formalization Notes

The notes below record mathematical statement discrepancies encountered while formalizing Peter Danchev,
Arash Javan, Omid Hasanzadeh, and Ahmad Moussavi, *"Rings Whose Non-Invertible Elements are Weakly
Nil-Clean"*, `arXiv:2407.10232v1` (`main.tex`), under standard Lean
axioms. Standard tacit ring-theoretic conventions (such as non-triviality `[Nontrivial R]` when a
ring is asserted to be local or when projections from products use non-units `(a, 0)`, and positive
exponents or matrix sizes `1 ≤ n`) are incorporated directly into the Lean typeclass and index
hypotheses rather than listed here.

### 1. Infinite Index Sets in Compiled Corollary 2.24 (`\label{corollary 2.23}`, `main.tex` lines 808–810)

- **Source statement**: Compiled Corollary 2.24 (`\label{corollary 2.23}`, lines 808–810 of
  `main.tex` in `arXiv:2407.10232v1`; shifted by one from its LaTeX
  label due to the unlabelled Corollary 2.10 at lines 473–483) states that for a direct product
  $L = \prod_{i \in I} R_i$ of rings $R_i \cong R$ with $\lvert I \rvert \ge 3$, $L$ is a GWNC ring
  if and only if $L$ is a GNC ring, if and only if $L$ is nil-clean, if and only if $R$ is
  nil-clean, without restricting the index set $I$ to be finite.
- **Discrepancy for infinite $I$**: While the downward implication ($\prod_{i \in I} R_i$ GWNC with
  $\lvert I \rvert \ge 3$ implies $R$ is nil-clean) holds for arbitrary index sets $I$, the upward
  implication ($R$ nil-clean implies $\prod_{i \in I} R_i$ is GWNC, GNC, or nil-clean) does not hold
  for infinite $I$ when nilpotent elements of $R$ have unbounded nilpotency indices. Specifically,
  over $I = \mathbb{N}$, let
  $$R = \mathbb{F}_2[X_0, X_1, X_2, \dots] \big/ \langle X_k^{k+2} : k \in \mathbb{N} \rangle.$$
  Every element of $R$ decomposes as the sum of its constant term in $\{0, 1\}$ (an idempotent) and
  a polynomial with zero constant term (which is nilpotent because its finitely many variables satisfy
  $X_k^{k+2} = 0$), so $R$ is a non-trivial commutative nil-clean ring. However, in the countable
  direct product $\prod_{k \in \mathbb{N}} R$, the sequence $x = (\overline{X_0}, \overline{X_1},
  \dots)$ has zero constant term in coordinate $0$ and is therefore not a unit; yet for any
  idempotent $e = (e_k)_{k \in \mathbb{N}} \in \prod_{k \in \mathbb{N}} R$, each $e_k$ reduces to
  $0$ or $1$ modulo the nilpotent ideal of zero-constant-term classes, and since $\overline{X_M}^M
  \ne 0$ in $R$ for every $M \ge 1$, neither $x - e$ nor $x + e$ is nilpotent in
  $\prod_{k \in \mathbb{N}} R$.
- **Counterexample and amended statements in Lean**
  (`Papers/arxiv_2407_10232/ProductRings.lean`, inside `namespace Papers.arxiv_2407_10232`):
  - Counterexample carrier and disproof: `UnboundedNilCleanRing`,
    `nontrivial_unboundedNilCleanRing`, `isNilCleanRing_unboundedNilCleanRing`,
    `not_isGWNCRing_nat_pi_unboundedNilCleanRing`, and
    `exists_nilCleanRing_not_isGWNCRing_infinite_pi`.
  - Arbitrary-index downward implication ($\lvert I \rvert \ge 3$):
    `isNilCleanRing_of_isGWNCRing_pi_iso`.
  - Repaired finite-index four-way equivalence (`[Finite ι]` and `3 ≤ Nat.card ι`):
    `isGWNCRing_pi_iso_tfae`.

## Source & Attribution

- **Title**: *Rings Whose Non-Invertible Elements are Weakly Nil-Clean*
- **Author(s)**: Peter Danchev, Arash Javan, Omid Hasanzadeh, Ahmad Moussavi
- **Copyright**: Copyright © 2024 Peter Danchev, Arash Javan, Omid Hasanzadeh, Ahmad Moussavi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.10232 (`arXiv:2407.10232v1`); arXiv math.RA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Every compiled definition, hierarchy implication, separation counterexample, lemma,
  proposition, theorem, and corollary across Sections 1–3 of `arXiv:2407.10232v1`, together with the
  inline definition of uniquely weakly nil-clean rings in Section 4 (`main.tex` line 1399), is
  formalized inside `namespace Papers.arxiv_2407_10232` over general (not necessarily commutative)
  unital associative rings. Section 4 (`Problems 4.1–4.2`) poses open qualitative research questions
  (*"Examine those rings..."*) rather than mathematical assertions with truth values.
- **Note**: One finiteness hypothesis omitted in compiled Corollary 2.24 for products of isomorphic rings over infinite index sets is documented
  with a counterexample and repaired equivalence in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2407_10232.lean`](Papers/arxiv_2407_10232/): Top-level umbrella re-exporting all
  nine formalization modules for `arXiv:2407.10232v1`.
- [`Defs.lean`](Papers/arxiv_2407_10232/Defs.lean): Weakly clean, weakly nil-clean, strongly weakly clean/nil-clean, UU,
  WUU, UWNC, GNC, GSNC, GWNC, weakly exchange, NR, strongly regular, Boolean, and IU ring
  definitions (Definitions 1.1–1.10 and inline Section 2–3 predicates); all 12 implications of the
  Section 1 $3 \times 3$ TikZ hierarchy diagram; Jacobson radical nilpotency, polynomial and power
  series non-GWNC theorems, involution-unit commutativity, nil-ideal and prime-radical quotient
  invariance, trivial-idempotent local characterization, $2 \in J(R)$ and local GNC equivalences,
  and nil-ideal subring decomposition (Lemmas 2.2, 2.4, 2.6, 2.28, 2.32, 2.49; Corollaries 2.3, 2.7,
  2.9, 2.10, 2.11; Example 2.5; Propositions 2.8, 2.19).
- [`DiagramExamples.lean`](Papers/arxiv_2407_10232/DiagramExamples.lean): All 12 concrete separation counterexamples for the
  Section 1 classification diagram (Example 2.1(i)–(xii)), including $M_2(\mathbb{Z}_2)$,
  $\mathbb{Z}_2\llbracket x \rrbracket$, $\mathbb{Z}_3$, $\mathbb{Z}_6$, $\mathbb{Z}_5$,
  $M_2(\mathbb{Z}_6)$, $M_2(\mathbb{Z}_2) \times M_2(\mathbb{Z}_2)$, $M_2(\mathbb{Z}_3)$,
  $M_2(\mathbb{Z}_{(2)})$, and $\mathbb{Z}_{(5)}[i]$.
- [`Extensions.lean`](Papers/arxiv_2407_10232/Extensions.lean): Trivial extensions $\mathrm{T}(R, M)$, truncated polynomial
  and formal power series quotients $R[x]/\langle x^n \rangle$ and
  $R\llbracket x \rrbracket / \langle x^n \rangle$, iterated trivial extensions $\mathrm{DT}(R, M)$
  and $R[x, y]/\langle x^2, y^2 \rangle$, and Wang/Toeplitz matrix subrings $\mathrm{S}_{n,m}(R)$,
  $\mathrm{T}_{n,m}(R)$, and $\mathrm{U}_n(R)$ (compiled Corollaries 2.12–2.14 and 2.18;
  `\label{corollary 2.11}`–`\label{corollary 2.13}`).
- [`SkewExtensions.lean`](Papers/arxiv_2407_10232/SkewExtensions.lean): Skew triangular matrix rings
  $\mathrm{T}_n(R, \alpha)$, isomorphisms with truncated Ore polynomial and skew power series
  quotients $R[x; \alpha]/\langle x^n \rangle$ and
  $R\llbracket x; \alpha \rrbracket / \langle x^n \rangle$, constant-diagonal upper-triangular
  matrix rings $\mathrm{S}_n(R)$ (with dedicated last-column bimodule `LastColBimodule`), and
  commuting- and noncommuting-indeterminate truncated bivariate quotients $\mathrm{A}_{n,m}(R)$
  (`TruncatedXY` and `NoncommTruncatedXY`) and $\mathrm{B}_{n,m}(R)$ (`CommTruncatedXY`)
  (compiled Corollaries 2.15–2.17; `\label{corollary 2.14}`–`\label{corollary 2.16}`).
- [`ProductRings.lean`](Papers/arxiv_2407_10232/ProductRings.lean): Binary and finite direct products,
  infinite-product counterexample `UnboundedNilCleanRing` and finite-index equivalence for products
  of isomorphic rings, upper-triangular matrix rings $\mathrm{T}_n(R)$, and UU/WUU/semipotent/
  strongly $\pi$-regular characterizations including the 9-way UU equivalence (compiled Propositions
  2.20–2.22, 2.26; Examples 2.23, 2.27; Corollaries 2.24, 2.25, 2.31; Lemmas 2.29, 2.30).
- [`SemilocalMatrix.lean`](Papers/arxiv_2407_10232/SemilocalMatrix.lean): Rank-one matrix obstructions and GWNC
  classifications for matrix rings $\mathrm{M}_n(D)$ over division rings, rings without non-trivial
  idempotents, and commutative rings, together with Wedderburn–Artin GWNC classifications for
  semilocal, semisimple, left Artinian, and finite rings (compiled Lemmas 2.33, 2.34; Corollaries
  2.35, 2.36, 2.39, 2.40; Theorems 2.37, 2.38; `\label{lemma 2.32}`–`\label{corollary 2.38}`).
- [`PrimalMatrix.lean`](Papers/arxiv_2407_10232/PrimalMatrix.lean): Matrix GWNC characterizations for
  $\mathrm{M}_n(R)$ ($n \ge 3$) over $2$-primal, NI, abelian (`Ring.IsIdempotentCentral`), NR,
  local, reduced, and strongly regular rings, with non-commutative joint non-vacuity witnesses
  (compiled Propositions 2.41, 2.43–2.45; Corollaries 2.42, 2.46–2.48;
  `\label{proposition 2.41}`–`\label{corollary 2.47}`).
- [`MoritaContexts.lean`](Papers/arxiv_2407_10232/MoritaContexts.lean): Morita context rings with nilpotent trace ideals,
  formal triangular matrix rings $\mathrm{T}(R, S, M)$, Krylov generalized matrix rings
  $\mathrm{K}_s(R)$, Tang–Zhou formal matrix rings $\mathrm{M}_n(R; s)$, and trivial Morita contexts
  (compiled Proposition 2.50; Corollaries 2.51–2.54;
  `\label{proposition 2.49}`–`\label{corollary 2.53}`).
- [`GroupRings.lean`](Papers/arxiv_2407_10232/GroupRings.lean): Augmentation descent, Connell's nilpotency criterion for
  augmentation ideals of locally finite $p$-groups, the $2$/$6$ nilpotency trichotomy, the
  $2 \notin U(R)$ splitting into GNC or weakly nil-clean rings, the Chen–Sheibani IU ring
  characterization, the classification of GWNC group rings $RG$ over non-trivial abelian groups when
  $2 \notin U(R)$, and the Section 4 uniquely weakly nil-clean ring definition and separation
  witnesses (Section 3 Lemmas 3.1–3.5 and Theorem 3.6; Section 4 line 1399).
