# $q$-Parikh Matrices and $q$-Deformed Binomial Coefficients of Words (`arXiv:2402.05657`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of every definition, lemma, proposition, theorem,
corollary, and worked mathematical example in Antoine Renard, Michel Rigo, and Markus A. Whiteland,
*$q$-Parikh matrices and $q$-deformed binomial coefficients of words* (`arXiv:2402.05657`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or
unproved hypotheses.

## Source & Attribution

- **Title**: *q-Parikh matrices and q-deformed binomial coefficients of words*
- **Author(s)**: Antoine Renard, Michel Rigo, Markus A. Whiteland
- **Copyright**: Copyright © 2025 Antoine Renard, Michel Rigo, Markus A. Whiteland (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.05657 (`arXiv:2402.05657v1`); DOI: https://doi.org/10.1016/j.disc.2024.114381; *Discrete Mathematics*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All declarations in `Papers/arxiv_2402_05657/` reside inside
  `namespace Papers.arxiv_2402_05657`.
- **Statement adjustments**: Three minor boundary/index adjustments (`z ≠ []` in Proposition 2.16,
  the descending lag $p_{n+s+1-k}$ in Corollary 3.11, and `u ≠ []` in the Section 4.2 morphism
  display formula) are documented with compiling counterexamples in `README.md#formalization-notes`.

## Module Map

### Paper Modules (`Papers/arxiv_2402_05657/`)

- `QBinomial.lean` — Section 1 and triangular numbers
  $\mathsf{s}(r)$: recursive $q$-binomial coefficients $\binom{u}{v}_q \in \mathbb{N}[q]$,
  right-concatenation and left-cons recurrences, single-letter formulas, injective-map invariance,
  integer lifts (`qBinomialInt`), semiring evaluations (`qBinomialEval`), and Laurent $1/q$
  evaluations (`qBinomialInvEval`).
- `SubwordWeights.lean` — Section 1 example, Section 2, and Section 2.2: combinatorial subword-embedding weight expansion, 1-indexed subset sum
  formula (`rightSubwordSets`), degree bound $|v|(|u|-|v|)$, Laurent concatenation splitting,
  reversal reflection duality, and benchmark computations ($\binom{abaaba}{ba}_q$).
- `ParikhMatrix.lean` — Section 2 and Section 3.2: elementary matrices
  $\mathcal{M}_{d,j}$, word-induced $q$-Parikh matrices $\mathcal{P}_z(w)$, entrywise $q$-binomial
  characterization, Hadamard factorization, Eğecioğlu matrices $\mathcal{E}_k$, non-morphism and
  injectivity properties, and shifted Hadamard matrices $H_{z,k}(u)$.
- `MatrixInverse.lean` — Sections 2.1–2.3: reversal symmetry of $\mathcal{P}_z(\widetilde{u})$, explicit
  $1/q$ and checkerboard-antitranspose inverse formulas when adjacent letters of $z$ are distinct,
  consecutive-block inverses, and alternating $q$-binomial identities.
- `PrefixSeries.lean` — Section 3.1: coefficient
  stabilization along left-infinite word prefixes, formal power series limits
  $\mathfrak{s}_{\mathbf{x},z} \in \mathbb{N}\llbracket q \rrbracket$ in
  `PowerSeries.WithPiTopology`, subword-sum identity, Thue–Morse / OEIS A133009 pair-sum counts,
  $k$-regularity and $O(n^\alpha)$ polynomial growth for $k$-automatic words, and periodic
  left-infinite words $\mathbf{u} = \cdots uuu$.
- `PeriodicRecurrence.lean` — Section 3.2: shifted
  product factorization of $\mathcal{P}_z(u^n)$, constructive cyclotomic-block rational
  representation of $\binom{u^n}{z}_q$ in `FractionRing (Polynomial ℤ)` and its limit series in
  `PowerSeries ℤ`, polynomial- and integer-coefficient linear recurrences generalizing Salomaa's
  theorem, and worked recurrences for $u = 0110$, $z = 01$.
- `PeriodicGrowth.lean` — Section 3.3: sharp $O(i^{|z|-1})$ upper bound, admissible suffix-length tuples, exact
  copy/suffix exponent formula and distinct-copy occurrences, modulo-$|u|$ congruence criterion,
  and the $\Theta(i^{|z|-1})$ vs. vanishing dichotomy.
- `MatrixMinors.lean` — Section 4.1: nonnegativity of all order-preserving
  minors of $\mathcal{P}_z(u)$ and sign-adjusted inverse entries, the $2 \times 2$ $q$-Cauchy
  minor and its non-unimodal $u = ababba, z = bba$ benchmark, and the dual $q$-Cauchy inequality.
- `Morphism.lean` — Section 4.2 (preliminary morphism formula): expansion of
  $\binom{\varphi(w)}{u}_q$ over non-empty target factorizations and pointed source factorizations,
  together with the $r$-uniform specialization.
- `PositionMorphism.lean` — Section 4.2: position-encoding morphism $\sigma_z$, monomial slice lemma,
  $r$-balanced $q$-binomial factorizations, Hadamard identities relating $\mathcal{P}_z(u)(q^r)$
  and its inverse to $\mathcal{E}_{|z|}(\sigma_z(u))$, and the worked $7 \times 7$ example for
  $z = 121323$, $u = 1121323$.

### Reusable Foundation Modules (`PaperLib/Computability/RegularSequence/`)

- `PaperLib/Computability/RegularSequence/Basic.lean` — $k$-regular sequences
  (`Computability.IsRegularSequence`), semilinear and ring-homomorphism functoriality, inclusion of
  $k$-automatic sequences, Noetherian submodule criteria, additive/shift/decimation closure, and
  radix-power base change.
- `PaperLib/Computability/RegularSequence/LinearRep.lean` — matrix linear representations
  (`Computability.RegularLinearRep`), equivalence with $k$-regularity for $k \ge 2$ over Noetherian
  rings, Kronecker product multiplicative closure (`Computability.regularSubring`), and
  $k$-regularity of automatic subword-sum counting (`Computability.orderedSumCount`).
- `PaperLib/Computability/RegularSequence/Growth.lean` — entry-sum matrix norm bounds, Shallit's
  $O(n^\alpha)$ polynomial growth theorem for $k$-regular sequences ($k \ge 2$), and exponential
  non-regularity ($2^n$).

## Formalization Notes

This section records minor boundary and indexing discrepancies encountered while formalizing
Antoine Renard, Michel Rigo, and Markus A. Whiteland,
*$q$-Parikh matrices and $q$-deformed binomial coefficients of words* (`arXiv:2402.05657`,
`parikh.tex`). Each item below is accompanied by a compiling
counterexample on concrete word/polynomial carriers together with the corresponding repaired
statement in `namespace Papers.arxiv_2402_05657`.

### 1. Empty-Word Boundary in Proposition 2.16 (`parikh.tex` lines 541–548)

- **Source statement**: Let $z = z_1 \cdots z_n$ be a word over $A$ where $z_i \neq z_{i+1}$ for
  all $1 \le i < n$. For all words $u$,
  \[
    \sum_{\substack{z = xy \\ x, y \in A^*}} (-1)^{|y|} q^{\mathsf{s}(|x|-1) + \mathsf{s}(|y|-1)}
      \binom{u}{x}_q \binom{u}{\widetilde{y}}_q = 0,
  \]
  or equivalently $\sum_{i=0}^n (-1)^{n-i} q^{\mathsf{s}(i-1) + \mathsf{s}(n-i-1)} \binom{u}{z_1 \cdots z_i}_q \binom{u}{z_n \cdots z_{i+1}}_q = 0$.
- **Observation**: The proof evaluates the $(1, n+1)$ entry of the identity matrix
  $\mathcal{P}_{z'}(u) \cdot \mathcal{P}_{z'}(u)^{-1} = I_{|z'|+1}$, which vanishes if and only if
  $n \ge 1$ ($z \ne \varepsilon$). When $n = 0$ ($z = \varepsilon \in A^*$), the condition
  $z_i \neq z_{i+1}$ for $1 \le i < 0$ holds vacuously, while the single $i = 0$ summand equals
  $(-1)^0 q^{0+0} \binom{u}{\varepsilon}_q \binom{u}{\varepsilon}_q = 1 \neq 0$ for every word $u$
  (for instance $u = 01$).
- **Counterexample & repair** (`Papers/arxiv_2402_05657/MatrixInverse.lean`):
  - Counterexample: `Papers.arxiv_2402_05657.pro_general_relation2_false_of_nil` (and
    `Papers.arxiv_2402_05657.pro_general_relation2_false_of_nil_bool` on $u = 01$).
  - Repaired statements (adding `z ≠ []`):
    `Papers.arxiv_2402_05657.pro_general_relation2_repaired` and
    `Papers.arxiv_2402_05657.pro_general_relation2_splits`.

### 2. Ascending vs. Descending Index in Corollary 3.11 (`parikh.tex` lines 993–1000)

- **Source statement**: For $p_n = \sum_{j=1}^s R_j(q) \sum_{i=0}^n q^{c_j i}$ with pairwise
  distinct non-negative integers $c_j$, lines 997–999 state the order-$(s+1)$ recurrence
  \[
    p_{n+s+1} = \sum_{k=1}^{s+1} (\mathfrak{D}_k - \mathfrak{D}_{k-1})\, p_{n+k}
  \]
  with $\mathfrak{D}_0 = -1$ and $\mathfrak{D}_{s+1} = 0$.
- **Observation**: The summand index on $p$ on the right-hand side is printed as $p_{n+k}$ rather
  than the descending lag $p_{n+s+1-k}$ (matching $p_{n+s-k}$ in Lemma 3.10).
  Note that the authors' worked application immediately following in Example 3.13 (`parikh.tex`
  lines 1012–1018, $s = 2, c_1 = 4, c_2 = 8$) uses the descending index
  $p_{n+3} = (1 + q^4 + q^8) p_{n+2} - (q^4 + q^8 + q^{12}) p_{n+1} + q^{12} p_n$, whereas the
  printed formula $\sum_{k=1}^3 (\mathfrak{D}_k - \mathfrak{D}_{k-1}) p_{n+k}$ fails already at
  $n = 0$ on $c = (4, 8)$, $R = (1, 1)$.
- **Counterexample & repair** (`Papers/arxiv_2402_05657/PeriodicRecurrence.lean`):
  - Counterexample: `Papers.arxiv_2402_05657.cor_rec_printed_false`.
  - Repaired statements (replacing $p_{n+k}$ with $p_{n+s+1-k}$):
    `Papers.arxiv_2402_05657.cor_rec_repaired` and
    `Papers.arxiv_2402_05657.cor_rec_repaired_rat`.

### 3. Empty-Target Boundary in the Morphism Expansion Formula (`parikh.tex` lines 1155–1161)

- **Source statement**: For a non-erasing morphism $\varphi : A^* \to B^*$ and words $w \in A^*$,
  $u \in B^*$, lines 1155–1161 express $\binom{\varphi(w)}{u}_q$ as
  $\sum_{\ell=1}^{|u|} \sum_{u_1, \dots, u_\ell \in B^+,\, u = u_1 \cdots u_\ell} \cdots$.
- **Observation**: When $u = \varepsilon \in B^*$, $|u| = 0$, so the outer sum $\sum_{\ell=1}^0$
  is empty and evaluates to $0$, whereas $\binom{\varphi(w)}{\varepsilon}_q = 1$ for every word $w$
  and morphism $\varphi$ (including non-erasing morphisms such as $\varphi(a) = a$ on non-empty $w$).
  Restricting $u$ to $B^+$ ($u \ne \varepsilon$) matches the non-empty block decomposition into
  $u_1, \dots, u_\ell \in B^+$.
- **Counterexample & repair** (`Papers/arxiv_2402_05657/Morphism.lean`):
  - Counterexample: `Papers.arxiv_2402_05657.not_morphismFormula_of_nil`.
  - Repaired statements (adding `u ≠ []`):
    `Papers.arxiv_2402_05657.qBinomial_flatMap_eq_sum` and
    `Papers.arxiv_2402_05657.qBinomial_flatMap_eq_sum_of_uniform`.
