# Manin Triples and Bialgebras of Left-Alia Algebras Associated to Invariant Theory

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chuangchuang Kang, Guilai Liu, Zhuo Wang, and Shizhuo Yu,
*Manin triples and bialgebras of Left-Alia algebras associated to invariant theory*
(`arXiv:2403.05339v1`).

## Formalization Notes

The following notes document statement discrepancies encountered while formalizing Chuangchuang
Kang, Guilai Liu, Zhuo Wang, and Shizhuo Yu, *Manin triples and bialgebras of Left-Alia algebras
associated to invariant theory*, `arXiv:2403.05339v1` (`main.tex`).
Each discrepancy is accompanied by a compiling Lean 4 counterexample satisfying every standing and
local hypothesis of the paper, together with the amended statement proved in the formalization.

---

### 1. Remark 2.8 after Theorem 2.7 (Section 2.2, ll. 444–446 of `arXiv:2403.05339v1`)

- **Compiled statement**: *"When restricting $D_R$ to $V^*$, $D_R = \Delta_R$ on $V^*$. When
  restricting $(I - D_R)$ to $V^*$, $(I - D_R)$ is a pseudo-reflection on $V^*$."*
- **Note**: The first assertion holds (`Papers.arxiv_2403_05339.pseudoReflectionTwistedDeriv_ι`):
  on degree-one elements $\iota(x) \in S = \mathrm{Sym}(V^*)$, $D_R(\iota(x)) = \Delta_R(x) \cdot 1_S$
  is a scalar in $\mathbb{K} \subset S$. Consequently, the map $I - D_R$ on $S$ sends $\iota(x)$ to
  $\iota(x) - \Delta_R(x) \cdot 1_S$, omitting the linear factor $l_R \in V^*$. For every
  pseudo-reflection $R$ over a characteristic-zero field, $I - D_R$ neither preserves the
  degree-one subspace $\iota(V^*) \subset S$ nor has finite order on $S$ (its iterates act on
  $\iota(x)$ as $\iota(x) - m \Delta_R(x) \cdot 1_S$).
- **Counterexample**:
  `Papers.arxiv_2403_05339.not_mapsTo_range_ι_id_sub_pseudoReflectionTwistedDeriv`,
  `Papers.arxiv_2403_05339.pow_id_sub_pseudoReflectionTwistedDeriv_ne_one`, and the fully
  instantiated witness `Papers.arxiv_2403_05339.remark28_counterexample` over
  $K = \overline{\mathbb{Q}}$, $G = S_2$, $V = K^2$ (satisfying `IsAlgClosed K`, `CharZero K`,
  `Finite G`, faithful representation, and `FiniteDimensional K V`).
- **Formalized statement**: Restoring the factor $l_R$ from Eq. (6) gives the linear
  automorphism $x \mapsto x - \Delta_R(x) l_R$ on $V^*$, which equals the induced pseudo-reflection
  $R$ on $V^*$ (`Papers.arxiv_2403_05339.id_sub_eval_smulRight_eq_dualAut` and
  `Papers.arxiv_2403_05339.isPseudoReflection_id_sub_eval_smulRight`).

---

### 2. Structure-Constants Characterization (Section 3.2, Proposition 3.7, Eq. (13), l. 571 of `arXiv:2403.05339v1`)

- **Compiled statement**: For a basis $\{e_1, \dots, e_n\}$ with $[e_i, e_j] = \sum_{t=1}^n C_{ij}^t e_t$,
  the proposition states that $(A, [\cdot, \cdot])$ is left-Alia if and only if
  \[
    \sum_{k,m=1}^{n} \bigl((C_{ij}^k - C_{ji}^k) C_{kl}^m + (C_{jl}^k - C_{lj}^k) C_{ki}^m +
    (C_{li}^k - C_{il}^k) C_{kj}^m\bigr) = 0, \qquad \forall 1 \le i, j, l \le n.
  \]
- **Note**: The condition sums over both $k$ and $m$, rather than requiring the coefficient
  of each basis vector $e_m$ (the sum over $k$ alone) to vanish for every $1 \le m \le n$. Summing
  over $m$ is necessary for the symmetric Jacobi identity, but not sufficient because nonzero
  coordinates can cancel across distinct $m$.
- **Counterexample**: `Papers.arxiv_2403_05339.structConst_sum_discrepancy_counterexample` defines
  a $3$-dimensional algebra over $\mathbb{C}$ with $[e_1, e_2] = e_1$, $[e_1, e_3] = e_2 - e_3$,
  and all other basis products zero. For every triple $(i, j, l)$ the double sum over $k, m$ is
  $0$, yet $[[e_1, e_2] - [e_2, e_1], e_3] + [[e_2, e_3] - [e_3, e_2], e_1] +
  [[e_3, e_1] - [e_1, e_3], e_2] = e_2 - e_3 \ne 0$.
- **Formalized statement**: Quantifying universally over $m \in I$ and summing only over $k \in I$
  yields the exact equivalence (`Papers.arxiv_2403_05339.isLeftAlia_iff_structConst`,
  `LeftAlia.isLeftAlia_iff_structConst`).

---

### 3. Matched-Pair Compatibility Equations (Section 3.5, Proposition 3.24, Eqs. (26)–(27), ll. 874–877 of `arXiv:2403.05339v1`)

- **Compiled statement**: Eq. (26) prints
  \[
    r_B(a)([x, y]_A - [y, x]_A)
      = (l_B - r_B)(a)[y, x]_A + (r_B - l_B)(a)[x, y]_A
        + l_B((r_A - l_A)(y)a)x + l_B((l_A - r_A)(x)a)y
  \]
  and Eq. (27) prints the symmetric formula with $(l_A - r_A)(x)$
  applied outside $[b, a]_B$ and $[a, b]_B$.
- **Note**: In the first two terms on the right-hand side, the square brackets around the
  arguments were misplaced: $(l_B - r_B)(a)$ is applied *outside* $[y, x]_A$ instead of to $y$
  *inside* $[(l_B - r_B)(a)y, x]_A$ (and likewise $(r_B - l_B)(a)$ should act on $x$ inside
  $[(r_B - l_B)(a)x, y]_A$, matching the proof of Theorem 4.7 on ll. 1197–1201, which
  evaluates $[\mathcal{R}_{A^*}^*(a^*)y, x]_A$). As literally printed, the first two terms collapse
  to $(r_B - l_B)(a)([x, y]_A - [y, x]_A)$ and fail on genuine matched pairs.
- **Counterexample**: `Papers.arxiv_2403_05339.matchedPair_eq_discrepancy_counterexample` exhibits a
  matched pair over $\mathbb{C}$ formed by the $2$-dimensional non-abelian Lie algebra
  $A = \mathbb{C}^2$ ($[e_1, e_2]_A = e_2$), $B = \mathbb{C}$ with zero bracket, $l_A = r_A = 0$,
  and $B$ acting on $A$ by the inner derivation $D(x_1, x_2) = (0, x_2)$ via $l_B(a) = a D$ and
  $r_B(a) = -a D$. This satisfies `IsMatchedPair`, yet on $(e_1, e_2, 1)$ the left-hand side of
  the literal printed Eq. (26) evaluates to $-2 e_2$ while the
  right-hand side evaluates to $-4 e_2$.
- **Formalized statement**: Replacing those two terms by
  $[(l_B - r_B)(a)y, x]_A + [(r_B - l_B)(a)x, y]_A$ (and symmetrically in
  Eq. (27)) restores the exact equivalence
  (`Papers.arxiv_2403_05339.isMatchedPair_iff_reps_and_compat`,
  `LeftAlia.isMatchedPair_iff_reps_and_compat`).

---

### 4. Double Bracket Formula in Theorem B(1) (Section 1.3, ll. 321–323 of `arXiv:2403.05339v1`)

- **Compiled statement**: Item (1) of Theorem B displays the double bracket on $A \oplus A^*$ as
  $[(x, u), (y, v)]_d = ([x, y],\, l(x)v + r(y)u)$.
- **Note**: This display is the semi-direct product bracket Eq. (24) (with
  zero multiplication on $A^*$ and zero action of $A^*$ on $A$), rather than the coadjoint
  matched-pair double bracket Eq. (35) (ll. 1117–1118) used in Theorem
  4.3 and Corollary 4.8. For any left-Alia bialgebra with nonzero
  comultiplication $\delta$, the dual bracket $\{\cdot, \cdot\}$ on $A^*$ is nonzero, whereas
  $[(0, u), (0, v)]_d = (0, 0)$ under the displayed semi-direct product formula, so $A^*$ cannot
  sit inside $A \oplus A^*$ as a subalgebra with bracket $\{\cdot, \cdot\}$.
- **Counterexample**: `Papers.arxiv_2403_05339.theoremB_semidirect_formula_discrepancy_counterexample`
  shows that for the paper's own Example 4.9 over $\mathbb{C}$, $(A, [\cdot, \cdot]_A, \delta)$ is
  a left-Alia bialgebra, yet no linear maps $l, r : A \to \mathrm{End}(A^*)$ make
  `semidirectBracket` a Manin triple for $(A, A^*)$.
- **Formalized statement**: Using the coadjoint double bracket Eq. (35)
  (`LeftAlia.coadjointDoubleBracket`) yields the exact equivalence of Theorem B and Corollary
  4.8 (`Papers.arxiv_2403_05339.theoremB_maninTriple_iff_bialgebra` and
  `Papers.arxiv_2403_05339.maninTriple_matchedPair_bialgebra_tfae`).

---

### Minor Typographical Notes

- **Section 1.2 (l. 268) vs. Section 3.1 Eq. (10) (l. 486)**: Line 268 displays
  $[f, g]_R = D(f) g - R(f) D(g)$ (which is the negated opposite of Eq. (10), hence
  a right-Alia bracket by `Papers.arxiv_2403_05339.isRightAlia_introTwistedBracket`), whereas
  Theorem 3.4 (l. 486) and Example 3.6 (l. 549) use
  $[x, y]_R = x D(y) - R(y) D(x)$, which is left-Alia
  (`Papers.arxiv_2403_05339.isLeftAlia_twistedBracket`).
- **Theorem 2.7 (ll. 411, 442)**: Line 411 writes *"For each $f \in S$, there exists a
  twisted derivation $D_R : S \to S$"*, whereas the proof constructs a single unique global map
  $D_R : S \to S$ independent of $f$
  (`Papers.arxiv_2403_05339.existsUnique_twistedDeriv_of_isPseudoReflection`).
  Line 442 prints $R(fh) = D_R(f)h + R(f)D_R(h)$ where the left-hand side is $D_R(fh)$.
- **Example 3.6 (ll. 535, 543)**: Line 535 prints $-x_1^{n_2-1} x_2$ instead of $-x_1^{n_2-2} x_2$,
  and line 543 prints $-x_1^{n_1} x_2^{n_2-1}$ instead of $-x_1^{n_{i,1}} x_2^{n_{i,2}-1}$.
- **Section 4.1, Proof of Theorem 4.3 (l. 1112)**: The second mixed-bracket display
  writes $[y, a^*]_d$ in place of $[a^*, y]_d$; the combined display Eq. (35)
  on lines 1117–1118 uses the intended order.

## Source & Attribution

- **Title**: Manin triples and bialgebras of Left-Alia algebras associated to invariant theory
- **Authors**: Chuangchuang Kang, Guilai Liu, Zhuo Wang, and Shizhuo Yu
- **Copyright**: Copyright © 2024 the authors (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2403.05339 (`arXiv:2403.05339v1`, submitted 2024-03-08)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work is provided under CC BY 4.0 without warranties
  of any kind (see Section 5 of the CC BY 4.0 legal code at
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2403_05339.lean`,
  `Papers/arxiv_2403_05339/**/*.lean`, `Papers/arxiv_2403_05339/README.md`, and
  `## Formalization Notes`) is an AI-generated adaptation translating and formalizing
  the mathematical definitions, theorems, examples, and proofs of the source preprint in Lean 4,
  with documented statement repairs recorded in `## Formalization Notes`. No endorsement by or affiliation with
  the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all compiled definitions, theorems, propositions, lemmas, corollaries,
  examples, and mathematical remarks of Sections 1–4 of `arXiv:2403.05339v1` inside namespace
  `Papers.arxiv_2403_05339`, including:
  - Hilbert–Noether finiteness, Chevalley–Shephard–Todd characterization, dual pseudo-reflections,
    divided-difference twisted derivations on `SymmetricAlgebra K (Module.Dual K V)`, Theorem A,
    its Chevalley-theorem corollary, and the $3$-variable reflection example on
    `MvPolynomial (Fin 3) K`.
  - General left-Alia and right-Alia algebras over arbitrary commutative rings, twisted derivation
    and special left-Alia brackets, structure-constants characterization, $2$-dimensional algebras,
    the $3$-dimensional example, right Leibniz algebras, anti-pre-Lie algebras, and Lie triple
    systems.
  - Representations, equivalence, negative dual and coadjoint representations, semi-direct
    products, matched pairs, quadratic left-Alia algebras, invariant tensors, double constructions
    of commutative Frobenius algebras, Manin triples, left-Alia coalgebras, left-Alia bialgebras,
    and the equivalence among Manin triples, coadjoint matched pairs, and left-Alia bialgebras
    (Theorem B, Theorems 4.3 and 4.7, Corollary 4.8, and Example 4.9).

## Module Map

| Source section (`arXiv:2403.05339v1`) | Lean module | Main results |
|:--- |:--- |:--- |
| General left-Alia theory (Sections 3–4) | `PaperLib.Algebra.LeftAlia.Basic`, `Representation`, `Coalgebra`, `Bialgebra` | Left-/right-Alia algebras, twisted derivations, representations, matched pairs, quadratic structures, invariant tensors, coalgebras, Manin triples, bialgebras |
| Section 1.2 (Theorem A(b) & Chevalley corollary), Section 2 (Section 2.1, Lemma 2.4, Section 2.2, Theorem 2.7), Section 3.2 Example 3.6 | `Papers.arxiv_2403_05339.InvariantTheory` | `hilbert_noether_invariants_finiteness`, `chevalley_shephard_todd`, `IsPseudoReflection.dualAut`, `existsUnique_twistedDeriv_of_isPseudoReflection`, `isLeftAlia_pseudoReflectionBracket`, `chevalley_generators_induce_leftAlia`, `swapTwistedDeriv_monomial`, `isLeftAlia_swapBracket`, `remark28_counterexample` |
| Section 1.2 (Theorem A(a)) & Section 3 (Theorem 3.4, Example 3.9, Proposition 3.18, Proposition 3.20, Definition 3.23, Proposition 3.24, Definition 3.25, Proposition 3.28, Example 3.29, Proposition 3.32) | `Papers.arxiv_2403_05339.LeftAliaTheory` | `isLeftAlia_twistedBracket`, `isLeftAlia_iff_structConst`, `structConst_sum_discrepancy_counterexample`, `isLeftAlia_dim_two`, `isLeftAlia_example38Bracket`, `isRepresentation_iff_semidirect`, `isRepresentation_dual_and_coadjoint`, `isMatchedPair_iff_reps_and_compat`, `matchedPair_eq_discrepancy_counterexample`, `isQuadraticLeftAlia_iff_bilinTensor` |
| Section 1.3 (Theorem B) & Section 4 (Definition 4.1, Theorem 4.3, Proposition 4.5, Theorem 4.7, Corollary 4.8, Example 4.9) | `Papers.arxiv_2403_05339.Bialgebra` | `isManinTriple_doubleCommFrobenius`, `maninTriple_bracket_eq_coadjoint`, `maninTriple_iff_coadjointMatchedPair`, `isLeftAliaCoalgebra_iff_dual`, `coadjointMatchedPair_iff_isLeftAliaBialgebra`, `maninTriple_matchedPair_bialgebra_tfae`, `theoremB_maninTriple_iff_bialgebra`, `example49_bialgebra_maninTriple_matchedPair`, `theoremB_semidirect_formula_discrepancy_counterexample` |
| Top-level paper export | `Papers.arxiv_2403_05339` | Re-exports all three paper modules |
