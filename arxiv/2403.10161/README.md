# Generalized Zero-Divisor Graph of $*$-Rings (`arXiv:2403.10161`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Anita Lande and Anil Khairnar, *Generalized zero-divisor graph of $*$-rings* (`Generalized_zero_divisor_graph_of_star_rings.tex`, `arXiv:2403.10161v1`, submitted 2024-03-15), strictly inside `namespace Papers.arxiv_2403_10161`.

## Formalization Notes

The notes below record mathematical discrepancies between the compiled preprint Anita Lande and Anil Khairnar, *Generalized zero-divisor graph of $*$-rings* (`Generalized_zero_divisor_graph_of_star_rings.tex`, `arXiv:2403.10161v1`, submitted `2024-03-15`) and the exact statements verified in Lean 4 under standard Lean axioms. Every item below is accompanied by a compiling counterexample on canonical algebraic rings in [`Counterexamples.lean`](Papers/arxiv_2403_10161/Counterexamples.lean) and a sharp amended theorem in the corresponding formalization module.

### 1. Lemma 2.6 (Neighborhood Lemma)

- **Source claim (Lemma 2.6(1)–(2))**: For any $x \in Z^*(R)$ and positive integer $k$, $N(x) \subseteq N(x^k)$ and $N(x^k) \subseteq N(x^{k+1})$.
- **Note**: $x^k$ may equal $0$ (leaving $x^k \notin Z^*(R)$) or coincide with an existing neighbor of $x$, which violates irreflexivity ($x^k \notin N(x^k)$).
- **Counterexample (`Counterexamples.lean`)**: `neighborSet_genZeroDivisorGraph_zmod_eight_not_subset` shows that in $\Gamma'(\mathbb{Z}_8)$, $4 = 2^2 \in N(2)$ while $4 \notin N(4)$, so $N(2) \not\subseteq N(4)$.
- **Amended statements (`Neighborhoods.lean`)**: `neighborSet_genZeroDivisorGraph_sdiff_subset` and `neighborSet_genZeroDivisorGraph_posPow_sdiff_subset` prove $N(x) \setminus \{x^k\} \subseteq N(x^k)$ (when $x^k \neq 0$) and $N(x^k) \setminus \{x^{k+1}\} \subseteq N(x^{k+1})$ (when $x^{k+1} \neq 0$).

- **Source claim (Lemma 2.6(3))**: If $x$ is a nonzero nilpotent element, then $N(x) = N(x^k) = Z^*(R)$ for any positive integer $k$.
- **Note**: Because $\Gamma'(R)$ is loopless, $x \notin N(x)$ and $x^k \notin N(x^k)$, and $x^k$ can vanish.
- **Counterexample (`Counterexamples.lean`)**: `neighborSet_genZeroDivisorGraph_zmod_four_ne_univ` proves that in $\mathbb{Z}_4$, $2$ is nonzero nilpotent ($2^2 = 0$), yet $2 \notin N(2)$, so $N(2) \neq Z^*(\mathbb{Z}_4)$.
- **Amended statement (`Neighborhoods.lean`)**: `neighborSet_genZeroDivisorGraph_eq_compl_singleton_of_posPow_eq_zero` proves $N(x) = \{x\}^c$ and $N(x^k) = \{x^k\}^c$ whenever $x^k \neq 0$.

- **Source claim (Lemma 2.6(4))**: If $x^m = x$ for some positive integer $m$, then $N(x) = N(x^k)$ for any positive integer $k$.
- **Note**: Taking $m = 1$ makes $x^1 = x$ vacuous on every element (including nilpotents whose higher powers vanish), and even for $m \ge 2$ and $x^k \neq x$, $x^k$ may lie in $N(x)$ while $x^k \notin N(x^k)$.
- **Counterexamples (`Counterexamples.lean`)**: `posPow_one_self_zmod_four_and_sq_notMem` gives $2^1 = 2$ in $\mathbb{Z}_4$ with $2^2 = 0 \notin Z^*(\mathbb{Z}_4)$; `neighborSet_genZeroDivisorGraph_swapProd_zmod_three_ne` shows that in `SwapProd (ZMod 3)`, $x = (2, 0)$ satisfies $x^3 = x$ and $x^2 = (1, 0)$, yet $x^2 \in N(x) \setminus N(x^2)$.
- **Amended statement (`Neighborhoods.lean`)**: `neighborSet_genZeroDivisorGraph_sdiff_eq_of_posPow_eq_self` assumes $m \ge 2$ and proves $x^k \neq 0$ and $N(x) \setminus \{x^k\} = N(x^k) \setminus \{x\}$ for all $k \ge 1$.

### 2. Lemma 2.7(2) (Power Adjacency)

- **Source claim**: If $x, y$ are adjacent in $\Gamma'(R)$, then $x^i, y^j$ are adjacent in $\Gamma'(R)$ for integers $i, j$.
- **Note**: Even restricting to positive integers $i, j \ge 1$, the powers $x^i$ and $y^j$ must be nonzero and distinct.
- **Counterexample (`Counterexamples.lean`)**: `not_adj_sq_zmod_eight` shows that $2$ and $6$ are adjacent in $\Gamma'(\mathbb{Z}_8)$, whereas $2^2 = 6^2 = 4$ are equal and therefore non-adjacent.
- **Amended statements (`Neighborhoods.lean`)**: `genZeroDivisorGraph_adj_posPow` and `genZeroDivisorGraph_adj_pow` require positive exponents with $x^i \neq 0$, $y^j \neq 0$, and $x^i \neq y^j$.

### 3. Theorem 2.11 (Diameter of Finite Trivial-Involution $*$-Rings)

- **Source claim**: Let $R$ be a finite $*$-ring with unity and an identity involution. Then $\Gamma'(R)$ is connected and its diameter is $2$.
- **Discrepancies**:
  1. If $Z^*(R) = \emptyset$ (finite fields or the zero ring), $\Gamma'(R)$ is empty and disconnected.
  2. If $|Z^*(R)| = 1$, $\Gamma'(R)$ is a singleton with diameter $0$.
  3. If $R \simeq \mathbb{Z}_2 \times \mathbb{Z}_2$, $\Gamma'(R) \simeq K_2$ has diameter $1$.
  4. In general reduced products of three or more fields, the diameter can equal $3$ rather than $2$ (the source proof overlooks that $z_i, z_j \neq 0$ leaves all other coordinates zero only if $k \ge 3$ holds, and still elements like $(1, 1, 0)$ and $(0, 1, 1)$ in $\mathbb{Z}_2^3$ have no common neighbor in $Z^*(\mathbb{Z}_2^3)$ because the only element annihilating both is $(0, 0, 0)$).
- **Counterexamples (`Counterexamples.lean`)**:
  - `not_connected_genZeroDivisorGraph_zmod_two`: $\Gamma'(\mathbb{Z}_2)$ is disconnected with `ediam = 0`.
  - `ediam_genZeroDivisorGraph_zmod_four`: $\Gamma'(\mathbb{Z}_4)$ has `ediam = 0` and `diam = 0`.
  - `ediam_genZeroDivisorGraph_zmod_two_prod`: $\Gamma'(\mathbb{Z}_2 \times \mathbb{Z}_2)$ has `ediam = 1` and `diam = 1`.
  - `edist_witness_zmod_two_cube`, `ediam_genZeroDivisorGraph_zmod_two_cube`: $\Gamma'(\mathbb{Z}_2 \times \mathbb{Z}_2 \times \mathbb{Z}_2)$ has `ediam = 3` and `diam = 3` (realized between $(1, 1, 0)$ and $(0, 1, 1)$).
- **Amended statements (`Diameter.lean`)**: `preconnected_and_ediam_le_three_genZeroDivisorGraph` and `connected_and_ediam_le_three_genZeroDivisorGraph` establish preconnectedness (and connectedness when $Z^*(R)$ is nonempty) with `ediam ≤ 3`, while `connected_and_ediam_le_two_genZeroDivisorGraph_of_not_isReduced` and `ediam_le_two_genZeroDivisorGraph_of_ringEquiv_pi_le_two` recover `ediam ≤ 2` when $R$ is non-reduced or decomposes into at most two fields.

### 4. Theorem 2.12 (Full Matrix Rings $M_n(\mathbb{Z}_m)$)

- **Source claim**: For $R = M_n(\mathbb{Z}_m)$ with transpose involution, $\Gamma'(R)$ is connected with $\mathrm{diam}(\Gamma'(R)) = 2$ and $\mathrm{gr}(\Gamma'(R)) = 3$.
- **Note**: The bounds $n \ge 2$ and $m \ge 2$ are omitted; all three conclusions fail when $n = 1$ or $m = 1$.
- **Counterexamples (`Counterexamples.lean`)**:
  - `not_connected_genZeroDivisorGraph_mat_one_zmod_two`: $\Gamma'(M_1(\mathbb{Z}_2))$ is empty and disconnected.
  - `ediam_egirth_genZeroDivisorGraph_mat_one_zmod_four`: $\Gamma'(M_1(\mathbb{Z}_4))$ has `ediam = 0` and `egirth = ⊤`.
  - `not_connected_genZeroDivisorGraph_mat_two_zmod_one`: $\Gamma'(M_2(\mathbb{Z}_1))$ is empty and disconnected.
- **Amended statements (`Diameter.lean`)**: `connected_genZeroDivisorGraph_matrix_zmod`, `ediam_genZeroDivisorGraph_matrix_zmod`, `diam_genZeroDivisorGraph_matrix_zmod`, `egirth_genZeroDivisorGraph_matrix_zmod`, `girth_genZeroDivisorGraph_matrix_zmod`, and `matrix_zmod_transpose_summary` prove all claims under `2 ≤ n` and `2 ≤ m`.

### 5. Proposition 2.14 (Proof Notes for Girth Trichotomy)

The statement of Proposition 2.14 ($\mathrm{gr}(\Gamma'(R)) \in \{3, 4, \infty\}$) holds unconditionally for all finite $*$-rings (`egirth_genZeroDivisorGraph_mem_three_four_top` and `girth_genZeroDivisorGraph_mem_three_four_zero` in [`GirthAndJoin.lean`](Papers/arxiv_2403_10161/GirthAndJoin.lean)), but two assertions inside the source proof do not hold as written:

- **Proof claim 1**: For $R = D_1 \times D_2$ with $|D_1| \ge 2$ and $|D_2| \ge 2$, the girth of $\Gamma'(R)$ is $4$.
  - **Counterexample (`Counterexamples.lean`)**: `egirth_genZeroDivisorGraph_zmod_two_prod` shows that for $D_1 = D_2 = \mathbb{Z}_2$, $|D_1| = |D_2| = 2$, yet $\Gamma'(\mathbb{Z}_2 \times \mathbb{Z}_2) = K_2$ is acyclic (`egirth = ⊤`). Girth $4$ requires $\max(|D_1|, |D_2|) \ge 3$.
- **Proof claim 2**: If $a^2 = 0$ is nonzero, then $1 - a, 1 + a, a$ belong to $Z^*(R)$ and form a triangle (and similarly $1 - a^2, 1 + a^2, a$ when $a^3 = 0$).
  - **Counterexample (`Counterexamples.lean`)**: `one_add_eps_isUnit_conjDual_zmod_three` proves that in `ConjDual (ZMod 3)`, $\varepsilon = \langle 0, 1 \rangle$ satisfies $\varepsilon^2 = 0$, yet $(1 + \varepsilon)(1 - \varepsilon) = 1$, so $1 + \varepsilon$ and $1 - \varepsilon$ are units and lie outside $Z^*(R)$. Our formal proof avoids this construction entirely via `egirth_eq_three_or_top_of_isUniversal`.

### 6. Lemma 2.19 (Finite-Degree Finiteness Lemma)

- **Source claim**: If $R$ is a $*$-ring such that every vertex of $\Gamma'(R)$ has finite degree, then $R$ is finite.
- **Note**: $Z^*(R)$ must be nonempty (any infinite integral domain has empty zero-divisor graph). Additionally, the source proof sets up $y^* R \subseteq r_R(x^n)$ for $x^n y^* = 0$, which handles left multiplication by $x^n$ when $y^* r$ appears on the right, whereas in noncommutative $*$-rings adjacency $x^n \leftrightarrow w$ puts $(y^* r)^* = r^* y$ on the left of $w^*$; the corrected map $r \mapsto r^* v$ handles arbitrary noncommutative $*$-rings cleanly.
- **Counterexample (`Counterexamples.lean`)**: `infinite_int_and_finite_neighborSet_genZeroDivisorGraph` verifies that `ℤ` is infinite while $Z^*(\mathbb{Z}) = \emptyset$ vacuously gives every vertex finite neighborhood.
- **Amended statement (`GirthAndJoin.lean`)**: `finite_of_finite_neighborSet_genZeroDivisorGraph` assumes `(nonZeroTwoSidedZeroDivisors R).Nonempty`.

### 7. Theorem 3.2 (Completeness Characterization)

- **Source claim**: For an abelian unital $*$-ring $R$, $\Gamma'(R)$ is complete iff $R \simeq \mathbb{Z}_2 \oplus \mathbb{Z}_2$ or $Z^*(R)$ consists of nilpotent elements; further, if $R$ is commutative and $\Gamma'(R) = K_n$ with $n > 2$, then $Z(R)$ is a $*$-ideal.
- **Note**: In the first equivalence, a plain ring isomorphism $R \simeq \mathbb{Z}_2 \times \mathbb{Z}_2$ is insufficient when the involution swaps coordinates rather than acting trivially. The second statement corresponds to `3 ≤ ENat.card (nonZeroTwoSidedZeroDivisors R)` (which rules out $\mathbb{Z}_2 \times \mathbb{Z}_2$, whose two-element set $Z^*(\mathbb{Z}_2 \times \mathbb{Z}_2)$ leaves $Z(\mathbb{Z}_2 \times \mathbb{Z}_2) = \{(0,0), (1,0), (0,1)\}$ not closed under addition).
- **Counterexample (`Counterexamples.lean`)**: `swapProd_zmod_two_abelian_ringEquiv_prod_and_not_complete` shows `SwapProd (ZMod 2)` is an abelian unital $*$-ring ring-isomorphic to $\mathbb{Z}_2 \times \mathbb{Z}_2$, contains non-nilpotent elements in $Z^*$, and has disconnected (hence non-complete) $\Gamma'$.
- **Amended statements (`CompletenessAndStars.lean`)**: `genZeroDivisorGraph_eq_top_iff` uses $*$-ring equivalence `R ≃⋆+* ZMod 2 × ZMod 2` under trivial involution, and `twoSidedZeroDivisors_eq_nilradical_of_genZeroDivisorGraph_eq_top` establishes `twoSidedZeroDivisors R = nilradical R` as a $*$-ideal under `3 ≤ ENat.card (nonZeroTwoSidedZeroDivisors R)`.

### 8. Lemma 3.3 (Square-Zero Star Center Lemma)

- **Source claim**: If $\Gamma'(R)$ is a star graph with center $e$ and $e^2 = 0$, then $e^* = e$ and $R$ contains no nontrivial idempotent element.
- **Note**: The conclusion $e^* = e$ fails when $|Z^*(R)| = 2$ (because the other vertex of $K_2$ can be $e^*$ and also be universal, contradicting the source proof's step that a star graph has a unique universal vertex). Nonexistence of nontrivial idempotents still holds unconditionally.
- **Counterexample (`Counterexamples.lean`)**: `genZeroDivisorGraph_conjDual_zmod_three_eq_starGraph_and_star_ne` proves that in `ConjDual (ZMod 3)` ($\mathbb{Z}_3[\varepsilon]/(\varepsilon^2)$ with $(a + b\varepsilon)^* = a - b\varepsilon$), $\varepsilon^2 = 0$ and $\Gamma'(R) = \mathrm{starGraph}(\varepsilon)$, yet $\varepsilon^* = -\varepsilon \neq \varepsilon$.
- **Amended statements (`CompletenessAndStars.lean`)**: `star_eq_self_of_eq_starGraph_of_sq_eq_zero` assumes `3 ≤ ENat.card (nonZeroTwoSidedZeroDivisors R)`, while `not_exists_nontrivial_isIdempotentElem_of_eq_starGraph_of_sq_eq_zero` holds unconditionally.

### 9. Theorem 3.4 (Proof Note for Star Graph Characterization)

- **Source proof note**: In the proof of Theorem 3.4 ruling out $e^2 = 0$ for an abelian Artinian proper $*$-ring with $\ge 3$ vertices, the identity written for $1 - r a^{m-n} = e$ ($1 = 2 r a^{m-n} + r a^{m-n} r a^{m-n}$) has a sign typo for $(1 - u)^2 = 1 - 2u + u^2 = 0$, and the triangle $\{1 - r a^{m-n}, (a^n)^*, e\}$ omits verifying $1 - r a^{m-n} \neq (a^n)^*$. Both steps are straightforwardly resolved in `exists_eq_starGraph_iff_exists_starRingEquiv_zmod_two_prod_domain` ([`CompletenessAndStars.lean`](Papers/arxiv_2403_10161/CompletenessAndStars.lean)), where properness of $*$ immediately separates $1 - r a$ from $(a^{n+1})^*$.

### 10. Theorem 3.6 (Patil–Waphare Direct-Product Theorem)

- **Source claim (Theorem 3.6, citing Patil–Waphare 2018, Theorem 2.4)**: Let $R_1, R_2$ be two $*$-rings with $V(\Gamma^*(R_1)) \neq \emptyset$ and $V(\Gamma^*(R_2)) \neq \emptyset$, and $R = R_1 \oplus R_2$ with componentwise involution. Then $\Gamma^*(R)$ is connected and $\mathrm{diam}(\Gamma^*(R)) \le 4$.
- **Note**: In noncommutative infinite $*$-rings, an element of $Z^*(R_i)$ can be a right zero divisor without being a left zero divisor. Then an element $(s, 1) \in Z^*(R_1 \times R_2)$ has no nonzero right annihilator in $R_1 \times R_2$, hence is an isolated vertex in $\Gamma^*(R_1 \times R_2)$.
- **Counterexample (`Counterexamples.lean`)**: `not_connected_starZeroDivisorGraph_toeplitzRing_prod` constructs `ToeplitzRing` ($\mathbb{Z}[\mathrm{BicyclicMonoid}]$ with $s^* = p$, $p s = 1$, $s p \neq 1$), shows `shift = s` satisfies $(1 - s p) s = 0$ so $Z^*(\mathrm{ToeplitzRing})$ is nonempty, and proves $(s, 1)$ has empty neighborhood in $\Gamma^*(\mathrm{ToeplitzRing} \times \mathrm{ToeplitzRing})$, so $\Gamma^*(\mathrm{ToeplitzRing} \times \mathrm{ToeplitzRing})$ is disconnected.
- **Amended statements (`ProductConnectedness.lean`)**: `connected_and_ediam_le_four_starZeroDivisorGraph_prod` adds left-zero-divisor symmetry on both factors (automatic for finite rings via `exists_mul_eq_zero_of_finite` and for reduced rings), while Corollaries 3.7 and 3.8 for $\Gamma'(R)$ (`connected_and_ediam_le_four_genZeroDivisorGraph_prod` and `connected_and_ediam_le_four_genZeroDivisorGraph_of_nontrivial_central_projection`) are proved unconditionally without any symmetry assumption.

## Source & Attribution

- **Title**: *Generalized zero-divisor graph of $*$-rings*
- **Author(s)**: Anita Lande, Anil Khairnar
- **Copyright**: Copyright © 2024 Anita Lande, Anil Khairnar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.10161 (`arXiv:2403.10161v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, lemmas, theorems, corollaries, examples, and counterexamples in this formalization are proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) — no custom axioms, external pillar axioms, or open-conjecture hypotheses are assumed.

Every compiled item in `Generalized_zero_divisor_graph_of_star_rings.tex` is formalized. Where the source preprint omits necessary boundary, nonemptiness, cardinality, or symmetry hypotheses (or overstates the general diameter bound as `2` instead of `3`), the Lean modules establish the sharp corrected theorems together with explicit counterexamples on genuine canonical rings; every such discrepancy is documented in `## Formalization Notes`.

Notes on standard conventions and source figures:

- **Nontriviality and domain conventions**: Proposition 3.5 assumes a nonzero ring tacitly (`[Nontrivial R]` in `connected_genZeroDivisorGraph_swapProd_iff`), while the graph-theoretic `Preconnected` version (`preconnected_genZeroDivisorGraph_swapProd_iff`) holds for every commutative ring including the zero ring. In Theorem 3.4 (`exists_eq_starGraph_iff_exists_starRingEquiv_zmod_two_prod_domain`), `IsDomain D` naturally covers both commutative integral domains and noncommutative division rings occurring in abelian Artinian proper $*$-rings.
- **Involution scoping**: The identity involution $x^* = x$ on $\mathbb{Z}_m$ is declared as the scoped instance `Papers.arxiv_2403_10161.ZModStar.instStarRing` (with `TrivialStar`) so it never leaks globally.
- **Figures**: The TikZ figures (Figures 1 and 4) and external-image figures (Figures 2, 3, 5, 6, 7, and 8) illustrate $\Gamma^*(\mathbb{Z}_8)$, $\Gamma'(\mathbb{Z}_8)$, $\overline{\Gamma(M_2(\mathbb{Z}_2))}$, $\Gamma'(M_2(\mathbb{Z}_2))$, $\Gamma'(\mathbb{Z}_3 \times \mathbb{Z}_3)$, $\Gamma^*(M_2(\mathbb{Z}_2))$, $\Gamma_1$, and $K_{|N|}$. External raster graphics files for those `\includegraphics` calls are not bundled in the source archive, and every mathematical property illustrated in those figures (graph non-isomorphisms, disconnectedness vs. connectedness, $|Z^*(M_2(\mathbb{Z}_2))| = 9 = 6 + 3$, and the join decomposition) is proved algebraically in Lean.

## Module Inventory

- [`Papers/arxiv_2403_10161.lean`](Papers/arxiv_2403_10161/): Root umbrella importing all seven modules below.
- [`Defs.lean`](Papers/arxiv_2403_10161/Defs.lean): Positive semigroup powers (`posPow`), `twoSidedZeroDivisors` ($Z(R)$), `nonZeroTwoSidedZeroDivisors` ($Z^*(R)$), left/right annihilator duality, `IsRickartStar`, `IsGeneralizedRickartStar`, `SwapProd`, `cornerStarRing` / `cornerProdStarRingEquiv` (extending `IsIdempotentElem.ringEquivCornerProd`), scoped `ZModStar`, `starZeroDivisorGraph` ($\Gamma^*(R)$), `genZeroDivisorGraph` ($\Gamma'(R)$), `redmondZeroDivisorGraph` ($\overline{\Gamma(R)}$), and `StarRingEquiv` / commutative `SimpleGraph.zeroDivisorGraph` isomorphisms (abelian rings use canonical `Ring.IsIdempotentCentral` from `PaperLib`).
- [`Neighborhoods.lean`](Papers/arxiv_2403_10161/Neighborhoods.lean): Rickart and generalized Rickart examples (`OfDivisionRing`, `prod`, `ZMod 2 × ZMod 2`, `ZMod 4`), Remark 2.3 ($\Gamma^*(R) \le \Gamma'(R)$), Theorem 2.4 (coincidence for reduced $*$-rings), repaired Lemma 2.6 (neighborhood inclusions/equalities), Lemma 2.7, Theorem 2.8 (nilpotent universality) and Corollary 2.9 (connectedness), and concrete separating examples (Examples 2.2, 2.5, and 2.10: $\mathbb{Z}_8$, $M_2(\mathbb{Z}_2)$, `SwapProd (ZMod 3)`).
- [`Diameter.lean`](Papers/arxiv_2403_10161/Diameter.lean): Wedderburn-Artin product decomposition for finite reduced non-unital/unital rings, repaired diameter bounds for finite trivial-involution $*$-rings (Theorem 2.11: `ediam ≤ 3` and `Connected` when $Z^*(R)$ is nonempty, plus `ediam ≤ 2` for non-reduced or `≤ 2`-factor rings and joint witness on `ZMod 6`), full matrix rings $M_n(\mathbb{Z}_m)$ for $n, m \ge 2$ (Theorem 2.12), and the $M_2(\mathbb{Z}_2)$ connectivity separation (Example 2.13).
- [`GirthAndJoin.lean`](Papers/arxiv_2403_10161/GirthAndJoin.lean): Girth trichotomy (Proposition 2.14: `egirth ∈ {3, 4, ⊤}`, `girth ∈ {3, 4, 0}`), generalized join $\bigvee_{K_2} \{G_1, G_2\}$ (Definition 2.16) via `SimpleGraph.sigmaLex` and `SimpleGraph.join`, exact join decomposition of $\Gamma'(M_2(F))$ over any field $F$ (Theorem 2.17) with $|Z^* \setminus N| = 6$ and $|N| = 3$ for $M_2(\mathbb{Z}_2)$ (Example 2.18), and the repaired finite-degree finiteness lemma (Lemma 2.19).
- [`CompletenessAndStars.lean`](Papers/arxiv_2403_10161/CompletenessAndStars.lean): Universal-vertex dichotomy (Lemma 3.1), completeness characterization (Theorem 3.2: `genZeroDivisorGraph_eq_top_iff`), $*$-ideal nilradical corollary (`twoSidedZeroDivisors_eq_nilradical_of_genZeroDivisorGraph_eq_top`) with $\mathbb{Z}_8$ witness, square-zero star center lemma (Lemma 3.3), and star graph characterization (Theorem 3.4: `exists_eq_starGraph_iff_exists_starRingEquiv_zmod_two_prod_domain`) with $\mathbb{Z}_2 \times \mathbb{Z}_3$ witness.
- [`ProductConnectedness.lean`](Papers/arxiv_2403_10161/ProductConnectedness.lean): Swap-product connectedness characterization (Proposition 3.5), repaired Patil-Waphare direct-product theorem (Theorem 3.6), unconditional $\Gamma'$ product and central-projection corollaries (Corollaries 3.7 and 3.8), and the $M_2(\mathbb{Z}_{21})$ diameter example (Example 2.15: $\mathrm{diam}(\Gamma^*) = 4$ vs. $\mathrm{diam}(\Gamma') = 2$).
- [`Counterexamples.lean`](Papers/arxiv_2403_10161/Counterexamples.lean): Explicit ring constructions (`ConjDual`, `ToeplitzRing`) and compiling counterexamples for every amended claim in `## Formalization Notes`.
- `## Formalization Notes`: Detailed comparison of source statements and proofs against the amended theorems and Lean counterexamples.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2403_10161
lake exe axioms --module Papers.arxiv_2403_10161
```
