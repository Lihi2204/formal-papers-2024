# Partial Difference Sets with Denniston Parameters in Elementary Abelian $p$-Groups

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record boundary hypotheses, implicit field or dimension assumptions, and minor typographical discrepancies encountered while formalizing Sections 1–3 of Jingjun Bao, Qing Xiang, and Meng Zhao, *Partial Difference Sets with Denniston Parameters in Elementary Abelian $p$-Groups* (`main.tex`, `arXiv:2407.15632v1`, compiled lines 49–593; post-`\end{document}` lines 594–1116 are excluded). All counterexamples and amended statements below are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Nonemptiness and Properness in Lemma 1.1 (`main.tex` line 108)

- **Source statement**: Lemma 1.1 states that for a subset $\mathcal{O} \subseteq \mathrm{PG}(m-1, q)$ of size $n$ and its punctured affine cone $\Omega = \mathbb{F}_q^* \mathcal{O} \subseteq V_m(q)$, $\mathcal{O}$ is a projective $(n, m, h_1, h_2)$ set if and only if $\Omega$ is a $(q^m, (q-1)n, \lambda, \mu)$-PDS in $(V_m(q), +)$, where $\lambda = (q-1)n + (qh_1 - n)(qh_2 - n) + q(h_1 + h_2) - 2n$ and $\mu = (q-1)n + (qh_1 - n)(qh_2 - n)$.
- **Note**: On line 101, a projective $(n, m, h_1, h_2)$ set is defined to be a *proper, nonempty* subset of $\mathrm{PG}(m-1, q)$. In the reverse direction of Lemma 1.1, $\mathcal{O} = \emptyset$ ($n = 0$, $h_1 = h_2 = 0$) yields the trivial $(q^m, 0, 0, 0)$-PDS $\Omega = \emptyset$, and $\mathcal{O} = \mathrm{PG}(m-1, q)$ ($n = \frac{q^m - 1}{q - 1}$, $h_1 = h_2 = \frac{q^{m-1} - 1}{q - 1}$) yields the trivial $(q^m, q^m - 1, q^m - 2, \mu)$-PDS $\Omega = V_m(q) \setminus \{0\}$ (for $\mu = q^m$ given by Lemma 1.1's formula, as well as any $\mu$ such as $q^m - 1 = 3$ since $(V_m(q) \setminus \{0\})^\mathrm{c} \setminus \{0\} = \emptyset$), neither of which is proper and nonempty.
- **Lean counterexamples and repair** (`Papers/arxiv_2407_15632/ProjectiveTwoWeight.lean`):
  - Counterexamples: `not_isProjectiveTwoIntersectionSet_empty` and `not_isProjectiveTwoIntersectionSet_univ` over $\mathrm{PG}(1, 2)$.
  - Amended statement: `isProjectiveTwoIntersectionSet_iff_isPartialDifferenceSet_cone`, which includes the hypotheses `O.Nonempty` and `O ≠ Set.univ`.

### 2. Upper Bound $d \le q$ for Maximal $(n, d)$-Arcs (`main.tex` lines 113–115)

- **Source statement**: For integers $n \ge 2$ and $d \ge 1$, an $(n, d)$-arc $\mathcal{K}$ in $\mathrm{PG}(2, q)$ is called maximal if $n = 1 + (q + 1)(d - 1)$. Lines 113–115 state that every line $L$ of $\mathrm{PG}(2, q)$ satisfies $|L \cap \mathcal{K}| \in \{0, d\}$, so $\mathcal{K}$ is a projective $(n, 3, 0, d)$ set and $d \mid q$.
- **Note**: Every line of $\mathrm{PG}(2, q)$ contains $q + 1$ points, so a subset $\mathcal{K} \subseteq \mathrm{PG}(2, q)$ can have no $d + 1$ collinear points even at $d = q + 1$. Taking $d = q + 1$ and $\mathcal{K} = \mathrm{PG}(2, q)$ gives $n = q^2 + q + 1 = 1 + (q + 1)(d - 1)$ and no $q + 2$ collinear points, yet every line meets $\mathcal{K}$ in $q + 1 \neq 0$ points (so $\mathcal{K}$ is neither proper nor a projective $(n, 3, 0, d)$ set) and $(q + 1) \nmid q$. Excluding $\mathcal{K} = \mathrm{PG}(2, q)$ is equivalent to assuming $d \le q$.
- **Lean counterexample and repair** (`Papers/arxiv_2407_15632/ProjectiveTwoWeight.lean`):
  - Counterexample: `isMaximalArc_univ_fano`, showing that $\mathrm{PG}(2, 2)$ is a maximal $(7, 3)$-arc ($q = 2$, $d = 3 = q + 1$) that is not a projective $(7, 3, 0, 3)$ set and satisfies $3 \nmid 2$.
  - Amended statements: `isProjectiveTwoIntersectionSet_of_isMaximalArc` and `dvd_card_of_isMaximalArc`, which include `d ≤ Fintype.card K`.

### 3. Perfectness Hypothesis in Definition 2.1 (`main.tex` lines 190–192)

- **Source statement**: Definition 2.1 defines a quadratic form $Q : V \to F$ to be nonsingular if $\{w \in V \mid Q(w) = 0 \text{ and } B(w, v) = 0 \;\forall v \in V\} = \{0\}$, where $B(u, v) = Q(u + v) - Q(u) - Q(v)$, and states on line 191 that if $V$ is an even-dimensional vector space over an even-characteristic field $F$, then $Q$ is nonsingular if and only if $B$ is nondegenerate.
- **Note**: In characteristic $2$, the equivalence of nonsingularity of $Q$ and nondegeneracy of $B$ in even dimension requires $F$ to be perfect (which holds automatically for the finite fields $F = \mathbb{F}_q$ used throughout the rest of the paper). Over an imperfect field of characteristic $2$, the equivalence fails even in dimension $2$: over $F = \mathbb{F}_2(t)$ and $V = F^2$ ($\dim_F V = 2$, even), $Q(x, y) = x^2 + t y^2$ satisfies $Q(x, y) = 0 \implies (x, y) = (0, 0)$ (since $t$ is not a square in $\mathbb{F}_2(t)$) and is therefore nonsingular, whereas $B((x_1, y_1), (x_2, y_2)) = 2 x_1 x_2 + 2 t y_1 y_2 = 0$ vanishes identically and is degenerate.
- **Lean counterexample and repair** (`Papers/arxiv_2407_15632/EllipticQuadric.lean`):
  - Counterexample: `ratFuncCharTwoCounterexampleForm`, `even_finrank_ratFuncCharTwoCounterexample`, `isNonsingular_ratFuncCharTwoCounterexampleForm`, and `not_polar_nondegenerate_ratFuncCharTwoCounterexampleForm` on `RatFunc (ZMod 2) × RatFunc (ZMod 2)`.
  - Amended statement: `isNonsingular_iff_polar_nondegenerate_of_even_finrank`, which assumes `[PerfectField F]` (with finite-field corollary `isNonsingular_iff_polar_nondegenerate_of_even_finrank_of_finite`).

### 4. Dimension Bound and Riesz-Polar Vector in Lemma 2.4 (`main.tex` lines 206–220, label `PDS1`)

- **Source statement**: Lemma 2.4 (label `PDS1`) states that for any nonsingular quadratic form $Q : \mathbb{F}_{q^{2m}} \to \mathbb{F}_q$, $X = \{x \in \mathbb{F}_{q^{2m}} \setminus \{0\} \mid Q(x) = 0\}$ is a regular $(q^{2m}, (q^m - \varepsilon)(q^{m-1} + \varepsilon), q^{2m-2} + \varepsilon q^{m-1}(q - 1) - 2, q^{2m-2} + \varepsilon q^{m-1})$-PDS in $(\mathbb{F}_{q^{2m}}, +)$ ($\varepsilon = 1$ if hyperbolic, $\varepsilon = -1$ if elliptic), and for $b \in \mathbb{F}_{q^{2m}} \setminus \{0\}$,
  $$\varphi_b(X) = \begin{cases} \varepsilon q^{m-1}(q - 1) - 1, & \text{if } Q(b) = 0, \\ -\varepsilon q^{m-1} - 1, & \text{otherwise.} \end{cases}$$
- **Statement discrepancies**:
  1. *(Dimension bound $m \ge 2$ in the elliptic case)*: When $\varepsilon = -1$ and $m = 1$, the zero-locus $X$ is empty and the formal expression $\lambda = q^{2m-2} + \varepsilon q^{m-1}(q - 1) - 2$ evaluates to $1 - (q - 1) - 2 = -q < 0$ (whereas in the hyperbolic case $\varepsilon = 1$, $m \ge 1$ suffices).
  2. *(Condition $Q(u_b) = 0$ vs. $Q(b) = 0$ for general nonsingular forms)*: For an arbitrary nonsingular quadratic form $Q$ on $\mathbb{F}_q^{2m}$, the character sum $\varphi_b(X) = \sum_{x \in X} \psi_{\mathbb{F}_q}(\mathrm{Tr}_{q^{2m}/q}(bx))$ depends on whether $Q(u_b) = 0$ for the unique Riesz-polar vector $u_b \in \mathbb{F}_q^{2m}$ satisfying $B(u_b, x) = \mathrm{Tr}_{q^{2m}/q}(bx)$ for all $x$, rather than whether $Q(b) = 0$. For the paper's elliptic trace-norm form $Q(x) = \mathrm{Tr}_{q^m/q}(x^{q^m+1})$, one has $B(b^{q^m}, x) = \mathrm{Tr}_{q^{2m}/q}(bx)$ and $Q(b^{q^m}) = Q(b)$, so $Q(u_b) = 0$ coincides with $Q(b) = 0$. For a nonsingular quadratic form whose polar form is not isometric to the trace pairing, $Q(b) = 0$ and $Q(u_b) = 0$ can differ: on $\mathbb{F}_5^4$ ($m = 2$, $q = 5$), the elliptic nonsingular form $Q(x) = x_0 x_1 + x_2^2 + 2 x_3^2$ and $b = (1, 1, 1, 2) \neq 0$ satisfy $Q(b) = 0$, whereas its Riesz-polar vector $u_b = (1, 1, 3, 3)$ satisfies $Q(u_b) = 3 \neq 0$, giving $\varphi_b(X) = 4$ instead of $-21$.
- **Lean counterexamples and repairs** (`Papers/arxiv_2407_15632/CyclotomicQuadric.lean`, `Papers/arxiv_2407_15632/QuadricPDS.lean`):
  - Counterexamples: `elliptic_m_one_lambda_neg` (at $m = 1, \varepsilon = -1$), `nonSelfDualCounterexampleForm`, and `nonSelfDualCounterexample_witness` (on $\mathbb{F}_5^4$).
  - Amended statements: `isRegularPDS_zeros_of_isNonsingular` (regular PDS structure for $m \ge 1$, requiring $m \ge 2$ in the elliptic case), `sum_polar_char_zeros_of_isNonsingular` (for arbitrary nonsingular quadratic forms via the polar form), `sum_mulAddChar_zeros_ellipticTraceNormForm` (for $Q(x) = \mathrm{Tr}_{q^m/q}(x^{q^m+1})$), and `isRegularPDS_ellipticCyclotomicUnion` (Lemma 2.6 regular PDS structure for $m \ge 2$).

### 5. Exact Shift Criterion in the Remark after Theorem 3.2 (`main.tex` lines 487–499)

- **Source statement**: The remark after Theorem 3.2 notes that $\mathcal{D}$ is $\mathbb{F}_q^*$-invariant but not $\mathbb{F}_{q^m}^*$-invariant, and writes on lines 487–499 that for any $1 \le k < q^m - 1$, $\omega^k \mathcal{D} \neq \mathcal{D}$.
- **Note**: Line 498 shows that $\omega^k \mathcal{D}$ replaces the index set $T \subseteq \{0, \dots, N - 1\}$ ($N = \frac{q^m - 1}{q - 1}$) by $T + k \pmod N$. Consequently, $\omega^k \mathcal{D} = \mathcal{D}$ holds whenever $N \mid k$ (which is equivalent to $\omega^k \in \mathbb{F}_q^*$, confirming the $\mathbb{F}_q^*$-invariance stated on line 486). For every $q > 2$ and $m \ge 2$, the integer $k = \frac{q^m - 1}{q - 1}$ satisfies $1 \le k < q^m - 1$ while $\omega^k \mathcal{D} = \mathcal{D}$. Conversely, $k = 1$ (and more generally any $k$ with $\omega^k R \neq R$, in particular any $k$ not divisible by $\frac{q^m - 1}{q - 1}$ when $m$ is prime) satisfies $\omega^k \mathcal{D} \neq \mathcal{D}$, proving that $\mathcal{D}$ is not $\mathbb{F}_{q^m}^*$-invariant.
- **Lean formalization and repair** (`Papers/arxiv_2407_15632/DennistonCyclotomic.lean`):
  - Exact invariance characterization: `omega_pow_smul_dennistonCyclotomicSet_eq_of_dvd` and `omega_pow_smul_dennistonCyclotomicSet_eq_iff`.
  - Non-$\mathbb{F}_{q^m}^*$-invariance ($k = 1$): `not_subfield_invariant_dennistonCyclotomicSet`.

### 6. Parameter Range $1 \le r < m$ in Corollary 3.3 (`main.tex` line 508, label `srgexistence`)

- **Source statement**: Corollary 3.3 (label `srgexistence`) states that for any integer $m \ge 2$, any $1 \le r < m - 1$, and any prime power $q$, there exists a strongly regular Cayley graph with Denniston parameters.
- **Note**: The strict inequality $1 \le r < m - 1$ is a typographical narrowing of the parameter range $1 \le r < m$ (i.e., $1 \le r \le m - 1$) proved in Theorem 3.2 (`main.tex` lines 278 and 374–376); for $m = 2$, $1 \le r < m - 1$ is empty, whereas $r = 1$ produces a strongly regular Cayley graph of order $q^6$.
- **Lean repair** (`Papers/arxiv_2407_15632/DennistonCyclotomic.lean`): `exists_isSRGWith_dennistonParams`, which proves existence for all $m \ge 2$ and $1 \le r < m$.

## Source & Attribution

- **Title**: *Partial Difference Sets with Denniston Parameters in Elementary Abelian $p$-Groups*
- **Author(s)**: Jingjun Bao, Qing Xiang, Meng Zhao
- **Copyright**: Copyright © 2024 Jingjun Bao, Qing Xiang, Meng Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.15632 (`arXiv:2407.15632v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, lemmas, propositions, theorems, and corollaries in Sections 1–3 of `main.tex` (`arXiv:2407.15632v1`, compiled lines 49–593; post-`\end{document}` lines 594–1116 are excluded). Section 4 (`Conclusions`, lines 512–514) discusses open problems on non-elementary abelian and nonabelian $p$-groups and contains no formalizable statements.

All theorems are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Mathematical Summary

For every prime power $q$, every integer $m \ge 2$, and every integer $1 \le r < m$, Bao, Xiang, and Zhao construct regular partial difference sets (PDS) in the elementary abelian group $(\mathbb{F}_{q^m} \times \mathbb{F}_{q^{2m}}, +)$ of order $q^{3m}$ with Denniston parameters
$$\left(q^{3m},\; (q^{m+r} - q^m + q^r)(q^m - 1),\; q^m - q^r + (q^{m+r} - q^m + q^r)(q^r - 2),\; (q^{m+r} - q^m + q^r)(q^r - 1)\right).$$

The formalization develops the full algebraic, geometric, and character-theoretic argument of the paper:

1. **Group rings, Cayley graphs, and spectral theory of PDS**: Characterizes multiplicative and additive partial difference sets in group algebras $\mathbb{Z}[G]$, establishes inverse symmetry ($D^{(-1)} = D$) whenever $\lambda \neq \mu$, constructs Paley PDS in $(\mathbb{F}_q, +)$ for $q \equiv 1 \pmod 4$, formalizes (negative) Latin square parameter families, proves the equivalence between regular PDS and strongly regular Cayley graphs, and establishes the complex character spectral criterion (Theorem 2.1, label `PDS`).
2. **Projective two-intersection sets and maximal arcs**: Connects projective $(n, m, h_1, h_2)$ two-intersection sets $\mathcal{O} \subset \mathrm{PG}(m-1, q)$ with $\mathbb{F}_q^*$-invariant PDS $\Omega = \mathbb{F}_q^* \mathcal{O} \subset V_m(q)$ (Lemmas 1.1 and 2.2), and proves the size bound, two-intersection property, and divisibility $d \mid q$ for maximal $(n, d)$-arcs in $\mathrm{PG}(2, q)$ ($d \le q$).
3. **Finite-field characters and the elliptic trace-norm quadratic form**: Formalizes canonical additive characters $\psi_{\mathbb{F}_{q^m}}(x) = \xi_p^{\mathrm{Tr}_{q^m/p}(x)}$, nonsingular quadratic forms in odd and even characteristic (Definition 2.1), and proves that $Q(x) = \mathrm{Tr}_{q^m/q}(x^{q^m+1})$ on $\mathbb{F}_{q^{2m}}$ is a nonsingular quadratic form of elliptic type with $(q^m + 1)(q^{m-1} - 1)$ nonzero zeros (Lemma 2.3, label `QF`).
4. **Hyperbolic/elliptic quadrics and cyclotomic decomposition**: Establishes normal forms, total isotropy bounds, Gauss sums, and character sums over nonzero zero-loci of nonsingular quadratic forms on $\mathbb{F}_q^{2m}$ (Lemma 2.4, label `PDS1`), defines $N$-th cyclotomic classes $C_i^{(N, q^{2m})}$ (Definition 2.2), and decomposes the elliptic quadric $\{x \in \mathbb{F}_{q^{2m}}^* \mid Q(x) = 0\}$ into $\frac{q^m - 1}{q - 1}$-th cyclotomic classes indexed by $\mathrm{Tr}_{q^m/q}(\omega^i) = 0$ (Lemmas 2.5 `QF1` and 2.6 `PDS2`).
5. **Cyclotomic Denniston PDS and strongly regular Cayley graphs**: Defines the subspace cyclotomic index set $T = \{0 \le i < \frac{q^m - 1}{q - 1} \mid \omega^i \in V_r\}$ for an $\mathbb{F}_q$-subspace $V_r \le \mathbb{F}_{q^m}$ of dimension $r$ (label `dimv`), proves the intersection dichotomy $\left|\{\alpha^{t+u} \mid t \in T\} \cap \bigcup_{i \in I} C_i^{((q^m-1)/(q-1), q^{2m})}\right| \in \left\{\frac{q^r - 1}{q - 1}, \frac{q^{r-1} - 1}{q - 1}\right\}$ (Lemma 3.1, label `QF2`), constructs the Denniston-parameter PDS $\mathcal{D} \subset \mathbb{F}_{q^m} \times \mathbb{F}_{q^{2m}}$ (Theorem 3.2, label `MT`), proves that $\mathcal{D}$ is $\mathbb{F}_q^*$-invariant but not $\mathbb{F}_{q^m}^*$-invariant (Remark after Theorem 3.2), deduces the existence of strongly regular Cayley graphs with Denniston parameters for all $m \ge 2$ and $1 \le r < m$ (Corollary 3.3, label `srgexistence`), and instantiates the construction on concrete finite-field towers.

## Module Map

- `Papers/arxiv_2407_15632/GroupRingPDS.lean`: group-ring characterization of PDS in $\mathbb{Z}[G]$, Paley PDS, (negative) Latin square parameters, equivalence between regular PDS and strongly regular Cayley graphs, and Spectral Theorem 2.1 (label `PDS`).
- `Papers/arxiv_2407_15632/ProjectiveTwoWeight.lean`: projective $(n, m, h_1, h_2)$ two-intersection sets, affine cones $\Omega = \mathbb{F}_q^* \mathcal{O}$, Lemma 1.1, Lemma 2.2, and maximal $(n, d)$-arcs in $\mathrm{PG}(2, q)$.
- `Papers/arxiv_2407_15632/EllipticQuadric.lean`: canonical finite-field additive characters, nonsingular quadratic forms in odd and even characteristic (Definition 2.1), and the elliptic trace-norm quadratic form $Q(x) = \mathrm{Tr}_{q^m/q}(x^{q^m+1})$ (Lemma 2.3, label `QF`).
- `Papers/arxiv_2407_15632/CyclotomicQuadric.lean`: hyperbolic/elliptic quadratic forms in dimension $2m$, character sums over nonsingular quadrics (Lemma 2.4, label `PDS1`), cyclotomic classes (Definition 2.2), and the cyclotomic decomposition of the elliptic quadric (Lemmas 2.5 `QF1` and 2.6 `PDS2`).
- `Papers/arxiv_2407_15632/QuadricPDS.lean`: regular PDS structure for nonzero zero-loci of nonsingular finite-field quadrics (Lemma 2.4, label `PDS1`) and elliptic cyclotomic unions (Lemma 2.6, label `PDS2`).
- `Papers/arxiv_2407_15632/DennistonCyclotomic.lean`: subspace cyclotomic index sets (label `dimv`), intersection dichotomy (Lemma 3.1, label `QF2`), the cyclotomic Denniston PDS construction (Theorem 3.2, label `MT`), $\mathbb{F}_q^*$-invariance vs. non-$\mathbb{F}_{q^m}^*$-invariance (Remark), strongly regular Cayley graphs with Denniston parameters (Corollary 3.3, label `srgexistence`), and concrete finite-field instantiations.
- `## Formalization Notes`: statement discrepancies and formalization notes with Lean counterexamples and adjusted formulations.
