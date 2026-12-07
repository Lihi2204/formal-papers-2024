# Combinatorial Nullstellensatz Techniques

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Daniel L. Freed's preprint *Combinatorial Nullstellensatz Techniques* (`arXiv:2408.03443v2`, `main.tex`).

## Formalization Notes

The notes below record statement discrepancies identified in the compiled source `main.tex` of Daniel L. Freed's preprint *Combinatorial Nullstellensatz Techniques* (`arXiv:2408.03443v2`) under the preprint's own standing assumptions. For each item, we provide the exact source location, a factual explanation of the discrepancy, a compiling Lean 4 counterexample on canonical carriers (`MvPolynomial` and `SimpleGraph`), and a sharp amended theorem formalized in `namespace Papers.arxiv_2408_03443`.

---

### 1. Boundary-Degree Chevalley–Warning Statement (Section 1.1, Theorem 4, lines 147–165)

#### Source Statement
Let $F$ be a finite field of order $q = p^k$, and let $P_1, \dots, P_m \in F[x_1, \dots, x_n]$ be nonzero polynomials satisfying $\sum_{i=1}^m \deg(P_i) \le n$. Theorem 4 (`main.tex`, lines 147–154) states:
- if every $P_i$ is non-constant and $\prod_{i=1}^m P_i$ contains $q' \prod_{i=1}^n x_i$ as a leading term (for $q' \ne 0$, written $q$ in the preprint), then the number of shared roots of $P_1, \dots, P_m$ in $F^n$ is $1 \pmod p$ if $n$ and $m$ have the same parity, and $-1 \pmod p$ if $n$ and $m$ have opposite parity;
- otherwise (if some $P_i$ is constant or $\prod_{i=1}^m P_i$ does not contain that leading term), the number of shared roots is $0 \pmod p$.

#### Note
- **Case $q = 2$**: Over $F \cong \mathbb{F}_2$, we have $q - 1 = 1$ and $-1 = 1$, so the common-root indicator $\prod_{i=1}^m (1 - P_i^{q-1}) = \prod_{i=1}^m (1 + P_i)$ has top-degree contribution $\prod_{i=1}^m P_i$, and the only nonzero scalar in $\mathbb{F}_2$ is $1$. Thus Theorem 4 holds verbatim over $\mathbb{F}_2$ (`theorem4_zmod_two` in [`ChevalleyWarningDegree.lean`](Papers/arxiv_2408_03443/ChevalleyWarningDegree.lean)).
- **Case $q > 2$**: Over a general finite field $F$ of order $q$, the common-root indicator is $f = \prod_{i=1}^m (1 - P_i^{q-1})$, and summing $f(x)$ over $x \in F^n$ extracts $(-1)^n$ times the coefficient of $\prod_{j=1}^n x_j^{q-1}$ in $f$. When $\sum_{i=1}^m \deg(P_i) = n$ and each $P_i$ is non-constant, the degree-$n(q - 1)$ part of $f$ is $(-1)^m \left(\prod_{i=1}^m P_i\right)^{q-1}$, not $(-1)^m \prod_{i=1}^m P_i$. Consequently:
  1. $\left(\prod_{i=1}^m P_i\right)^{q-1}$ can have a nonzero $\prod_{j=1}^n x_j^{q-1}$ coefficient even when $\prod_{i=1}^m P_i$ has zero $\prod_{j=1}^n x_j$ coefficient;
  2. $\left(\prod_{i=1}^m P_i\right)^{q-1}$ can have zero $\prod_{j=1}^n x_j^{q-1}$ coefficient (or a nonzero coefficient $c \in F \setminus \{1\}$) even when $\prod_{i=1}^m P_i$ has a nonzero $\prod_{j=1}^n x_j$ coefficient.

#### Lean Counterexamples and Adjusted formulations ([`ChevalleyWarningDegree.lean`](Papers/arxiv_2408_03443/ChevalleyWarningDegree.lean))
- **Counterexample to the "otherwise" branch (`erratum_theorem4_counterexample`)**: Over $F = \mathbb{F}_3$ (`ZMod 3`) with $n = m = 2$, let $P_0 = x_0 - x_1$ and $P_1 = x_0 + x_1$. Both polynomials are non-constant of degree $1$ with $\deg(P_0) + \deg(P_1) = 2 \le 2$, and $P_0 P_1 = x_0^2 - x_1^2$ has zero $x_0 x_1$ coefficient; yet $(P_0 P_1)^2 = x_0^4 - 2 x_0^2 x_1^2 + x_1^4$ has coefficient $-2 \equiv 1 \pmod 3$ at $x_0^2 x_1^2$, and $(0, 0)$ is the unique common root ($1 \not\equiv 0 \pmod 3$).
- **Counterexample to the main branch (`erratum_theorem4_counterexample_main_branch`)**: Over $F = \mathbb{F}_3$ (`ZMod 3`) with $n = m = 2$, let $P_0 = x_0 + x_1$ and $P_1 = x_0 + x_1$. Both are non-constant of degree $1$ with $\deg(P_0) + \deg(P_1) = 2 \le 2$, and $P_0 P_1 = x_0^2 + 2 x_0 x_1 + x_1^2$ has nonzero $x_0 x_1$ coefficient $2$; yet $(P_0 P_1)^2 = x_0^4 + x_0^3 x_1 + x_0 x_1^3 + x_1^4$ in $\mathbb{F}_3[x_0, x_1]$ has zero $x_0^2 x_1^2$ coefficient, and $P$ has $3$ common roots $(0, 0), (1, 2), (2, 1)$ ($3 \equiv 0 \not\equiv 1 \pmod 3$).
- **Amended theorems (`theorem4_repaired_indicator`, `theorem4_repaired`)**: For any finite field $F$ of characteristic $p$ and nonzero polynomials $P_1, \dots, P_m \in F[x_0, \dots, x_{n-1}]$ with $\sum_{i=1}^m \deg(P_i) \le n$:
  - if every $P_i$ is non-constant and $\sum_{i=1}^m \deg(P_i) = n$, the common-root count cast to $F$ equals $(-1)^{n+m}$ times the coefficient of $\prod_{j=0}^{n-1} x_j^{\lvert F \rvert - 1}$ in $\left(\prod_{i=1}^m P_i\right)^{\lvert F \rvert - 1}$ (equivalently, $(-1)^n$ times the coefficient of $\prod_{j=0}^{n-1} x_j^{\lvert F \rvert - 1}$ in $\prod_{i=1}^m (1 - P_i^{\lvert F \rvert - 1})$);
  - otherwise (if some $P_i$ is constant or $\sum_{i=1}^m \deg(P_i) < n$), $p$ divides the common-root count.

---

### 2. Boolean-Cube Top-Coefficient Parity Formula (Section 2, Theorem 7, lines 178–182)

#### Source Statement
For $f \in \mathbb{F}_p[x_1, \dots, x_n]$, let $S_e$ and $S_o$ denote the subsets of $\{0, 1\}^n$ with even and odd numbers of ones, respectively, where $f \ne 0$. Theorem 7 (`main.tex`, lines 178–180) states: reduce the degrees of terms of $f^{p-1}$ modulo $p - 1$ to obtain a reduced polynomial $g$ with equivalent evaluation map; if $g$ contains the term $d \prod_{i=1}^n x_i$, then $\lvert S_e \rvert - \lvert S_o \rvert \equiv (-1)^n d \pmod p$.

#### Note
- **Case $p = 2$**: When $p = 2$, a reduced polynomial $g$ has exponents in $\{0, 1\}$, so the only monomial divisible by $\prod_{i=1}^n x_i$ is $\prod_{i=1}^n x_i$ itself, and Theorem 7 holds verbatim (`theorem7_zmod_two` in [`BooleanParity.lean`](Papers/arxiv_2408_03443/BooleanParity.lean)).
- **Case $p > 2$**: Reducing exponents modulo $p - 1$ (into $\{0, 1, \dots, p - 1\}$ via Fermat's Little Theorem) retains exponents $u_i \in \{2, \dots, p - 1\}$. On the Boolean cube $\{0, 1\}^n$, however, $x_i^{u_i} = x_i$ for every integer $u_i \ge 1$. Thus any monomial $\prod_{i=1}^n x_i^{u_i}$ in $g$ with $u_i \ge 1$ for all $i$ evaluates identically to $\prod_{i=1}^n x_i$ on $\{0, 1\}^n$ and contributes its coefficient to the multilinear top term upon Boolean-cube reduction ($x_i^{u_i} \mapsto x_i$ for $u_i \ge 1$).

#### Lean Counterexample and Adjusted formulations ([`BooleanParity.lean`](Papers/arxiv_2408_03443/BooleanParity.lean))
- **Counterexample (`erratum_theorem7_counterexample`)**: Take $p = 3$, $n = 1$, and $f(x_0) = x_0 \in \mathbb{F}_3[x_0]$. Then $f^{3-1} = x_0^2$ is already reduced modulo $3$ (every exponent in its support is $< 3$), so $g = x_0^2$ has coefficient $d = 0$ at $x_0$. Yet on $\{0, 1\}^1$, $f(0) = 0$ and $f(1) = 1 \ne 0$, giving $\lvert S_e \rvert = 0$, $\lvert S_o \rvert = 1$, and $\lvert S_e \rvert - \lvert S_o \rvert = -1 \equiv 2 \not\equiv 0 = (-1)^1 \cdot 0 \pmod 3$.
- **Amended theorems (`theorem7_repaired_boolReduce`, `theorem7_repaired_sum`)**: Defining the multilinear Boolean reduction `boolReduce` via $x_i^u \mapsto x_i^{\min(u, 1)}$ (which preserves evaluations on $\{0, 1\}^n$), for every prime $p$ and $f \in \mathbb{F}_p[x_0, \dots, x_{n-1}]$,
  $$\lvert S_e \rvert - \lvert S_o \rvert \equiv (-1)^n \cdot \mathrm{boolReduce}(f^{p-1}).\mathrm{coeff}\!\left(\prod_{i=0}^{n-1} x_i\right) \pmod p,$$
  and equivalently, for any polynomial $g \in \mathbb{F}_p[x_0, \dots, x_{n-1}]$ agreeing with $f^{p-1}$ on $\{0, 1\}^n$,
  $$\lvert S_e \rvert - \lvert S_o \rvert \equiv (-1)^n \sum_{\substack{u \in \mathrm{supp}(g) \\ \forall i,\, u_i \ge 1}} g.\mathrm{coeff}(u) \pmod p.$$

---

### 3. Equality-Case Condition in Proposition 6.2 (Section 2, Footnote 7, line 220)

#### Source Statement
Proposition 6.2 (`main.tex`, line 220) states that for a prime $p$ and a graph $G = (V, E)$ with $\lvert V \rvert > d(p - 1)$, there exists a nonempty subset $U \subseteq V$ such that the number of $d$-cliques of $G$ intersecting $U$ is divisible by $p$. Footnote 7 attaches to $\lvert V \rvert > d(p - 1)$ and states: *"Can have equality provided $\lvert V \rvert \ne d$ or $V$ is not complete"*.

#### Note
When $p = 2$, $d(p - 1) = d$, so equality $\lvert V \rvert = d(p - 1)$ implies $\lvert V \rvert = d$; for a $d$-vertex graph $G$, every nonempty $U \subseteq V$ intersects the unique $d$-clique iff $G$ is complete, so non-completeness characterizes the equality case at $p = 2$. When $p > 2$, however, $\lvert V \rvert = d(p - 1)$ automatically satisfies $\lvert V \rvert > d$ (for $d \ge 1$), yet non-completeness does not suffice to guarantee a nonempty subset $U \subseteq V$ whose intersecting $d$-clique count is divisible by $p$.

#### Lean Counterexample ([`GraphApplications.lean`](Papers/arxiv_2408_03443/GraphApplications.lean))
- **Counterexample (`erratum_prop62_footnote_counterexample`)**: Take $p = 3$, $d = 2$, $V = \mathrm{Fin}\ 4$, and $G = K_2 \sqcup K_2$ (the graph on $4$ vertices with two disjoint edges $\{0, 1\}$ and $\{2, 3\}$). Then $\lvert V \rvert = 4 = 2(3 - 1) = d(p - 1)$, $\lvert V \rvert \ne 2$, and $G$ is not complete ($G \ne \top$), yet $G$ has exactly two $2$-cliques ($\{0, 1\}$ and $\{2, 3\}$), and every nonempty subset $U \subseteq \mathrm{Fin}\ 4$ intersects either $1$ or $2$ of them—neither of which is divisible by $3$.
- **Strict-inequality theorem (`proposition_6_2`)**: Under the strict bound $d(p - 1) < \lvert V \rvert$, Proposition 6.2 holds for all primes $p$ and all finite graphs $G$.

---

### 4. Extra-Subset Lower Bound for $k = 0$ (Section 2, line 224)

#### Source Statement
In the discussion following Proposition 6.2 (`main.tex`, line 224, under $\lvert V \rvert > d(p - 1)$), the text states: *"in the case where $k = 0$, if we have a non-empty subset with even cardinality satisfying the property, then after excluding both it and the empty set, we have that there exist at least two more subsets satisfying it."*

#### Note
Let $E$ and $O$ be the families of even-cardinality and odd-cardinality subsets $U \subseteq V$ whose intersecting $d$-clique count is divisible by $p$. The parity theorem only guarantees $\lvert E \rvert \equiv \lvert O \rvert \pmod p$. Given $\emptyset \in E$ and a distinct nonempty $U_0 \in E$, we have $\lvert E \rvert \ge 2$:
- if $p > 3$, $\lvert E \rvert \equiv \lvert O \rvert \pmod p$ with $\lvert E \rvert \ge 2$ forces $\lvert E \rvert + \lvert O \rvert \ge 4$ (at least $2$ additional subsets beyond $\emptyset$ and $U_0$);
- if $p = 3$, $\lvert E \rvert = 3, \lvert O \rvert = 0$ satisfies $3 \equiv 0 \pmod 3$, so only $\lvert E \rvert + \lvert O \rvert \ge 3$ (at least $1$ additional subset) is guaranteed in general;
- if $p = 2$, $\lvert E \rvert = 2, \lvert O \rvert = 0$ satisfies $2 \equiv 0 \pmod 2$, so $0$ additional subsets need exist.

#### Lean Boundary Counterexample and Adjusted formulations ([`GraphApplications.lean`](Papers/arxiv_2408_03443/GraphApplications.lean))
- **Boundary counterexample at $p = 2$ (`prop62_extra_subsets_p_two_counterexample`)**: Take $p = 2$, $d = 1$, $V = \mathrm{Fin}\ 2$, and the edgeless graph $G = \bot$. Then $1 \cdot (2 - 1) = 1 < 2 = \lvert V \rvert$, and $U_0 = \mathrm{Fin}\ 2$ is nonempty and even with $2$ intersecting $1$-cliques ($2 \mid 2$), yet $\emptyset$ and $\mathrm{Fin}\ 2$ are the only subsets $U \subseteq \mathrm{Fin}\ 2$ whose intersecting $1$-clique count is divisible by $2$ (so there are $2$ satisfying subsets in total and $0$ additional subsets).
- **Sharp repaired lower bounds (`proposition_6_2_extra_subsets`)**: Under $d(p - 1) < \lvert V \rvert$, given nonempty even $U_0 \subseteq V$ with $p \mid \mathrm{intersectingCliqueCount}\ G\ d\ U_0$, there are at least $3$ satisfying subsets in total (at least $1$ more beyond $\emptyset$ and $U_0$) whenever $p > 2$, and at least $4$ satisfying subsets in total (at least $2$ more beyond $\emptyset$ and $U_0$) whenever $p > 3$.

## Source & Attribution

- **Title**: *Combinatorial Nullstellensatz Techniques*
- **Author(s)**: Daniel L. Freed
- **Copyright**: Copyright © 2024 Daniel L. Freed (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.03443 (`arXiv:2408.03443v2`); arXiv cs.DM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized source version**: `arXiv:2408.03443v2` (the latest version on arXiv; `main.tex`, lines 1–251).
- **Mathematical coverage**: Every formalizable theorem, proposition, corollary, and exclusion-polynomial construction in the compiled preprint is formalized on canonical Mathlib multivariate polynomials (`MvPolynomial`) and simple graphs (`SimpleGraph`):
  - **Introduction**: Alon's Combinatorial Nullstellensatz (Theorem 1) and Lasoń's Generalized Combinatorial Nullstellensatz (Theorem 2).
  - **Section 1 ("Excluding a Value")**: multivariate point-exclusion and common-root indicator polynomials over finite fields, and Chevalley's theorem (Theorem 3).
  - **Section 1.1 ("A Generalization of the Chevalley-Warning Theorem")**: Warning's divisibility extension over arbitrary finite fields (`ZMod p` and general finite fields `F`), boundary-degree root counting (`∑ i, deg(P_i) ≤ n`, Theorem 4: counterexamples for `p = 3`, validity over `ZMod 2`, and sharp amended formulas over general finite fields), and higher-degree root counting via Fermat–Lagrange exponent reduction (`∑ i, deg(P_i) > n`, Theorem 5, reducing positive exponents modulo `p - 1` into `{1, ..., p - 1}`, plus a `ZMod 3` non-vacuity witness).
  - **Section 2 ("General Corollaries of Exclusion Polynomials")**: Boolean-cube `{0, 1}^n` parity congruences modulo `p` for non-vanishing and vanishing loci (Theorem 6) and its two corollaries (common roots in `{0, 1}^n` and subsets `S ⊆ A` under `(p - 1) ∑ i, deg(f_i) < |A|`), Boolean-cube top-coefficient parity (Theorem 7: counterexample for `p = 3`, validity over `ZMod 2`, and adjusted formulations via multilinear Boolean reduction `boolReduce` and full-support coefficient sums), and reduced polynomials over `ZMod p` with a unique nonzero value (Theorem 8).
  - **Section 2 ("Expressions in $F_p$")** *(the preprint uses section number `2.` twice)*: graph edge-subset degree parity modulo `p` (Theorem 9, formalized via both `subgraphEdgeDegree` and `SimpleGraph.fromEdgeSet`), vertex-subset degree parity for `2(p - 1)|U| < |V|` and `k ≠ 0` together with a `Fin 4` sharpness witness at `p = 2, |V| = 2(p - 1)|U| > 2` answering the parenthetical equality-case check at line 215, and Alon's Proposition 6.2 on intersecting `d`-cliques together with its modulo-`p` parity generalization, extra-subset lower bounds for `p > 2` and `p > 3` (with a `p = 2` boundary counterexample), and a `Fin 4` (`G = K_2 ⊔ K_2`, `p = 3`, `d = 2`) counterexample to Footnote 7's equality condition. (Lines 217–219 contain an informal remark sketching variant polynomial expressions with unquantified indices `k_{v,e}` rather than a formal claim.)
  - **Section 1.2 ("A Different Approach")** *(so numbered in the preprint)*: unrestricted sum-product avoidance via `f(x, y) = xy - (x + y)` over arbitrary fields (`|A|, |B| ≥ 2`, same-subset three-case disjunction, and the `a^2 = 2a, b^2 = 2b` corollary) and restricted sum-product avoidance over `ZMod p` avoiding `0` and additive inverses via `g(x, y)` and `h(x, y)`, together with a concrete `ZMod 5` non-vacuity witness.
- **Axioms and namespacing**: All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero external megatheorem axioms. All paper-specific definitions, lemmas, theorems, and instances reside in `namespace Papers.arxiv_2408_03443`.

## Section-to-Module Mapping

| Preprint Section & Result (`main.tex`) | Lean Module | Key Declarations in `Papers.arxiv_2408_03443` |
|:--- |:--- |:--- |
| Intro, Theorem 1 (lines 86–88) | [`Exclusion.lean`](Papers/arxiv_2408_03443/Exclusion.lean) | `monomialOfTuple`, `combinatorial_nullstellensatz` |
| Intro, `Supp(f)` & Theorem 2 (lines 90–92) | [`Exclusion.lean`](Papers/arxiv_2408_03443/Exclusion.lean) | `polySupp`, `IsMaximalInSupp`, `generalized_combinatorial_nullstellensatz` |
| §1, Exclusion & Indicator Polynomials (lines 97–99, 115–130) | [`Exclusion.lean`](Papers/arxiv_2408_03443/Exclusion.lean) | `pointExclusionPoly`, `commonRootIndicator`, evaluation/degree/coeff API |
| §1, Theorem 3 (Chevalley, lines 108–130) | [`Exclusion.lean`](Papers/arxiv_2408_03443/Exclusion.lean) | `chevalley_theorem`, `chevalley_theorem_finiteField` |
| §1.1, Warning's Extension & Footnote 2 (lines 133–144) | [`Exclusion.lean`](Papers/arxiv_2408_03443/Exclusion.lean) | `warning_theorem_zmod`, `warning_theorem_finiteField` |
| §1.1, Theorem 4 (lines 147–165) | [`ChevalleyWarningDegree.lean`](Papers/arxiv_2408_03443/ChevalleyWarningDegree.lean) | `erratum_theorem4_counterexample`, `erratum_theorem4_counterexample_main_branch`, `theorem4_zmod_two`, `theorem4_repaired_indicator`, `theorem4_repaired` |
| §1.1, Theorem 5 (lines 167–170) | [`ChevalleyWarningDegree.lean`](Papers/arxiv_2408_03443/ChevalleyWarningDegree.lean) | `reduceExp`, `fermatReduce`, `theorem5_of_reduced`, `theorem5`, `theorem5_zmod_three_witness` |
| §2, Theorem 6 (lines 173–174) | [`BooleanParity.lean`](Papers/arxiv_2408_03443/BooleanParity.lean) | `boolCube`, `boolExclusionPoly`, `theorem6_ne_zero`, `theorem6_eq_zero` |
| §2, Corollaries to Theorem 6 (lines 175–176) | [`BooleanParity.lean`](Papers/arxiv_2408_03443/BooleanParity.lean) | `theorem6_corollary_common_roots`, `theorem6_corollary_subsets` |
| §2, Theorem 7 (lines 178–182) | [`BooleanParity.lean`](Papers/arxiv_2408_03443/BooleanParity.lean) | `erratum_theorem7_counterexample`, `theorem7_zmod_two`, `boolReduce`, `theorem7_repaired_boolReduce`, `theorem7_repaired_sum` |
| §2, Theorem 8 (lines 183–187) | [`BooleanParity.lean`](Papers/arxiv_2408_03443/BooleanParity.lean) | `IsReducedModPrime`, `theorem8_multiple_nonzero`, `theorem8_unique_nonzero_coeff` |
| §2 (`Expressions in F_p`), Theorem 9 (lines 195–205) | [`GraphApplications.lean`](Papers/arxiv_2408_03443/GraphApplications.lean) | `subgraphEdgeDegree`, `edgeDegreePoly`, `theorem9_graph_edge_degree_parity`, `theorem9_graph_edge_degree_parity_fromEdgeSet` |
| §2 (`Expressions in F_p`), Vertex-Subset Parity (lines 207–216) | [`GraphApplications.lean`](Papers/arxiv_2408_03443/GraphApplications.lean) | `vertexSubsetDegreePoly`, `vertex_subset_degree_parity`, `vertex_subset_equality_sharpness_zmod_two` |
| §2 (`Expressions in F_p`), Prop. 6.2 & Footnote 7 (lines 220–224) | [`GraphApplications.lean`](Papers/arxiv_2408_03443/GraphApplications.lean) | `cliqueInclusionExclusionPoly`, `proposition_6_2_generalized`, `proposition_6_2`, `proposition_6_2_extra_subsets`, `prop62_extra_subsets_p_two_counterexample`, `erratum_prop62_footnote_counterexample` |
| §1.2 (`A Different Approach`), Sum-Product (lines 226–243) | [`SumProduct.lean`](Papers/arxiv_2408_03443/SumProduct.lean) | `sumProdDiffPoly`, `exists_add_ne_mul_of_card_ge_two`, `exists_add_ne_mul_pair_or_sq`, `add_ne_mul_of_sq_eq_two_mul`, `restrictedSumProdPoly`, `exists_add_ne_mul_restricted_zmod`, `restricted_sum_product_zmod_five_witness` |
