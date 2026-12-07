# Ghost-OSD Method on Numerical Max-Plus Algebra

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Yohei Oshida's preprint *"Ghost-OSD Method on Numerical Max-Plus Algebra"* (`arXiv:2407.10682`).

## Formalization Notes

The notes below record the statement discrepancies identified when formalizing Yohei Oshida's preprint *"Ghost-OSD Method on Numerical Max-Plus Algebra"* (`arXiv:2407.10682`, source file `20240831.tex`, submitted 2024-07-15). Every discrepancy below occurs in compiled source text before `\end{document}` under the paper's standing assumptions ($m \ge 2$ and honest matrix $A$ of order $2m + 1$ over $\mathbb{R}_{\max}$), is witnessed by a compiling Lean 4 counterexample on genuine mathematical carriers in [ErrataCounterexamples.lean](Papers/arxiv_2407_10682/ErrataCounterexamples.lean) (or [JetBlack.lean](Papers/arxiv_2407_10682/JetBlack.lean)), and is amended in the corresponding formalized statements.

---

### 1. Index Transposition in the Two-Term Matrix-Multiplication Recurrence

- **Source location**: `20240831.tex`, Section 1, Theorem 1.1 (parts (1)–(5), including eqs. (1.0.2), (1.0.4), and (1.0.5)) and Section 2, Lemma 2.4 (eqs. (2.0.11) and (2.0.12)).
- **Note**: In Theorem 1.1, the paper writes
  $$[X(k)]_{i,j} = \max \{ [X(k-1)]_{j+1,j} + [A]_{j+1,j},\; [X(k-1)]_{j+2,j} + [A]_{j+2,j} \},$$
  and in Lemma 2.4 (eq. (2.0.11)), it writes
  $$[X(k)]_{i,j} = \max \{ [X(k-1)]_{i+1,i} + [u_1]_{i+1},\; [X(k-1)]_{i+2,i} + [u_1]_{i+2} \}$$
  (with corresponding right-hand side in eq. (2.0.12)). Since $X(k) = A^{\otimes (k+1)} = X(k-1) \otimes A$ and column $j$ of $A$ has finite entries only at rows $j + 1$ and $j + 2$ (equal to $[A]_{j+1,j}$ and $[A]_{j+2,j}$), the $(i, j)$ entry of $X(k-1) \otimes A$ is
  $$[X(k)]_{i,j} = \max \{ [X(k-1)]_{i,j+1} + [A]_{j+1,j},\; [X(k-1)]_{i,j+2} + [A]_{j+2,j} \}.$$
  Neither the paper's right-hand side depends on $i$ (or $j$ in Lemma 2.4) nor does it match $[X(k)]_{i,j}$ in general.
- **Counterexample (`ErrataCounterexamples.lean`)**: `erratum_transposed_recurrence_false` constructs an explicit $5 \times 5$ ($m = 2$) honest matrix `witnessMat2` (`isHonestMatrix_witnessMat2`) and proves for $k = 1$ and 0-based indices $(i, j) = (0, 3)$ (1-based $(1, 4)$) that $[X(1)]_{0,3} = 9$ differs from both $\max \{ [X(0)]_{4,3} + [A]_{4,3}, [X(0)]_{0,3} + [A]_{0,3} \} = 8$ and $\max \{ [X(0)]_{1,0} + [A]_{1,0}, [X(0)]_{2,0} + [A]_{2,0} \} = 2$.
- **Amended formalization (`GhostOSD.lean`)**: `lemma_helpCal`, `lemma_helpCal_eq`, and `theorem_main_part1`–`theorem_main_part5_nonApex` use the true $(i, j+1)$ and $(i, j+2)$ entries of `ghostPower A (k - 1)` together with column $j$ of $A$.

---

### 2. Missing Modular Wrap-Around and Subtraction Sign in Band Bounds (Theorem 1.1 (1))

- **Source location**: `20240831.tex`, Section 1, Theorem 1.1, part (1), and Section 2, Proof of (1) of Theorem 1.1.
- **Note**:
  1. Part (1) of Theorem 1.1 states that for $1 \le k \le m - 1$, $[X(k)]_{i,j} \neq -\infty$ if and only if $\beta_1(k) + i \le j \le \beta_2(k) + i - 2$ in $\mathbb{Z}$. For large row indices $i$ (such as $i = 2m + 1$), $\beta_1(k) + i > 2m + 1$, so the un-wrapped integer inequality fails for every $j \in \{1, \dots, 2m + 1\}$.
  2. In the proof, the paper attempts to wrap indices exceeding $2m + 1$ by replacing $\beta_1(k) + i$ with $(2m + 1) - (\beta_1(k) + i)$ instead of $(\beta_1(k) + i) - (2m + 1)$ (producing negative indices when $\beta_1(k) + i > 2m + 1$), and still expresses the wrapped range as a linear inequality $a \le j \le b$ even when the cyclic arc wraps across $2m + 1 \to 1$ so that its wrapped endpoints satisfy $a > b$.
- **Counterexamples (`ErrataCounterexamples.lean`)**:
  - `erratum_unwrap_band_false`: For $m = 2$, $k = 1$, and `witnessMat2`, at 0-based $(i, j) = (4, 2)$ (1-based $(5, 3)$), $[X(1)]_{4,2} \neq -\infty$, whereas both `literalBandCond 2 1 5 3` and `literalProofWrappedCond 2 1 5 3` evaluate to `False`.
  - `erratum_wrap_interval_empty_m3`: For $m = 3$, $k = 1$, and `witnessMat3`, at 1-based row $i = 4$ (0-based $i = 3$), the wrapped arc endpoints are $7$ and $2$, and both $(4, 7)$ and $(4, 1)$ have finite entries in $X(1)$ even though the linear interval $[7, 2]$ is empty.
- **Amended formalization (`GhostOSD.lean`)**: `InGhostBand` defines membership modulo $2m + 1$ and is proved equivalent (`inGhostBand_iff_cyclicArc`) to the wrapped cyclic arc condition on $\{1, \dots, 2m + 1\}$, yielding the exact characterization `ghostPower_ne_zero_iff_inGhostBand` and `theorem_main_part1`.

---

### 3. Quotient Polynomial Period ($2m$ vs. $2m + 1$) and Cyclic Arc Endpoints (Theorem 4.3)

- **Source location**: `20240831.tex`, Section 4, definition of $F_{2m+1}$ and Theorem 4.3 (and its proof).
- **Note**:
  1. The paper defines $F_{2m+1} = \{ u \in \mathbb{F}_2[X] \mid x^{2m+i} := x^i \text{ for } i = 2, \dots, 2m + 1 \}$, which sets $x^{2m+2} = x^2$ (period $2m$, i.e. $x^{2m} = 1$) and omits the $(2m+1)$-th basis monomial $x^{2m+1}$. By contrast, the map $h$ (eq. (4.0.18)), the target $\sum_{i=1}^{2m+1} x^i$, the $m = 2$ calculation, and the proof step $\sum_{i=1}^{2m-1} x^{2m+1+i} = \sum_{i=1}^{2m-1} x^i$ all require period $2m + 1$ ($x^{2m+1} = 1$, i.e. $\mathbb{F}_2[X] / \langle X^{2m+1} - 1 \rangle$).
  2. Theorem 4.3 defines $g_i$ by pattern-matching on a contiguous integer exponent range $x^{m_1} + \dots + x^{m_2}$ with $m_1 > m_2$. Once cyclic wrap-around occurs at step $k \ge m$ (for instance at $k = 3$ when $m = 3$, where the support in $\mathbb{F}_2[X]/\langle X^7 - 1 \rangle$ is $x^7 + x^6 + x^5 + x^4 + x^1 = x^8 + x^7 + x^6 + x^5 + x^4$), reading $(m_2, m_1)$ from naive integer minimum and maximum exponents $(1, 7)$ yields a different polynomial from the true cyclic arc endpoints $(4, 8)$.
- **Counterexamples (`ErrataCounterexamples.lean`)**:
  - `erratum_literal_quotient_period`: In `LiteralPolyRing 2 := Polynomial (ZMod 2) ⧸ Ideal.span {X ^ 6 - X ^ 2}`, `mk (X ^ 6) = mk (X ^ 2) ≠ mk X`, so two applications of the arc rule to $x^2 + x$ fail to reach $\sum_{i=1}^5 x^i$.
  - `erratum_arc_endpoints_ambiguous_m3` and `witnessMat3_poly_step3_and_step4`: In `CyclicPolyRing 3 := Polynomial (ZMod 2) ⧸ Ideal.span {X ^ 7 - 1}`, applying the arc rule to the step-3 polynomial $x^7 + x^6 + x^5 + x^4 + x^1$ with integer endpoints $(1, 7)$ produces $x^7 + x^6 + x^5 + x^4 + x^2 + x^1$, whereas the cyclic arc endpoints $(4, 8)$ produce the true step-4 polynomial $x^7 + x^6 + x^5 + x^3 + x^2 + x^1$.
- **Amended formalization (`JetBlack.lean`)**: `CyclicPolyRing m` is modeled as `Polynomial (ZMod 2) ⧸ Ideal.span {Polynomial.X ^ (2 * m + 1) - 1}` with period $2m + 1$ (`xMonomial_period`), `jetBlackStepPoly` is a well-defined quotient operator satisfying `theorem_ojbt_1997_commute` on all vectors and `theorem_ojbt_1997_iterate` for $m$-step iteration, and `jetBlackStepPoly_cyclicArcPoly` establishes the exact arc-endpoint formula for all proper cyclic arcs `cyclicArcPoly m m₂ m₁`.

---

### 4. Cellular Automaton Boundary Maps $S$ and $L$ and Initial-Value Conjecture

- **Source location**: `20240831.tex`, Section 4, definitions of $S$ and $L$ (eqs. (4.0.29)–(4.0.30)), eq. (4.0.32), and Conjecture 4.4 (*Initial value problem of Oshida-Rule*, eq. (4.0.34)).
- **Discrepancies**:
  1. **Literal $S$ and $L$ (eqs. (4.0.29)–(4.0.30))**: The paper defines $S$ to flip the largest active index $\max \{ i \mid [\Lambda]_i \neq 0 \}$ and $L$ to flip $\min \{ i \mid [\Lambda]_i \neq 0 \} + 1$ and $\min \{ i \mid [\Lambda]_i \neq 0 \} + 2$ modulo $2m + 1$. On the initial vector $\Lambda_0 = h'(h(e)) = (1, 1, 0, \dots, 0)$, $S$ flips index $2$ to $0$ (leaving $\{1\}$) and $L$ flips indices $2, 3$ to $1$ (producing $\{1, 2, 3\}$ instead of $\{2, 3, 4\}$), so $(L \circ S)^{2m-1}(h'(h(e))) \neq h'(h(f_1^{2m-1}(e)))$ for every $m \ge 2$.
  2. **Swapping $\min$ and $\max$ without cyclic wrap-around**: Even if $\min$ and $\max$ are interchanged so that $S$ flips $\min \{ i \mid [\Lambda]_i \neq 0 \}$ and $L$ flips $\max \{ i \mid [\Lambda]_i \neq 0 \} + 1, +2$, the $(2m - 1)$-step identity happens to hold for $m = 2$ (where wrap-around occurs only at step $2$, leaving the single gap $\{2\}$ whose minimum $1$ coincides with the cyclic arc start), but fails for every $m \ge 3$ once the active cyclic arc wraps past $2m + 1$ (e.g. at step $3$ for $m = 3$, the active set $\{4, 5, 6, 7, 1\}$ has integer minimum $1$ rather than the cyclic arc start $4$).
  3. **Initial-value uniqueness conjecture (Conjecture 4.4, eq. (4.0.34))**: Conjecture 4.4 asserts that $h' \circ h \circ f_1^{2m-1}(u) \neq H_{245}^{2m-1} \circ h' \circ h(u)$ for every $u \neq e$. Because $h(u)$ records only the finite support of $u$, scaling the finite entries of $e$ produces $u \neq e$ with $h'(h(u)) = h'(h(e))$ and identical evolution under $f_1$; moreover, under literal $S$ and $L$, eq. (4.0.32) already fails at $u = e$.
- **Counterexamples (`ErrataCounterexamples.lean` and `JetBlack.lean`)**:
  - `erratum_literal_ca_fails_m2` and `erratum_literal_ca_witnessMat2` prove `(literalH245 2)^[3] (eVec 2) ≠ (fun _ ↦ 1)`.
  - `erratum_swapped_ca_holds_m2` and `erratum_swapped_ca_fails_m3` prove that the $\min/\max$-swapped rule succeeds for $m = 2$ (`(swappedH245 2)^[3] (eVec 2) = fun _ ↦ 1`) and fails for $m = 3$ (`(swappedH245 3)^[5] (eVec 3) 2 = 0 ≠ 1`).
  - `not_initialValueProblem_oshidaRule` (in `JetBlack.lean`) and `erratum_conjecture1_false` (in `ErrataCounterexamples.lean`) disprove Conjecture 4.4 for every $m \ge 2$ and every honest matrix $A$.
- **Amended formalization (`JetBlack.lean`)**: `caShorten` and `caLengthen` flip the bottom and top endpoints of cyclic arcs modulo $2m + 1$, giving `oshidaRuleCA := caLengthen ∘ caShorten` and proving `theorem_oshidaRule_cyclic` for all $m \ge 2$.

## Source & Attribution

- **Title**: *Ghost-OSD Method on Numerical Max-Plus Algebra*
- **Author(s)**: Yohei Oshida
- **Copyright**: Copyright © 2024 Yohei Oshida (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.10682 (`arXiv:2407.10682v2`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

Over the max-plus semiring $\mathbb{R}_{\max} = \mathbb{R} \cup \{-\infty\}$ (modeled via `MaxTropical (WithBot ℝ)` where `0` is $-\infty$, addition is $\max$, and multiplication is real addition), an **honest matrix** $A$ of odd order $2m + 1$ ($m \ge 2$) has strictly positive real entries on its first cyclic subdiagonal $(j+1, j)$, strictly negative real entries on its second cyclic subdiagonal $(j+2, j)$, and $-\infty$ everywhere else.

The formalization establishes:

1. **Support and Two-Term Recurrence**: Every honest matrix satisfies $\mathrm{supp}(A) = 2$, reducing each matrix-multiplication step $X(k) = A^{\otimes (k+1)}$ to a two-term recurrence along the two finite entries in each column of $A$.
2. **Short Closed-Walk Vanishing and First-Row Support**: On the associated directed graph $\mathcal{G}(A)$ with out-edges $u \to u + 1, u + 2 \pmod{2m + 1}$, no closed walk has length $q \in \{1, \dots, m\}$, and for $1 \le k \le m - 1$ the first row of $A^{\otimes (k+1)}$ has finite entries precisely on the $(k + 2)$-element integer interval $[\beta_1(k) + 1, \beta_2(k) - 1]$.
3. **Shortcut Relation and Maximum Cycle Weight**: Every closed walk of length $2m + 1$ has total weight at most $L = [A]_{1, 2m+1} + \sum_{p=1}^{2m} [A]_{p+1, p}$, achieved uniquely by the pure $+1$-step Hamiltonian cycle using no $+2$-step shortcut edges.
4. **Ghost-OSD Method across All Five Regimes**:
   - **Regime (1)** ($1 \le k \le m - 1$): Entries outside the cyclic band vanish, while entries inside satisfy the two-term recurrence.
   - **Regime (2)** ($m \le k \le 2m - 1$): All entries are finite and follow the two-term recurrence.
   - **Regime (3)** ($k = 2m$): Diagonal entries equal $L$, while off-diagonal entries follow the two-term recurrence.
   - **Regime (4)** ($(\alpha - 1)(2m + 1) - 1 \le k \le \alpha(2m + 1) - 1$, $\alpha > 1$): All entries satisfy the two-term recurrence.
   - **Regime (5)** ($k = \alpha(2m + 1) - 1$, $\alpha > 1$): When $X(2m)$ satisfies the apex bound $[X(2m)]_{i,j} \le L$, diagonal entries of $X(k)$ equal $\alpha L$; otherwise the two-term recurrence applies. Both regimes are shown to be inhabited on explicit honest matrices.
5. **Tropical Binomial Expansion**: Any max-plus matrix commutes with a scalar-diagonal matrix $B$, yielding $(B \oplus A)^{\otimes n} = B^{\otimes n} \oplus \bigoplus_{k=1}^{n-1} (B^{\otimes (n-k)} \otimes A^{\otimes k}) \oplus A^{\otimes n}$ for all $n \ge 1$ by tropical additive idempotence.
6. **Perfection Index, Jet Black Theorem, and Cellular Automaton $H_{245}$**: Every honest matrix of order $2m + 1$ ($m \ge 2$) is $2m$-perfect. Under the support-indicator map $h : \mathbb{R}_{\max}^{2m+1} \to \mathbb{F}_2[X]/\langle X^{2m+1} - 1\rangle$, tropical right multiplication $u \mapsto u \otimes A$ is semiconjugate to a well-defined cyclic polynomial operator $g$ that agrees with Oshida's arc-endpoint formula on every proper cyclic arc and reaches $\sum_{i=1}^{2m+1} x^i$ in $2m - 1$ steps from the first row $e$ of $A$. Translating to $(\mathbb{F}_2)^{2m+1}$ yields the cyclic cellular automaton $H_{245} = L \circ S$, which agrees with $(2m - 1)$-step tropical evolution on $e$, while the initial-value uniqueness conjecture (Conjecture 4.4) is refuted for every $m \ge 2$ and every honest matrix $A$.

## Scope

- **Formalized scope**: All formal definitions, lemmas, propositions, corollaries, examples, and theorems in Sections 1, 2, and 4 of `arXiv:2407.10682` (source file `20240831.tex`, submitted 2024-07-15), together with a formal refutation of Conjecture 4.4 in Section 4.
- **Unformalized prose / non-formal items**: Section 3 (*Computation Speed Analysis*) presents empirical Python execution-time benchmarks ($t_1, t_2, t_3$ for $m \le 50$) without formal theorems. Conjecture 4.5 is an informal meta-remark regarding matrix-only constructibility rather than a formal mathematical equation.
- **Statement discrepancies**: Four compiled-source discrepancies (index transposition in the two-term recurrence, missing modular wrap-around in the band condition, quotient polynomial period $2m$ vs. $2m + 1$ and cyclic arc endpoints, and boundary endpoints in the cellular automaton maps $S$ and $L$) are amended in the main formal statements and accompanied by compiling counterexamples in `## Formalization Notes`.

## Module Structure

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv_2407_10682.lean](Papers/arxiv_2407_10682/) | Top-level umbrella re-exporting all submodules |
| [Defs.lean](Papers/arxiv_2407_10682/Defs.lean) | `MaxPlus`, `IsHonestMatrix`, `ghostPower`, `cycleWeight`, `bandLower`, `bandUpper`, `matSupport`, `honestDigraph`, walk-weight bridge, `IsPerfect` |
| [GhostOSD.lean](Papers/arxiv_2407_10682/GhostOSD.lean) | Sections 1 & 2: `lemma_hwc`, `lemma_helpCal`, `lemma_cpNo`, `corollary_cpNoCoro_part1`/`_part2`, `proposition_nhrr_*`, `theorem_main_part1`–`_part5_nonApex`, `lemma_kakan`, `theorem_main_binomial` |
| [JetBlack.lean](Papers/arxiv_2407_10682/JetBlack.lean) | Section 4: `theorem_perfectHonest`, `CyclicPolyRing`, `theorem_ojbt_1997_commute`/`_iterate`, `oshidaRuleCA`, `theorem_oshidaRule_cyclic`, `not_initialValueProblem_oshidaRule` |
| [ErrataCounterexamples.lean](Papers/arxiv_2407_10682/ErrataCounterexamples.lean) | Compiling counterexamples on genuine honest-matrix, polynomial, and cellular-automaton witnesses for all compiled-source discrepancies |

## Section-to-Declaration Correspondence

| Source Location (`20240831.tex`) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Section 1, eq. (1.0.1) | `IsHonestMatrix`, `honestMatrixOfWeights`, `exists_isHonestMatrix` | [Defs.lean](Papers/arxiv_2407_10682/Defs.lean) |
| Section 1, Theorem 1.1 (1)–(5) | `InGhostBand`, `theorem_main_part1`–`_part4`, `HasApexProperty`, `theorem_main_part5_apex`, `theorem_main_part5_nonApex` | [GhostOSD.lean](Papers/arxiv_2407_10682/GhostOSD.lean) |
| Section 1, Theorem 1.2 / eq. (2.0.28) | `theorem_main_binomial` | [GhostOSD.lean](Papers/arxiv_2407_10682/GhostOSD.lean) |
| Section 2, eqs. (2.0.1)–(2.0.3) | `honestColVec`, `col_eq_honestColVec` | [Defs.lean](Papers/arxiv_2407_10682/Defs.lean) |
| Section 2, Definition 2.1 & Example 2.2 | `vecSupportCount`, `matSupport`, `exampleSupportMatrix`, `matSupport_exampleSupportMatrix` | [Defs.lean](Papers/arxiv_2407_10682/Defs.lean) |
| Section 2, Lemma 2.3 | `lemma_hwc` | [GhostOSD.lean](Papers/arxiv_2407_10682/GhostOSD.lean) |
| Section 2, Lemma 2.4 | `lemma_helpCal`, `lemma_helpCal_eq` | [GhostOSD.lean](Papers/arxiv_2407_10682/GhostOSD.lean) |
| Section 2, Lemma 2.5 | `pow_diag_eq_zero_of_le`, `lemma_cpNo`, `card_closedWalk_eq_zero` | [GhostOSD.lean](Papers/arxiv_2407_10682/GhostOSD.lean) |
| Section 2, Corollary 2.6 | `pow_zero_row_ne_zero_iff`, `corollary_cpNoCoro_part1`, `corollary_cpNoCoro_part2` | [GhostOSD.lean](Papers/arxiv_2407_10682/GhostOSD.lean) |
| Section 2, Proposition 2.7 | `proposition_nhrr_sSup`, `proposition_nhrr_entry`, `proposition_nhrr_no_shortcut` | [GhostOSD.lean](Papers/arxiv_2407_10682/GhostOSD.lean) |
| Section 2, Lemma 2.8 | `lemma_kakan` | [GhostOSD.lean](Papers/arxiv_2407_10682/GhostOSD.lean) |
| Section 4, Definition 4.1 (Perfect) | `IsPerfect` | [Defs.lean](Papers/arxiv_2407_10682/Defs.lean) |
| Section 4, Theorem 4.2 | `pow_two_mul_ne_zero`, `pow_two_mul_sub_one_entry_eq_zero`, `theorem_perfectHonest` | [JetBlack.lean](Papers/arxiv_2407_10682/JetBlack.lean) |
| Section 4, Theorem 4.3 | `CyclicPolyRing`, `jetBlackPolyMap`, `jetBlackStepPoly`, `jetBlackStepPoly_cyclicArcPoly`, `theorem_ojbt_1997_commute`, `theorem_ojbt_1997_iterate` | [JetBlack.lean](Papers/arxiv_2407_10682/JetBlack.lean) |
| Section 4, eqs. (4.0.32), (4.0.33) | `CAState`, `jetBlackCAEmbed`, `caShorten`, `caLengthen`, `oshidaRuleCA`, `theorem_oshidaRule_cyclic` | [JetBlack.lean](Papers/arxiv_2407_10682/JetBlack.lean) |
| Section 4, Conjecture 4.4 (Initial value problem) | `not_initialValueProblem_oshidaRule` | [JetBlack.lean](Papers/arxiv_2407_10682/JetBlack.lean) |

## Building and Checking

```bash
lake build
lake exe axioms --module Papers.arxiv_2407_10682
```
