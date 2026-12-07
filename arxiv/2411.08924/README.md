# The Geometry of Codes for Random Access in DNA Storage (`arXiv:2411.08924v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **Anina Gruica, Maria Montanucci, and Ferdinando Zullo**, *The Geometry of Codes for Random Access in DNA Storage* (`arXiv:2411.08924v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero imported external megatheorems.

## Formalization Notes

**Paper**: *The Geometry of Codes for Random Access in DNA Storage*  
**Authors**: Anina Gruica, Maria Montanucci, Ferdinando Zullo  
**Source Version**: `arXiv:2411.08924v2` (`main.tex`)

### Statement and Proof Discrepancies

### 1. Directed-Graph Proof of Proposition 5.7 (`\label{prop:recN}`, `main.tex:1061` and `main.tex:1118`)

The statement of Proposition 5.7 (`main.tex:1039-1054`) holds unconditionally as written (`Papers.arxiv_2411_08924.betaNRateHalf_ge` in `Papers/arxiv_2411_08924/RateHalfNonFundamental.lean`), because each counted case in `main.tex:1120-1126` stays inside the complement of all subsets recovering $E_{1,2}$ over $\mathbb{F}_2$. However, two statements in the proof's directed-graph characterization (Figure 3) require adjustment:

1. **Red-edge index range (`main.tex:1061`, item `(iv)`)**:
   - **Source text**: "For every $2 \le i \le k-1$ there are two outgoing red edges from $E_{i,i+1}$: one to the vertex $E_i$ and one to the vertex $E_{i-1,i}$."
   - **Note**: At $i = 2$, $E_{1,2}$ is not a vertex of $G_k = \mathcal{G}_k \setminus \{E_{1,2}\}$ (so the edge $E_{2,3} \to E_{1,2}$ cannot exist in $G_k$), Figure 3 (`main.tex:1069-1113`) draws no red edge from $E_{2,3}$ to $E_2$ either, and over $\mathbb{F}_2$ the pair $\{E_{2,3}, E_2\}$ does not span $E_{1,2}$ (proved at $k = 4$ in `Papers.arxiv_2411_08924.e12_not_mem_span_e23_e2_four`).
   - **Correction**: The outgoing red edges from $E_{i,i+1}$ in item `(iv)` start at $i = 3$ ($3 \le i \le k - 1$, matching Figure 3 and `recE12RedEdge`).

2. **Monochromatic-path bijection claim (`main.tex:1118`)**:
   - **Source text**: "There is a one-to-one correspondence between $s$-sets of points in $\mathcal{G}_k$ that do *not* recover $E_{1,2}$ and subsets of vertices in $G_k$ that do not contain a monochromatic path starting from either $E_{2,3}$ or $E_{k,1}$ and ending in either $E_1$ or $E_2$."
   - **Note**: Over $\mathbb{F}_2$, avoiding monochromatic paths from $\{E_{2,3}, E_{k,1}\}$ to $\{E_1, E_2\}$ is strictly weaker than failing to recover $E_{1,2}$ (failing to recover $E_{1,2}$ implies avoiding such paths, but not conversely), as witnessed at $k = 4$ by three compiling counterexamples in `Papers/arxiv_2411_08924/RateHalfNonFundamental.lean`:
     - `e12_span_e1_e2_four`: $\{E_1, E_2\}$ spans $E_{1,2}$ without containing $E_{2,3}$ or $E_{k,1}$.
     - `e12_span_all_other_cyclic_four`: $\{E_{2,3}, E_{3,4}, E_{4,1}\}$ spans $E_{1,2}$ ($\sum_{i=1}^k E_{i,i+1} = 0$) without containing $E_1$ or $E_2$.
     - `e12_span_e23_e3_e4_e41_four`: $\{E_{2,3}, E_3, E_4, E_{4,1}\}$ spans $E_{1,2}$ ($E_{2,3} + E_3 = E_2$ and $E_{4,1} + E_4 = E_1$) without containing $E_1$ or $E_2$.
   - **Formalization**: `Papers.arxiv_2411_08924.mem_span_e12_iff_sharp` (and graph form `mem_span_e12_iff_paths`) proves for all $k \ge 3$ and $S \subseteq \mathcal{G}_k \setminus \{E_{1,2}\}$ that $E_{1,2} \in \langle S \rangle_{\mathbb{F}_2}$ if and only if either $\{E_{2,3}, \dots, E_{k,1}\} \subseteq S$, or $S$ both reaches $E_1$ (`E_1 ∈ S` or a red path from $E_{k,1}$ to $E_2$ in $S \cup \{E_2\}$) and reaches $E_2$ (`E_2 ∈ S` or a blue path from $E_{2,3}$ to $E_1$ in $S \cup \{E_1\}$).

## Source & Attribution

- **Title**: *The Geometry of Codes for Random Access in DNA Storage*
- **Author(s)**: Anina Gruica, Maria Montanucci, Ferdinando Zullo
- **Copyright**: Copyright © 2025 Anina Gruica, Maria Montanucci, Ferdinando Zullo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.08924 (`arXiv:2411.08924v2`, `main.tex`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint `arXiv:2411.08924v2`, translating its definitions, constructions, lemmas, propositions, theorems, corollaries, claims, and worked examples into machine-checked Lean 4 code. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, constructions, lemmas, propositions, theorems, corollaries, claims, and explicit worked examples across Sections 2–5 and Appendix A of `arXiv:2411.08924v2` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (`\label{sec:prelim}` — Preliminaries)**: Projective geometry $\mathrm{PG}(k-1, F) = \mathbb{P}(F^k)$, projective span and projective lines (Definition 2.2(i)–(ii)), fundamental and non-fundamental points (Definition 2.2(iii)), rank-$k$ point multisets and point sets (Definition 2.2(iv)), the random access expectation $\mathbb{E}[\tau_P(\mathcal{G})]$ (Problem 2.3), and the harmonic-number expectation formula $\mathbb{E}[\tau_P(\mathcal{G})] = n H_n - \sum_{s=1}^{n-1} \alpha_P(\mathcal{G}, s) / \binom{n-1}{s}$ (Lemma 2.6).
- **Section 3 (`\label{sec:quasi}` — Balanced Quasi-Arcs in Projective Planes)**: Balanced quasi-arcs of weight $x$ in $\mathrm{PG}(2, F)$ and the equivalence of the non-fundamental line secant condition with $\langle P_1, P_2, P_3 \rangle = \mathrm{PG}(2, F)$ for all $P_i \in \mathcal{G}_i$ (Definition 3.1), cardinality $|\mathcal{G}| = 3x + 3$ (Remark 3.2), the upper bound $x \le \lfloor (q - 1) / 2 \rfloor$ for $x > 0$ over a finite field of order $q$ (Proposition 3.3), $(S_1, S_2, S_3)$-projective triangles (Definition 3.4), the subgroup construction of balanced quasi-arcs from $(H, H, \tilde{H})$-projective triangles (Proposition 3.6), tightness for odd prime powers $q$ with $x = (q - 1) / 2$ via nonzero squares and non-squares (Corollary 3.7), worked examples for $q = 5$ of weight $2$ and $q = 4$ of weight $1$ (Example 3.8), the $q = 2$ degeneracy $x = 0$ showing Proposition 3.3 is trivially tight for $q = 2$ (Remark 3.9), and existence of balanced quasi-arcs of every weight $x \le (q - 1) / 2$ for odd $q$ (Corollary 3.10).
- **Section 4 (`\label{sec:constr}` — A Construction for $k = 3$)**:
  - **Subsection 4.1 (`\label{subsec:dp}` — Distinct points)**: Exact recovery counts $\alpha_F(\mathcal{G}_x, s)$ for a balanced quasi-arc $\mathcal{G}_x$ of weight $x$ (Proposition 4.2, including transport to arbitrary non-collinear reference triangles via `IsGeneralBalancedQuasiArcWith`), the closed-form expectation formula for $\mathbb{E}[\tau_F(\mathcal{G}_x)]$ (Corollary 4.3), exact expectations $201 / 70 \approx 2.87$ for $q = 5, x = 2$ and $29 / 10 = 2.9$ for $q = 4, x = 1$ (Example 4.4), and the finite-$x$ geometric-series bound, exact limit $3 - 1 / 6$, and normalized bound $\limsup_{x \to \infty} \mathbb{E}[\tau_F(\mathcal{G}_x)] / 3 \le 17 / 18$ (Theorem 4.5, instantiated unconditionally on `canonicalBalancedQuasiArc`).
  - **Subsection 4.2 (`\label{subsec:mp}` — Fundamental points with multiplicity)**: Multiset construction $\mathcal{G}_{x, y}$ with fundamental-point multiplicity $y \ge 1$, exact recovery counts $\alpha_F(\mathcal{G}_{x, y}, s)$ (Proposition 4.6), the closed-form expectation formula for $\mathbb{E}[\tau_F(\mathcal{G}_{x, y})]$ (Corollary 4.7; the illustrative numerical plot curves in Figure 1 are not separate mathematical claims), closed-form evaluation and $8 / 225$ limit of the secondary binomial sum $\sum_{s=3}^{x+1} 2 \binom{x}{s-1} x / \binom{6x-1}{s}$ (Claim A), and the finite-$x$ upper bound, exact limit $3 - 53 / 150$, and normalized bound $\limsup_{x \to \infty} \mathbb{E}[\tau_F(\mathcal{G}_{x, x})] / 3 \le 397 / 450$ for equal multiplicity $y = x$ (Theorem 4.8, instantiated unconditionally on `canonicalBalancedQuasiArcMult`).
- **Section 5 (`\label{sec:conj}` — On a rate $1/2$ construction for any dimension) & Appendix A**:
  - The total expectation identity $\sum_{P \in \mathcal{G}} \mathbb{E}[\tau_P(\mathcal{G})] = k n$ for any rank-$k$ multiset of $n$ points in $\mathrm{PG}(k-1, F)$ (Theorem 5.1) and the recovery-gap formula $\mathbb{E}[\tau_F(\mathcal{G})] = k - \frac{n - k}{n} \delta$ (Lemma 5.2).
  - Worked computation for the $8$-point set $\mathcal{G}_4$ in $\mathrm{PG}(3, \mathbb{F}_2)$ giving $\delta = 34 / 105$ and $\mathbb{E}[\tau_F(\mathcal{G}_4)] = 403 / 105 < 4$ (Example 5.3).
  - The rate-$1/2$ point family $\mathcal{G}_k = \mathcal{F} \cup \mathcal{N}$ of $2k$ points in $\mathrm{PG}(k-1, F)$ (Definition 5.4), its full projective rank, pairwise distinctness for $k \ge 3$, fundamental and non-fundamental balancedness, and minimum distance $d = 3$ ($2$-erasure recovery for $s \ge 2k - 2$).
  - The exact first-order recurrence for $\beta_F(\mathcal{G}_k, s)$ over $\mathbb{F}_2$ (Proposition 5.6) and the recursive lower bound for $\beta_N(\mathcal{G}_k, s)$ over $\mathbb{F}_2$ (Proposition 5.7, whose proof discrepancy in `main.tex:1061, 1118` and sharp replacement are documented with compiling $k = 4$ counterexamples in [Formalization Notes](#formalization-notes)).
  - The asymptotic binomial ratio evaluations $\sum_{s=13}^{2k-3} \binom{2k - 2j - 5}{s - j - 2} / \binom{2k - 1}{s} \sim c_j k$ for $j = 0, \dots, 9$ (Claim B, proved via Chu–Vandermonde convolution in Appendix A), the $10$-step unrolled asymptotic lower bound $\liminf_{k \to \infty} \delta_k / k \ge 4045443 / 37182145$ (Theorem 5.8), and the resulting asymptotic upper bound $\limsup_{k \to \infty} \mathbb{E}[\tau_F(\mathcal{G}_k)] / k \le 70318847 / 74364290 < 0.9456$ resolving the asymptotic inequality of Conjecture 5.5 from Bar-Lev et al. (Corollary 5.9, proved in `barLevConjectureAsymptotic_holds`). The first clause of Conjecture 5.5—that $\mathbb{E}[\tau_F(\mathcal{G}_k)] / k$ is monotonically decreasing in $k$—is not proved in `arXiv:2411.08924v2` and is formalized as the open predicate `BarLevConjectureMonotonicity` on `{k : ℕ | 3 ≤ k}` (the domain where $\mathcal{G}_k$ consists of $2k$ distinct points of rate $1/2$).

## Section-to-Module Mapping

| Paper Section | Lean 4 Module | Contents |
|:--- |:--- |:--- |
| Sections 2, 3, and 5 base definitions | `Papers/arxiv_2411_08924/Defs.lean` | $\mathrm{PG}(k-1, F)$, projective span and lines, fundamental points, `codeOfPoints`, $\tau_P(\mathcal{G})$, $\alpha_P(\mathcal{G}, s)$, $\mathbb{E}[\tau_P(\mathcal{G})]$, balancedness, Definitions 3.1, 3.4, and 5.4, `chooseSub` |
| Section 2, Theorem 5.1, Lemma 5.2 | `Papers/arxiv_2411_08924/Expectation.lean` | Stopping-time prefixes, coupon-collector tail probabilities, Lemma 2.6, Theorem 5.1, code dimension $k$, erasure recovery, and Lemma 5.2 |
| Section 3 definitions & bounds | `Papers/arxiv_2411_08924/BalancedQuasiArcs.lean` | Fundamental lines, $\mathrm{PGL}_3(F)$ frame transport, equivalence of Definition 3.1(iii), Remark 3.2, Proposition 3.3, weight-$0$ characterization, Remark 3.9 |
| Section 3 constructions & examples | `Papers/arxiv_2411_08924/ProjectiveTriangles.lean` | Proposition 3.6, Corollary 3.7, Example 3.8, Corollary 3.10, canonical prime-field family `canonicalBalancedQuasiArc` |
| Section 4 binomial reductions & limits | `Papers/arxiv_2411_08924/QuasiArcAsymptotics.lean` | Closed-form expectation reductions for Corollaries 4.3 and 4.7, Claim A, finite-$x$ bounds and limits $3 - 1/6$ and $3 - 53/150$ |
| Section 4.1 distinct points | `Papers/arxiv_2411_08924/QuasiArcDistinct.lean` | Proposition 4.2, Corollary 4.3, Example 4.4 ($201/70$ over $\mathbb{F}_5$, $29/10$ over $\mathbb{F}_4$), Theorem 4.5, general reference triangles |
| Section 4.2 multiplicity $y \ge 1$ | `Papers/arxiv_2411_08924/QuasiArcMultiplicity.lean` | Multiset construction $\mathcal{G}_{x,y}$, `canonicalBalancedQuasiArcMult`, Proposition 4.6, Corollary 4.7, Theorem 4.8 |
| Section 5 & Appendix A combinatorics | `Papers/arxiv_2411_08924/BinomialAsymptotics.lean` | Pascal identity reduction (`rateHalf_chooseSub_pascal_reduction`), Chu–Vandermonde convolution, Claim B / Appendix A limits, Theorem 5.8 / Corollary 5.9 rational constants |
| Section 5 rate-$1/2$ structure | `Papers/arxiv_2411_08924/RateHalfBasic.lean` | Full rank, injectivity for $k \ge 3$, fundamental/non-fundamental balancedness, $d = 3$ ($2$-erasure recovery), $\mathbb{F}_2$ span equivalence |
| Section 5 fundamental recursion | `Papers/arxiv_2411_08924/RateHalfFundamental.lean` | Graph $G_k$ for $E_1$, red-path avoidance counting, Proposition 5.6 |
| Section 5 non-fundamental lower bound | `Papers/arxiv_2411_08924/RateHalfNonFundamental.lean` | Graph $G_k$ for $E_{1,2}$, sharp $\mathbb{F}_2$ criterion (`mem_span_e12_iff_sharp`), $k = 4$ counterexamples, Proposition 5.7 |
| Section 5 example & asymptotics | `Papers/arxiv_2411_08924/RateHalfAsymptotics.lean` | Lemma 5.2 specialization, Example 5.3 (`\label{ex:lines}`: $\delta_4 = 34/105$, $\mathbb{E} = 403/105$), Theorem 5.8, Corollary 5.9, Conjecture 5.5 |
| Paper umbrella | `Papers/arxiv_2411_08924.lean` | Re-exports all 12 submodules of `Papers.arxiv_2411_08924` |
