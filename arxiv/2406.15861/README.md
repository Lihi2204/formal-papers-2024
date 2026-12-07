# Elliptic Sombor and Euler Sombor Indices of Join and Corona Product Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of B. Kirana, M. C. Shanmukha, and A. Usha, *On the Elliptic Sombor and Euler Sombor indices of Corona product of certain graphs* (`arXiv:2406.15861v1`, submitted `2024-06-22`), corresponding to `Corona_Product.tex`.

## Formalization Notes

The notes below record the eleven statement discrepancies encountered in the compiled LaTeX preprint `Corona_Product.tex` (`arXiv:2406.15861v1`, submitted `2024-06-22`). All standing assumptions of each theorem ($r, s \ge 2$ for path joins and path coronas; $r, s \ge 3$ for cycle joins and cycle coronas; $r \ge 3, s \ge 1$ for cycle–complete joins) hold on every counterexample below, and in each case the printed preprint proof or edge-count table confirms the intended corrected formula.

---

### 1. Theorem 2.1, Case 3 ($r > 2, s = 2$) — `Corona_Product.tex:151, 235, 237`

- **Printed statement**: The final term of the $r > 2, s = 2$ branch prints $2(r - 2)(s + 5)\sqrt{16 + (r + 1)^2}$ (both in the theorem display at line 151 and at the end of Case 3 in the proof at lines 235 and 237).
- **Note**: Substituting $s = 2$ into $2(r - 2)(r + s + 3)\sqrt{(s + 2)^2 + (r + 1)^2}$ from line 232 yields $(r + 5)$, not $(s + 5)$.
- **Counterexample**: At $r = 3, s = 2$ ($P_3 + P_2$, satisfying $r > 2, s = 2$), the exact value is $70 + 32\sqrt{2} + 140 + 64\sqrt{2} = 210 + 96\sqrt{2}$ whereas the printed expression evaluates to $210 + 88\sqrt{2}$ (refuted by `Papers.arxiv_2406_15861.erratum_2_1_case3_counterexample` in [`Join.lean`](Papers/arxiv_2406_15861/Join.lean)).
- **Corrected formula**: Replace $(s + 5)$ by $(r + 5)$ (`ellipticSomborIndex_pathGraph_join_pathGraph_ge_three_two` in [`Join.lean`](Papers/arxiv_2406_15861/Join.lean)).

### 2. Theorem 2.1, Case 4 ($r, s > 2$) — `Corona_Product.tex:152-154`

- **Printed statement**: The $r, s > 2$ branch prints
  $2(2s + 3)\sqrt{(s + 1)^2 + (s + 2)^2} + (r - 3)(2s + 4(s + 2)\sqrt{2} + 2(2r + 3)\sqrt{(r + 1)^2 + (r + 2)^2} + (s - 3)(2r + 4)(r + 2)\sqrt{2} + 4(r + s + 2)\sqrt{(r + 1)^2 + (s + 1)^2}$.
- **Note**: The theorem display omits a closing parenthesis in `(2s + 4(s + 2)` and omits the last three cross-edge terms ($2(s - 2)(r + s + 3)\sqrt{(r + 2)^2 + (s + 1)^2}$, $(r - 2)(s - 2)(r + s + 4)\sqrt{(r + 2)^2 + (s + 2)^2}$, and $2(r - 2)(r + s + 3)\sqrt{(r + 1)^2 + (s + 2)^2}$) that appear in the paper's own proof at lines 243–245.
- **Counterexample**: At $r = 3, s = 3$ ($P_3 + P_3$, satisfying $r, s > 2$), both natural parenthesizations of `(2s + 4(s + 2)` fail to equal $ESO(P_3 + P_3)$ (refuted by `Papers.arxiv_2406_15861.erratum_2_1_case4_counterexample` in [`Join.lean`](Papers/arxiv_2406_15861/Join.lean)).
- **Corrected formula**: Restore $(2s + 4)(s + 2)$ and the three cross-edge terms from lines 241–245 (`ellipticSomborIndex_pathGraph_join_pathGraph_ge_three_ge_three` in [`Join.lean`](Papers/arxiv_2406_15861/Join.lean)).

### 3. Theorem 2.2, Case 3 ($r > 2, s = 2$) — `Corona_Product.tex:256, 300`

- **Printed statement**: The $r > 2, s = 2$ branch prints $(5s - 11)\sqrt{3}$ in place of $(5r - 11)\sqrt{3}$.
- **Note**: Substituting $s = 2$ into $\sqrt{3}[(r + 1) + (s + 2)(r - 3)]$ from line 296 produces $(5r - 11)\sqrt{3}$, not $(5s - 11)\sqrt{3}$.
- **Counterexample**: At $r = 3, s = 2$ ($P_3 + P_2$, satisfying $r > 2, s = 2$), the $(5r - 11)\sqrt{3}$ term contributes $(5(3) - 11)\sqrt{3} = 4\sqrt{3}$ rather than $(5(2) - 11)\sqrt{3} = -\sqrt{3}$, giving exact value $12\sqrt{3} + 6\sqrt{37}$ versus $7\sqrt{3} + 6\sqrt{37}$ for the printed expression (refuted by `Papers.arxiv_2406_15861.erratum_2_2_case3_counterexample` in [`Join.lean`](Papers/arxiv_2406_15861/Join.lean)).
- **Corrected formula**: Replace $(5s - 11)\sqrt{3}$ by $(5r - 11)\sqrt{3}$ (`eulerSomborIndex_pathGraph_join_pathGraph_ge_three_two` in [`Join.lean`](Papers/arxiv_2406_15861/Join.lean)).

### 4. Theorem 2.3 ($C_r + C_s$ Elliptic Sombor) — `Corona_Product.tex:317`

- **Printed statement**: Line 317 prints $2\sqrt{2}(s + 2)^2 + s(r + 2)^2] + rs(r + s + 4)\sqrt{(r + 2)^2 + (s + 2)^2}$.
- **Note**: The opening parenthesis/bracket is missing and the factor $r$ before $(s + 2)^2$ is dropped in the theorem statement, whereas the proof at line 343 gives the correct factor $2\sqrt{2}(r(s + 2)^2 + s(r + 2)^2)$.
- **Counterexample**: At $r = 3, s = 3$ ($C_3 + C_3$, satisfying $r, s \ge 3$), both parenthesizations of the printed first term fail to match $ESO(C_3 + C_3)$ (refuted by `Papers.arxiv_2406_15861.erratum_2_3_counterexample` in [`Join.lean`](Papers/arxiv_2406_15861/Join.lean)).
- **Corrected formula**: Restore $2\sqrt{2}(r(s + 2)^2 + s(r + 2)^2)$ (`ellipticSomborIndex_cycleGraph_join_cycleGraph` in [`Join.lean`](Papers/arxiv_2406_15861/Join.lean)).

### 5. Theorem 2.5 ($C_r + K_s$ Elliptic Sombor) — `Corona_Product.tex:377`

- **Printed statement**: Line 377 prints $C(s, 2)(r + s - 1)\sqrt{2}$ as the last term of $ESO(C_r + K_s)$.
- **Note**: As computed in the paper's own proof at line 403, the $C(s, 2)$ internal edges of $K_s$ each carry degree weight $\phi_{ESO}(r + s - 1, r + s - 1) = 2\sqrt{2}(r + s - 1)^2$, so the last term is $2\sqrt{2}C(s, 2)(r + s - 1)^2$.
- **Counterexample**: At $r = 3, s = 2$ ($C_3 + K_2$, satisfying $r \ge 3, s \ge 1$), the printed term evaluates to $4\sqrt{2}$ instead of $32\sqrt{2}$ (refuted by `Papers.arxiv_2406_15861.erratum_2_5_counterexample` in [`Join.lean`](Papers/arxiv_2406_15861/Join.lean)).
- **Corrected formula**: Replace $C(s, 2)(r + s - 1)\sqrt{2}$ by $2\sqrt{2}C(s, 2)(r + s - 1)^2$ (`ellipticSomborIndex_cycleGraph_join_top` in [`Join.lean`](Papers/arxiv_2406_15861/Join.lean)).

### 6. Theorem 2.6, Case 2 ($r = 2, s > 2$) — `Corona_Product.tex:416-417`

- **Printed statement**: Lines 416–417 print $20\sqrt{13} + 2\sqrt{2}(s + 1)^2 + 4(s + 3)\sqrt{4 + (s + 1)^2} + 2(s - 2)(s + 4)\sqrt{9 + (s + 1)^2}$.
- **Note**: Both the theorem statement and the proof calculation (lines 475–480) omit the contribution of the $2(s - 3)$ fiber edges of degree pair $(3, 3)$ listed in Table 4 (line 438: $r(s - 3) = 2(s - 3)$ edges), which add $2(s - 3)\phi_{ESO}(3, 3) = 36\sqrt{2}(s - 3)$.
- **Counterexample**: At $r = 2, s = 4$ ($P_2 \odot P_4$, satisfying $r = 2, s > 2$), the omitted $(3, 3)$ fiber edges contribute $36\sqrt{2} > 0$ (refuted by `Papers.arxiv_2406_15861.erratum_2_6_case2_counterexample` in [`Corona.lean`](Papers/arxiv_2406_15861/Corona.lean)).
- **Corrected formula**: Add $36\sqrt{2}(s - 3)$ (`ellipticSomborIndex_pathGraph_two_corona_pathGraph` in [`Corona.lean`](Papers/arxiv_2406_15861/Corona.lean)).

### 7. Theorem 2.6, Case 4 ($r, s > 2$) — `Corona_Product.tex:420, 495`

- **Printed statement**: Line 420 (and proof line 495) prints $2(r - 1)(s + 4)\sqrt{4 + (s + 2)^2}$ for the $(2, s + 2)$ cross-edge term.
- **Note**: Every internal vertex of $P_r$ has $2$ pendant neighbors of degree $2$ in its $P_s$-fiber, giving $2(r - 2)$ cross edges of degree pair $(2, s + 2)$ as correctly tabulated in Table 4 (line 453), not $2(r - 1)$.
- **Counterexample**: At $r = 3, s = 3$ ($P_3 \odot P_3$, satisfying $r, s > 2$), the printed term overcounts by $2(3 + 4)\sqrt{4 + 5^2} = 14\sqrt{29}$ (refuted by `Papers.arxiv_2406_15861.erratum_2_6_case4_counterexample` in [`Corona.lean`](Papers/arxiv_2406_15861/Corona.lean)).
- **Corrected formula**: Replace $2(r - 1)$ by $2(r - 2)$ (`ellipticSomborIndex_pathGraph_corona_pathGraph_of_three_le` in [`Corona.lean`](Papers/arxiv_2406_15861/Corona.lean)).

### 8. Theorem 2.7, Case 2 ($r = 2, s > 2$) — `Corona_Product.tex:507-508`

- **Printed statement**: Lines 507–508 print $4\sqrt{19} + (s + 1)\sqrt{3} + 4\sqrt{4 + (s + 1)^2 + 2(s + 1)} + 2(s - 2)\sqrt{9 + (s + 1)^2 + 3(s + 1)}$.
- **Note**: As in Theorem 2.6 Case 2, the theorem statement and proof (lines 525–531) omit the $r(s - 3) = 2(s - 3)$ fiber edges of degree pair $(3, 3)$, which contribute $2(s - 3)\phi_{EU}(3, 3) = 6(s - 3)\sqrt{3}$.
- **Counterexample**: At $r = 2, s = 4$ ($P_2 \odot P_4$, satisfying $r = 2, s > 2$), the printed formula is strictly too small by $6\sqrt{3}$ (refuted by `Papers.arxiv_2406_15861.erratum_2_7_case2_counterexample` in [`Corona.lean`](Papers/arxiv_2406_15861/Corona.lean)).
- **Corrected formula**: Add $6(s - 3)\sqrt{3}$ (`eulerSomborIndex_pathGraph_two_corona_pathGraph` in [`Corona.lean`](Papers/arxiv_2406_15861/Corona.lean)).

### 9. Theorem 2.7, Case 3 ($r > 2, s = 2$) — `Corona_Product.tex:509`

- **Printed statement**: Line 509 prints $4\sqrt{19} + 2\sqrt{3}r + 8\sqrt{2}r + 32\sqrt{2}(r - 3) + 24(r - 2)\sqrt{5}$.
- **Note**: Line 509 repeats the trailing elliptic-Sombor terms $8\sqrt{2}r + 32\sqrt{2}(r - 3) + 24(r - 2)\sqrt{5}$ from Theorem 2.6 Case 3 in place of the Euler-Sombor expression $2\sqrt{37} + 4(r - 3)\sqrt{3} + 4(r - 2)\sqrt{7}$ proved in line 538.
- **Counterexample**: At $r = 3, s = 2$ ($P_3 \odot P_2$, satisfying $r > 2, s = 2$), the printed expression differs strictly from $EU(P_3 \odot P_2) = 4\sqrt{19} + 2\sqrt{37} + 6\sqrt{3} + 4\sqrt{7}$ (refuted by `Papers.arxiv_2406_15861.erratum_2_7_case3_counterexample` in [`Corona.lean`](Papers/arxiv_2406_15861/Corona.lean)).
- **Corrected formula**: Use $4\sqrt{19} + 2\sqrt{37} + 2\sqrt{3}r + 4(r - 3)\sqrt{3} + 4(r - 2)\sqrt{7}$ (`eulerSomborIndex_pathGraph_corona_pathGraph_two` in [`Corona.lean`](Papers/arxiv_2406_15861/Corona.lean)).

### 10. Theorem 2.7, Case 4 ($r, s > 2$) — `Corona_Product.tex:511, 542`

- **Printed statement**: Line 511 (and proof line 542) prints $2(r - 1)\sqrt{4 + (s + 2)^2 + 2(s + 2)}$ for the $(2, s + 2)$ cross-edge term.
- **Note**: Consistent with Table 4 (line 453), there are $2(r - 2)$ cross edges of degree pair $(2, s + 2)$, not $2(r - 1)$.
- **Counterexample**: At $r = 3, s = 3$ ($P_3 \odot P_3$, satisfying $r, s > 2$), the printed expression overcounts by $2\sqrt{4 + 5^2 + 10} = 2\sqrt{39}$ (refuted by `Papers.arxiv_2406_15861.erratum_2_7_case4_counterexample` in [`Corona.lean`](Papers/arxiv_2406_15861/Corona.lean)).
- **Corrected formula**: Replace $2(r - 1)$ by $2(r - 2)$ (`eulerSomborIndex_pathGraph_corona_pathGraph_of_three_le` in [`Corona.lean`](Papers/arxiv_2406_15861/Corona.lean)).

### 11. Theorem 2.8 ($C_r \odot C_s$ Euler Sombor) — `Corona_Product.tex:553`

- **Printed statement**: Line 553 prints $3\sqrt{3} + rs\sqrt{3^2 + (s + 2)^2 + 3(s + 2)} + \sqrt{3}r(s + 2)$.
- **Note**: The theorem statement omits the factor $rs$ after $3\sqrt{3}$, whereas the proof at line 562 correctly writes $3\sqrt{3}rs$.
- **Counterexample**: At $r = 3, s = 3$ ($C_3 \odot C_3$, satisfying $r, s \ge 3$), the printed expression is strictly too small by $24\sqrt{3}$ (refuted by `Papers.arxiv_2406_15861.erratum_2_8_counterexample` in [`Corona.lean`](Papers/arxiv_2406_15861/Corona.lean)).
- **Corrected formula**: Restore $3\sqrt{3}rs$ (`eulerSomborIndex_cycleGraph_corona_cycleGraph` in [`Corona.lean`](Papers/arxiv_2406_15861/Corona.lean)).

## Source & Attribution

- **Title**: *On the Elliptic Sombor and Euler Sombor indices of Corona product of certain graphs*
- **Author(s)**: B. Kirana, M. C. Shanmukha, A. Usha
- **Copyright**: Copyright © 2024 B. Kirana, M. C. Shanmukha, A. Usha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.15861 (`arXiv:2406.15861v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, intermediate decompositions, and main theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `SimpleGraph` types:

- **Elliptic Sombor and Euler Sombor indices (`Equations (1)–(2)`)**: formalized in [`SomborVariants.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/TopologicalIndex/SomborVariants.lean) via `SimpleGraph.ellipticSomborIndex` and `SimpleGraph.eulerSomborIndex` over edge degree pairs `SimpleGraph.edgeDegreeSum`.
- **Join and corona decompositions**: formalized in [`Operations.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/TopologicalIndex/Operations.lean) (`SimpleGraph.join`, `SimpleGraph.corona`, `SimpleGraph.topJoinTopIso`, `SimpleGraph.ellipticSomborIndex_join`, `SimpleGraph.eulerSomborIndex_join`, `SimpleGraph.ellipticSomborIndex_corona`, `SimpleGraph.eulerSomborIndex_corona`, and concrete benchmarks on $P_2 + P_3$ and $K_3 \odot P_2$).
- **All compiled theorems in Section 2 (`Theorems 2.1–2.8`)**: proved in `Papers.arxiv_2406_15861.Join` and `Papers.arxiv_2406_15861.Corona`, with eleven typographical/algebraic discrepancies in the printed preprint statements documented in `## Formalization Notes` and accompanied by explicit Lean counterexamples and proofs of the sharp corrected formulas.
- **Note on external figure files**: `Corona_Product.tex` references two external graphics (`join` and `corona1` in Figures 1–2) that are absent from the staged TeX directory; all mathematical definitions and computations are completely specified in the LaTeX text, and concrete benchmarks for $P_2 + P_3$ and $K_3 \odot P_2$ are verified in Lean.

## Source-to-Module Mapping

| Source Location (`Corona_Product.tex`) | Mathematical Content | Lean Module / Declarations |
|:--- |:--- |:--- |
| §1, Eq. (1)–(2) (lines 111–134) | $G_1 + G_2$, $G \odot H$, $ESO(G)$, $EU(G)$ | `SimpleGraph.join`, `SimpleGraph.corona`, `SimpleGraph.ellipticSomborIndex`, `SimpleGraph.eulerSomborIndex` |
| §2, Theorem 2.1 (lines 141–248) | $ESO(P_r + P_s)$ for $r, s \ge 2$ (Cases 3–4 repaired) | [`Join.lean`](Papers/arxiv_2406_15861/Join.lean): `ellipticSomborIndex_pathGraph_join_pathGraph` (+ branch lemmas and `erratum_2_1_case3_counterexample`, `erratum_2_1_case4_counterexample`) |
| §2, Theorem 2.2 (lines 249–313) | $EU(P_r + P_s)$ for $r, s \ge 2$ (Case 3 repaired) | [`Join.lean`](Papers/arxiv_2406_15861/Join.lean): `eulerSomborIndex_pathGraph_join_pathGraph` (+ branch lemmas and `erratum_2_2_case3_counterexample`) |
| §2, Theorem 2.3 (lines 314–351) | $ESO(C_r + C_s)$ (repaired) and $EU(C_r + C_s)$ for $r, s \ge 3$ | [`Join.lean`](Papers/arxiv_2406_15861/Join.lean): `ellipticSomborIndex_cycleGraph_join_cycleGraph`, `eulerSomborIndex_cycleGraph_join_cycleGraph`, `erratum_2_3_counterexample` |
| §2, Theorem 2.4 (lines 352–372) | $ESO(K_r + K_s)$ and $EU(K_r + K_s)$ for $r, s \ge 0$ | [`Join.lean`](Papers/arxiv_2406_15861/Join.lean): `ellipticSomborIndex_top_join_top`, `eulerSomborIndex_top_join_top` |
| §2, Theorem 2.5 (lines 373–410) | $ESO(C_r + K_s)$ (repaired) and $EU(C_r + K_s)$ for $r \ge 3, s \ge 0$ | [`Join.lean`](Papers/arxiv_2406_15861/Join.lean): `ellipticSomborIndex_cycleGraph_join_top`, `eulerSomborIndex_cycleGraph_join_top`, `erratum_2_5_counterexample` |
| §2, Theorem 2.6 (lines 411–500) | $ESO(P_r \odot P_s)$ for $r, s \ge 2$ (Cases 2, 4 repaired) | [`Corona.lean`](Papers/arxiv_2406_15861/Corona.lean): `ellipticSomborIndex_pathGraph_corona_pathGraph` (+ branch lemmas and `erratum_2_6_case2_counterexample`, `erratum_2_6_case4_counterexample`) |
| §2, Theorem 2.7 (lines 502–547) | $EU(P_r \odot P_s)$ for $r, s \ge 2$ (Cases 2, 3, 4 repaired) | [`Corona.lean`](Papers/arxiv_2406_15861/Corona.lean): `eulerSomborIndex_pathGraph_corona_pathGraph` (+ branch lemmas and `erratum_2_7_case2_counterexample`, `erratum_2_7_case3_counterexample`, `erratum_2_7_case4_counterexample`) |
| §2, Theorem 2.8 (lines 549–565) | $ESO(C_r \odot C_s)$ and $EU(C_r \odot C_s)$ (repaired) for $r, s \ge 3$ | [`Corona.lean`](Papers/arxiv_2406_15861/Corona.lean): `ellipticSomborIndex_cycleGraph_corona_cycleGraph`, `eulerSomborIndex_cycleGraph_corona_cycleGraph`, `erratum_2_8_counterexample` |
| Umbrella export | Combined paper library export | [`Papers/arxiv_2406_15861.lean`](Papers/arxiv_2406_15861/) |
