# Formalization of arXiv:2403.12919v1 — *Generalized Ramsey–Turán Density for Cliques*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Source Paper**: Jun Gao, Suyun Jiang, Hong Liu, and Maya Sankar, *Generalized Ramsey–Turán density for cliques* (`arXiv:2403.12919v1`, published in *Forum of Mathematics, Sigma*, 2025).  
**Umbrella Target**: `Papers.arxiv_2403_12919` (`Papers/arxiv-2403.12919.lean`).  
**Axiom Footprint**: **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound` only); zero `sorry`, `admit`, `axiom`, `native_decide`, or external axiomatized pillars; zero assumed open conjectures (the Balogh–Liu–Sharifzadeh conjecture is formalized as a `Prop` predicate `RamseyTuran.BLSConjecture` and explicitly proved/disproved across the parameter regimes of Theorem 1.3 (`main 2`)).

## Formalization Notes

### Discrepancy 1: Strict Inequality for $r > 0$ in Claim `clm:NmrR` (`main.tex:1150–1152`, `arXiv:2403.12919v1`)

1. **Source location**: `main.tex` (`arXiv:2403.12919v1`), Section 3.3, Claim `clm:NmrR` (lines 1150–1152), inside the proof of Lemma `P3-2`:
   > We have $N_{m,r}(R) \le N_{m,r}(R')$ for any $0 \le r \le \lfloor m/2 \rfloor$. Moreover, the inequality is strict when $r > 0$.
   where $R = R(p, P; q, Q)$ and $R' = R(p', P - 1; q', Q + 1)$ with $P \ge Q + 2$, $Q \ge 1$, $p, q > 0$, $Pp + Qq = 1$, $(P - 1)p \le Qq$, $p' = Pp/(P-1)$, $q' = Qq/(Q+1)$, and $2 \le m \le P + Q$.
2. **Counterexample**:
   The strict inequality fails for $r > 0$ in two regimes:
   - At $P = 3$, $Q = 1$, $m = 2$, $r = 1$, $p = 1/6$, $q = 1/2$ (so $p' = 1/4$, $q' = 1/4$, $Pp + Qq = 1$, $(P-1)p = 1/3 \le 1/2 = Qq$), the inner product $\prod_{i=1}^{r-1}$ is empty and the remaining sum has $m - 2r = 0$, giving
     $$N_{2,1}(R) = (Pp)(Qq) = \frac{1}{2} \cdot \frac{1}{2} = \frac{1}{4} = (P'p')(Q'q') = N_{2,1}(R'),$$
     so equality holds rather than strict $<$.
   - Likewise, whenever $r > Q + 1$ (e.g., $P = 6$, $Q = 1$, $m = 6$, $r = 3$, $p = 1/12$, $q = 1/2$), both $\binom{Q}{r} = 0$ and $\binom{Q+1}{r} = 0$, giving $N_{m,r}(R) = 0 = N_{m,r}(R')$.
3. **Lean 4 counterexample and formalization**:
   `RamseyTuran.not_twoPartBasis_strict_lt_shift_of_pos` in `Papers/arxiv-2403.12919/WeightedTwoPart.lean` explicitly instantiates $P = 3$, $Q = 1$, $m = 2$, $r = 1$, $p = 1/6$, $q = 1/2$, verifies every hypothesis of Lemma `P3-2` and Claim `clm:NmrR`, and proves $\neg (\forall P\,Q\,m\,r\,p\,q,\ \dots \to N_{m,r}(R) < N_{m,r}(R'))$.
4. **Sharp amended theorems**:
   In `Papers/arxiv-2403.12919/WeightedTwoPart.lean`:
   - `RamseyTuran.twoPartBasis_le_shift` proves the sharp non-strict inequality $N_{m,r}(R) \le N_{m,r}(R')$ for all $0 \le r \le m/2$;
   - `RamseyTuran.twoPartBasis_zero_lt_shift` proves the strict inequality $N_{m,0}(R) < N_{m,0}(R')$ at $r = 0$ for all $2 \le m \le P + Q$.
   Because the basis expansion of Lemma `P3-2a` (`RamseyTuran.exists_pos_coeffs_cliqueDensity_twoPart`) has strictly positive coefficient $c_0 > 0$ on $N_{m,0}$, this adjusted formulation establishes Lemma `P3-2` (`RamseyTuran.cliqueDensity_twoPart_lt_shift` and `RamseyTuran.exists_twoPart_shift_strict_gt`) — and all downstream theorems (`thm:weight:main`, `main 1`, `main 2`) — unconditionally with zero loss of strength.

### Discrepancy 2: Equality Case at $k = 1$ in Maclaurin's Inequality (`maclaurin`, `main.tex:943–947`, `arXiv:2403.12919v1`)

1. **Source location**: `main.tex` (`arXiv:2403.12919v1`), Section 3, Lemma `maclaurin` (lines 943–947):
   > Let $x_1, \ldots, x_n$ be positive real numbers and let $x = (x_1 + \cdots + x_n)/n$ be their average. For any integer $1 \le k \le n$, we have
   > $$\sum_{1 \le i_1 < \cdots < i_k \le n} x_{i_1} x_{i_2} \cdots x_{i_k} \le \binom{n}{k} x^k,$$
   > with equality if and only if all the $x_i$ are equal.
2. **Counterexample**:
   For $k = 1$ and any $n \ge 2$ with non-constant positive reals (for instance $n = 2$, $x_1 = 1$, $x_2 = 2$, average $x = 3/2$), every hypothesis holds ($1 \le k \le n$ and $x_i > 0$), yet equality holds trivially ($x_1 + x_2 = 3 = \binom{2}{1}(3/2)^1$) even though $x_1 \ne x_2$.
3. **Lean 4 counterexample and formalization**:
   `Finset.esymmSum_fin2_k1_sharpness_witness` in `PaperLib/Analysis/Convex/Maclaurin.lean` instantiates $n = 2$, $k = 1$, $x = (1, 2)$, proving $x_i > 0$, $x_0 \ne x_1$, and $e_1(x) = \binom{2}{1}\bigl((x_0 + x_1)/2\bigr)^1$.
4. **Sharp amended theorems**:
   In `PaperLib/Analysis/Convex/Maclaurin.lean`:
   - `Finset.esymmSum_le_choose_mul_avg_pow_of_pos` proves the inequality for all $1 \le k \le n$;
   - `Finset.esymmSum_eq_choose_mul_avg_pow_iff` proves that equality holds if and only if all $x_i$ are equal under the sharp condition $2 \le k \le n$;
   - `Finset.esymmSum_eq_choose_mul_avg_pow_iff_of_one_le` proves that for all $1 \le k \le n$, equality holds if and only if $k = 1$ or all $x_i$ are equal.
   All uses of the equality characterization in `arXiv:2403.12919v1` occur at $k = s \ge 3$, so every downstream theorem is unaffected.

---

### Minor Proof-Text / Notation Notes (No Theorem Statement Altered)

1. **Sphere dimension notation in Lemma `lem:BE` (`main.tex:858, 865`, `arXiv:2403.12919v1`)**: Lines 858 and 865 write $\mathbb{S}^h$, whereas the setup immediately above (lines 846, 860) and the proof of Theorem `reduction-LB` (line 880) consistently use the unit sphere $\mathbb{S}^{h-1} \subset \mathbb{R}^h$ (`Metric.sphere (0 : EuclideanSpace ℝ (Fin h)) 1`).
2. **Overview sentence in Section 4 (`main.tex:1320`, `arXiv:2403.12919v1`)**: The roadmap prose at line 1320 writes $t > s^2(s-1)/2 + s + 1$, whereas Theorem `main 2` (line 645) and Lemma 4.1 (lines 1331–1332) state and prove the sharp threshold $t > s^2(s-1)/2 + s$. We formalize the sharp threshold $t > s^2(s-1)/2 + s$ (`s ^ 2 * (s - 1) + 2 * s < 2 * t`).
3. **Edge case in proof of Lemma `P3-1` (`main.tex:1024`, `arXiv:2403.12919v1`)**: At $P = Q + 1$ and $m = P + Q$, a single vertex flip gives equality and is followed by twin weight-averaging inside the $(Q + 1)$-part to achieve the strict improvement stated in Lemma `P3-1` (`RamseyTuran.exists_twoPart_flip_strict_gt`).

## Source & Attribution

- **Title**: *Generalized Ramsey–Turán density for cliques*
- **Author(s)**: Jun Gao, Suyun Jiang, Hong Liu, and Maya Sankar
- **Source**: [https://arxiv.org/abs/2403.12919](https://arxiv.org/abs/2403.12919) (formalized version: [`arXiv:2403.12919v1`](https://arxiv.org/abs/2403.12919v1), 2024-03-19; published in *Forum of Mathematics, Sigma*, 2025, DOI: [https://doi.org/10.1017/fms.2025.29](https://doi.org/10.1017/fms.2025.29))
- **Copyright**: Copyright © 2024 Jun Gao, Suyun Jiang, Hong Liu, and Maya Sankar (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2403.12919.lean` and `Papers/arxiv-2403.12919/**/*.lean`) and accompanying `README.md` is a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (and any formalization discrepancies recorded in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Highlights & Formalized Scope

This formalization covers all definitions, auxiliary claims, lemmas, and main theorems across Sections 1–4 of `arXiv:2403.12919v1`, including:

- **Reduction to weighted graphs (`thm:reduction-to-R`, `RamseyTuran.ramseyTuranDensity_eq_weightedTuranDensity`)**: $\varrho_s(K_t) = \pi_s(\mathcal{K}_t)$ for all $2 \le s < t$, via Szemerédi's regularity lemma and multipartite counting (`ReductionUB.lean`) together with the Bollobás–Erdős sphere graph and Haar-random $SO(h)$-rotated blowups (`BollobasErdos.lean`, `ReductionLB.lean`).
- **Structure of extremal weighted graphs (`thm:weight:main`, `RamseyTuran.exists_extremal_weightedGraph_admitsWeightedPartition` and `RamseyTuran.IsMinOrderExtremal.admitsWeightedPartition`)**: for all $3 \le s \le t - 2$, there exists an extremal $\mathcal{K}_t$-free weighted graph achieving $\pi_s(\mathcal{K}_t)$ and admitting a $(b, a)$-partition with $a + b = t - 1$ (properties `(A1)`–`(A5)`), and every minimum-order extremal weighted graph satisfies `(A1)`–`(A5)`.
- **Main structure theorem (`main 1`, `RamseyTuran.exists_extremalFamily_admitsGraphPartition`)**: for all $3 \le s \le t - 2$, there exists an asymptotic extremal graph family for $\varrho_s(K_t)$ admitting a $(b, a)$-partition with $1 \le a \le b$ and $a + b = t - 1$.
- **Resolution of the BLS conjecture (`main 2`, `RamseyTuran.blsConjecture_main` and `RamseyTuran.blsWeightedConjecture_main`)**: the Balogh–Liu–Sharifzadeh conjecture (`RamseyTuran.BLSConjecture`) fails for all sufficiently large $s$ (explicitly $s \ge 282$) and $2s \le t \le 2.08s$ (as well as the smallest counterexamples $(s, t) \in \{(5, 10), (5, 11)\}$ in `not_blsConjecture_5_10` and `not_blsConjecture_5_11`), and holds whenever $3 \le s \le t - 2$ and $t > s^2(s - 1)/2 + s$, $t = s + 2$, $s = 3$, or $s = 4$.

## Supporting Library Foundations

This formalization builds directly on reusable library modules in `Mathlib`, `TauCeti`, and `PaperLib`:

- [`PaperLib/Analysis/Convex/Maclaurin.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Convex/Maclaurin.lean): elementary symmetric sums `esymmSum`, coordinate averaging, and Maclaurin's inequality with strict equality characterization.
- [`PaperLib/Geometry/Sphere/CapMeasure.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Sphere/CapMeasure.lean): quantitative open spherical-cap lower bounds and radial-cone isodiametric upper bounds for `uniformSphereMeasure` on $\mathbb{S}^{h-1} \subset \mathbb{R}^h$, plus atomlessness/distinctness for i.i.d. uniform sphere points.
- `Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma` (Szemerédi regularity), `Mathlib.Combinatorics.SimpleGraph.Extremal.Turan`, `PaperLib.Combinatorics.Regularity.PartiteCounting`, `TauCeti.Probability.Distributions.Uniform.Sphere.{Basic,Coordinate}`, `TauCeti.MeasureTheory.Measure.Lebesgue.Isodiametric`, `PaperLib.Geometry.Sphere.Covering`, and `PaperLib.MeasureTheory.Group.SpecialOrthogonal`.

## Module Architecture (`Papers/arxiv-2403.12919/`)

| Module | Source Coverage |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2403_12919/Defs.lean) | $\mathrm{RT}(n, K_s, K_t, \ell)$, $\varrho_s(K_t)$, `WeightedGraph`, $d_H(R)$, $\mathcal{K}_t$-freeness, $\pi_s(\mathcal{K}_t)$, `(A1)`–`(A5)`, Definition `def:type`, Conjectures `conj` and `conj-wg` |
| [`ReductionUB.lean`](Papers/arxiv_2403_12919/ReductionUB.lean) | Section 2.1: Claim `reduction-UB-claim`, Theorem `reduction-UB`, upper bound $\varrho_s(K_t) \le \pi_s(\mathcal{K}_t)$ |
| [`BollobasErdos.lean`](Papers/arxiv_2403_12919/BollobasErdos.lean) | Section 2.2: Bollobás–Erdős sphere graph $\mathrm{BE}(X, Y)$, Lemma `lem:BE` (1)–(4), $SO(h)$-rotation laws, deterministic blowup properties |
| [`ReductionLB.lean`](Papers/arxiv_2403_12919/ReductionLB.lean) | Section 2.2: Theorem `reduction-LB`, structural partitioned blowup theorem, lower bound $\pi_s(\mathcal{K}_t) \le \varrho_s(K_t)$ |
| [`WeightedBasic.lean`](Papers/arxiv_2403_12919/WeightedBasic.lean) | Section 3 (intro, 3.1, 3.2): restricted densities, Lemma `maclaurin` (via `Maclaurin.lean`), compactness/contraction, minimum-order extremal existence, `(A1)` and `(A2)` ($a + b = t - 1$) |
| [`WeightedTwoPart.lean`](Papers/arxiv_2403_12919/WeightedTwoPart.lean) | Section 3.3: $R(p, P; q, Q)$, Lemmas `P3-1`, `P3-2a`, `P3-2` (Claim `clm:pq`, amended Claim `clm:NmrR` + disproof), and `P3-3` |
| [`WeightedStructure.lean`](Papers/arxiv_2403_12919/WeightedStructure.lean) | Sections 3.4–3.5 & Theorem `thm:weight:main`: `(A3)`–`(A4)` for all $a$, `(A5)`, full characterization of minimum-order extremal weighted graphs |
| [`EventualPeriodicity.lean`](Papers/arxiv_2403_12919/EventualPeriodicity.lean) | Section 4.1: strict concavity of $f(x) = \prod_{i=1}^{s-1}(1 - i/x)$, Lemma 4.1(1) (odd $t > s^2(s-1)/2$) and Lemma 4.1(2) (even $t > s^2(s-1)/2 + s$) |
| [`SmallCases.lean`](Papers/arxiv_2403_12919/SmallCases.lean) | Section 4.2: algebraic/structural core of Lemmas 4.2–4.4 ($t = s + 2$, $s = 3$ for $t \ge 6$, $s = 4$ for $t \ge 7$) |
| [`Counterexamples.lean`](Papers/arxiv_2403_12919/Counterexamples.lean) | Section 4.3: graph-to-weighted partition bridge, concrete counterexamples $(5, 10)$ & $(5, 11)$, asymptotic counterexamples ($s \ge 282$, $2s \le t \le 2.08s$) |
| [`Main.lean`](Papers/arxiv_2403_12919/Main.lean) | Assembly of Theorem `thm:reduction-to-R`, diagonalized extremal family bridge, Theorem `main 1`, unconditional Lemmas 4.2–4.4, Theorem `main 2` |
| [`../arxiv-2403.12919.lean`](Papers/arxiv_2403_12919/) | Umbrella module re-exporting all 11 paper modules |

## Verification

All modules compile with `warningAsError = true` and `0` `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
