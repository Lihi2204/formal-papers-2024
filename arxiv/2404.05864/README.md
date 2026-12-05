# `arxiv-2404.05864` — Near-Tight Bounds for 3-Query Locally Correctable Binary Linear Codes via Rainbow Cycles

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of:

> Omar Alrabiah and Venkatesan Guruswami, *Near-Tight Bounds for 3-Query Locally Correctable Binary Linear Codes via Rainbow Cycles*, `arXiv:2404.05864` (`3-lcc.tex`).

## Formalization Notes

Boundary repairs and formalization conventions identified during the Lean 4 formalization of
*Near-Tight Bounds for 3-Query Locally Correctable Binary Linear Codes via Rainbow Cycles* by Omar
Alrabiah and Venkatesan Guruswami (`3-lcc.tex`).

---

### 1. Colored vs Uncolored Hyperedge Union in Definition 4.1 and Proposition 4.1

1. **Source location**:
   - `3-lcc.tex`, lines 419–422 (Definition 4.1) and lines 426–429 (Proposition 4.1).
2. **Mathematical issue and counterexample**:
   - Both statements write *"there exists a nonempty collection of hyperedges
     $\mathcal{E} \subseteq \bigcup_{i=1}^k \mathcal{H}_i$ such that
     $\bigoplus_{E \in \mathcal{E}} E = \varnothing$ and $|\mathcal{E} \cap \mathcal{H}_i| \le 1$
     for all $i \in [k]$"* (resp. *$|\mathcal{E} \cap \mathcal{H}_i|$ is odd for some $i \in [k]$*).
   - If $\bigcup_{i=1}^k \mathcal{H}_i$ is interpreted literally as an **uncolored set union** of
     subsets of $[n]$, repeated hyperedges shared across distinct matchings
     $\mathcal{H}_i = \mathcal{H}_j$ collapse to a single element. Take $n = 2$, $r = 2$,
     $\delta = 1/2$, and $k$ identical $2$-uniform matchings
     $\mathcal{H}_1 = \dots = \mathcal{H}_k = \{\{1, 2\}\}$ on $[2]$. Every matching has size
     $1 \ge (1/2) \cdot 2$, yet the uncolored union $\bigcup_{i=1}^k \mathcal{H}_i = \{\{1, 2\}\}$
     has only one nonempty subset $\mathcal{E} = \{\{1, 2\}\}$, whose symmetric difference is
     $\{1, 2\} \neq \varnothing$. Thus no finite threshold $k_{\mathrm{rainbow}}^{(2)}(1/2, 2)$ or
     $k_{\mathrm{odd}}^{(2)}(1/2, 2)$ would exist.
   - As confirmed by Footnote 5 (line 441, properly edge-colored hypergraphs where shared hyperedges
     carry their matching's color $i \in [k]$, which for $r = 2$ yields a rainbow $2$-cycle of
     parallel edges as noted on line 329) and lines 478–481 (indexing chosen hyperedges by
     distinct colors $i_1, \dots, i_m \in [k]$), the intended object is a **color-indexed**
     selection from the disjoint union $\bigsqcup_{i=1}^k \mathcal{H}_i$.
3. **Compiling Lean counterexample**:
   - `TauCeti.exists_counterexample_uncolored_rainbow_ldc` in
     `Papers/arxiv_2404_05864/RainbowLDC.lean`: proves that for every $k \in \mathbb{N}$, the
     constant family of $2$-uniform matchings $H_i = \{\{0, 1\}\}$ on `Fin 2` satisfies
     `(H i).IsEdgeMatching` and `(1 / 2) * 2 ≤ (H i).edges.card`, admits a colored rainbow even
     cover whenever $2 \le k$, and yet admits **no** nonempty subset $\mathcal{E}$ of the uncolored
     union $\bigcup_i (H_i).\mathrm{edges}$ folding under `symmDiff` to $\varnothing$.
4. **Sharp amended statements**:
   - `TauCeti.HasRainbowEvenCover` (`S : Finset κ` nonempty and `E : κ → Finset V` with
     `E i ∈ (H i).edges` for `i ∈ S` and `S.fold symmDiff ∅ E = ∅`), `TauCeti.IsRainbowLDCBound`,
     and `TauCeti.rainbowLDCThreshold` in `Papers/arxiv_2404_05864/RainbowLDC.lean`, shown always
     finite (`TauCeti.rainbowLDCThreshold_le_succ : rainbowLDCThreshold r δ n ≤ n + 1`).
   - `TauCeti.HasOddEvenCover` (`F : κ → Finset (Finset V)` with `F i ⊆ (H i).edges`, some
     `Odd (F i₀).card`, and iterated symmetric difference `∅`), `TauCeti.IsOddLDCBound`,
     `TauCeti.oddCoverThreshold`, `TauCeti.oddCoverThreshold_le_rainbowLDCThreshold`,
     `Matrix.IsLocallyDecodable.card_lt_oddCoverThreshold`, and
     `Matrix.IsLocallyDecodable.card_lt_rainbowLDCThreshold` in
     `Papers/arxiv_2404_05864/RainbowLDC.lean`.

---

### 2. Unguarded $\log \log n$ at Boundary $n \le 2$ in Theorem 2.1 and the $r = 2$ Rainbow LDC Upper Bound

1. **Source location**:
   - `3-lcc.tex`, lines 328–334 (Theorem 2.1)
     and line 443 (inline $r = 2$ rainbow LDC threshold upper bound).
2. **Mathematical issue and counterexample**:
   - Theorem 2.1 quantifies over $n \ge 2$ (*"Let $G$ be a properly edge-colored graph on $n \ge 2$
     vertices with at least $c_0 n \log n \log \log n$ edges. Then $G$ contains a rainbow cycle"*),
     and line 443 writes $k_{\mathrm{rainbow}}^{(2)}(\delta, n) \le O(\delta^{-1} \log n \log \log n)$.
   - At $n = 2$, $0 < \log 2 < 1$, so $\log \log 2 < 0$. Consequently, for every positive constant
     $c_0 > 0$ (resp. $C_0 > 0$) and $\delta \in (0, 1)$:
     - $c_0 \cdot 2 \log 2 \log \log 2 < 0 = |E(\bot)|$, so the edgeless simple graph $\bot$ on
       `Fin 2` vacuously satisfies proper edge-coloring and the edge-count threshold while
       containing no cycle (no simple graph on $\le 2$ vertices has a cycle);
     - $C_0 \delta^{-1} \log 2 \log \log 2 < 0 < 1 \le k_{\mathrm{rainbow}}^{(2)}(\delta, 2)$, so
       $(n, \delta) = (2, 1/2)$ violates $k_{\mathrm{rainbow}}^{(2)}(\delta, n) \le
       C_0 \delta^{-1} \log n \log \log n$ (and at $n = 1$, $\log 1 = 0$ likewise gives
       $0 < 1 = k_{\mathrm{rainbow}}^{(2)}(\delta, 1)$).
3. **Compiling Lean counterexamples**:
   - `SimpleGraph.abszz_bound_neg_at_two`, `SimpleGraph.not_hasRainbowCycle_of_card_le_two`,
     `SimpleGraph.not_hasRainbowCycle_bot_fin_two`, and
     `SimpleGraph.exists_counterexample_abszz_at_two` in
     `PaperLib/Combinatorics/EdgeColoring/RainbowCycle.lean`.
   - `TauCeti.not_rainbowLDCThreshold_two_le_at_two` and
     `TauCeti.exists_counterexample_rainbowLDCThreshold_two_at_two` in
     `Papers/arxiv_2404_05864/RainbowLDC.lean`.
4. **Sharp amended theorems**:
   - `SimpleGraph.exists_abszz_rainbowCycle_constant`, `SimpleGraph.exists_abszz_hasRainbowCycle`,
     `Graph.exists_abszz_hasRainbowCycle`, and `SimpleGraph.exists_abszz_rainbow_even_cover`
     (`3 ≤ n`) in `PaperLib/Combinatorics/EdgeColoring/RainbowCyclePillar.lean`, together with
     `Graph.hasRainbowCycle_of_not_simple` for loopless multigraphs with parallel edges at $n \ge 2$
     in `PaperLib/Combinatorics/EdgeColoring/RainbowCycle.lean`.
   - `TauCeti.exists_rainbowLDCThreshold_two_le` (`3 ≤ n`) in
     `Papers/arxiv_2404_05864/RainbowLDC.lean`.
   - Note that Theorems 1.1 and 1.2 (`TauCeti.LinearCode.exists_three_lcc_finrank_le` and
     `TauCeti.LinearCode.exists_three_lcc_coveringRadius_dual_le`) require **no** extra $n \ge 3$
     hypothesis: any binary linear $(3, \delta)$-LCC on a nonempty coordinate set with $\delta > 0$
     automatically satisfies $n \ge 3$ (`3 * δ ≤ 1` with nonempty $3$-uniform query matchings).

---

### 3. Unguarded $\log n$ at Boundary $n = 1$ in Proposition 4.3

1. **Source location**:
   - `3-lcc.tex`, lines 447–450 (Proposition 4.3).
2. **Mathematical issue and counterexample**:
   - Proposition 4.3 states: *"For any even $r \ge 4$ and $\delta \in (0, 1)$, we have
     $k_{\mathrm{rainbow}}^{(r)}(\delta, n) \le O(\delta^{-1} n^{1 - 2/r} \log^2 n)$."*
   - In non-asymptotic universal form over positive block lengths $n \in \mathbb{Z}_+$, at $n = 1$
     there are zero $r$-element subsets of $[1]$ for $r \ge 4$, so $k = 0$ fails (`Fin 0` vacuously
     satisfies the matching hypotheses but has no nonempty color subset) while $k = 1$ holds
     vacuously (no $r$-uniform hypergraph on $[1]$ has $\ge \delta \cdot 1 > 0$ hyperedges). Hence
     $k_{\mathrm{rainbow}}^{(r)}(\delta, 1) = 1$, whereas $\log 1 = 0$ makes
     $C \delta^{-1} 1^{1 - 2/r} (\log 1)^2 = 0 < 1$ for every constant $C \in \mathbb{R}$.
3. **Compiling Lean counterexamples**:
   - `TauCeti.rainbowLDCThreshold_eq_one_of_lt`, `TauCeti.not_rainbowLDCThreshold_le_log_sq_one`,
     and `TauCeti.exists_counterexample_even_rainbow_ubs_one` in
     `Papers/arxiv_2404_05864/HigherQueryLCC.lean`.
4. **Sharp amended theorems**:
   - `TauCeti.exists_rainbowLDCThreshold_even_le` in `Papers/arxiv_2404_05864/HigherQueryLCC.lean`
     proves the exact $(\log n)^2$ bound for all $n \ge 2$, even $r \ge 4$, and $\delta \in (0, 1)$.
   - `TauCeti.exists_rainbowLDCThreshold_even_le_max` in
     `Papers/arxiv_2404_05864/HigherQueryLCC.lean` proves the unconditional bound for all $n \ge 1$
     with $\max(1, \log n)^2$.
   - Note that Theorem 1.3 (`TauCeti.LinearCode.exists_odd_lcc_finrank_le`) requires **no** extra
     $n \ge 2$ or $\delta < 1$ hypothesis: any binary linear $(r, \delta)$-LCC on a nonempty
     coordinate set with $r \ge 5$ and $\delta > 0$ automatically satisfies $n \ge r \ge 5$ and
     $r \delta \le 1$.

---

### 4. Unguarded $\log k$ at Boundary $k = 1$ in Theorem A.2 (First Bullet)

1. **Source location**:
   - `3-lcc.tex`, lines 584–591 (Theorem A.2, first bullet).
2. **Mathematical issue and counterexample**:
   - The first bullet of Theorem A.2 asserts that for a $(2, \delta)$-LDC matrix
     $M \in \mathbb{F}_q^{n \times k}$ and every $x \in \mathbb{F}_q^k$, there exists
     $I \subseteq [n]$ with $|I| \le c q \delta^{-1} \log k$ such that $x$ lies in the
     $\mathbb{F}_q$-span of $\{v_i\}_{i \in I}$.
   - When $k = 1$, $\log k = \log 1 = 0$, forcing $|I| \le 0$ ($I = \varnothing$) for every constant
     $c \in \mathbb{R}$, whose span is $\{0\}$ and therefore misses every nonzero message vector
     $x \in \mathbb{F}_q^1 \setminus \{0\}$. Concretely, over $\mathbb{F}_2$ at block length $n = 2$
     and message length $k = 1$, the matrix $M = \begin{bmatrix} 1 \\ 0 \end{bmatrix} \in
     \mathbb{F}_2^{2 \times 1}$ is $(2, 1/2)$-locally decodable via the $2$-matching
     $\mathcal{H}_1 = \{\{0, 1\}\}$ ($v_0 + v_1 = 1 + 0 = 1 = e_1$), yet no subset $I \subseteq [2]$
     of size $\le c \cdot 2 \cdot (1/2)^{-1} \cdot \log 1 = 0$ spans $x = (1)$.
3. **Compiling Lean counterexample**:
   - `Matrix.exists_counterexample_compression_two_ldc_card_one` in
     `Papers/arxiv_2404_05864/TwoQueryLDC.lean`: exhibits an explicit $(2, 1/2)$-locally decodable
     column generator matrix $M : \mathrm{Matrix}\ (\mathrm{Fin}\ 2)\ (\mathrm{Fin}\ 1)\ (\mathrm{ZMod}\ 2)$
     (`M 0 0 = 1`, `M 1 0 = 0`) and nonzero message vector `x = fun _ ↦ 1` such that for every
     $c \in \mathbb{R}$, no `I : Finset (Fin 2)` with
     `(I.card : ℝ) ≤ c * 2 * (1 / 2)⁻¹ * Real.log 1` contains `x` in
     `Submodule.span (ZMod 2) (M '' I)`.
4. **Sharp amended theorem**:
   - `Matrix.exists_compression_two_ldc` in `Papers/arxiv_2404_05864/TwoQueryLDC.lean` proves all
     three sharp conclusions simultaneously with a single universal constant $c > 0$:
     1. Under `2 ≤ Fintype.card ρ`, exact span compression with
        `I.card ≤ c * |F| * δ⁻¹ * Real.log |ρ|`.
     2. Unconditionally for all finite `ρ`, exact span compression with
        `I.card ≤ c * |F| * δ⁻¹ * max 1 (Real.log |ρ|)`.
     3. Unconditionally for all finite `ρ`, the second bullet of Theorem A.2 (`J.card ≤ c * |F| * δ⁻¹`
        and `hammingDist x y ≤ |ρ| / 4` for `y ∈ Submodule.span F (M '' J)`), from which Theorem A.3
        (`Matrix.exists_two_ldc_qaryEntropy_bound`,
        `Matrix.exists_two_ldc_dim_le_log`, and `TauCeti.LinearCode.exists_two_ldc_finrank_le_log`)
        follows unconditionally for all message dimensions.

---

### Minor Typographical Notes (No Hypothesis Repair Required)

* **Variable typo and decoder quantifier order in Definition 2.1 (`3-lcc.tex`, line 302)**:
  Definition 2.1 writes *"for any received codeword $y \in \mathbb{F}_2^n$ ... there exists a
  randomized algorithm $\mathcal{D}^y$ ... if there exists a codeword $c \in C$ satisfying
  $d(x, c) \le \delta n$, then $\mathcal{D}^y(i)$ outputs $c_i$ with probability at least $2/3$"*,
  writing $d(x, c)$ in place of $d(y, c)$ and placing $\exists \mathcal{D}^y$ after $\forall y$
  in prose, whereas a local decoder is a single randomized oracle algorithm $\mathcal{D}$ given
  query access to any $y \in \mathbb{F}_2^n$ ($\exists \mathcal{D}, \forall y$, matching Section 1
  line 98). `TauCeti.LinearCode.IsOracleLocallyCorrectable` in `Papers/arxiv_2404_05864/Defs.lean`
  formalizes a uniform randomized query-tree family
  `D : ι → PMF (LocalQueryTree ι (ZMod 2) (ZMod 2) r)` evaluated against arbitrary received words
  `y : ι → ZMod 2` satisfying `(hammingDist y c : ℝ) ≤ δ * Fintype.card ι`.

## Source & Attribution

- **Title**: *Near-Tight Bounds for 3-Query Locally Correctable Binary Linear Codes via Rainbow Cycles*
- **Author(s)**: Omar Alrabiah, Venkatesan Guruswami
- **Copyright**: Copyright © 2024 Omar Alrabiah, Venkatesan Guruswami (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.05864 (`arXiv:2404.05864v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

### Reusable Rainbow Cycle Infrastructure (`PaperLib.Combinatorics.EdgeColoring`)

* `PaperLib/Combinatorics/EdgeColoring/RainbowCycle.lean`:
  Theory (under standard Lean axioms) of rainbow cycles in properly edge-colored simple graphs (`SimpleGraph.HasRainbowCycle`) and loopless multigraphs (`Graph.Walk.IsRainbow`, `Graph.HasRainbowCycle`), non-nil closed walk shortcutting (`SimpleGraph.hasRainbowCycle_iff_exists_closed_not_nil`, `Graph.hasRainbowCycle_iff_exists_closed_not_nil`), symmetric-difference endpoint cancellation (`Graph.Walk.foldr_symmDiff_edgeEnds_closed`), standard Lean axioms $K_3$ base case, hypothesis-sharpness counterexamples ($n \le 2$, monochromatic $K_n$, and the $\frac{1}{2} N \log_2 N$-edge Boolean hypercube direction coloring), and parallel-edge / simple-multigraph bridges.
* `PaperLib/Combinatorics/EdgeColoring/RainbowCyclePillar.lean`:
  Canonical monomorphic `SimpleGraph.exists_abszz_rainbowCycle_constant` for Alon–Bucić–Sauermann–Zakharov–Zamir (*Proc. London Math. Soc.* (3) 130 (2025), e70010, Theorem 1.1) and universe-polymorphic consequences `SimpleGraph.exists_abszz_hasRainbowCycle`, `Graph.exists_abszz_hasRainbowCycle`, and `SimpleGraph.exists_abszz_rainbow_even_cover`.

### Paper Formalization (`Papers/arxiv_2404_05864.lean`)

* `Papers/arxiv_2404_05864/Defs.lean`:
  Column generator matrices (`TauCeti.LinearCode.IsColumnGeneratorMatrix`) and the dual covering-radius bridge (`coveringRadius_euclideanDual_le_of_forall_sum_rows`); multiset odd-multiplicity support (`Multiset.oddSupport`) and $\mathbb{F}_2$ symmetric-difference parity sums; adaptive query trees (`TauCeti.LocalQueryTree`) and local-decoder LCCs (`TauCeti.LinearCode.IsOracleLocallyCorrectable`); combinatorial binary linear LCCs (`Matrix.IsLocallyCorrectableMatrix`, `TauCeti.LinearCode.IsLocallyCorrectable`), basis invariance, and the combinatorial-to-oracle decoder bridge; normal-form linear LDCs over general fields (`Matrix.IsLocallyDecodable`) and basis dependence; `[Nontrivial]` `[8, 4]` Reed–Muller `(3, 1 / 8)`-LCC witnesses (`affineRM3Code`).
* `Papers/arxiv_2404_05864/ThreeQueryLCC.lean`:
  Section 3 shift representation lemma (`Matrix.shiftSet`, `Matrix.exists_shift_representation_three_lcc`), iterative row-sum compression (`Matrix.exists_three_lcc_sum_compression`, `TauCeti.LinearCode.exists_three_lcc_row_sum_bound`), dual covering-radius upper bound (`TauCeti.LinearCode.exists_three_lcc_coveringRadius_dual_le`), main dimension upper bound $k \le O(\delta^{-2} \log^2 n \log \log n)$ (`TauCeti.LinearCode.exists_three_lcc_finrank_le`), and joint-hypothesis witnesses on `affineRM3Code`.
* `Papers/arxiv_2404_05864/RainbowLDC.lean`:
  Colored rainbow even covers and rainbow LDC thresholds (`TauCeti.HasRainbowEvenCover`, `TauCeti.IsRainbowLDCBound`, `TauCeti.rainbowLDCThreshold`), odd-even covers and binary linear LDC dimension bounds (`TauCeti.HasOddEvenCover`, `TauCeti.oddCoverThreshold`, `Matrix.IsLocallyDecodable.card_lt_oddCoverThreshold`, `Matrix.IsLocallyDecodable.card_lt_rainbowLDCThreshold`), $2$-query hypercube lower bound (`TauCeti.lt_rainbowLDCThreshold_two_hypercube`), ABSZZ upper bound (`TauCeti.exists_rainbowLDCThreshold_two_le`), $n = 2$ boundary counterexamples (`TauCeti.not_rainbowLDCThreshold_two_le_at_two`, `TauCeti.exists_counterexample_rainbowLDCThreshold_two_at_two`), and the general $r$-LCC to $(r - 1)$-rainbow-LDC reduction (`TauCeti.LinearCode.exists_lcc_finrank_le_rainbowLDCThreshold`).
* `Papers/arxiv_2404_05864/HigherQueryLCC.lean`:
  Kerenidis–de Wolf direct-sum deletion reduction for even $r \ge 4$ (`TauCeti.exists_rainbowLDCThreshold_even_le`, `TauCeti.exists_rainbowLDCThreshold_even_le_max`), the odd-$r \ge 5$ binary linear LCC dimension upper bound $k \le O(\delta^{-2} n^{1 - 2/(r-1)} \log^3 n)$ (`TauCeti.LinearCode.exists_odd_lcc_finrank_le`), and `[Nontrivial]` `[16, 5]` `(5, 1 / 16)`-LCC Reed–Muller witnesses (`affineRM4Code`, `exists_affineRM4Code_finrank_le`).
* `Papers/arxiv_2404_05864/TwoQueryLDC.lean`:
  Appendix A path-coupling weight contraction lemma (`Matrix.IsLocallyDecodable.exists_hammingNorm_add_le`), iterative span compression and $k/4$ Hamming-ball covering (`Matrix.exists_compression_two_ldc`), and the standard Lean axioms $q$-ary entropy exponential lower bound $k \le O_{q, \delta}(\log n)$ for linear $2$-LDCs over arbitrary finite fields (`Matrix.exists_two_ldc_qaryEntropy_bound`, `Matrix.exists_two_ldc_dim_le_log`, `TauCeti.LinearCode.exists_two_ldc_finrank_le_log`).

## Source Correspondence Summary

| Source Item (`3-lcc.tex`) | Primary Lean Declarations | Module |
|:--- |:--- |:--- |
| Theorem 1.1 | `TauCeti.LinearCode.exists_three_lcc_finrank_le` | `ThreeQueryLCC.lean` |
| Theorem 1.2 | `TauCeti.LinearCode.exists_three_lcc_row_sum_bound`, `TauCeti.LinearCode.exists_three_lcc_coveringRadius_dual_le` | `ThreeQueryLCC.lean` |
| Theorem 1.3 | `TauCeti.LinearCode.exists_odd_lcc_finrank_le` | `HigherQueryLCC.lean` |
| Definition 2.1 | `TauCeti.LocalQueryTree`, `TauCeti.LinearCode.IsOracleLocallyCorrectable` | `Defs.lean` |
| Definition 2.2 & Remark 2.1 | `Matrix.IsLocallyCorrectableMatrix`, `TauCeti.LinearCode.IsLocallyCorrectable`, `isLocallyCorrectable_iff_forall_isColumnGeneratorMatrix`, `IsLocallyCorrectable.isOracleLocallyCorrectable` | `Defs.lean` |
| Definition 2.3 & Theorem 2.1 | `SimpleGraph.HasRainbowCycle`, `Graph.HasRainbowCycle`, `SimpleGraph.exists_abszz_rainbowCycle_constant`, `SimpleGraph.exists_abszz_rainbow_even_cover` | `PaperLib/Combinatorics/EdgeColoring/` |
| Theorem 3.1 | `Matrix.exists_three_lcc_sum_compression` | `ThreeQueryLCC.lean` |
| Lemma 3.2 | `Matrix.shiftSet`, `Matrix.exists_shift_representation_three_lcc` | `ThreeQueryLCC.lean` |
| Definition 4.1 | `TauCeti.HasRainbowEvenCover`, `TauCeti.IsRainbowLDCBound`, `TauCeti.rainbowLDCThreshold` | `RainbowLDC.lean` |
| Proposition 4.1 | `TauCeti.HasOddEvenCover`, `TauCeti.oddCoverThreshold`, `Matrix.IsLocallyDecodable.card_lt_oddCoverThreshold`, `Matrix.IsLocallyDecodable.card_lt_rainbowLDCThreshold` | `RainbowLDC.lean` |
| Theorem 4.2 | `TauCeti.LinearCode.exists_lcc_finrank_le_rainbowLDCThreshold` | `RainbowLDC.lean` |
| Proposition 4.3 | `TauCeti.exists_rainbowLDCThreshold_even_le`, `TauCeti.exists_rainbowLDCThreshold_even_le_max` | `HigherQueryLCC.lean` |
| Definition A.1 & Remark A.1 | `Matrix.IsLocallyDecodable`, `Matrix.exists_same_code_isLocallyDecodable_and_not_isLocallyDecodable` | `Defs.lean` |
| Lemma A.1 | `Matrix.IsLocallyDecodable.exists_hammingNorm_add_le` | `TwoQueryLDC.lean` |
| Theorem A.2 | `Matrix.exists_compression_two_ldc` | `TwoQueryLDC.lean` |
| Theorem A.3 | `Matrix.exists_two_ldc_qaryEntropy_bound`, `Matrix.exists_two_ldc_dim_le_log`, `TauCeti.LinearCode.exists_two_ldc_finrank_le_log` | `TwoQueryLDC.lean` |
