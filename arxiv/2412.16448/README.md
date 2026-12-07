# Lower Bounds for the Universal TSP on the Plane (`arXiv:2412.16448v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Cosmas Kravaris, *"Lower bounds for the universal TSP on the plane"* (`arXiv:2412.16448v2`), establishing the $\Omega(\sqrt{\log n / \log \log n})$ lower bound for the competitive ratio of any linear order on the Euclidean unit square $[0, 1]^2$.

## Formalization Notes

The notes below record statement refinements, constant adjustments, and formalization conventions identified while formalizing Cosmas Kravaris, *"Lower bounds for the universal TSP on the plane"* (`main.tex`, `arXiv:2412.16448v2`, published in *Discrete & Computational Geometry* (2026), DOI `10.1007/s00454-026-00850-w`).

### 1. Spiral Chain Length Inside `[0, 1]^2` (`main.tex`, Section 3, Lemma 3.1, lines 319–377)

- **Source statement**: Lemma 3.1 states that if $[0, 1]^2$ contains no backtrack of length $l$ and width $w$ ($l \leq 0.01 M^{-4}$, $4 \mid M$), there exists a chain $p_1 > p_2 > \dots > p_{M^2}$ in $[0, 1]^2$ satisfying $d(p_i, (\frac{1}{2}, \frac{1}{2})) \geq \frac{1}{4}\sec(\frac{2\pi}{M})^{i-1} - 2il$, while at the end of the proof (`main.tex`, lines 370–373) the text remarks that $p_i$ remains inside $[0, 1]^2$ so long as $\frac{1}{4}\sec(\frac{2\pi}{M})^i < \frac{1}{2} - 2il$ and concludes *"we can take $i \asymp M^2$."*
- **Note**: The inradius of $[0, 1]^2$ around $(\frac{1}{2}, \frac{1}{2})$ is $\frac{1}{2}$ (minimum distance to $\partial[0, 1]^2$, where axis-aligned rays exit), while the circumradius (maximum distance inside $[0, 1]^2$ from $(\frac{1}{2}, \frac{1}{2})$, reached at the corners) is $\frac{\sqrt{2}}{2}$. Thus points at radius $> \frac{\sqrt{2}}{2}$ (i.e. $i \gtrsim \frac{3\ln 2}{4\pi^2} M^2$, and in particular the literal upper index $i = M^2$, where $\lim_{M \to \infty} \frac{1}{4}\sec(\frac{2\pi}{M})^{M^2} = \frac{1}{4} e^{2\pi^2} > 9.3 \times 10^7$) necessarily lie outside $[0, 1]^2$, and already for $i \geq \lceil \frac{\ln 2}{2\pi^2} M^2 \rceil$ points along axis-aligned rays exit $[0, 1]^2$.
- **Counterexample**: `Papers.arxiv_2412_16448.spiral_radius_exceeds_half_at_sq` in [`Papers/arxiv_2412_16448/MainTheorem.lean`](Papers/arxiv_2412_16448/MainTheorem.lean) proves that for every $M > 180^2$,
  $$\frac{1}{4}\left(\cos\frac{2\pi}{M}\right)^{-M^2} > 1,$$
  exceeding $1$ (and hence both the circumradius $\frac{\sqrt{2}}{2}$, the maximum distance from $(\frac{1}{2}, \frac{1}{2})$ inside $[0, 1]^2$, and the inradius $\frac{1}{2}$).
- **Formalization**: Truncating the spiral chain at $K = \lfloor M^2 / 50 \rfloor$ (`spiralChainLength M := M ^ 2 / 50`) with the explicit threshold $M > 180^2$ ensures $\frac{1}{4}\sec(\frac{2\pi}{M})^i \leq \frac{1}{4}e^{1/2} < 0.42 < \frac{1}{2} - 2il$ for all $0 \leq i < K$, keeping all chain points and backtrack rectangles inside $[0, 1]^2$ while preserving the $K \asymp M^2$ asymptotic scaling required in Sections 4 and 5 (`Papers.arxiv_2412_16448.spiral_chain_exists` in [`Papers/arxiv_2412_16448/SpiralChain.lean`](Papers/arxiv_2412_16448/SpiralChain.lean)).

### 2. Order-Gap Linear Branch for Path TSP (`main.tex`, Section 2, Theorem 2.2, lines 235–240)

- **Source statement**: Section 1 (`main.tex`, lines 83–88) defines $\mathrm{cost}_{\leq}(S)$ and $tsp(S)$ as path lengths over $n - 1$ edges, whereas Section 2 (Theorem 2.2, lines 235–240) states the Erschler–Mitrofanov dichotomy as *"either $\rho_n(\mathcal{M}, \leq) \lesssim \log n$ for all $n \in \mathbb{N}$ or else $\rho_n(\mathcal{M}, \leq) = n$ for all $n \in \mathbb{N}$."*
- **Note**: For closed-tour order cost divided by open-path TSP (or MST), the worst-case competitive ratio reaches $n$ (while for closed-tour order cost vs. closed-tour TSP it is bounded by $n / 2$); whereas for open-path TSP ($n - 1$ edges), the triangle inequality implies that every edge of the ordered path has length at most $tsp(S)$, so $\rho_n([0, 1]^2, \leq) \leq n - 1 < n$ for all $n \geq 2$.
- **Counterexample**: `Papers.arxiv_2412_16448.orderRatio_le_pred` in [`Papers/arxiv_2412_16448/MainTheorem.lean`](Papers/arxiv_2412_16448/MainTheorem.lean) proves that for every linear order `le` on `UnitSquare` and every $n \geq 2$, `orderRatio UnitSquare n ≤ (n : ℝ) - 1`.
- **Formalization**: `Papers.arxiv_2412_16448.ErschlerMitrofanovOrderGap` in [`Papers/arxiv_2412_16448/Basic.lean`](Papers/arxiv_2412_16448/Basic.lean) states the linear growth alternative as $\exists c > 0,\ \forall n \geq 2,\ c \cdot n \leq \rho_n([0, 1]^2, \leq)$, matching Erschler and Mitrofanov (*Comment. Math. Helv.* **98** (2023), 217–260) for path order ratios, and `Papers.arxiv_2412_16448.erschler_mitrofanov_order_gap` in [`Papers/arxiv_2412_16448/OrderGap.lean`](Papers/arxiv_2412_16448/OrderGap.lean) proves this dichotomy unconditionally on $[0, 1]^2$.

### 3. Adjusted Explicit Constants and Statement Refinements

- **Proposition 2.1 (`caseA_or_caseB`, `caseA_lower_bound`, `caseB_lower_bound`)**:
  - In **Case A**, `caseA_or_caseB` matches `main.tex` Proposition 2.1's hypothesis $180^2 < M \leq 10^{-5} (r / \log r)^{1/9}$ (which already implies $r \geq 16$ and $\log r > 2$ without extra thresholds on $\log r$) together with the divisibility condition $4 \mid M$ required by Lemma 3.1, and uses the slightly looser explicit constants $|S| \leq 2^{r+5}$ (instead of $2^{r+2}$) and ratio constant $10^{-10}$ (instead of $10^{-4}$), which suffice for the asymptotic contradiction establishing Theorem 1.2.
  - In **Case B**, `main.tex` Proposition 2.1 asserts $|S| \lesssim M^{2/3}$ with $\mathrm{cost}_{\leq}(S) / tsp(S) \gtrsim M^{1/3} \gtrsim \sqrt{|S|}$. Both `caseB_lower_bound` ([`Papers/arxiv_2412_16448/ZigZagRatio.lean`](Papers/arxiv_2412_16448/ZigZagRatio.lean)) and `caseA_or_caseB` ([`Papers/arxiv_2412_16448/MainTheorem.lean`](Papers/arxiv_2412_16448/MainTheorem.lean)) construct $S$ with $2 \leq |S| \leq 10 M^{2/3}$ and prove $\mathrm{cost}_{\leq}(S) / tsp(S) \geq \frac{1}{20000} \max(M^{1/3}, \sqrt{|S|})$.
- **Lemma 4.1 (`CycleWalkDichotomy`, `cycle_walk_dichotomy` in [`Papers/arxiv_2412_16448/CycleWalk.lean`](Papers/arxiv_2412_16448/CycleWalk.lean))**:
  - Generalizes the walk length from $M^2$ to any $K \geq \max(M s, 2 s^3)$ so it applies directly to the truncated spiral chain of length $K = \lfloor M^2 / 50 \rfloor$.
  - Uses $s \leq 9 m$ (i.e., $m \geq s / 9$) instead of $m \geq s / 7$ in the second scenario to accommodate the exact count $8 s^2 + 4 \leq 9 s^2$ (for $s \geq 2$, with $s = 1$ handled directly) of vertices in the closed ball of radius $4 s^2 + 1$ (proved from fewer than $3 s^2$ bad indices in `CycleWalk.lean`).
- **Lemma 6.2 (`backtrack_charging`, `backtrack_ratio_of_sigma_gt` in [`Papers/arxiv_2412_16448/BacktrackCharging.lean`](Papers/arxiv_2412_16448/BacktrackCharging.lean))**:
  - Repairs the literal constants in `main.tex` Lemma 6.2 from $2\,\mathrm{cost}_{\leq}(S) + 1$ and $18 / 2^c$ to $288\,\mathrm{cost}_{\leq}(S) + 288$ and $3456 / 2^c$. These constants account for shared boundaries of closed dyadic squares (where a single point can belong to up to $4$ squares at a given scale), the $11 \times 11$ grid neighborhood covering $3Q$, and the exact bound $|Bad_{c\tau}| \leq 12 \cdot 2^{c\tau}$. The resulting competitive-ratio bound in `backtrack_ratio_of_sigma_gt` preserves the $\Omega(l / w)$ scaling needed in Section 7 and Proposition 2.1.

### Formalization Conventions

- **Angular grid divisibility (`main.tex`, Section 3, Lemma 3.1)**: Lines perpendicular to radial rays of angle $\frac{2\pi j}{M}$ belong to the grid $\{\frac{2\pi k}{M} : k \in \mathbb{Z}/M\mathbb{Z}\}$ when $4 \mid M$; this divisibility assumption is carried explicitly in `spiral_chain_exists`, `caseB_lower_bound`, and `caseA_or_caseB`.
- **Backtrack half-width (`main.tex`, Section 2, Definition, lines 253–260)**: `Backtrack` ([`Papers/arxiv_2412_16448/Basic.lean`](Papers/arxiv_2412_16448/Basic.lean)) parameterizes $w$ as the strip **half-width** ($|normalCoord\ \theta\ x - offset| \leq w$ and $|normalCoord\ \theta\ p - offset| < w / 2$), i.e., total strip width $2w$ rather than $w$ (a uniform rescaling $w \mapsto 2w$ of an internal definition, matching the $w$-neighborhood phrasing in `main.tex`, lines 357 and 554).
- **Cycle exit radius (`main.tex`, Section 4, Lemma 4.1)**: Following the proof of Lemma 4.1, the first index $j_\mu > i_\mu$ exiting the closed geodesic ball of radius $s^2$ around $a \in \mathbb{Z}/M\mathbb{Z}$ lies at geodesic distance $s^2 + 1$, i.e., $a_{j_\mu} \in \{a + (s^2 + 1), a - (s^2 + 1)\}$ (rather than $a \pm s^2$ as written in the lemma statement).
- **Line-through-backtrack predicate (`main.tex`, Section 6, line 500)**: `PassesThrough L Q bt` ([`Papers/arxiv_2412_16448/BacktrackCharging.lean`](Papers/arxiv_2412_16448/BacktrackCharging.lean)) is defined via exact grid-angle equality `L.angleIdx = bt.angleIdx` and parallel normal-offset proximity `|L.offset - bt.offset| ≤ (1 / 4) * 2^(-t) * w` (in place of Hausdorff distance $\leq \frac{1}{16} w 2^{-t}$ on $L \cap Q$).
- **Line equation and random-line expectation (`main.tex`, Section 7, lines 623–637)**: The line of direction $(\cos\theta, \sin\theta)$ and signed normal offset $b$ is formalized via its unit normal as $-x\sin\theta + y\cos\theta = b$, and `exists_good_line` ([`Papers/arxiv_2412_16448/RandomLine.lean`](Papers/arxiv_2412_16448/RandomLine.lean)) averages over the $M$ grid angles and $b \in [-3, 3]$ (length $6$), yielding $\Sigma \geq \frac{r w}{12 c M}$ instead of $\frac{r w}{2 c M}$.

## Source & Attribution

- **Title**: *Lower Bounds for the Universal TSP on the Plane*
- **Author(s)**: Cosmas Kravaris
- **Copyright**: Copyright © 2026 Cosmas Kravaris (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.16448v2 (`arXiv:2412.16448v2`); DOI: https://doi.org/10.1007/s00454-026-00850-w; *Discrete & Computational Geometry*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Unconditional results under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)**:
  - All definitions, constructions, and intermediate lemmas in Sections 1–7 (`orderCost`, `tsp`, `orderRatio`, `Backtrack`, `radialRay_perp_sec`, `spiral_chain_exists`, `cycle_walk_dichotomy`, `zigzag_first_scenario`, `zigzag_second_scenario`, `caseB_lower_bound`, `backtrack_tsp_le`, `backtrack_charging`, `backtrack_ratio_of_sigma_gt`, `exists_good_line`, and `caseA_lower_bound`).
  - The Erschler–Mitrofanov (2023) order-gap theorem `erschler_mitrofanov_order_gap` (Theorem 2.2) on $[0, 1]^2$ (`Papers/arxiv_2412_16448/OrderGap.lean`).
  - The combined Case A / Case B dichotomy `caseA_or_caseB` (Proposition 2.1) for every linear order on $[0, 1]^2$ and admissible $(r, M)$.
  - Theorem `exists_frequently_orderRatio_lower_bound`, proving unconditionally that for every linear order $\leq$ on $[0, 1]^2$, there exists $C > 0$ such that for infinitely many $n \in \mathbb{N}$ there is an $n$-point subset $S \subset [0, 1]^2$ with $\mathrm{cost}_{\leq}(S) \geq C \sqrt{\log n / \log \log n}\, tsp(S)$.
  - Theorem `main_theorem` (Theorem 1.2), proving unconditionally that for every linear order $\leq$ on $[0, 1]^2$, there exists $C > 0$ such that for **all** $n \in \mathbb{N}$ there is an $n$-point subset $S \subset [0, 1]^2$ with $\mathrm{cost}_{\leq}(S) \geq C \sqrt{\log n / \log \log n}\, tsp(S)$.
- **Open conjecture stated as a `Prop`**:
  - Conjecture 1.1 of Bertsimas and Grigni (1989) is stated as `BertsimasGrigniConjecture : Prop` in `Papers/arxiv_2412_16448/Basic.lean`.

## Module Organization

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1–2 (Definitions & Backtracks) | [`Papers/arxiv_2412_16448/Basic.lean`](Papers/arxiv_2412_16448/Basic.lean) | `UnitSquare`, `pathCost`, `orderCost`, `tsp`, `orderRatio`, `BertsimasGrigniConjecture`, `ErschlerMitrofanovOrderGap`, `DyadicSquare`, `Backtrack`, `ContainsBacktrack`, `exists_not_containsBacktrack` |
| Section 2 (Order-Gap Theorem, Theorem 2.2) | [`Papers/arxiv_2412_16448/OrderGap.lean`](Papers/arxiv_2412_16448/OrderGap.lean) | `erschler_mitrofanov_order_gap` |
| Section 3 (Spiral Chain, Lemma 3.1) | [`Papers/arxiv_2412_16448/SpiralChain.lean`](Papers/arxiv_2412_16448/SpiralChain.lean) | `centerPoint`, `spiralChainLength`, `radialRay_perp_sec`, `SpiralChainData`, `spiral_chain_exists` |
| Section 4 (Cycle Walk Dichotomy, Lemma 4.1) | [`Papers/arxiv_2412_16448/CycleWalk.lean`](Papers/arxiv_2412_16448/CycleWalk.lean) | `cycleDist`, `cycleDist_triangle`, `CycleWalkDichotomy`, `cycle_walk_dichotomy` |
| Section 5 (Zig-Zag Ratio & Case B) | [`Papers/arxiv_2412_16448/ZigZagRatio.lean`](Papers/arxiv_2412_16448/ZigZagRatio.lean) | `zigzag_first_scenario`, `zigzag_second_scenario`, `caseB_lower_bound` |
| Section 6 (Backtrack Charging, Lemmas 6.1–6.2) | [`Papers/arxiv_2412_16448/BacktrackCharging.lean`](Papers/arxiv_2412_16448/BacktrackCharging.lean) | `OrientedLine`, `PassesThrough`, `BacktrackChoice`, `badSquares`, `backtrackSet`, `badSigma`, `backtrack_tsp_le`, `backtrack_charging`, `backtrack_ratio_of_sigma_gt` |
| Section 7 (Random Line & Parameters) | [`Papers/arxiv_2412_16448/RandomLine.lean`](Papers/arxiv_2412_16448/RandomLine.lean) | `exists_good_line`, `caseA_lower_bound` |
| Section 2 & Theorem 1.2 (Main Bounds) | [`Papers/arxiv_2412_16448/MainTheorem.lean`](Papers/arxiv_2412_16448/MainTheorem.lean) | `caseA_or_caseB`, `exists_frequently_orderRatio_lower_bound`, `main_theorem`, `spiral_radius_exceeds_half_at_sq`, `orderRatio_le_pred`, `exists_backtrackChoice`, `exists_backtrack_ratio_witness` |

See `## Formalization Notes` for statement refinements, adjusted constants, and counterexample proofs.
