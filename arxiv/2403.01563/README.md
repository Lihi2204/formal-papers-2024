# The $k$-Representation Number of the Random Graph (`arXiv:2403.01563v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *The $k$-representation number of the random graph* by Ayush Basu, Vojtěch Rödl, and Marcelo Sales (`arXiv:2403.01563v1`), proving every compiled definition, lemma, proposition, corollary, and Theorem 1.1 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero `sorry`s.

## Source & Attribution

- **Title**: *The $k$-representation number of the random graph*
- **Author(s)**: Ayush Basu, Vojtěch Rödl, Marcelo Sales
- **Copyright**: Copyright © 2024 Ayush Basu, Vojtěch Rödl, Marcelo Sales (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.01563 (`arXiv:2403.01563v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all 43 compiled definitions, facts, claims, lemmas, propositions, corollaries, and Theorem 1.1 across `MainDraft.tex` and `Section1.tex`–`Section8.tex` of `arXiv:2403.01563v1`.
- **Canonical carriers**: Graph-theoretic and probabilistic statements are built on `SimpleGraph`, `SimpleGraph.binomialRandom`, `ProbabilityTheory.erdosRenyiMeasure`, `SimpleGraph.AlmostAll`, `Papers.arxiv_2403_01563.nCliqueCoverNum`, `Real.binEntropy`, `MeasureTheory.Martingale`, multiplicative and hypergeometric Chernoff bounds, and Azuma–Hoeffding.
- **Joint non-vacuity**: `Papers.arxiv_2403_01563.intended_domain_nonvacuity` (`MainTheorem.lean`) witnesses a concrete graph $G$ on `Fin n` in the Theorem 1.1 parameter window simultaneously satisfying `SatisfiesP1 G`, `IsAlphaTGood G α t`, and both bounds of Theorem 1.1.

## Formalization Notes

During formalization of `arXiv:2403.01563v1`, the following source discrepancies were identified, witnessed by compiling Lean theorems under standard Lean axioms, and repaired so that Theorem 1.1 and all downstream results hold cleanly:

1. **Lemma 3.8 (`Section3.tex:89–96`, `arXiv:2403.01563v1`) — missing hypothesis $\varepsilon < 1/2$**:
   - The compiled statement quantifies over *"For every $\epsilon > 0$"* and assumes $G$ is $(k^{-1/2+\epsilon}, c k^{1-2\epsilon}\log n)$-good for $(\log\log n)^{1/\epsilon} \le k \le \log n$. Whenever $\varepsilon \ge 1/2$, we have $\alpha = k^{-1/2+\varepsilon} \ge 1$, so for $t \ge 2$ the target edge count $T = (\frac{1}{2} + \alpha)\binom{t}{2} > \binom{t}{2}$ exceeds the maximum possible edge count of a $t$-vertex graph. Hence $\mathcal{Q}_G^{\alpha,t} = \emptyset$ and (3.1)–(3.3) hold vacuously for every $n$-vertex graph $G$. Taking $G \cong K_{m,m}$ ($n = 2m$) yields $\Phi_k(K_{m,m}) \ge m^2 / k = n^2 / (4k)$ by Cauchy–Schwarz (`Papers.arxiv_2403_01563.kCoverNumber_completeBipartiteGraph_ge`), violating the claimed upper bound $c_2 n^2 / (k^{1-4\varepsilon}\log^2 n)$.
   - **Counterexample**: `Papers.arxiv_2403_01563.lemma3_8_false_of_half_le_eps` (`UpperBoundErrata.lean`) proves under all standing and local hypotheses of Lemma 3.8 that for every $\varepsilon \ge 1/2$, $c_2 > 0$, and $n_1 \in \mathbb{N}$, there exist $n = 2m \ge n_1$, $k$ in the stated range, and $G \cong K_{m,m}$ that is $(k^{-1/2+\varepsilon}, \lfloor c k^{1-2\varepsilon}\log n \rfloor_+)$-good yet has $c_2 n^2 / (k^{1-4\varepsilon}\log^2 n) < \Phi_k(G)$.
   - **Repair**: For $0 < \varepsilon < 1/2$, `Papers.arxiv_2403_01563.lemma3_8_upper_bound` (`UpperBound.lean`) proves Lemma 3.8 via the Section 5 random sampling and alteration argument (`Papers.arxiv_2403_01563.proposition5_1_approximation`), proved across the full standing range $k \le \log n$ (avoiding the display typos $k \le (\log n)^{1/2}$ at `Section5.tex:117,150` and $<$ for $\ge$ at `Section5.tex:99`). For $\varepsilon \ge 1/2$, Theorem 1.1 (`Papers.arxiv_2403_01563.theorem1_1_main`, `theorem1_1_upper_prob_single`, `theorem1_1_upper_whp`) remains unconditionally true by routing through $\alpha = 1/2$: `Papers.arxiv_2403_01563.clique_cover_bound_of_isAlphaTGood_half` and `Papers.arxiv_2403_01563.upper_bound_of_half_le_eps` (`UpperBoundErrata.lean`) construct a $1$-cover of size $O(n^2 \log\log n / \log^2 n)$ from an $(1/2, \lfloor 4c\log n \rfloor_+)$-good graph and add $k - 1$ copies of $V(G)$ (`kCoverNumber_le_kCoverNumber_one_add`).

2. **Proof of Claim 4.8 (`Section4.tex:215–225`, `arXiv:2403.01563v1`) — merged weight $w'_0$ exceeding $1$**:
   - Definition 4.3 (`Section4.tex:125`) requires $0 \le w_i \le 1$ for every pair $(x_i, w_i)$ in a $k$-fractional pseudocover. Merging $A_m \in \mathcal{L}(\mathcal{A})$ with balancing weights $(\beta_i)_{i \in S}$ into a single pair $(x_0, w'_0)$ with $w'_0 := w_m + \sum_{i \in S} \beta_i$ violates $w'_0 \le 1$ whenever $w_m = 1$ and $\sum_{i \in S} \beta_i > 0$.
   - **Witness & repair**: `Papers.arxiv_2403_01563.claim4_8_proof_weight_exceeds_one` (`MainTheorem.lean`) exhibits an explicit $1$-FPC on $n = 3$ with $1 < w_m + \sum_{i \in S} \beta_i$. `Papers.arxiv_2403_01563.claim4_8_eliminate_large` (`LowerBound.lean`) splits $(x_0, w'_0)$ into $\lfloor w'_0 \rfloor_+$ copies of $(x_0, 1)$ plus $(x_0, w'_0 - \lfloor w'_0 \rfloor_+)$, preserving total weight, (P1), (P2), and $w_i \in [0, 1]$, so Claim 4.8 holds verbatim.

3. **Proof of Fact 7.4 (`Section7.tex:128–137`, `arXiv:2403.01563v1`) — sign of $f'(\beta)$ near $\beta = 1/2$**:
   - For $f(\beta) := H(\frac{1}{2} + \beta) - 1 + 4\beta^2$, `Section7.tex:134–137` claims $f'(\beta) > 4\beta(2 - \frac{1}{(1-2\beta)\log 2}) > 0$ for $\beta \in (0, 2\alpha]$, which fails near $\beta = 1/2$ when $\alpha \le 1/2$.
   - **Witness & repair**: `Papers.arxiv_2403_01563.fact7_4_proof_deriv_negative` (`MainTheorem.lean`) verifies that both expressions are strictly negative at $\alpha = 1/2, \beta = 49/100$. `Papers.arxiv_2403_01563.fact7_4_binEntropy_sub_one_ge` (`ExtensionProperty.lean`) proves Fact 7.4 on all of $[0, 1/2]$ by splitting at the inflection point $\beta_0 = \frac{1}{2}\sqrt{1 - \frac{1}{2\log 2}}$.

4. **Non-integrality of $t, T$ and Section 7–8 minor adjustments (`Section3.tex:37–83`, `Section6.tex:8`, `Section7.tex:24–50, 152`, `Section8.tex:195`, `arXiv:2403.01563v1`)**:
   - The formulas $t = c\alpha^{-2}\log n$ and $T = (\frac{1}{2} + \alpha)\binom{t}{2}$ are non-integral for infinitely many $n, t$ (`Papers.arxiv_2403_01563.nonintegrality_witness_t`, `Papers.arxiv_2403_01563.nonintegrality_witness_T` in `MainTheorem.lean`). The formalization uses `Nat.floor` (`t = ⌊constC * α ^ (-2 : ℤ) * Real.log n⌋₊` and `Papers.arxiv_2403_01563.quasicliqueEdges`), agreeing identically whenever the formulas are integers.
   - Condition $(2')$ of Claim 7.1 (`Section7.tex:27`) omits the upper bound $j \le s$ needed when $\alpha > 1/4$ (whereas $j > s$ holds deterministically since $W_S^j = W_{S,x}^j = \emptyset$ and $\mu_s^j = \omega_s^j = 0$); `Section7.tex:152` omits $\log 2$ in $2^{-16 c \log n} = n^{-4/25} \ge n^{-1/5}$, and `Section7.tex:50` omits the Chernoff factor $1/3$. All bounds still yield the stated conclusions (`Papers.arxiv_2403_01563.claim7_1_binomial_lower`, `Papers.arxiv_2403_01563.proposition7_2_extNeighborsAdj_bad_prob`).
   - In Claim 8.4 (`Section8.tex:195`), the stated index inequality $1 \le s \le r \le i \le t$ is slightly off at $i = t$ (where $z_{i+1}, j_i$ require $i \le t - 1$) and $r = 1$ (for $l = 2$); `Papers.arxiv_2403_01563.claim8_3_cond_adj_prob` (`MartingaleProcess.lean`) states the exact 0-indexed domain `s.1 < r`, `l ≤ r`, `r ≤ i.1` for `s i : Fin t`.

## Main Results

- **Theorem 1.1 (`theorem1_1_main`, `Papers.arxiv_2403_01563.MainTheorem`)**: Existence of absolute constants $c_1, c_2 > 0$ such that for every $\varepsilon > 0$, there exists $n_1(\varepsilon)$ such that in `SimpleGraph.binomialRandom (Fin n) halfProb` ($G(n, 1/2)$):
  1. for $n \ge n_1$ and $1 < k < n^{1/2 - \varepsilon}$, $\theta_k(G) \ge c_1 n^2 / (k^3 \log^2 n)$ with probability at least $1 - 2 n^{-10/3}$ and simultaneously for all $k$ with probability tending to $1$ (`theorem1_1_lower_prob_single`, `theorem1_1_lower_whp`);
  2. for $n \ge n_1$ and $(\log\log n)^{1/\varepsilon} \le k \le \log n$, $\theta_k(G) \le c_2 n^2 / (k^{1 - 4\varepsilon} \log^2 n)$ with probability at least $1 - 2 \exp(-n^{1/5})$ and simultaneously for all $k$ with probability tending to $1$ (`theorem1_1_upper_prob_single`, `theorem1_1_upper_whp`).
- **Counting Lemma (`lemma3_7_counting_lemma`, `CountingLemma.lean`)**: For every $\varepsilon > 0$ and $(\log n)^{-1/2+\varepsilon} \le \alpha \le 1/2$ with $t = \lfloor c \alpha^{-2} \log n \rfloor_+$, $G(n, 1/2)$ is $(\alpha, t)$-good with probability at least $1 - 2 \exp(-n^{1/5})$.
- **Lower Bound (`lemma3_2_lower_bound`, `LowerBound.lean`)**: Deterministic lower bound on $\Phi_k(G)$ via $k$-fractional pseudocovers under Property $\mathscr{P}_1$.
- **Upper Bound (`lemma3_8_upper_bound`, `UpperBound.lean`; `upper_bound_of_half_le_eps`, `UpperBoundErrata.lean`)**: Deterministic upper bound on $\Phi_k(G)$ for $(\alpha, t)$-good graphs, proved for $0 < \varepsilon < 1/2$ by Section 5 random sampling and alteration, and extended to $\varepsilon \ge 1/2$ via $\alpha = 1/2$ clique covers.

## Module Map

- `Papers/arxiv-2403.01563.lean` — Root umbrella re-exporting all modules below.
- `Papers/arxiv-2403.01563/Defs.lean` — Constants (`constC`, `constA`), `InPM`, `halfProb`, `inducedEdges`, `inducedDeg`, $k$-representations ($\theta_k$), $k$-covers ($\Phi_k$), Fact 2.2 ($\theta_k = \Phi_k$), $k = 1$ bridge to `nCliqueCoverNum`, and Property $\mathscr{P}_1$.
- `Papers/arxiv-2403.01563/QuasicliqueDefs.lean` — $\alpha$-quasicliques, $(\alpha, t)$-good graphs, extension sets $W_S^j$, $W_{S,x}^j$, Property $\mathscr{P}(\alpha, t)$, backward degree sequences $\mathcal{J}_\gamma(U)$, admissible tuples $\overrightarrow{\mathcal{B}}_\gamma(U)$, and ordered quasicliques $\overrightarrow{\mathcal{Q}}_\gamma(U)$.
- `Papers/arxiv-2403.01563/Concentration.lean` — Lemma 2.3 (binomial & hypergeometric Chernoff bounds), Lemma 2.4 (Azuma–Hoeffding inequality), $G(n, 1/2)$ binomial laws, and Fact 3.1 ($\mathscr{P}_1$ holds w.h.p.).
- `Papers/arxiv-2403.01563/LowerBound.lean` — Section 4: Claims 4.1–4.2, $k$-fractional pseudocovers (Def 4.3), Claim 4.4, Corollary 4.5, Proposition 4.6, Claims 4.7–4.8, and Lemma 3.2.
- `Papers/arxiv-2403.01563/ExtensionProperty.lean` — Section 7 analytic estimates: star identity (6.2), binary-entropy Facts 7.3–7.4, Claim 7.1, and Proposition 7.2 union-bound asymptotics.
- `Papers/arxiv-2403.01563/ExtensionPropertyProb.lean` — Probabilistic verification of Proposition 7.2, boundary cases $s = 0$ or $j = 0$, and Sublemma 6.2.
- `Papers/arxiv-2403.01563/TupleMultiplicity.lean` — Section 8.3: Claim 8.7 and Proposition 6.9.
- `Papers/arxiv-2403.01563/TupleCounting.lean` — Section 8.1: Claim 8.1 and Proposition 6.6.
- `Papers/arxiv-2403.01563/MartingaleProcessDefs.lean` & `MartingaleProcess.lean` — Section 8.2: sequential random tuple process, Claims 8.2–8.5, Corollaries 8.2 and 8.6, and Proposition 6.8.
- `Papers/arxiv-2403.01563/UpperBoundErrata.lean` — Cauchy–Schwarz lower bound on $\Phi_k(K_{m,m})$, counterexample `lemma3_8_false_of_half_le_eps` ($\varepsilon \ge 1/2$), and $\alpha = 1/2$ clique-sampling repair (`upper_bound_of_half_le_eps`).
- `Papers/arxiv-2403.01563/UpperBound.lean` — Section 5: Proposition 5.1, alteration steps, and Lemma 3.8 (`0 < ε < 1/2`).
- `Papers/arxiv-2403.01563/CountingLemma.lean` — Claim 6.7, Sublemma 6.3, and Lemma 3.7 (Counting Lemma).
- `Papers/arxiv-2403.01563/MainTheorem.lean` — Theorem 1.1 (`theorem1_1_main`), source discrepancy witnesses, and `intended_domain_nonvacuity`.
