# Extending the Limit Theorem of Barmpalias and Lewis-Pye to all reals (`arXiv:2407.14445`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ivan Titov, *"Extending the Limit Theorem of Barmpalias and Lewis-Pye to all reals"* (`arXiv:2407.14445`), inside `namespace Papers.arxiv_2407_14445` and exported via `Papers/arxiv_2407_14445.lean`.

## Formalization Notes

This section records six statement-level discrepancies encountered while formalizing Ivan Titov, *"Extending the Limit Theorem of Barmpalias and Lewis-Pye to all reals"*, `arXiv:2407.14445` (`main.tex`). None of the six affects the validity of the paper's main theorems, and each is accompanied by a compiling counterexample theorem in `namespace Papers.arxiv_2407_14445`.

---

### 1. Constant $2^{i+2}$ vs. $2^{-i}$ in Section 2.1 (Claim 3)

- **Source location**: `arXiv:2407.14445`, `main.tex` lines 430–435 (statement of Claim 3) and lines 670–696 (proof in Subsection *"The proof of Claim 3"*).
- **Source statement**: For a nondecreasing translation function $g$ from $\beta$ to $\alpha$ with effective domain enumeration $\bigcup_n Q_n$ and boundedness test $Y_i = \bigcup_n Y_i^n$ built from intervals $I[k, m] = [q_m, q_k + (g(q_m) - g(q_k)) / 2^{i+1}]$ whenever $g(q_m) - g(q_k) \ge 2^{i+1}(q_m - q_k)$ (Eq. (18), lines 457–464), Claim 3 states that $\beta \notin Y_i$ implies $\alpha \le_S \beta$ via $g$ with Solovay constant $2^{-i}$.
- **Formalization note**: In the proof of Claim 3 (`main.tex` lines 674–695), Eq. (42)–(43) write $\alpha - g(q) \ge 2^{-i}(\beta - q) > 2^{-(i+1)}(\beta - q)$, choose $p_K$ with $g(p_K) - g(q) > 2^{-(i+1)}(\beta - q)$, and then at line 693 divide by $2^{i+1}$ rather than $2^{-(i+1)}$ to obtain $\beta < q + (g(p_K) - g(q)) / 2^{i+1}$ and place $\beta \in I[k, m]$. Because $I[k, m]$ triggers at secant slopes $\ge 2^{i+1}$ (growing with $i$ while $\lambda(Y_i) \le 2^{-(i+1)}$ shrinks), avoiding $Y_i$ bounds difference quotients from above by $2^{i+1}$ (`le_two_pow_succ_of_not_mem_boundedLevelSet`), yielding Solovay reducibility via $g$ with any constant $c > 2^{i+1}$ such as $c = 2^{i+2}$. Since Section 2.1 only uses the existence of *some* level $i$ with $\beta \notin Y_i$ to conclude boundedness of $(\alpha - g(q)) / (\beta - q)$ (Eq. (14), lines 403–406 and 443–445), replacing $2^{-i}$ by $2^{i+2}$ leaves all downstream arguments unchanged.
- **Lean repair & counterexample** (`Papers/arxiv_2407_14445/BoundedTest.lean`):
  - Amended statement: `solovayRedVia_of_not_mem_boundedLevelSet` (and `solovayRedVia_of_not_mem_boundedLevelSet_of_gt` for every $c > 2^{i+1}$).
  - Counterexample to $2^{-i}$: `solovayRedVia_two_neg_i_counterexample` constructs Martin-Löf random reals $\alpha, \beta \in (0, 1)$ with $\alpha = \frac{3}{2}\beta$, the monotone translation function $g(q) = \frac{3}{2}q$ on $[0, 1/2) \cap \mathbb{Q}$, and a computable sorted graph approximation `pts` for which `boundedLevelSet pts i = ∅` (so $\beta \notin Y_i$ for every $i \in \mathbb{N}$), while `SolovayRedVia α β (2⁻¹ ^ i) g` fails for every $i \in \mathbb{N}$ since $(\alpha - g(0)) / (\beta - 0) = 3/2 > 2^{-i}$.

---

### 2. Non-Endpoint Guard $p \ne (d - c)\max Q$ in Section 2.2 (Claim 20)

- **Source location**: `arXiv:2407.14445`, `main.tex` lines 1177–1190 (Claim 20).
- **Source statement**: Line 1177 introduces Claim 20 as showing that adding one element larger than all members of $Q$ increases the cover function *"at most by one on all nonrational arguments"*, whereas the displayed claim (`lines 1178–1183`) quantifies over *every* real $p \in [0, 1]$:
  $$\mathrm{coverset}(Q \setminus \{\max Q\}, p) \le \mathrm{coverset}(Q, p) \le \mathrm{coverset}(Q \setminus \{\max Q\}, p) + 1.$$
- **Formalization note**: In the proof (`lines 1185–1190`), the step-$n$ difference intervals $V_0^n, \dots, V_{n-1}^n$ are half-open intervals $(a, b]$ disjoint from one another, while the new singleton interval $U_n^n = [(d - c)q_n, (d - c)q_n]$ is already initialized at step $0$ (with $V_n^n = \emptyset$). At the single rational point $p = (d - c)\max Q$, $p$ belongs to the newly added singleton $U_n^n$ and can simultaneously belong to an expanded interval $V_i^n$ for some $i < n$, increasing the cover count by $2$. For every $p \ne (d - c)\max Q$ (in particular, on every irrational $p$ and a.e. with respect to Lebesgue measure), the upper bound $+ 1$ holds as stated, which suffices for all integral bounds and for Claims 23 and 10 (where $q_n = \max Q > p$ ensures $(d - c)q_n > (d - c)p$).
- **Lean repair & counterexample** (`Papers/arxiv_2407_14445/MillerMeasure.lean`):
  - Amended statement: `millerCover_le_dropLast_add_one` (with hypothesis `x ≠ ((d - c) * q_n : ℝ)`, alongside unconditional lower bound `millerCover_dropLast_le`).
  - Counterexamples at $p = (d - c)\max Q$: `millerCover_dropLast_counterexample` and `millerCoverset_dropLast_counterexample` exhibit $c = 0$, $d = 1/2$, monotone $g(q) = q / 2$ on $[0, 1) \cap \mathbb{Q}$, $Q = \{0, 1/2\}$, and $p = 1/4 = (d - c)\max Q \in [0, 1]$, where $\mathrm{coverset}(Q \setminus \{\max Q\}, p) = 0$ while $\mathrm{coverset}(Q, p) = 2$.

---

### 3. Strict-Approximation & Left-Endpoint Hypotheses in Section 1 (Propositions 1.4, 1.5, and 1.9)

- **Source location**: `arXiv:2407.14445`, `main.tex` lines 145, 165–201, and 247–281 (Propositions 1.4, 1.5, and 1.9).
- **Source statement**: Under the standing unit-interval convention (`main.tex` line 145, all rationals and reals in $[0, 1)$) and Definition 1.3 ($g : \mathbb{Q} \cap [0, 1) \rightharpoonup \mathbb{Q} \cap [0, 1)$ with $0 < \alpha - g(q) < c(\beta - q)$ for $q \in [0, \beta) \cap \mathbb{Q}$), Propositions 1.4, 1.5, and 1.9 state index-form equivalences in terms of arbitrary nondecreasing computable approximations $a_n \nearrow \alpha$ and $b_n \nearrow \beta$ in $[0, 1)$.
- **Formalization note**: Two unit-interval endpoint degeneracies cause the forward direction of Propositions 1.4, 1.5, and 1.9 to fail if non-strict rational approximations $b_n = \beta$ or the left endpoint $\alpha = 0$ are permitted:
  1. If $\beta \in (0, 1) \cap \mathbb{Q}$ and $b_n = \beta$ is constant while $a_n < \alpha$, then $\beta - b_n = 0$, so the strict inequality $\alpha - a_{f(n)} < c(\beta - b_n)$ in Proposition 1.4 cannot hold even when $\alpha \le_S \beta$ with constant $c$.
  2. If $\alpha = 0$ and $\beta \in (0, 1)$, then $a_n = 0 \nearrow \alpha$ satisfies $0 - a_n < c(\beta - b_n)$ for every $b_n < \beta$, whereas no $g : \mathbb{Q} \cap [0, 1) \rightharpoonup \mathbb{Q} \cap [0, 1)$ can satisfy $0 < 0 - g(0)$ at $q = 0 < \beta$.
  Accordingly, Propositions 1.4, 1.5, and 1.9 are formalized on interior unit-interval reals $\alpha, \beta \in (0, 1)$ with strict unit-interval left-c.e. approximations (`IsStrictUnitLeftCEApprox`, which always exist for every left-c.e. real in $(0, 1)$ by `exists_strictMono_isStrictUnitLeftCEApprox`). Meanwhile, Proposition 1.10 (`solovayRedWithConst_iff_monotone`, `solovayRed_iff_monotoneSolovayRed`) holds on the full standing domain $\alpha, \beta \in [0, 1)$; Proposition 1.11 (`exists_nonmonotone_translationFn_oscillating`) holds for $\alpha \in [0, 1)$ and $\beta \in (0, 1)$ (note that $\alpha \le_S \beta$ already forces $\beta > 0$ under Definition 1.3); and Lemma 1.6 (`kucera_slaman_leftCE`) and Theorem 1.7 (`blp_leftCE_index`) are proved for **all** left-c.e. reals $\alpha, \beta \in \mathbb{R}$ and **all** nondecreasing computable approximations (`IsLeftCEApprox`), since Martin-Löf randomness of $\beta$ automatically forces irrationality of $\beta$ and hence $b_n < \beta$ for all $n$.
- **Lean counterexamples** (`Papers/arxiv_2407_14445/LeftCERandomness.lean`):
  - `solovayRed_index_nonStrict_counterexample`: proves `SolovayRedWithConst (1/4) (1/2) 1` while giving a counterexample to `∃ f : ℕ → ℕ, ∀ n, 1/4 - a_{f(n)} < 1 * (1/2 - b_n)` for $a_n = 1/4 - 2^{-(n+3)}$ and $b_n = 1/2$.
  - `solovayRed_zero_leftEndpoint_counterexample`: proves $0 - a_n < 1 \cdot (1/2 - b_n)$ for $a_n = 0$ and $b_n = 1/2 - 2^{-(n+2)}$ while giving a counterexample to `SolovayRedWithConst 0 (1/2) 1`.

---

### 4. Singleton Equality $I[k, i_j] = \{q_{i_j}\}$ at Slope $2^{i+1}$ in Section 2.1 (Claim 6)

- **Source location**: `arXiv:2407.14445`, `main.tex` lines 547–552 (Claim 6).
- **Source statement**: Claim 6 states that for every staircase step $j$ and every $k < i_{j+1}$, the interval $I[k, i_j]$ is empty.
- **Formalization note**: By Eq. (18), $I[k, i_j] = [q_{i_j}, q_k + (g(q_{i_j}) - g(q_k)) / 2^{i+1}]$ whenever $g(q_{i_j}) - g(q_k) \ge 2^{i+1}(q_{i_j} - q_k)$, and by definition of the staircase, $(g(q_{i_j}) - g(q_k)) / (q_{i_j} - q_k) \le 2^{i+1}$. When equality $(g(q_{i_j}) - g(q_k)) / (q_{i_j} - q_k) = 2^{i+1}$ holds, the condition triggers with matching endpoints, so $I[k, i_j] = \{q_{i_j}\}$ is a nonempty singleton rather than $\emptyset$. The sharp inclusion $I[k, i_j] \subseteq \{q_{i_j}\}$ holds unconditionally and still excludes every point $x > q_{i_j}$ in the uncovered open gap intervals.
- **Lean repair & counterexample** (`Papers/arxiv_2407_14445/BoundedStair.lean`):
  - Amended statement: `boundedIntervalSet_dominating` proves `boundedIntervalSet i pts k i_j ⊆ {(pts[i_j].1 : ℝ)}`.
  - Counterexample: `boundedIntervalSet_dominating_eq_slope_counterexample` constructs $i = 0$ and the valid sorted monotone unit-interval sample `[(0, 0), (1/4, 1/2)]` (with staircase `[0, 1]`), proving `boundedIntervalSet 0 pts 0 1 = {1/4} ≠ ∅`.

---

### 5. Endpoint Positivity $q > 0$ in Section 2.2 (Claim 11)

- **Source location**: `arXiv:2407.14445`, `main.tex` lines 773–777 (Claim 11).
- **Source statement**: Claim 11 asserts that whenever $g(q)$ is defined, $\gamma(q) - \delta(q) = (d - c)q > 0$ and $\gamma(q) > \delta(q)$.
- **Formalization note**: Because $[0, 1)$ is the standing domain of translation functions, $q = 0$ lies in $[0, \beta) \cap \mathbb{Q} \subseteq \mathrm{dom}(g)$ for every translation function, and at $q = 0$ one has $\gamma(0, g(0)) - \delta(0, g(0)) = (d - c) \cdot 0 = 0$. The strict inequalities hold for all $q > 0$, while for $q_0 < q_1 < \dots \nearrow \beta$ we automatically have $q_i > 0$ for all $i \ge 1$.
- **Lean repair & counterexample** (`Papers/arxiv_2407_14445/MillerCover.lean`):
  - Amended statements: `millerGamma_sub_millerDelta_pos` and `millerDelta_lt_millerGamma` carry the sharp hypothesis `0 < p.1`.
  - Counterexample: `millerGamma_sub_millerDelta_zero_counterexample` exhibits $c = 0$, $d = 1/2$, and $g(q) = q/2$ on $[0, 1)$, proving `millerGamma c (0, g 0) = millerDelta d (0, g 0)`.

---

### 6. Endpoint Equality $\delta_{s_1} = \gamma_{t_1}$ at $q_0 = 0, j = 1$ in Section 2.2 (Claim 15)

- **Source location**: `arXiv:2407.14445`, `main.tex` lines 962–972 (Claim 15, Eq. (65)).
- **Source statement**: For step $j > 0$ with $l > 0$, Eq. (65) states $\delta_{s_1} < \dots < \delta_{s_l} < \gamma_{t_l} < \dots < \gamma_{t_1} \le \gamma_j$, invoking Claim 11 to conclude $\delta_{t_l} < \gamma_{t_l}$.
- **Formalization note**: At $j = 1$ when $q_0 = 0$ and the index stair is $(t_0, s_1, t_1) = (-1, 0, 0)$, one has $q_{t_1} = q_0 = 0$, so $\delta_{s_1} = g(0) = \gamma_{t_1}$. In general, $\delta_{s_h} \le \gamma_{t_h}$ holds whenever $0 \le q_{t_h}$, and strict inequality $\delta_{s_h} < \gamma_{t_h}$ holds whenever $0 < q_{t_h}$.
- **Lean repair & counterexample** (`Papers/arxiv_2407_14445/MillerComb.lean`):
  - Amended statement: `millerStair_spec` proves both `(0 ≤ (pts.getD L[h].2 (0, 0)).1 → ptDelta d pts L[h].1 ≤ ptGamma c pts L[h].2)` and `(0 < (pts.getD L[h].2 (0, 0)).1 → ptDelta d pts L[h].1 < ptGamma c pts L[h].2)`.
  - Counterexample: `millerStair_zero_endpoint_eq_counterexample` exhibits $c = 0$, $d = 1/2$, and `pts = [(0, 0), (1/2, 1/4)]`, proving `millerStair c d pts 1 = [(0, 0)]` and `ptDelta d pts 0 = ptGamma c pts 0`.

## Source & Attribution

- **Title**: *Extending the Limit Theorem of Barmpalias and Lewis-Pye to all reals*
- **Author(s)**: Ivan Titov
- **Copyright**: Copyright © 2024 Ivan Titov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.14445 (`arXiv:2407.14445v1`); arXiv math.LO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.arxiv_2407_14445.S2aLimitConjecture` (`Papers/arxiv_2407_14445/S2aReducibility.lean`), passed explicitly via `(hconj : S2aLimitConjecture)` to `Papers.arxiv_2407_14445.s2aLimitConjecture_self_slope` for the unnumbered Conjecture in Section 3 (`main.tex:1652–1659`).

## Mathematical Scope

- **Cited external results proved under standard Lean axioms**: Every external theorem stated in the paper — Calude, Hertling, Khoussainov, and Wang's index characterization of Solovay reducibility (1998), the Kučera–Slaman (2001) / Miller (2017) upper-bound lemma, the Barmpalias–Lewis-Pye Limit Theorem on left-c.e. reals (2017, including the zero-limit criterion $d = 0 \iff \alpha$ is not Martin-Löf random), Zheng and Rettinger's implication from Solovay reducibility to S2a-reducibility (2004), and the Kumabe–Miyabe–Suzuki Lipschitz characterization of S2a-reducibility on computably approximable reals (2023) — is proved from `Mathlib`, `TauCeti`, and `PaperLib` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Open conjecture**: The open conjecture in Section 3 proposing a derivative analogue of the Barmpalias–Lewis-Pye Limit Theorem for S2a-reducibility on computably approximable reals is formalized as the `Prop` predicate `Papers.arxiv_2407_14445.S2aLimitConjecture` (together with unconditional derivative agreement `hasDerivAt_eq_of_le_of_eq_at` and the conditional self-reduction corollary `s2aLimitConjecture_self_slope` taking `(hconj : S2aLimitConjecture)` explicitly).
- **Statement notes**: Following the paper's standing convention (`main.tex:145`), rational translation functions in Section 1 and Theorem 2.1 (`blp_generalized`) act on $[0, 1) \cap \mathbb{Q}$ and reals $\alpha, \beta \in [0, 1)$ (while the left-c.e. index formulations `blp_leftCE_index` and `kucera_slaman_leftCE` generalize to all $\alpha, \beta \in \mathbb{R}$ via rational affine rescaling). Six minor statement-level boundary/constant discrepancies identified during formalization (all preserving the paper's main theorems, and backed by compiling counterexample theorems) are documented in `## Formalization Notes`.

## Shared Canonical Carriers

- Real-line algorithmic randomness (`PaperLib.Computability.AlgorithmicRandomness.RealRandomness`): `Computability.IsRealMartinLofRandom`, `Computability.IsRealMartinLofTest`, `Computability.IsRealSolovayTest`, `Computability.CapturesRealSolovay`, `Computability.IsUniformCEOpenRealSeq`, and rational affine invariance of Martin-Löf randomness on `ℝ`.
- Left-computable and computably approximable reals, S2a-reducibility, and semi-computable functions (`PaperLib.Computability.ComputableAnalysis.LeftComputableReal`, `PaperLib.Computability.ComputableAnalysis.SolovayReducibility`): `Computability.IsLeftComputableReal`, `Computability.IsRightComputableReal`, `Computability.IsLeftComputableOn`, `Computability.IsComputablyApproximableReal`, `Computability.IsS2aReducible`.
- Partial computable functions, Lebesgue measure, filters, Lipschitz functions, and derivatives (`Mathlib`): `Partrec`, `Computable`, `MeasureTheory.volume`, `Filter.Tendsto`, `Filter.liminf`, `Filter.limsup`, `LipschitzWith`, `HasDerivAt`.

## Module Overview

| Module | Contents |
|:--- |:--- |
| `Defs.lean` | Computable and left-c.e. approximations (`IsComputableApprox`, `isComputablyApproximableReal_iff_exists_isComputableApprox`, `IsLeftCEApprox`, `IsStrictUnitLeftCEApprox`), left cuts (`leftCut`, `unitLeftCut`), left-limit filter `ratLeftFilter`, partial computable translation functions (`IsTranslationFn`, `IsMonotoneTranslationFn`), and Solovay reducibility (`SolovayRedVia`, `SolovayRedWithConst`, `SolovayRed`, `MonotoneSolovayRed`). |
| `LeftCEIndex.lean` | Index characterizations of Solovay reducibility (`solovayRedWithConst_iff_index`, `solovayRedWithConst_iff_exists_approx`), monotonizability (`solovayRedWithConst_iff_monotone`, `solovayRed_iff_monotoneSolovayRed`), and equivalence between index and rational forms of the Limit Theorem (`limitTheorem_index_iff_rational`). |
| `LeftCEOsc.lean` | Construction of oscillating nonmonotone translation functions witnessing `SolovayRedVia α β c g` with $\liminf_{q \nearrow \beta} \frac{\alpha - g(q)}{\beta - q} = 0$ and $\limsup_{q \nearrow \beta} \frac{\alpha - g(q)}{\beta - q} > 0$ (`exists_nonmonotone_translationFn_oscillating`) and the $\beta = 0$ boundary witness (`not_solovayRedWithConst_zero_zero`). |
| `LeftCERandomness.lean` | Strictness/constancy dichotomy for left-c.e. approximations, upward transfer of `IsRealMartinLofRandom` under left-c.e. dominance (`isRealMartinLofRandom_of_leftCE_dom`), zero-limit characterization (`tendsto_quotient_eq_zero_iff_not_isRealMartinLofRandom`), existence of an $\Omega$-like Martin-Löf random left-c.e. real in $(0, 1)$ (`exists_isLeftComputableReal_and_isRealMartinLofRandom_Ioo`), and Section 1 boundary counterexamples. |
| `LeftCE.lean` | Index and rational forms of the Barmpalias–Lewis-Pye Limit Theorem (`blp_leftCE_index`, `blp_leftCE_rational`), the Kučera–Slaman–Miller upper-bound lemma (`kucera_slaman_leftCE`), and non-vacuity witnesses (`exists_blp_leftCE_index_nontrivial`, `exists_blp_leftCE_rational_nontrivial`). |
| `BoundedComb.lean`, `BoundedStair.lean`, `BoundedTest.lean` | Section 2.1 Martin-Löf boundedness test $Y_i = \bigcup_n Y_i^n$: neighbor reduction (`mem_boundedIntervalSet_exists_iff`), staircase domination (`boundedIntervalSet_dominating`) and equality-slope counterexample, measure bound `< 2^{-(i+1)}` (`volume_boundedStageSet_lt`), stage monotonicity (`boundedStageSet_mono_succ`), Solovay reducibility from $\beta \notin Y_i$ (`solovayRedVia_of_not_mem_boundedLevelSet`), and boundedness of difference quotients (`exists_quotient_bounds_of_isMonotoneTranslationFn`). |
| `MillerInterval.lean`, `MillerComb.lean`, `MillerMeasure.lean` | Section 2.2 recursive construction of Miller's finite interval test $\mathcal{M}(Q)$ (`millerTest`), greedy staircase invariants (`millerStair_spec`), right-endpoint monotonicity, step-difference interval formulas and disjointness (`millerDiffInterval_eq_of_mem_stair`, `millerDiffInterval_disjoint`, `sum_millerDiffLen_eq_full`), single-stage integral bound $\le g(\max Q) - g(\min Q)$ (`setIntegral_millerCover_le`), and single-element extension bounds (`millerCover_dropLast_le`, `millerCover_le_dropLast_add_one`). |
| `MillerCover.lean`, `MillerSublist.lean`, `MillerCoverBound.lean` | Separation of test index sets $S$ and $T$, computability of `millerTest` and `millerCoverallRat`, three-point strict cover increase (`millerCoverset_prefix_lt_of_between`), agreement of `coverset` and `coverall` past `max Q` (`millerCoverset_eq_millerCoverall_of_max_lt`), stability of cover differences (`millerCoverset_prefix_eq_of_ne_after`), and global bound $\mathrm{coverall}(Q, x) \le \mathrm{coverset}(Q, x) + 1$ (`millerCoverall_le_millerCoverset_add_one`). |
| `UniqueLimit.lean` | Section 2.3 greedy disjoint Solovay test (`greedySolovayEndpoints`, `tsum_volume_greedySolovayEndpoints_le_one`) and uniqueness of the left limit across all monotone translation functions (`tendsto_quotient_unique_of_isRealMartinLofRandom`). |
| `GeneralizedLimit.lean` | Divergence of `millerCoverall` under oscillating slopes (`tendsto_millerCoverall_atTop`), restricted designated-interval Martin-Löf test $X_i = \bigcup_n X_i^n$ (`millerDesignatedUnion`, `volume_iUnion_millerDesignatedUnion_le`), existence of the left limit (`exists_tendsto_quotient_of_isMonotoneTranslationFn`), and the headline unit-interval generalized Limit Theorem for all reals (`blp_generalized`) with non-vacuity witness (`exists_blp_generalized_nontrivial`). |
| `S2aReducibility.lean` | Uniform right-computability (`IsRightComputableOn`), S2a-reducibility characterizations (`isS2aReducible_iff_exists_pos`, `isS2aReducible_iff_strict`, `solovayRed_imp_isS2aReducible`), Kumabe–Miyabe–Suzuki semi-computable Lipschitz characterization (`isS2aReducible_iff_exists_lipschitz`), and the open S2a Limit Conjecture (`S2aLimitConjecture`, `hasDerivAt_eq_of_le_of_eq_at`, `s2aLimitConjecture_self_slope`). |
