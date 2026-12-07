# Multi-dimensional Approximate Counting (`arXiv:2411.03071`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Dingyu Wang, *Multi-dimensional Approximate Counting*
(`arXiv:2411.03071`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Multi-dimensional Approximate Counting*
- **Author(s)**: Dingyu Wang
- **Copyright**: Copyright © 2024 Dingyu Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.03071 (`arXiv:2411.03071v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all definitions, lemmas, theorems, and corollaries of `arXiv:2411.03071`:
the variable-length approximate counting algorithm and its mean, variance, tail, and space upper
bounds (Section 2), together with the multiplicative space-covering reduction, volumetric sphere
and shell covering lower bounds, and counter space lower bounds (Section 3).

As detailed in `## Formalization Notes`, the unconditioned asymptotic bit lower bound in
Theorem 1 (`thm:main`) and Corollary 3 (`cor:lower_bound`) fails when $d \sigma^{-1}$ is unbounded
relative to $n$; we provide compiling counterexamples in both the small-$\sigma$ and large-$d$
regimes and prove the repaired bit lower bound under the sublinear regime condition
$d \sigma^{-1} \le n^{2/3}$ (matching $n / (d \sigma^{-1}) \ge n^{1/3}$ in the paper's proof).

## Module Structure

- `Papers/arxiv_2411_03071/Defs.lean`: Count vectors (`countVec`), randomized streaming counters
  (`EuclideanCounter`, `EuclideanCounter.IsCounter`, Definition 1), `σ`-multiplicative space
  coverings (`IsMultiplicativeCovering`, Definition 2), and positive orthant/sphere/shell sets.
- `Papers/arxiv_2411_03071/Encoding.lean`: Variable-length integer encoding over `{0, 1, |}`
  (`CodeSymbol`, `encodeNat`, `encodeVec`, `psi`, `psiVec`, Definition 3), unique decodability,
  cardinality bound on budget-constrained vectors, and all four properties of Lemma 1
  (`lem:encoding`).
- `Papers/arxiv_2411_03071/UpperBound.lean`: The variable-length approximate counter (`AlgoState`,
  `algoStep`, `algoRun`), unbiasedness, variance decomposition (`variance_decomposition`, Lemma 2),
  scale lower bound (`scale_pos_sum_ge`, unnamed lemma), mean/variance/tail analysis
  (`theorem_mean_var`, Theorem 2), and truncated finite-state counter space upper bound
  (`corollary_upper_bound`, Corollary 1).
- `Papers/arxiv_2411_03071/SphereCovering.lean`: Self-contained Lebesgue-volume and Householder
  reflection proof of the sphere covering bound (`cover_sphere_sharp`, `cover_sphere_card_ge`,
  Lemma 5) and positive spherical-shell covering bound (`cover_shell_card_ge`, Corollary 2).
- `Papers/arxiv_2411_03071/LowerBound.lean`: Reduction from randomized counters to multiplicative
  coverings (`two_sigma_covering`, `integer_to_real_covering`, Lemma 4), cardinality lower bound
  (`lower_bound_card`, Corollary 3 Part 1), counterexamples to the unconditioned bit lower bound,
  and repaired bit lower bound (`lower_bound_bits`, Corollary 3 Part 2).
- `Papers/arxiv_2411_03071/Main.lean`: Theorem 1 (`theorem_main_upper_bound`,
  `theorem_main_lower_bound`, `theorem_main`) and intended-domain joint non-vacuity witness
  (`main_hypotheses_nonvacuous`).

## Source-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2411_03071`) | Notes |
| :--- | :--- | :--- |
| Definition 1 (`def:counter`, L104–107) | `EuclideanCounter`, `EuclideanCounter.IsCounter` | Randomized state transitions & query measures |
| Theorem 1 Upper (`thm:main`, L123–124) | `theorem_main_upper_bound` | Explicit universal constant `C = 20` |
| Theorem 1 Lower (`thm:main`, L125–126) | `theorem_main_lower_bound` | Repaired under `d σ⁻¹ ≤ n^(2/3)` (`c = 1/32`) |
| Definition 2 (`def:cover`, L170–172) | `IsMultiplicativeCovering` | Canonical `EuclideanSpace ℝ (Fin d)` |
| Definition 3 (`def:code`, L186–200) | `CodeSymbol`, `encodeNat`, `encodeVec`, `psi`, `psiVec` | Includes table & worked example checks |
| Lemma 1 (`lem:encoding`, L228–236) | `psiVec_le_log_bound`, `psiVec_update_succ_le`, `psiVec_le_floor_half_add`, `psiVec_ceil_half_le` | All four properties |
| Theorem 2 (`thm:mean_var`, L253–264) | `theorem_mean_var`, `theorem_mean_var_general` | Exact `M_* = 4d + 2d log₂(1+a)` & general `M ≥ 4d + d log₂(1+a)` |
| Lemma 2 (`lem:var_decomp`, L267–272) | `variance_decomposition` | Via single-step potential telescoping |
| Unnamed Lemma (L316–318) | `scale_pos_sum_ge` | `U ≥ 1 → ‖V‖² ≥ ∑ V_j ≥ a d` |
| Corollary 1 (`cor:upper_bound`, L368–370) | `corollary_upper_bound` | Explicit `detCounter` & `truncCounter` |
| Lemma 4 (`lem:integer_to_real`, L397–399) | `integer_to_real_covering`, `two_sigma_covering` | Both `4σ`-covering and sharper `2σ`-covering |
| Lemma 5 (`lem:cover_sphere`, L447–450) | `cover_sphere_card_ge`, `cover_sphere_sharp` | Self-contained volumetric proof on `(0, 2/3)` |
| Corollary 2 (`cor:cover_shell`, L471–473) | `cover_shell_card_ge` | Valid for all `0 < α < β`, `σ ∈ (0, 1/3)` |
| Corollary 3 Part 1 (`cor:lower_bound`, L496–499) | `lower_bound_card` | Full range `σ ∈ (0, 1/3)` |
| Corollary 3 Part 2 (`cor:lower_bound`, L500–502) | `lower_bound_bits` | Repaired under `d σ⁻¹ ≤ n^(2/3)` |

## Formalization Notes

1. **Missing sublinear regime condition in Theorem 1 (Lower bound) and Corollary 3 (Part 2)
   (`arXiv:2411.03071`, `main.tex:125-126`, `main.tex:500-512`):**
   The paper states that for any $n \ge e^2$, $d \ge 1$, and $\sigma \in (0, 1/16)$, every
   $(n, d, \sigma)$-counter with state space $\Omega$ satisfies
   $\log_2 |\Omega| \ge \log_2 \log_2 n + \Omega(d \log_2 \sigma^{-1})$. In the proof at
   `main.tex:508`, the case $\sigma^{-1} \ge n^{1/6}$ or $d \ge n^{1/6}$ is dismissed by noting
   $\log_2 \log_2 n = o(d \log \sigma^{-1})$, overlooking that the cardinality lower bound
   $|\Omega| \ge \frac{1}{3} 2^{-d} (4\sigma)^{-d} \log(n / (e \sigma^{-1} d))$ becomes
   nonpositive when $e \sigma^{-1} d \ge n$. Indeed, the unconditioned statement does not hold in
   either extreme:
   - **Small-$\sigma$ counterexample** (`Papers.arxiv_2411_03071.lower_bound_bits_counterexample_small_sigma`):
     fixing $n = 8 \ge e^2$ and $d = 1$, the exact deterministic counter `detCounter 8 1` is an
     $(8, 1, \sigma)$-counter for every $\sigma > 0$ using only $|\Omega| = 9$ states, whereas
     $c \cdot d \log_2 \sigma^{-1} - C_0 \to \infty$ as $\sigma \to 0^+$.
   - **Large-$d$ counterexample** (`Papers.arxiv_2411_03071.lower_bound_bits_counterexample_large_dim`):
     fixing $n = 8 \ge e^2$ and $\sigma = 1/32 \in (0, 1/16)$, the exact stream-buffer counter
     `bufCounter 8 d` is an $(8, d, 1/32)$-counter using $|\Omega| = 9 d^8$ states
     ($\log_2 |\Omega| = \log_2 9 + 8 \log_2 d$), whereas $c \cdot d \log_2 \sigma^{-1} - C_0 = 5 c d - C_0$
     grows linearly in $d$.

   **Repaired statement & non-vacuity:** Adding the sublinear regime hypothesis
   $d \sigma^{-1} \le n^{2/3}$ (corresponding to $n / (d \sigma^{-1}) \ge n^{1/3}$ in
   `main.tex:508`, and strictly generalizing $d < n^{1/6} \wedge \sigma^{-1} < n^{1/6}$) makes the
   bound hold for every $n \ge e^2$, $d \ge 1$, and $\sigma \in (0, 1/16)$ with explicit universal
   constant $c = 1/32$ and no additive loss (`Papers.arxiv_2411_03071.lower_bound_bits`,
   `Papers.arxiv_2411_03071.theorem_main_lower_bound`). Joint non-vacuity of all standing and
   repaired hypotheses on an intended-domain instance ($n = 1000, d = 2, \sigma = 1/20$) is proved
   in `Papers.arxiv_2411_03071.main_hypotheses_nonvacuous`.

2. **Empty-stream convention in Definition 1 (`def:counter`, `main.tex:104-107`):**
   Definition 1 asks for $\mathbb{E}|\hat{x} - x|^2 < \sigma^2 |x|^2$ on input sequences of length
   $k \le n$. When $k = 0$ (the empty stream), $x = 0$ and $|x|^2 = 0$, so the strict inequality
   $\mathbb{E}|\hat{x}|^2 < 0$ is impossible. Accordingly, `EuclideanCounter.IsCounter` enforces
   the strict mean squared error bound on all nonempty streams $1 \le k \le n$ (all constructed
   counters `detCounter`, `bufCounter`, and `truncCounter` deterministically return $0$ with zero
   error on the empty stream).

## Implementation Notes

- **Elementary proof of Lemma 5 (`lem:cover_sphere`):** proved directly under standard Lean axioms
  via Lebesgue volume of radial cones over spherical caps, Householder reflections, and Fubini's
  theorem, holding on the full range $\sigma \in (0, 2/3)$ (`cover_sphere_sharp`,
  `cover_sphere_card_ge`).
- **Full range $\sigma \in (0, 1/3)$ in Corollary 3, Part 1 (`cor:lower_bound`):** passing from the
  randomized query to its conditional expectation $\mu_s = \int y\, d(\mathrm{query}(s))$ yields a
  $2\sigma$-covering (`two_sigma_covering`), which combines with `cover_sphere_sharp` on $(0, 2/3)$
  and anchored geometric layers $b_k = \alpha ((1 + 2\sigma)/(1 - 2\sigma))^k$ to establish
  `lower_bound_card` verbatim across all $\sigma \in (0, 1/3)$.
- **Theorem 2 budget:** `theorem_mean_var_general` establishes Theorem 2
  for every budget $M \ge 4d + d \log_2(1 + a)$, specializing to $M_* = 4d + 2d \log_2(1 + a)$ in
  `theorem_mean_var`.
