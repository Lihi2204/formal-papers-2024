# Non-uniform Berry–Esseen bounds for Gaussian, Poisson and Rademacher processes (`arXiv:2409.09439`)

Lean 4 formalization (`namespace Papers.arxiv_2409_09439`) of Marius Butzek and Peter
Eichelsbacher, *"Non-uniform Berry–Esseen bounds for Gaussian, Poisson and Rademacher processes"*,
`arXiv:2409.09439v1` (submitted September 14, 2024; published in *Electronic Journal of
Probability*, 2026, DOI: `https://doi.org/10.1214/26-ejp1607`).

All declarations in `Papers/arxiv_2409_09439/` are proved without `sorry` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `megatheorem` axioms and one
explicit external-preprint hypothesis binder
(`Papers.arxiv_2409_09439.SchulteThaleRggConcentrationHypothesis` for the unrefereed preprint
Schulte & Thäle, `arXiv:2304.00876`) on Theorem 5.3 (listed under `## Conditional Hypotheses`
below).

Two application statements in `arXiv:2409.09439` exhibit typographical or boundary discrepancies
in their literal compiled wording (detailed under `## Formalization Notes`):

- **Theorem 5.3** (`main.tex:916, 920-931`, Section 5.2, random geometric graph subgraph counts)
  prints $S_n(G)$ where the centered, variance-standardized functional
  $F_n = (S_n(G) - \mathbb{E}[S_n(G)])/\sqrt{\mathrm{Var}(S_n(G))}$ is intended by Remark 2.6
  and Schulte & Thäle (`arXiv:2304.00876`). We commit both the literal-unstandardized
  counterexamples `Papers.arxiv_2409_09439.not_theorem_5_3_literal_unstandardized` and
  `Papers.arxiv_2409_09439.not_theorem_5_3_literal` (under standard Lean axioms) and the
  repaired standardized bound `Papers.arxiv_2409_09439.theorem_5_3` for $F_n$
  (`rggSubgraphNormalized`), accompanied by the joint standing-hypothesis witness
  `Papers.arxiv_2409_09439.exists_section_5_2_standing_hypotheses_witness` and theorem witness
  `Papers.arxiv_2409_09439.exists_theorem_5_3_witness`.
- **Theorem 5.7** (`main.tex:1037-1048`, Section 5.4, Erdős–Rényi subgraph counts) relies on
  uniform boundedness of standardized $2k$-th moments in Ruciński (1988, Theorem 2), which
  requires $(1 - p)\Psi$ to stay bounded away from $0$. We commit both the sparse-boundary
  counterexample `Papers.arxiv_2409_09439.not_theorem_5_7_without_psi_lower_bound` (under
  standard Lean axioms) and the repaired bound `Papers.arxiv_2409_09439.theorem_5_7` under
  $c_0 \le (1 - p)\Psi$ ($c_0 > 0$).

## Source & Attribution

- **Title**: *Non-uniform Berry–Esseen bounds for Gaussian, Poisson and Rademacher processes*
- **Author(s)**: Marius Butzek, Peter Eichelsbacher
- **Copyright**: Copyright © 2026 Marius Butzek, Peter Eichelsbacher (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.09439 (`arXiv:2409.09439v1`, submitted 2024-09-14); published in *Electronic Journal of Probability* (2026), DOI: https://doi.org/10.1214/26-ejp1607
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Preprint / External Hypothesis Binders:**
  - `Papers.arxiv_2409_09439.SchulteThaleRggConcentrationHypothesis` (`Papers/arxiv_2409_09439/RandomGraphs.lean`) — M. Schulte & C. Thäle, *Moderate deviations on Poisson chaos* (`arXiv:2304.00876`, 2023, unrefereed preprint, Theorem 3.2 & Corollary 4.2), passed as an explicit `Prop` hypothesis `(hST : SchulteThaleRggConcentrationHypothesis)` to `Papers.arxiv_2409_09439.theorem_5_3` and `Papers.arxiv_2409_09439.exists_theorem_5_3_witness`.

## Module Overview & Source Correspondence

The umbrella module `Papers/arxiv_2409_09439.lean` re-exports seven submodules under
`Papers/arxiv_2409_09439/`:

| Submodule | Source Section (`main.tex`) | Key Formalized Declarations (`Papers.arxiv_2409_09439`) |
| :--- | :--- | :--- |
| `SteinPrelims.lean` | §2.1 Eqs. (2.1)–(2.3), §2.2 Uniform Baselines, §3 Lemma 3.1 & Eqs. (3.3)–(3.5) | `stein_lemma`, `stein_indicator_left_deriv`, `stein_indicator_ode_and_bounds`, `lemma_3_1`, `lemma_3_1_explicit`, `stein_fragments_3_3_to_3_5`, `theorem_2_1_ennreal`, `theorem_2_1_wasserstein_and_kolmogorov`, `theorem_2_1_sobolev_four`, `fourth_moment_kolmogorov`, `exists_theorem_2_1_witness` (**Theorem 2.1**), `theorem_2_4`, `exists_theorem_2_4_witness` (**Theorem 2.4**), `theorem_2_7`, `exists_theorem_2_7_witness` (**Theorem 2.7**) |
| `NonUniformBounds.lean` | §2.2 & §3 First-Order Non-Uniform Bounds & Tail Remarks | `theorem_2_2`, `theorem_2_2_exists`, `theorem_2_2_wiener_chaos`, `theorem_2_2_wiener_chaos_exists`, `exists_theorem_2_2_witness` (**Theorem 2.2**), `remark_2_3_one_sided`, `remark_2_3_two_sided`, `remark_2_3_subgamma_chaos` (**Remark 2.3**, Eq. (2.5)), `theorem_2_5`, `theorem_2_5_combined`, `theorem_2_5_exists`, `exists_theorem_2_5_witness` (**Theorem 2.5**), `remark_2_6_one_sided`, `remark_2_6_tail_transfer`, `remark_2_6_subgamma` (**Remark 2.6**, Eq. (2.6)), `theorem_2_8`, `theorem_2_8_combined`, `theorem_2_8_exists`, `theorem_2_8_tail_transfer`, `exists_theorem_2_8_witness` (**Theorem 2.8**) |
| `SecondOrderPoincare.lean` | §4 Second-Order Poincaré Non-Uniform Bounds | `theorem_4_1`, `theorem_4_1_combined`, `theorem_4_1_exists`, `exists_theorem_4_1_witness` (**Theorem 4.1**, omitting $\gamma_3, \gamma_4$ as noted in **Remark 4.2**, `main.tex:760-769`), `theorem_4_3`, `theorem_4_3_combined`, `theorem_4_3_exists`, `exists_theorem_4_3_witness` (**Theorem 4.3**) |
| `FractionalBM.lean` | §5.1 Discretized Quadratic Variation of Fractional Brownian Motion | `fbm_quad_var_uniform_bound` (Eq. (5.1), `main.tex:845-854`), `fbm_quad_var_concentration` (`main.tex:869-871`), `theorem_5_1`, `theorem_5_1_literal_z`, `theorem_5_1_polynomial` (**Theorem 5.1**, `main.tex:874-882`), `exists_theorem_5_1_witness` |
| `TwoRunsSeries.lean` | §5.3 Doubly-Infinite Rademacher 2-Run Series Construction | `symRademacherParam`, `symRademacherLaw`, `twoRunsRademacher`, `twoRunsBernoulli`, `twoRunsBernoulli_mul_sub_quarter`, `twoRunsCoeffFourth`, `twoRunsCoeffFourth_norm_sq_div_norm_sq`, `twoRunsTrunc`, `twoRunsVar`, `twoRunsVar_bounds`, `twoRunsVar_pos`, `twoRunsCenteredLp`, `twoRunsNormalized`, `variance_twoRunsNormalized_eq_one` |
| `TwoRuns.lean` | §5.3 Uniform 6th-Moment Bound Eq. (5.2) & Theorem 5.6 | `two_runs_sixth_moment_le` (Eq. (5.2), `main.tex:959-1006`), `theorem_5_6`, `theorem_5_6_tsum`, `theorem_5_6_sequence` (**Theorem 5.6**, `main.tex:1009-1020`), `exists_theorem_5_6_witness` |
| `RandomGraphs.lean` | §5.2 Random Geometric Graphs & §5.4 Erdős–Rényi Subgraph Counts | `SchulteThaleRggConcentrationHypothesis`, `schulteThaleRggConcentrationHypothesis_iff`, `exists_section_5_2_standing_hypotheses_witness`, `not_theorem_5_3_literal_unstandardized`, `not_theorem_5_3_literal`, `theorem_5_3` (**Theorem 5.3**, `main.tex:920-931`), `exists_theorem_5_3_witness`, `not_theorem_5_7_without_psi_lower_bound`, `theorem_5_7` (**Theorem 5.7**, `main.tex:1037-1048`), `exists_theorem_5_7_witness` |

## Formalization Notes

### 1. Section 5.2, Theorem 5.3 (`main.tex:899, 916, 920-931`, `arXiv:2409.09439`)

- **Notation in the compiled source**: In Section 5.2, `main.tex:899` defines $S_n(G)$ as the
  uncentered, unstandardized number of non-induced copies of a connected $q$-vertex graph $G$ in
  $\mathrm{RGG}(\eta_n, r_n)$ on a compact convex window $W \subset \mathbb{R}^d$ with nonempty
  interior under Poisson intensity $t_n \mathrm{Leb}|_W$ ($t_n \to \infty$). Both `main.tex:916`
  (which also prints $e^{-x^2/4}$ for $e^{-z^2/4}$) and `main.tex:926` display $S_n(G)$ inside
  $\mathbb{P}(\cdot > z/2)$ and $|\mathbb{P}(\cdot \le z) - \Phi(z)|$ without writing the
  standardization $F_n := (S_n(G) - \mathbb{E}[S_n(G)])/\sqrt{\mathrm{Var}(S_n(G))}$ required
  by Remark 2.6 (`main.tex:399-415`) and the Schulte–Thäle concentration inequality
  (`arXiv:2304.00876`, unrefereed preprint, Theorem 3.2 & Corollary 4.2, referenced at `main.tex:902-913`).
- **Lean formalization**:
  - `Papers.arxiv_2409_09439.not_theorem_5_3_literal_unstandardized` and
    `Papers.arxiv_2409_09439.not_theorem_5_3_literal`: prove under standard Lean axioms (`0`
    megatheorem axioms, `0` `hST`) that the literal unstandardized display (`S_n(K_2)` vs $\Phi(z)$)
    fails on $W = [-1/2, 1/2] \subset \mathbb{R}^1$ with $r_n = 1$ and $t_n = n + 2$ at $z = 1$.
  - `Papers.arxiv_2409_09439.theorem_5_3`: formalizes Theorem 5.3 directly for the standardized
    subgraph count $F_n$ (`ProbabilityTheory.rggSubgraphNormalized`) for all connected `G` on `Fin q`
    (`q = 1` unconditionally via Poisson Chernoff and `2 ≤ q` taking
    `(hST : Papers.arxiv_2409_09439.SchulteThaleRggConcentrationHypothesis)`), yielding $A_n \ge 0$
    and $c = 3 > 0$ satisfying the uniform Kolmogorov bound (`theorem_2_4`), the second-order
    Poincaré bound (`exists_poissonSecondOrder_rate_bounds`), and the non-uniform bound for
    $z > 0$ (`remark_2_6_tail_transfer` + `hST`).
  - `Papers.arxiv_2409_09439.exists_section_5_2_standing_hypotheses_witness`: unconditionally
    verifies under standard Lean axioms (`0` megatheorems, `0` `hST`) that $d = 1$, $q = 2$,
    $W = [-1/2, 1/2]$, $G = K_2$, $t_n = n + 2$, $r_n = 1$, $v = 1$ satisfy all Section 5.2
    standing hypotheses and $0 < \mathrm{rate}_n$.
  - `Papers.arxiv_2409_09439.exists_theorem_5_3_witness`: instantiates `theorem_5_3` on this
    non-degenerate Section 5.2 configuration.

### 2. Section 5.4, Theorem 5.7 (`main.tex:1026-1048`, `arXiv:2409.09439`)

- **Compiled statement**: Section 5.4 considers a fixed graph $G_0$ with at least one edge in the
  Erdős–Rényi random graph $G(n, p)$, defines $\Psi := \min_{H \subset G_0,\, e_H \ge 1} n^{v_H}
  p^{e_H}$ (`main.tex:1032`) and $q := 1 - p$, and states in Theorem 5.7 (`main.tex:1037-1048`) that
  $$\bigl|\mathbb{P}(F \le z) - \Phi(z)\bigr| \le \frac{C}{(1 + |z|)^k} (q \Psi)^{-1/2}$$
  with a constant $C$ depending only on $k \in \mathbb{N}$ and $G_0$, citing Ruciński (1988,
  Theorem 2) for boundedness of all standardized moments $\mathbb{E}[F^{2k}]$ (`main.tex:1034`).
- **Boundary behavior as $(1 - p)\Psi \to 0$ and repair**: In Ruciński (*Probab. Theory Related
  Fields* 78, 1988, Theorem 2), convergence to $\mathcal{N}(0, 1)$ and uniform boundedness of
  $\mathbb{E}[F^{2k}]$ hold iff $(1 - p)\Psi$ stays bounded away from $0$. When $(1 - p)\Psi \to 0$,
  $\mathbb{E}[F^{2k}]$ diverges like $((1 - p)\Psi)^{-(k - 1)}$: for $G_0 = K_2$ on $n = 2$ vertices
  ($\Psi = 4p$) and $k = 4$, evaluating at $z_p = \frac{1 - p}{2\sqrt{p(1 - p)}}$ as $p \to 0^+$
  gives $|\mathbb{P}(F \le z_p) - \Phi(z_p)| \ge p/2$ whereas $\frac{C}{(1 + |z_p|)^4}
  ((1 - p)\Psi)^{-1/2} = O(C p^{3/2})$, contradicting any $p$-independent constant $C(k, G_0)$.
  Imposing the standard lower bound $(1 - p)\Psi \ge c_0 > 0$ makes $\mathbb{E}[F^{2k}]$ uniformly
  bounded in terms of $(G_0, k, c_0)$ and yields Theorem 5.7 with $C = C(G_0, k, c_0) > 0$.
- **Lean formalization**:
  - `Papers.arxiv_2409_09439.not_theorem_5_7_without_psi_lower_bound`: proves under standard Lean
    axioms (zero megatheorem axioms) that no constant $C > 0$ depending only on $(G_0, k)$
    satisfies Theorem 5.7 uniformly over $p \in (0, 1)$ at $G_0 = K_2$, $k = 4$.
  - `Papers.arxiv_2409_09439.theorem_5_7`: proves the repaired non-uniform Berry–Esseen bound for
    all $G_0 \neq \bot$, $k \in \mathbb{N}$, and $c_0 > 0$ under $c_0 \le (1 - p)\Psi$, accompanied
    by the non-vacuity witness `Papers.arxiv_2409_09439.exists_theorem_5_7_witness`.

## Notes on Auxiliary Hypotheses and Prose Remarks

- **Auxiliary Sobolev Hypotheses (`main.tex:264-268, 287, 371, 390, 485, 509, 735, 779`)**: In
  Theorems 2.1 and 2.2, absolute continuity of the law of $F$ is not needed; in Theorems 2.4, 2.5,
  2.7, 2.8, 4.1, and 4.3, the auxiliary indicator Sobolev assumptions $F f_z(F) \in
  \hat{\mathbb{D}}^{1,2}$ and $F f_z(F) + \mathbf{1}_{\{F > z\}} \in \mathbb{D}^{1,2}$ are
  discharged directly from $F \in \mathbb{D}^{1,2}$ via Lipschitz stability and monotone ramp
  approximation.
- **Section 5.1 Intermediate Inequality (`main.tex:868, 880`)**: On `main.tex:868`,
  $\|f_n \otimes_1 f_n\| \le \frac{1}{\sqrt{8}} A_n$ yields the lower bound
  $c_n(2, f_n) \ge 2^{-9/4} A_n^{-1/2}$ (printed with $\le$), which gives the concentration bound
  at `main.tex:869-871` (`fbm_quad_var_concentration`). In Theorem 5.1 (`main.tex:880`),
  `theorem_5_1` establishes the two-sided $|z|$ bound across all $z \in \mathbb{R}$, from which
  the literal $z$ expression `theorem_5_1_literal_z` follows immediately.
- **Prose Literature Remarks**: The unnumbered prose remark in Section 4 (`main.tex:713-719`)
  briefly recalls the Nourdin–Peccati–Reinert Gaussian second-order Poincaré bound; **Remark 4.2**
  (`main.tex:760-769`, absence of $\gamma_3, \gamma_4$ in Theorem 4.1) is reflected directly in
  `theorem_4_1`; **Remark 5.2** (`main.tex:885-890`), **Remark 5.4** (`main.tex:933-936`),
  **Remark 5.5** (`main.tex:938-941`), and **Remark 5.8** (`main.tex:1050-1054`) are brief prose
  pointers to external examples with details explicitly skipped in `main.tex`.
