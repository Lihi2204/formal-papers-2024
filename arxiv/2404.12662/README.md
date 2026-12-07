# Best Simultaneous Approximation of Functions and a Generalized Minimax Theorem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Shinji Tanimoto**, *Best Simultaneous Approximation of Functions and a Generalized Minimax Theorem* (`arXiv:2404.12662v1`).

## Formalization Notes

One minor statement discrepancy was noted in the compiled LaTeX source (`main.tex`) of Shinji Tanimoto, *Best Simultaneous Approximation of Functions and a Generalized Minimax Theorem* (`arXiv:2404.12662v1`, 2024-04-19). It concerns an omitted hypothesis in the preliminary restatement of a cited minimax lemma and does not affect any of the paper's approximation theorems (Theorems 2, 4, and 5 or Corollary 3), where convexity is explicitly verified before applying the lemma.

### 1. Omitted Convexity Hypothesis in the Restatement of Lemma 1

- **Source location**: `arXiv:2404.12662v1`, Section 1, Lemma 1 (`main.tex`, lines 74–84).
- **Note**: Lemma 1 is stated for convenience as a restatement of Corollary 3.3 of S. Tanimoto, *Uniform approximation and a generalized minimax theorem*, *Journal of Approximation Theory* **45** (1985), 1–10, for an $n$-dimensional compact convex subset $U$ of a Hausdorff topological vector space, a compact Hausdorff space $V$, and a jointly continuous function $J : U \times V \to \mathbb{R}$. The printed text of Lemma 1 omits the hypothesis from [4, Corollary 3.3] that $u \mapsto J(u, v)$ is convex on $U$ for each $v \in V$. (Note that when Lemma 1 is applied in Section 2, line 112, and Section 4, lines 296–297, `main.tex` explicitly verifies that $J$ is convex in its first argument $f$ before invoking Lemma 1.)
  Without convexity of $J(\cdot, v)$ on $U$, the sufficiency direction ($\Leftarrow$) still holds, but the necessity direction ($\Rightarrow$) does not hold in general: on the $1$-dimensional compact convex interval $U = [-1, 1] \subset \mathbb{R}$ ($n = 1$) and two-point compact Hausdorff space $V = \{\mathrm{true}, \mathrm{false}\}$, the piecewise-linear jointly continuous function
  $$J(u, \mathrm{true}) = \min(-u, -2u), \qquad J(u, \mathrm{false}) = \min(2u, u)$$
  has strictly monotone (hence quasiconvex) slices in $u$ and satisfies $\max_{v \in V} J(u, v) = |u|$ on $[-1, 1]$, so $u^* = 0 \in U$ uniquely minimizes $\max_{v \in V} J(u, v)$ over $U$ with minimum value $0$. However, for any nonnegative weights $\lambda_1, \lambda_2$ with $\lambda_1 + \lambda_2 = 1$ and $v^*_1, v^*_2 \in V$, grouping the total weight $\alpha \in [0, 1]$ on $\mathrm{true}$ and $1 - \alpha$ on $\mathrm{false}$ gives $\sum_{i=1}^2 \lambda_i J(1, v^*_i) = 1 - 3\alpha$ and $\sum_{i=1}^2 \lambda_i J(-1, v^*_i) = 3\alpha - 2$, which cannot both be nonnegative ($\frac{2}{3} \le \alpha \le \frac{1}{3}$).
- **Lean witness**: `Papers.arxiv_2404_12662.generalized_minimax_counterexample_without_convexity` (`Papers/arxiv_2404_12662/Minimax.lean`) verifies all hypotheses of the printed Lemma 1 (plus slicewise quasiconvexity) for `minimaxCounterexampleJ` on `Set.Icc (-1 : ℝ) 1` (`n = 1`) and `Bool`, and disproves the existence of `Fin 2` simplex weights satisfying inequality (1).
- **Amended statements**: `Papers.arxiv_2404_12662.generalized_minimax_of_weights` proves the sufficiency direction without convexity, and `Papers.arxiv_2404_12662.generalized_minimax_eq_dim_iff`, `Papers.arxiv_2404_12662.generalized_minimax_subtype_eq_dim_iff`, and `Papers.arxiv_2404_12662.generalized_minimax_pos_weights_eq_dim_iff` (`Papers/arxiv_2404_12662/Minimax.lean`) prove the full equivalence under `∀ v : V, ConvexOn ℝ U (fun u ↦ J u v)`.

## Source & Attribution

- **Title**: *Best Simultaneous Approximation of Functions and a Generalized Minimax Theorem*
- **Author(s)**: Shinji Tanimoto (Department of Mathematics, University of Kochi, former affiliation)
- **Copyright**: Copyright © 2024 Shinji Tanimoto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.12662 (`arXiv:2404.12662v1`, posted 2024-04-19); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2404_12662.lean` and `Papers/arxiv_2404_12662/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from `arXiv:2404.12662v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, corollaries, and theorems of `arXiv:2404.12662v1` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproven conjecture assumptions. All paper-specific declarations reside in `namespace Papers.arxiv_2404_12662`:

- **Section 1 — Generalized minimax theorem and envelope reduction**:
  - Formalization of the `(n + 1)`-point saddle-point minimax characterization (`generalized_minimax_eq_dim_iff`, `generalized_minimax_subtype_eq_dim_iff`, `generalized_minimax_iff`) for an `n`-dimensional compact convex subset $U$ of a Hausdorff real topological vector space $E$, a nonempty compact space $V$, and a jointly continuous payoff $J : U \times V \to \mathbb{R}$ convex in its first argument, proved via Helly's theorem on `vectorSpan ℝ U`, Sion's minimax theorem, and Cantor's compact intersection property.
  - Positive-weight reduction (`generalized_minimax_pos_weights_eq_dim_iff`) discarding zero coordinates to obtain $1 \le k \le n + 1$ strictly positive weights summing to $1$.
  - Reduction of simultaneous uniform approximation for real-valued families with continuous attained pointwise envelopes $\inf_{a \in A} f_a$ and $\sup_{a \in A} f_a$ to two-function approximation (`isUniformBSA_two_envelopes_iff`).
- **Section 2 — Uniform BSA characterization in $C(X, Y)$**:
  - Simultaneous uniform error `maxUniformError` and best simultaneous approximation `IsUniformBSA` on `C(X, Y)` for compact `X` and normed real vector space `Y`, including finite-dimensional existence (`exists_isUniformBSA`) and double-supremum equivalence over $A \times X$ (`isUniformBSA_iff_iSup_prod`).
  - Characterization theorem (`isUniformBSA_iff_exists_posSimplexWeight`) characterizing uniform BSAs from an $n$-dimensional subspace $H \subseteq C(X, Y)$ by $1 \le k \le n + 1$ extremal pairs $(a_i, x_i) \in A \times X$ and positive simplex weights $\lambda_i$.
  - Finite-family simplex reduction (`convexCombFamily`, `isUniformBSA_fin_iff_exists_posSimplexWeight`) reducing simultaneous approximation of $g_1, \dots, g_\ell \in C(X, Y)$ to the compact simplex $A = \Delta^{\ell - 1}$.
- **Section 3 — Inner-product characterization and strong unicity in Haar subspaces**:
  - Inner-product characterization (`isUniformBSA_inner_iff_exists_posSimplexWeight`, `isUniformBSA_real_iff_exists_posSimplexWeight`) replacing the weighted norm inequality with weighted inner-product orthogonality $\sum_{i=1}^k \lambda_i \langle f_{a_i}(x_i) - f^*(x_i), f(x_i)\rangle = 0$ for all $f \in H$.
  - Basis-free Lagrange interpolation and 1D/2D determinantal characterizations of Haar subspaces (`ContinuousMap.IsHaarSubspace` via `isHaarSubspace_iff_existsUnique_eval_of_exists_injective`, `isHaarSubspace_span_singleton_iff`, `isHaarSubspace_span_pair_iff`).
  - Strong unicity theorem (`exists_strongUnicity_of_isHaarSubspace`) establishing $k = n + 1$ and the existence of $\gamma > 0$ such that $\max_{a \in A} \|f_a - h\| \ge \max_{a \in A} \|f_a - f^*\| + \gamma \|f^* - h\|$ for all $h \in H$ whenever the $k$ extremal nodes are distinct and the optimal simultaneous error is nonzero, together with strict uniqueness and Lipschitz stability corollaries and a two-dimensional Haar benchmark (`strongUnicityBenchmark_nonvacuous`).
- **Section 4 — BSA characterization in $L^p(S, m)$**:
  - Simultaneous $L^p$ approximation (`maxLpError`, `IsLpBSA`, `exists_isLpBSA`) on $\sigma$-finite measure spaces $(S, m)$ for $1 \le p < \infty$ with Hölder conjugate exponent $q \in (1, \infty]$.
  - Genuine weak-* topology $\sigma(L^q(S, m), L^p(S, m))$ (`WeakStarLp`), weak-* compactness of the closed unit ball $G = \{g \in L^q(S, m) : \|g\|_q \le 1\}$ (`isCompact_lpDualUnitBall`), norming duality $\|f\|_p = \max_{g \in G} \int_S g f \, dm$ (`exists_norm_le_one_integral_mul_eq_norm`, `ciSup_integral_lpDualUnitBall_eq_norm`), and joint continuity of $J(f, a, g) = \int_S g(f_a - f)\, dm$ on $L^p(S, m) \times A \times G$ (`continuous_lpPayoff_on_unitBall`).
  - Characterization theorem (`isLpBSA_characterization_iff`, `isLpBSA_conjExponent_characterization_iff`) characterizing $L^p$ BSAs by $1 \le k \le n + 1$ parameters $a_i \in A$, unit-ball dual witnesses $g_i \in G$, and positive simplex weights $\lambda_i$ satisfying $\int_S (\sum_{i=1}^k \lambda_i g_i) h \, dm = 0$ on $H$ and extremal norm attainment, together with non-finite-measure $(\mathbb{R}, \mathrm{volume})$ benchmarks at $p = 1$ and $p = 2$ (`lpBSA_volume_L1_benchmark`, `lpBSA_volume_L2_benchmark`).

## Section-to-Module Mapping

| Paper Section (`arXiv:2404.12662v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2404_12662.lean` | Re-exports all four modules below |
| §1 Generalized minimax theorem (Lemma 1 & positive-weight remark) | `Papers/arxiv_2404_12662/Minimax.lean` | `IsSimplexWeight`, `IsPosSimplexWeight`, `generalized_minimax_eq_dim_iff`, `generalized_minimax_subtype_eq_dim_iff`, `generalized_minimax_pos_weights_eq_dim_iff`, `generalized_minimax_counterexample_without_convexity` |
| §1 Envelope discussion & §2 Characterization theorem in $C(X, Y)$ (Theorem 2 & finite-family reduction) | `Papers/arxiv_2404_12662/UniformCharacterization.lean` | `maxUniformError`, `IsUniformBSA`, `exists_isUniformBSA`, `uniformObjective`, `isUniformBSA_iff_exists_posSimplexWeight`, `convexCombFamily`, `isUniformBSA_fin_iff_exists_posSimplexWeight`, `isUniformBSA_two_envelopes_iff`, `uniformBSABenchmark_nonvacuous` |
| §3 Inner-product BSA & strong unicity in Haar subspaces (Corollary 3 & Theorem 4) | `Papers/arxiv_2404_12662/StrongUnicity.lean` | `isUniformBSA_inner_iff_exists_posSimplexWeight`, `isUniformBSA_real_iff_exists_posSimplexWeight`, `isHaarSubspace_iff_existsUnique_eval_of_exists_injective`, `isHaarSubspace_span_singleton_iff`, `isHaarSubspace_span_pair_iff`, `exists_strongUnicity_of_isHaarSubspace`, `strongUnicityBenchmark_nonvacuous` |
| §4 BSA on $L^p$-spaces (Properties (a)–(b) & Theorem 5) | `Papers/arxiv_2404_12662/LpCharacterization.lean` | `maxLpError`, `IsLpBSA`, `WeakStarLp`, `lpDualUnitBall`, `isCompact_lpDualUnitBall`, `exists_norm_le_one_integral_mul_eq_norm`, `lpPayoff`, `isLpBSA_characterization_iff`, `lpBSA_volume_L1_benchmark`, `lpBSA_volume_L2_benchmark` |

See `## Formalization Notes` for one minor statement discrepancy noted during formalization of `arXiv:2404.12662v1`.
