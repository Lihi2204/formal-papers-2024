# Joint Parameter Estimations for Spin Glasses (`arXiv:2406.10760`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Wei-Kuo Chen, Arnab Sen, and Qiang Wu,
*Joint parameter estimations for spin glasses* (`arXiv:2406.10760`).

## Formalization Notes

Source: Wei-Kuo Chen, Arnab Sen, and Qiang Wu, *Joint parameter estimations for spin glasses*,
`arXiv:2406.10760` (`main.tex`).

The four items below document discrepancies in compiled statements of `main.tex` that are
not valid under the stated hypotheses as printed under the paper's standing assumptions. Each discrepancy is
accompanied by a compiling counterexample in `Papers/arxiv_2406_10760/Errata.lean` and the
corresponding amended theorem in the main formalization.

---

### 1. Trailing $-\log 2$ instead of $-N \log 2$ in the log-pseudolikelihood (`eq:likeli`)

- **Location**: `main.tex`, Section 1.2, equation `eq:likeli`
  (line 122).
- **Printed statement**:
  $$\log \prod_{i=1}^N P_{\beta, h}(\sigma_i \mid \sigma_{-i})
  = \sum_{i=1}^N \Bigl(\sigma_i (\beta m_i(\sigma) + h)
  - \log \cosh(\beta m_i(\sigma) + h)\Bigr) - \log 2.$$
- **Note**: Each single-site conditional factor contributes $-\log 2$ via
  $\log(2 \cosh(\beta m_i(\sigma) + h)) = \log \cosh(\beta m_i(\sigma) + h) + \log 2$, so summing
  over $i = 1, \dots, N$ yields $-N \log 2$ rather than $-\log 2$.
- **Counterexample**: `Papers.arxiv_2406_10760.erratum_eq_likeli_log_two_counterexample`
  (`Papers/arxiv_2406_10760/Errata.lean`), evaluated on $V = \mathrm{Fin}\,2$ with $J = 0$,
  $\beta = 1$, $h = 0$, and $\sigma \equiv +1$, where the exact conditional-product
  log-pseudolikelihood equals $-2 \log 2 \ne -\log 2$.
- **Formalization**: `Papers.arxiv_2406_10760.pseudolikelihood_eq_sum_log_condProb`
  (`Papers/arxiv_2406_10760/Pseudolikelihood.lean`) defines and proves the exact identity with
  $-|V| \log 2$. Since this additive constant does not depend on $(\beta, h)$, all score and
  Hessian equations downstream are unaffected.

---

### 2. Omission of the maximum-degree bound $d_{\max} \le C d$ in Theorem 1.5 (`thm:TN-check`)

- **Location**: `main.tex`, Section 1.3, Theorem 1.5
  (`\label{thm:TN-check}`, lines 372–382).
- **Printed statement**: Assumes equation `eq:disorder-cond` on $G$, Assumption `ass:graph` $(i)$
  ($d \gg \log N$), and $d \to \infty$, without stating Assumption `ass:graph` $(ii)$
  ($d_{\max} \le C d$), and concludes that $\mathbb{P}(\min_\sigma \widetilde{T}_N(\sigma) \le c_0)
  \le K \exp(-c N)$ for some $c_0, c, K > 0$.
- **Note**: Without $d_{\max} \le C d$, the graph can concentrate all edges on a
  vanishing fraction of vertices while still satisfying $d \gg \log N$ and $d \to \infty$.
  Specifically, letting $\mathcal{G}_N$ be the disjoint union of a clique on
  $k = \lfloor \sqrt{N} \rfloor \cdot \lfloor \sqrt{\lfloor \sqrt{N} \rfloor} \rfloor
  = \Theta(N^{3/4})$ vertices and $N - k$ isolated vertices with i.i.d. symmetric Rademacher
  disorder $G_N$, we have $d_N = \Theta(\sqrt{N}) \gg \log N$ and `eq:disorder-cond`, yet for
  every realization of $G_N$ and every $\sigma$, all $N - k$ isolated vertices have
  $m_i(\sigma) = 0$, forcing $\widetilde{T}_N(\sigma) \le O(k / N) = O(N^{-1/4}) \to 0$
  deterministically. The Section 4 proof in `main.tex` (Lemma 4.2, Propositions 4.4, 4.5, and 4.8)
  explicitly uses $d_{\max} \le C d$.
- **Counterexample**: `Papers.arxiv_2406_10760.erratum_thm_TN_check_missing_deg_bound_counterexample`
  (`Papers/arxiv_2406_10760/Errata.lean`).
- **Formalization**: `Papers.arxiv_2406_10760.thm_TN_check`
  (`Papers/arxiv_2406_10760/HessianLowerBound.lean`) includes the maximum-degree condition
  $d_{\max} \le C d$ (Assumption `ass:graph` $(ii)$) together with $d \to \infty$ and
  $|V_n| \to \infty$. (In the Section 4.3 proof at `main.tex` line 1906, expanding
  $\frac{(c'')^2}{N^2} \sum_{i, j \in B_\sigma} (m_i - m_j)^2$ yields
  $\frac{2 (c'')^2 |B_\sigma|}{N^2} \sum_{i \in B_\sigma} (m_i - \bar{m}_{B_\sigma})^2$ rather
  than $\frac{2 (c'')^2}{N} \sum_{i \in B_\sigma} (m_i - \bar{m}_{B_\sigma})^2$; using
  $|B_\sigma| \ge |T|/2 \ge N / (32 C)$ gives the valid factor $(c'')^2 / (16 C N)$, which
  adjusts only the positive constant $c_0$.)

---

### 3. Inverted normalization constant in Remark 1.6 (continuous sphere $S_N$)

- **Location**: `main.tex`, Section 1.3, Remark 1.6 (line 389).
- **Printed statement**: Sets $\sigma^* = \gamma J^{-1} \mathbf{1}$ with
  $\gamma := N^{-1/2} \|J^{-1} \mathbf{1}\|$ to produce a point on the sphere
  $S_N = \{\sigma \in \mathbb{R}^N : \|\sigma\|^2 = N\}$.
- **Note**: With $\gamma = N^{-1/2} \|J^{-1} \mathbf{1}\|$, one obtains
  $\|\sigma^*\|^2 = N^{-1} \|J^{-1} \mathbf{1}\|^4$, which does not equal $N$ in general. The
  correct normalization is the reciprocal $\gamma = \sqrt{N} / \|J^{-1} \mathbf{1}\|$.
- **Counterexample**: `Papers.arxiv_2406_10760.erratum_remark_sphere_scaling_counterexample`
  (`Papers/arxiv_2406_10760/Errata.lean`), evaluated on $V = \mathrm{Fin}\,2$ with the symmetric
  zero-diagonal nonsingular matrix $J = \begin{pmatrix} 0 & 2 \\ 2 & 0 \end{pmatrix}$, where the
  printed scaling gives $\|\gamma J^{-1} \mathbf{1}\|_2^2 = 1/8 \ne 2$, while the reciprocal
  scaling satisfies $\|\sigma^*\|_2^2 = 2$ and yields $\widetilde{T}_2(\sigma^*) = 0$.
- **Formalization**: `Papers.arxiv_2406_10760.continuousSphere_exists_detTildeTN_eq_zero`
  (`Papers/arxiv_2406_10760/Pseudolikelihood.lean`) proves the Remark 1.6 conclusion using
  $\gamma = \sqrt{|V|} / \|J^{-1} \mathbf{1}\|_2$.

---

### 4. Omission of a positive entry-variance lower bound in Theorem 1.7 (`thm:conclu`)

- **Location**: `main.tex`, Section 1.3, Theorem 1.7
  (`\label{thm:conclu}`, lines 400–407).
- **Printed statement**: Assumes only that (1) $G$ is a symmetric $\kappa^2$-sub-Gaussian random
  matrix with vanishing diagonal and (2) Assumption `ass:graph` holds, and concludes that with
  $\mathbb{P}$-probability tending to $1$ the bivariate MPLE $(\hat{\beta}(\tau), \hat{h}(\tau))$
  is jointly $\sqrt{N}$-consistent.
- **Note**: The sub-Gaussian MGF condition $\mathbb{E}[e^{t G_{ij}}] \le e^{\kappa^2 t^2/2}$
  places only an upper bound on the variance of $G_{ij}$, so the identically zero matrix $G \equiv 0$
  satisfies both (1) and (2) on complete graphs. When $G \equiv 0$, $J = 0$, $m_i(\sigma) \equiv 0$,
  and the score function $S(\beta, h \mid \sigma) \equiv 0$ is independent of $\beta$, so no unique
  MPLE exists for any spin configuration $\sigma$ and MPLE existence has probability $0$. To invoke
  Theorem 1.5 (`thm:TN-check`), the entry variances must be uniformly bounded away from $0$.
- **Counterexample**: `Papers.arxiv_2406_10760.erratum_thm_conclu_zero_disorder_counterexample`
  (`Papers/arxiv_2406_10760/Errata.lean`).
- **Formalization**: `Papers.arxiv_2406_10760.thm_conclu_quenched` and
  `Papers.arxiv_2406_10760.thm_conclu_annealed` (`Papers/arxiv_2406_10760/MainResults.lean`)
  include the sharp uniform variance lower bound $\sigma_0^2 \le \mathbb{E}[G_{ij}^2]$ for some
  $\sigma_0 > 0$ (which covers the unit-variance normalization $\mathbb{E}[G_{ij}^2] = 1$ used in
  Theorem 1.5 and Example 1.8).

## Source & Attribution

- **Title**: *Joint parameter estimations for spin glasses*
- **Author(s)**: Wei-Kuo Chen, Arnab Sen, Qiang Wu
- **Copyright**: Copyright © 2025 Wei-Kuo Chen, Arnab Sen, Qiang Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.10760 (`arXiv:2406.10760v2`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, proposition, theorem, corollary, example, and remark in
`main.tex` is formalized and proved under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or megatheorems. All
paper declarations live in `namespace Papers.arxiv_2406_10760` and are exported via
`Papers/arxiv_2406_10760.lean`.

Four minor statement discrepancies in `main.tex` (the trailing $-\log 2$ in `eq:likeli`, the
omitted maximum-degree bound $d_{\max} \le C d$ in Theorem 1.5, the inverted continuous-sphere
scaling factor in Remark 1.6, and the omitted entry-variance lower bound in Theorem 1.7) are
repaired in the main theorems and documented with compiling counterexamples in
[Formalization Notes](#formalization-notes) and `Papers/arxiv_2406_10760/Errata.lean`. For Example 1.8, the
classical Sherrington–Kirkpatrick model (complete graph with i.i.d. standard Gaussian disorder) is
explicitly constructed and verified as a joint non-vacuity witness for Theorem 1.7
(`example_classical_SK_mple_consistency`); the subsequent sentence mentioning the diluted
Erdős–Rényi SK model is an informal application of Theorem 1.7 to random graphs.

## Module Structure

### Paper modules (`Papers/arxiv_2406_10760/`)

| Module | Source section | Key results |
| --- | --- | --- |
| `Defs.lean` | Sections 1.1–1.3 | `SatisfiesSpinGlassGraphAssumptions`, `IsTightRatio`, `IsBoundedAwayInProb`, `disorderCouplingMatrix`, `IsSubgaussianSymmMatrix`, `IsThirdMomentSymmMatrix`, `spinGlassGibbsMeasure`, `localField`, `pseudolikelihood`, `scoreBeta`, `scoreField`, `negHessian`, `tildeTN`, `unweightedTN`, `IsMPLE`, `mple` |
| `Pseudolikelihood.lean` | Sections 1.2–1.3 | Conditional-product formula (`eq:likeli`), score/Hessian derivatives (`eq:score`, `eq:score2`, `eq:det-hess`), variational identity for $T_N$ (`eq:inf_representation`), eigenvalue bound (`eq:mineig_bd1`), strict concavity, MPLE characterization, Remark 1.6 (`continuousSphere_exists_detTildeTN_eq_zero`) |
| `CavityConcentration.lean` | Section 2.1 | Lemma 2.1 (`spinGlassExpect_sq_sum_sub_condLocalExpect_le`), Corollary 2.2 (`spinGlassExpect_scoreBeta_sq_le`, `spinGlassExpect_scoreField_sq_le`, `isTightRatio_abs_scoreBeta_sqrt`, `isTightRatio_abs_scoreField_sqrt`) |
| `MPLEExistence.lean` | Section 2.2 | Lemma 2.3 (`exists_isMPLE_of_four_sites`), Lemma 2.4 (`exists_gap_intervals_of_detTildeTN_ge`), Theorem 1.1 existence (`prob_not_exists_isMPLE_le_of_norm_le`, `tendsto_prob_exists_isMPLE_one`) |
| `MPLEConsistency.lean` | Section 2.3 | Lemma 2.5 (`exists_restricted_dispersion_ge_half`), Theorem 1.1 (`prob_mple_error_gt_le_of_norm_le`, `thm_exs_cons_joint`, `thm_exs_cons`) |
| `OperatorNorm.lean` | Section 3 | Lemma 3.2 (`integral_l2_opNorm_disorderCouplingMatrix_le`), Lemma 3.3 (`prob_abs_l2_opNorm_disorderCouplingMatrix_sub_mean_ge_le`), Theorem 1.4 (`thm_J_norm`, `tendsto_prob_l2_opNorm_le_one`) |
| `GraphPartition.lean` | Section 4.1 | Definition 4.1 (`IsGoodVertexSubset`), Lemma 4.3 (`exists_balanced_cut_ge_half_edges`), Lemma 4.2 (`exists_good_vertex_subset`) |
| `SmallBallBound.lean` | Section 4.2 | Proposition 4.4 (`prob_min_subvector_localField_le_of_good`, `prop_TN_reduced`), Proposition 4.5 (`prob_min_unweightedTN_le_single`, `prop_TN`) |
| `HessianLowerBound.lean` | Section 4.3 | Proposition 4.8 (`prob_exists_spin_few_bounded_localFields_le_of_good`, `prop_mi_bound`), Theorem 1.5 (`prob_min_tildeTN_le_single`, `thm_TN_check`, `prob_min_tildeTN_le_of_var_ge`) |
| `MainResults.lean` | Section 1.3 | Theorem 1.7 (`thm_conclu_quenched`, `thm_conclu_annealed`), Example 1.8 (`skGaussianMeasure`, `skGaussianMatrix`, `example_classical_SK_mple_consistency`), Remark 1.9 (`remark_curie_weiss_nonidentifiability`) |
| `Errata.lean` | Formalization Notes | Compiling counterexamples for all four documented discrepancies in `## Formalization Notes` |

### Supporting reusable library modules (`PaperLib/`)

All cited textbook concentration, anti-concentration, and random-matrix results used in Sections 3
and 4 are proved directly under standard Lean axioms in reusable `PaperLib` modules:

- `PaperLib.Probability.RandomMatrix.WalkTraceMoment`: even trace-moment bounds for symmetric
  random matrices with independent centered entries via closed-walk tree encodings.
- `PaperLib.Probability.RandomMatrix.SubgaussianOpNorm`: Bandeira–van Handel (2016) Corollary
  3.3 expected operator-norm bound for structured symmetric sub-Gaussian random matrices.
- `PaperLib.Probability.Concentration.SubgaussianConvex`: convex Euclidean-Lipschitz
  concentration for independent sub-Gaussian vectors (Proposition A.1 of Chen–Dey–Granovsky 2023).
- `PaperLib.Probability.AntiConcentration.LinearSmallBall`: Berry–Esseen small-ball estimate
  for linear combinations of independent third-moment random variables (Rudelson–Vershynin 2008
  Corollary 2.9).
