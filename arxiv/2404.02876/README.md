# Sensing Resource Allocation Against Data-Poisoning Attacks in Traffic Routing

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Sensing Resource Allocation Against Data-Poisoning Attacks in Traffic
Routing* (`arXiv:2404.02876v2`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source of Yue Yu,
Adam J. Thorpe, Jesse Milzman, David Fridovich-Keil, and Ufuk Topcu, *Sensing Resource Allocation
Against Data-Poisoning Attacks in Traffic Routing* (`arXiv:2404.02876v2`), together with compiling
Lean 4 counterexamples and adjusted formulations. All source citations refer strictly to the active
compiled LaTeX of `arXiv:2404.02876v2`.

---

### 1. Clustering Objective in Optimization

- **Source location (`arXiv:2404.02876v2`)**: `selection/selection.tex`, lines 88--92.
- **Printed statement**:
  $$\underset{v^1, v^2, \ldots, v^{n_c}}{\mathrm{minimize}} \; \sum_{j=1}^{n_c} \sum_{i=1}^{n_a}
  \|v^i - \hat{z}^j_\star\|_1.$$
- **Note**: In addition to the swapped summation indices (`i` and `j`), summing over all
  pairs `(k, i)` rather than taking the minimum over cluster centers `k` for each attack `i`
  decouples the centers `v^1, ..., v^{n_c}` completely: every minimizer simply sets every center
  equal to a single coordinatewise median of `{\hat{z}^i_\star}_{i=1}^{n_a}`, rather than
  partitioning the attack flows into `n_c` distinct clusters whose `\epsilon`-balls cover all
  `\hat{z}^i_\star`.
- **Lean witness**: `Papers.arxiv_2404_02876.printedClusterObjective_decouples_witness` in
  `Papers/arxiv_2404_02876/SensorAllocation.lean` constructs two distinct flows `z^0 = 0` and
  `z^1 = 2` with `n_c = 2` where the collapsed centers `(1, 1)` achieve the exact same printed
  objective value (`4`) as the separated centers `(0, 2)`, whereas the repaired $k$-medians
  objective `Papers.arxiv_2404_02876.kMediansClusterObjective` (`∑_i min_k ‖v^k - z^i‖₁`) strictly prefers
  `(0, 2)` (value `0`) over `(1, 1)` (value `2`).
- **Formalization**: Formalized the repaired $k$-medians objective
  `Papers.arxiv_2404_02876.kMediansClusterObjective` alongside `Papers.arxiv_2404_02876.attackCluster` and
  `Papers.arxiv_2404_02876.trivial_exact_clustering`.

---

### 2. Difference Matrix Entry vs. Gaussian Kullback–Leibler Divergence

- **Source location (`arXiv:2404.02876v2`)**: `selection/selection.tex`, lines 130--135.
- **Printed statement**:
  $$M_{ij} = (\xi^{pj} - \xi^{qj})^\top (\Lambda^{pj} + \Lambda^{qj})^\dagger (\xi^{pj} - \xi^{qj}),$$
  followed by the prose claim: *"The value $M_{ij}$ gives the Kullback–Leibler divergence between
  distribution $\mathcal{N}(\xi^{pj}, \Lambda^{pj})$ and distribution
  $\mathcal{N}(\xi^{qj}, \Lambda^{qj})$."*
- **Note**: For two nondegenerate multivariate Gaussians $\mathcal{N}(\xi_1, \Lambda_1)$
  and $\mathcal{N}(\xi_2, \Lambda_2)$ on $\mathbb{R}^{n_s}$, the Kullback–Leibler divergence is
  $$\mathrm{KL}\bigl(\mathcal{N}(\xi_1, \Lambda_1) \| \mathcal{N}(\xi_2, \Lambda_2)\bigr)
  = \frac{1}{2}\Bigl(\log \frac{\det \Lambda_2}{\det \Lambda_1} - n_s +
  \mathrm{tr}(\Lambda_2^{-1} \Lambda_1) +
  (\xi_2 - \xi_1)^\top \Lambda_2^{-1} (\xi_2 - \xi_1)\Bigr).$$
  When $\Lambda_1 = \Lambda_2 = \Lambda$ (which holds in the paper's Section 4.1 zip-code model
  where $\sigma^i = \frac{1}{10} c$ is independent of $i$), we have
  $(\Lambda + \Lambda)^{-1} = \frac{1}{2}\Lambda^{-1}$ and therefore $M_{ij}$ agrees **exactly**
  with $\mathrm{KL}(\mathcal{N}(\xi_1, \Lambda) \| \mathcal{N}(\xi_2, \Lambda))$. However, when
  $\Lambda_1 \neq \Lambda_2$, the printed formula $M_{ij}$ omits the trace and log-determinant
  terms and uses $(\Lambda_1 + \Lambda_2)^{-1}$ instead of $\Lambda_2^{-1}$, so it can vanish even
  when the two distributions differ and have strictly positive KL divergence.
- **Lean witness**: `Papers.arxiv_2404_02876.exists_differenceEntry_ne_klDiv_diff_cov` in
  `Papers/arxiv_2404_02876/SensorAllocation.lean` exhibits $\xi_1 = \xi_2 = 0 \in \mathbb{R}^1$
  with $\Lambda_1 = (1)$ and $\Lambda_2 = (2)$ (both positive definite), proving
  `differenceEntry ξ₁ ξ₂ Λ₁ Λ₂ = 0` while
  `(klDiv (multivariateGaussian ξ₁ Λ₁) (multivariateGaussian ξ₂ Λ₂)).toReal > 0`.
- **Formalization**: `Papers.arxiv_2404_02876.differenceEntry_eq_klDiv_same_cov` proves the sharp equal-covariance
  identity, and `Papers.arxiv_2404_02876.zipCodeAttack_differenceEntry_eq_klDiv` verifies that this exact
  KL identification holds throughout the Section 4.1 attack model.

---

### 3. Sensing Selection Matrix Definition (`selection/optimal_routing.tex`, lines 8--13)

- **Source location (`arXiv:2404.02876v2`)**: `selection/optimal_routing.tex`, lines 8--13 and
  lines 34--36.
- **Printed statement**: Defines $E \in \mathbb{R}^{n_m \times n_l}$ by
  $$E_{ij} = \begin{cases} 1, & \text{if } j \in \mathcal{M}, \\ 0, & \text{otherwise,} \end{cases}$$
  and subsequently writes $\det(E \mathrm{diag}(\sigma^i \odot \sigma^i) E^\top)$ in the
  denominator of the multivariate Gaussian likelihood.
- **Note**: Because the printed condition `$j \in \mathcal{M}$` does not depend on the row
  index $i$, every row of $E$ is identical. Consequently, whenever $n_m = |\mathcal{M}| \ge 2$,
  the matrix $E \mathrm{diag}(\sigma^i \odot \sigma^i) E^\top$ has rank at most $1$ and
  determinant $0$, making the likelihood denominator vanish.
- **Lean witness**: `Papers.arxiv_2404_02876.printedSensingMatrix_det_zero_witness` in
  `Papers/arxiv_2404_02876/PostSensingRouting.lean` verifies that for $n_m = n_l = 2$ and
  $\sigma^i = (1, 1)$, the printed matrix $E$ with identical rows yields
  `(E * D * Eᵀ).det = 0`.
- **Formalization**: Formalized $E$ (`Papers.arxiv_2404_02876.sensingMatrix`) as the row-indexed selection matrix
  $E_{kj} = 1$ iff link $j$ is the $k$-th link of $\mathcal{M}$ (matching
  `\label{eqn: selection matrix}`), under which `Papers.arxiv_2404_02876.sensedCov_posDef` proves positive
  definiteness and `Papers.arxiv_2404_02876.attackLikelihood_eq_multivariateGaussianPDFReal` recovers the
  exact multivariate Gaussian density.

---

### 4. Minor Notational Typos Handled Quietly in Formalization

The following minor typographical slips in `arXiv:2404.02876v2` have clear intended meanings from
surrounding equations and are noted for completeness:

- `routing/routing.tex`, line 26: prose refers to `$F_{ij}$` immediately before display
  `\label{eqn: rod incidence}`, which correctly defines `$H_{ij}$`.
- `selection/selection.tex`, line 31 and line 126: covariance is
  written `diag(σ^i)` instead of `diag(σ^i ⊙ σ^i)` (line 25 and `\label{eqn: exp link cost}` on
  lines 38--40 correctly use squared standard deviations `(σ^i_j)^2`).
- `selection/selection.tex`, line 149: prose writes `$q \in \mathbb{R}^{n_p}$` for the subnetwork
  cost vector instead of `$q \in \mathbb{R}^{n_g}$` (used in `qᵀ x ≤ γ` with `x ∈ {0, 1}^{n_g}`
  on line 146).
- `selection/optimal_routing.tex`, line 35: the quadratic form in the
  Gaussian exponent is written `‖E μ^i - o‖^2_{Σ}` for `Σ = E diag(σ^i ⊙ σ^i) Eᵀ`, following the
  paper's convention for the Mahalanobis quadratic form `(o - E μ^i)ᵀ Σ⁻¹ (o - E μ^i)` matching
  the multivariate Gaussian density of `o = E a`.
- `experiments/experiments.tex`, lines 76--77: `$N^i_{ij}$` reuses the attack-type index `i` as
  the matrix row index; formalized with distinct indices `k, l` in
  `Papers.arxiv_2404_02876.subnetworkMaskMatrix`.

## Source & Attribution

- **Title**: *Sensing Resource Allocation Against Data-Poisoning Attacks in Traffic Routing*
- **Author(s)**: Yue Yu, Adam J. Thorpe, Jesse Milzman, David Fridovich-Keil, and Ufuk Topcu
- **Copyright**: Copyright © 2024 Yue Yu, Adam J. Thorpe, Jesse Milzman, David Fridovich-Keil, and
  Ufuk Topcu (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: [https://arxiv.org/abs/2404.02876](https://arxiv.org/abs/2404.02876)
  (`arXiv:2404.02876v2`, published 2024-04-03)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source material is provided as-is without warranties of any
  kind; see Section 5 (Disclaimer of Warranties and Limitation of Liability) of the CC BY 4.0
  license at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (all `.lean` modules under
  `Papers/arxiv_2404_02876/`, `Papers/arxiv_2404_02876.lean`, and `README.md`) is an
  AI-generated formalization adapted from `arXiv:2404.02876v2`, translating the mathematical
  models, equations, and theoretical claims into machine-checked Lean 4 definitions and proofs.
  No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: All mathematical definitions, optimization problems, Gaussian moment and
  pushforward identities, convexity/existence/uniqueness theorems, Kullback–Leibler divergence
  comparisons, and lexicographic binary allocation properties from Sections 2, 3, and 4.1 of
  `arXiv:2404.02876v2`, together with compiling Lean counterexamples and adjusted formulations for
  discrepancies in the printed equations (`## Formalization Notes`).
- **Outside scope**: Numerical Mosek solver outputs and empirical plots on the external 416-node,
  914-link Anaheim benchmark transportation dataset (Section 4.2, Figs. 2--4).

## Module Overview

| Module | Paper Section | Key Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2404_02876.Routing` | Sections 2, 3.1 | Directed links, OD pairs, routes, link-route (`F`) and route-OD (`H`) incidence matrices, BPR cost kernel `φ_j`, compactness of the feasible route-flow polytope, system-optimal routing existence, exact fourth-moment derivation `𝔼[φ_j(y_j + f̂_j - a_j)] = ψ_j^i(y_j)` under `ProbabilityTheory.gaussianReal`, equivalence of stochastic and deterministic best-response problems, strict convexity and uniqueness of optimal link flows, and a 3-node/3-link/2-route non-vacuity witness. |
| `Papers.arxiv_2404_02876.SensorAllocation` | Sections 3.1--3.3 | `ℓ₁` route-flow clustering, counterexample to the printed double-sum objective in `\label{opt: cluster}` vs. repaired `k`-medians objective, `ε`-ball clusters `C_j`, same/distinct-cluster pair sets `Q`/`P`, subnetwork selection matrices `S^j`, Gaussian pushforward `S^j a ~ N(ξ^{ij}, Λ^{ij})`, difference matrix `M`, exact KL-divergence match under equal covariances (`differenceEntry_eq_klDiv_same_cov`), counterexample for unequal covariances (`exists_differenceEntry_ne_klDiv_diff_cov`), lexicographic binary sensor allocation existence, lower-level characterization, budget monotonicity, full-budget optimality, and a strict tie-breaking witness. |
| `Papers.arxiv_2404_02876.PostSensingRouting` | Sections 3.4, 4.1 | Sensed link set `M`, row-indexed sensing matrix `E` (and rank-1 determinant-zero witness for the printed row-independent matrix), Gaussian observation law `o = E a`, exact identification of `attackLikelihood` with `TauCeti.Probability.multivariateGaussianPDFReal`, positivity and unit-sum normalization of likelihood weights `ω^i`, post-sensing routing objective, existence and link-flow uniqueness, boundary reductions to ground-truth routing (`M = univ`) and single-type best response (`M = ∅`), and the Section 4.1 zip-code attack model (`μ^i = 30 N^i c`, `σ^i = (1/10) c`) with exact KL-divergence correspondence. |
| `Papers.arxiv_2404_02876` | Umbrella | Re-exports all three modules above. |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2404_02876'
lake exe axioms --module 'Papers.arxiv_2404_02876'
```
