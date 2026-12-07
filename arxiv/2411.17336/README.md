# Formalization of `arXiv:2411.17336v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of every mathematical model, order parameter,
frame/time-rescaling reduction, equilibrium characterization, Jacobian derivation, eigenvalue
spectrum, bifurcation curve, and analytical stability/existence boundary in Anwar, Ghosh, and
O'Keeffe, *On forced swarmalators that move in higher-dimensional spaces* (`arXiv:2411.17336v1`,
compiled source `main-v2.tex`), proved **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

The notes below record three local analytical statement discrepancies identified during the
formalization of Md Sayeed Anwar, Dibakar Ghosh, and Kevin O'Keeffe, *On forced swarmalators that
move in higher-dimensional spaces* (`arXiv:2411.17336v1`, compiled source `main-v2.tex`), together
with their compiling counterexamples and adjusted formulations under standard Lean axioms in
`Papers.arxiv_2411_17336`, plus minor typographical notes.

### 1. Off-Diagonal Phase Jacobian Entry in Pinned and Split-Pinned Blocks (`main-v2.tex:370, 405`)

- **Compiled statement**: In the 2D ($p = 2$) pinned-state phase block (`pinned_A1`, Eq. (10),
  `main-v2.tex:370`) and split-pinned phase block (Eq. (14), `main-v2.tex:405`), the off-diagonal
  entries ($i \neq j$) of $M_1$ are written as $\frac{K}{N}$.
- **Note**: Because the 2D phase coupling sums $\cos(x_j - x_i) + \cos(y_j - y_i)$ over both
  spatial coordinates, at $x_j = x_i$ and $y_j = y_i$ (or shifted together by $\pi$ in both
  coordinates) the cosine sum equals $2$ (and equals $p$ in $p$ spatial dimensions). Hence the true
  off-diagonal partial derivative $\partial \dot{\theta}_i / \partial \theta_k$ ($k \neq i$) is
  $\frac{2K}{N}$ in 2D and $\frac{pK}{N}$ in $p$D. Notably, the paper's eigenvalue expressions
  (`main-v2.tex:374, 416-419, 504-508, 520-524`) already correspond to the true $\frac{pK}{N}$
  off-diagonal entry rather than $\frac{K}{N}$.
- **Lean verification**:
  - `Papers.arxiv_2411_17336.pinned_phase_offdiag_deriv` and
    `Papers.arxiv_2411_17336.splitPinned_phase_offdiag_deriv` establish the exact partial
    derivative $\frac{pK}{N}$.
  - `Papers.arxiv_2411_17336.erratum_pinnedA1_offdiag_counterexample` and
    `Papers.arxiv_2411_17336.erratum_eq14_offdiag_counterexample` verify for $N = 2, p = 2,
    K = 1, F = 0$ that the printed $\frac{K}{N}$ blocks have characteristic polynomial
    $X^2 + 2X + \frac{3}{4}$ (missing the zero eigenvalue), whereas the corrected blocks
    `pinnedPhaseBlock 2 2 1 0` and `splitPinnedPhaseBlock 2 1 1 0` have characteristic polynomial
    $X^2 + 2X$ and eigenvalues $0, -2$.

### 2. Equal-Cluster Instability and Unequal-Cluster Repair for Split-Pinned States (`main-v2.tex:418-425, 524-529, 568`)

- **Compiled statement**: In the split-pinned analysis (Eqs. (15)–(16) at `main-v2.tex:414-425`
  for 2D, Eqs. (28)–(29) at `518-530` for 3D, and Table 2 at `568`), the authors write the phase
  eigenvalues $-F - pK$, $F - pK$, and $\lambda_{\pm} = \frac{1}{2}(-pK \pm \sqrt{4F^2 + p^2 K^2})$
  and conclude that the split-pinned state is stable for $F < pK$ with $K > 0$.
- **Note**: For equal clusters ($m_1 = m_2 = m$, $N = 2m$) and any $F \neq 0$,
  $\sqrt{p^2 K^2 + 4F^2} > |pK| \ge pK$, so the inter-cluster eigenvalue
  $\lambda_+ = \frac{1}{2}(-pK + \sqrt{p^2 K^2 + 4F^2})$ is strictly positive for every $K \in \mathbb{R}$
  and every $F \neq 0$. Thus, while the within-cluster eigenvalues satisfy $\max(-F - pK, F - pK) < 0$
  iff $F < pK$ (for $F > 0$), an equal-cluster split-pinned state is linearly unstable whenever
  $F \neq 0$.
- **Formalization**: Allowing unequal cluster sizes $m_1, m_2 > 0$ ($N = m_1 + m_2$,
  $\alpha = m_1 / N$), as noted physically in `main-v2.tex:266`, changes the $2 \times 2$
  cluster-mean phase quotient polynomial to $\lambda^2 + pK\lambda + F(pK(2\alpha - 1) - F)$. For
  $F > 0, K > 0, p \ge 1$, every phase (non-translational) eigenvalue of the unequal-cluster
  split-pinned Jacobian (`unequalSplitPinnedPhaseBlock p m₁ m₂ K F`, alongside the $p$ translational
  zero spatial eigenvalues and $p(N - 1)$ spatial eigenvalues equal to $-1$) is strictly negative if
  and only if $m_1 > m_2$ and $F < pK \frac{m_1 - m_2}{m_1 + m_2}$ (whose supremum as
  $m_1 / N \to 1$ yields the $F < pK$ envelope plotted in Figs. 5 and 8).
- **Lean verification**:
  - `Papers.arxiv_2411_17336.erratum_equalSplitPinned_pos_eigenvalue` proves $\lambda_+ > 0$ is
    an eigenvalue of `splitPinnedPhaseBlock p m K F` for all $p, m \ge 1, K \in \mathbb{R}, F \neq 0$.
  - `Papers.arxiv_2411_17336.erratum_equalSplitPinned_witness_2D` gives an explicit 2D
    equilibrium witness ($N = 2, K = 1, F = 1$, satisfying $0 < F < 2K$) with positive eigenvalue
    $\sqrt{2} - 1 > 0$.
  - `Papers.arxiv_2411_17336.unequalSplitPinned_quotient_stable_iff`,
    `Papers.arxiv_2411_17336.unequalSplitPinned_stability_iff`, and
    `Papers.arxiv_2411_17336.unequalSplitPinned_implies_table2_bound` prove the adjusted formulation.

### 3. Sync-Dots Lower Stability Bound for $-1 < K < 0$ (`main-v2.tex:450, 553, 570`)

- **Compiled statement**: Eqs. (19) and (32) and Table 2 (`main-v2.tex:450, 553, 570`) state that
  for all $K < 0$ the equal-cluster one-axis sync-dots state is stable when
  $-\frac{pK + 1}{\sqrt{2}} < F < -\frac{pK}{\sqrt{2}}$.
- **Note**: For $m \ge 2$ agents per cluster, the $2 \times 2$ within-cluster transverse
  block `syncDotsTransverseMode p K F (sin Δ₀)` has characteristic polynomial
  $\lambda^2 + \frac{\sqrt{2} F + pK + 1}{2}\lambda + \frac{(\sqrt{2} F + pK)(\sqrt{2} F + (p-1)K)}{4K}$.
  While positivity of the trace coefficient gives $F > -\frac{pK + 1}{\sqrt{2}}$, positivity of
  the constant term (since $4K < 0$) requires **both** $F < -\frac{pK}{\sqrt{2}}$ and
  $F > -\frac{(p - 1)K}{\sqrt{2}}$ (alongside $F > 0$). When $-1 < K < 0$, the lower bound
  $-\frac{(p - 1)K}{\sqrt{2}}$ is strictly larger than $-\frac{pK + 1}{\sqrt{2}}$; in particular,
  for $-1/p < K < 0$ the claimed lower bound $-\frac{pK + 1}{\sqrt{2}}$ drops below $0$, whereas
  the true one-axis linear stability threshold $F = -\frac{(p - 1)K}{\sqrt{2}}$ stays positive and
  meets $(K, F) = (0, 0)$.
- **Formalization**: Across all $K < 0$ and $m \ge 2$, the one-axis sync-dots Jacobian has
  $2p - 1$ zero translational eigenvalues and all remaining eigenvalues with strictly negative real
  part if and only if
  $$\max\Big(-\frac{pK + 1}{\sqrt{2}}, -\frac{(p - 1)K}{\sqrt{2}}, 0\Big) < F < -\frac{pK}{\sqrt{2}}.$$
  When $K \le -1$, this reduces identically to $-\frac{pK + 1}{\sqrt{2}} < F < -\frac{pK}{\sqrt{2}}$.
- **Lean verification**:
  - `Papers.arxiv_2411_17336.erratum_syncDots_stability_counterexample` constructs an explicit
    2D $N = 4$ ($m = 2$) equilibrium at $(K, F) = (-1/2, 1/(4\sqrt{2}))$ with $\Delta_1 = 2\pi/3$
    strictly satisfying Eq. (19), and verifies via both `syncDotsTransverseBlock` and full 12D
    directional derivatives (`HasDerivAt`) that $\lambda = 1/4 > 0$ is an unstable eigenvalue.
  - `Papers.arxiv_2411_17336.syncDots_transverse_stable_iff`,
    `Papers.arxiv_2411_17336.syncDotsJacobian_hurwitz_iff`, and
    `Papers.arxiv_2411_17336.syncDotsJacobian_hurwitz_iff_of_le_neg_one` prove the sharp
    condition and its $K \le -1$ coincidence with Eqs. (19), (32), and Table 2.

### 4. Minor Typographical & Indexing Notes

- **`main-v2.tex:223, 306`**: The rainbow order parameter equations (Eqs. (5)–(6)) print
  $W_\pm, Z_\pm$ on the left-hand side while writing only $+$ on the right-hand side
  ($e^{\mathrm{i}(\theta_j + \phi_j)}$ and $e^{\mathrm{i}(x_j + \theta_j)},
  e^{\mathrm{i}(y_j + \theta_j)}$); `OrderParameters.lean` defines both signs explicitly.
- **`main-v2.tex:522-523, 422, 527`**: In Eq. (28) (`main-v2.tex:518-527`), the 3D split-pinned
  eigenvalues are indexed $\lambda_0, \lambda_1, \lambda_2, \lambda_4, \lambda_{5,6}$ (omitting
  index $\lambda_3$), and multiplicities in Eq. (15) (`422`) and Eq. (28) (`527`) are stated with
  $\frac{N}{2} - 1$ (valid for even $N = 2m$, with `422` listing multiplicities for
  $\lambda_{1,2}$ and $\lambda_{3,4}$ concisely as $\frac{N}{2} - 1, \frac{N}{2} - 1, 1$).
- **`main-v2.tex:269` vs `432`**: Prose at `269` mentions $\theta^* = \pi/4$ while Eq. (17) at
  `432` writes $\theta^* = -\pi/4$; swapping the two equal-cluster labels yields the same
  configuration $\{-\pi/4, \pi/4\}$.
- **`main-v2.tex:91, 110, 564`**: Eq. (1) writes $\sin(\Omega t - \theta)$ for
  $\sin(\Omega t - \theta_i)$, Eq. (3) labels the $y$-drift $\nu$ (`161` sets
  $u = \nu = w = \omega = 0$), and the Table 2 header at `564` contains a trailing `??`.

## Source & Attribution

- **Title**: *On forced swarmalators that move in higher-dimensional spaces*
- **Author(s)**: Md Sayeed Anwar, Dibakar Ghosh, Kevin O'Keeffe
- **Copyright**: Copyright © 2024 Md Sayeed Anwar, Dibakar Ghosh, Kevin O'Keeffe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.17336 (`arXiv:2411.17336v1`); arXiv nlin.CD (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Analytical Repairs

The formalization covers **100% of the analytical mathematical content** of `main-v2.tex` across
arbitrary spatial dimension $p \ge 1$ together with explicit 1D ($p = 1$), 2D ($p = 2$), and 3D
($p = 3$) specializations:

1. **Models & Resonant-Forcing Reduction** (`Models.lean`): 2D Euclidean power-law swarmalators
   with exponents $(p, q, r)$ and $(0, 2, 1)$, periodic-BC swarmalator equations in 1D/2D/3D/$p$D,
   the co-moving frame and $J$-time-rescaling reduction (`hasDerivAt_coMovingRescaled_spatial`,
   `hasDerivAt_coMovingRescaled_phase`), spatial translation invariance, and odd $\mathbb{Z}_2$
   phase-reflection symmetry.
2. **Order Parameters & Collective-State Values** (`OrderParameters.lean`): rainbow order parameters
   $W_\pm, S_\pm, S, Z_\pm, T_\pm$, spatial/phase coherence order parameters $R_{x_d}, R_\theta$,
   and mean population speed $\langle V \rangle$ built on `Dynamics.kuramotoMeanField` and
   `Dynamics.kuramotoOrderParam`, including $[0, 1]$ bounds and exact values on pinned,
   split-pinned, sync-dots ($R_\theta = 1/\sqrt{2}$), and phase-locked states.
3. **Pinned & Split-Pinned Linear Stability** (`BlockSpectra.lean`, `PinnedAnalysis.lean`,
   `SplitPinnedAnalysis.lean`): full $p$D Fréchet derivative `hasFDerivAt_normPeriodicVectorField`,
   exact block characteristic polynomials via `Matrix.IsSymm.charpoly_fromBlocks_smul_allOnes`,
   pinned stability iff $F > -pK$ with zero-eigenvalue bifurcation at $F = -pK$, equal-cluster
   within-cluster bound $F < pK$, and the sharp unequal-cluster split-pinned phase stability
   criterion $F < pK(m_1 - m_2)/(m_1 + m_2)$ (alongside the $p$ translational zero eigenvalues and
   $p(N-1)$ spatial eigenvalues equal to $-1$).
4. **Sync-Dots Equilibria & Hurwitz Stability** (`SyncDotsEquilibrium.lean`, `SyncDotsJacobian.lean`,
   `SyncDotsStability.lean`): equilibrium characterization $\sum_{d=1}^p \cos \Delta_d = -\sqrt{2} F / K$,
   one-axis existence interval, exact $(p+1)(2m) \times (p+1)(2m)$ Jacobian verification, complete
   characteristic polynomial factorization, closed-form complex roots $\lambda_{3,4}, \lambda_{5,6}$
   in 2D and 3D, full Hurwitz characterization for all $K < 0$, and coincidence with Table 2 for
   $K \le -1$.
5. **Phase-Locked Kuramoto Reduction & Bifurcations** (`PhaseLockedAnalysis.lean`): spatial collapse
   and exact reduction to $pK R_\theta \sin(\psi_\theta - \theta_i) - F \sin \theta_i$, forced
   mean-field alignment $\psi_\theta = 0$ and $p K R_\theta = -F$, bifurcation endpoints
   $F = -pK/\sqrt{2}$ and $F = -pK$, explicit symmetric two-branch equilibrium
   $\theta_i = \pm \arccos(-F/(pK))$, and spatial Jacobian stability transition at
   $F = -pK/\sqrt{2}$.
6. **Verified Statement Discrepancies & Adjusted formulations** (`ErrataCounterexamples.lean`, `## Formalization Notes`):
   three local analytical discrepancies in `main-v2.tex` are accompanied by compiling
   counterexamples and adjusted formulations (`pinned_A1` / Eq. (14) off-diagonal $pK/N$ vs $K/N$,
   instability of equal-cluster split-pinned states for $F \neq 0$ repaired for unequal clusters,
   and the $-1 < K < 0$ transverse lower stability bound for sync dots).

*Non-analytical empirical content*: Consistent with the authors' remarks (`main-v2.tex:246, 336,
613`), the nonstationary chimera and unsteady incoherence regimes as well as the full 2D power-law
parameter-plane diagrams are investigated numerically in the paper and have no analytical theorems
to formalize.

## Module Map (`Papers.arxiv_2411_17336`)

| Module | Summary |
|:--- |:--- |
| `Papers/arxiv_2411_17336.lean` | Root entry point re-exporting all 10 submodules |
| `Models.lean` | 2D Euclidean and 1D/2D/3D/$p$D periodic-BC equations, frame/time reduction, symmetries |
| `OrderParameters.lean` | Rainbow, spatial, and phase order parameters, mean speed, collective-state values |
| `BlockSpectra.lean` | Characteristic polynomials and eigenvalues for uniform and two-cluster blocks |
| `ErrataCounterexamples.lean` | Compiling counterexamples and adjusted formulations for the three statement discrepancies |
| `PinnedAnalysis.lean` | General Fréchet derivative/Jacobian and $p$D/1D/2D/3D pinned-state stability |
| `SplitPinnedAnalysis.lean` | Equal- and unequal-cluster split-pinned equilibria, Jacobians, and stability |
| `SyncDotsEquilibrium.lean` | Equal-cluster sync-dots equilibrium condition and one-axis existence intervals |
| `SyncDotsJacobian.lean` | Exact $(p+1)(2m) \times (p+1)(2m)$ sync-dots Jacobian and `HasDerivAt` verification |
| `SyncDotsStability.lean` | Characteristic polynomial factorization, 2D/3D roots, and full Hurwitz criteria |
| `PhaseLockedAnalysis.lean` | Kuramoto reduction, $\psi_\theta = 0$ proof, two-branch equilibrium, spatial stability |
