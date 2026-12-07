# Near-Field Beamforming for Stacked Intelligent Metasurfaces-assisted MIMO Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical models, definitions, propositions, and optimization results
from:

> Anastasios Papazafeiropoulos, Pandelis Kourtessis, Symeon Chatzinotas, Dimitra I. Kaklamani, and
> Iakovos S. Venieris, *"Near-Field Beamforming for Stacked Intelligent Metasurfaces-assisted MIMO
> Networks"*, `arXiv:2408.01684v1` (2024).

## Formalization Notes

The notes below record three statement discrepancies in
Anastasios Papazafeiropoulos, Pandelis Kourtessis, Symeon Chatzinotas, Dimitra I. Kaklamani, and
Iakovos S. Venieris, *"Near-Field Beamforming for Stacked Intelligent Metasurfaces-assisted MIMO
Networks"*, `arXiv:2408.01684v1` (compiled from `NearFieldSIM.tex`), together with minor notational
normalizations used in the Lean 4 formalization.

---

### 1. Printed Minimization Sense of Problem $(\mathcal{P}2)$ (Eq. (16a))

- **Source location**: `NearFieldSIM.tex`, Section IV.A ("Problem Formulation"),
  Eq. (16a) (line 222) and Section IV.A.5 (line 340) in
  `arXiv:2408.01684v1`.
- **Statement in `arXiv:2408.01684v1`**:
  Problem $(\mathcal{P}2)$ is displayed as
  $$(\mathcal{P}2) \quad \min_{\mathbf{Z}, \mathbf{U}, \mathbf{P}, \mathbf{\Phi}}
    \sum_{i=1}^{K} \eta_i g_i(\mathbf{Z}, \mathbf{U}, \mathbf{P}, \mathbf{\Phi})$$
  with
  $$g_i(\mathbf{Z}, \mathbf{U}, \mathbf{P}, \mathbf{\Phi})
    = \log|\mathbf{Z}_i| - \mathrm{tr}(\mathbf{Z}_i \mathbf{E}_i) + M, \qquad \mathbf{Z}_i \succeq \mathbf{0},$$
  whereas Section IV.A.1–IV.A.2 solve $\partial g_i / \partial \mathbf{U}_i = 0$ and
  $\partial g_i / \partial \mathbf{Z}_i = 0$ for $\mathbf{U}_k^{\mathrm{opt}}$ and
  $\mathbf{Z}_k^{\mathrm{opt}} = (\mathbf{E}_k^{\mathrm{opt}})^{-1}$, and Section IV.A.5
  (line 340) states that Eq. (16a) is non-decreasing at each iteration of Algorithm 1.
- **Nature of the discrepancy**:
  For $\mathbf{E}_i \succ \mathbf{0}$ (and any $M \ge 1$, $\eta_{k_0} > 0$), $g_i$ is concave in
  $\mathbf{Z}_i$ and diverges to $-\infty$ as $\mathbf{Z}_i = t \mathbf{I}_M \to \mathbf{0}^+$.
  Hence minimizing $\sum_{i=1}^K \eta_i g_i$ over $\mathbf{Z}_k \succ \mathbf{0}$ is unbounded
  below, whereas *maximizing* $\sum_{i=1}^K \eta_i g_i$ jointly over $(\mathbf{Z}, \mathbf{U},
  \mathbf{P}, \mathbf{\Phi})$ attains $\sum_{i=1}^K \eta_i R_i(\mathbf{P}, \mathbf{\Phi})$
  at $(\mathbf{Z}^{\mathrm{opt}}, \mathbf{U}^{\mathrm{opt}})$, matches the ascent claim of
  line 340, and reduces the $(\mathbf{P}, \mathbf{\Phi})$ subproblems to minimizing the
  weighted MSE trace $\sum_{i=1}^K \eta_i \mathrm{tr}(\mathbf{Z}_i \mathbf{E}_i)$.
- **Lean counterexample and amended theorems (`Papers/arxiv_2408_01684/WmmseEquivalence.lean`)**:
  - `Papers.arxiv_2408_01684.wmmseUserObjFromCov_unbounded_below` and
    `Papers.arxiv_2408_01684.weightedWmmseObj_unbounded_below` prove that for every $M \ge 1$ and
    threshold $B \in \mathbb{R}$, there exist feasible $(\mathbf{Z}, \mathbf{U}, \mathbf{P})$ with
    $\mathbf{Z}_k \succ \mathbf{0}$ achieving objective $< B$.
  - `Papers.arxiv_2408_01684.weightedWmmseObj_max_eq_weightedSumRate`,
    `Papers.arxiv_2408_01684.isMaxOn_weightedSumRate_iff_isMaxOn_weightedWmmseObj`, and
    `Papers.arxiv_2408_01684.isMaxOn_weightedSumRate_of_isMaxOn_weightedWmmseObj` establish the
    exact variational equivalence between maximizing $(\mathcal{P}1)$ and maximizing
    `weightedWmmseObj`.

---

### 2. Ascent Step Sign, Line-Search Direction, and Real Inner Product in Eqs. (25)–(27)

- **Source location**: `NearFieldSIM.tex`, Section IV.A.4 ("Optimization with respect to
  $\Phi$"), lines 285–300, Eqs. (25)–(27) in `arXiv:2408.01684v1`.
- **Statement in `arXiv:2408.01684v1`**:
  Problem $(\mathcal{P}2.2)$ is formulated as minimizing $\sum_{i=1}^K g_i(\boldsymbol{\phi}_l)$
  subject to unit-modulus constraints $|\phi_n^l| = 1$. However, lines 285–300 write a projected
  gradient *ascent* step
  $$\boldsymbol{\phi}_l^{i+1} = P_{\Phi_l}\!\left(\boldsymbol{\phi}_l^i + \mu_i \nabla_{\boldsymbol{\phi}_l} g_j(\boldsymbol{\phi}_l^i)\right)$$
  with Armijo-Goldstein condition
  $$g_j(\boldsymbol{\phi}_l^{i+1}) \ge B_{T_i \bar{\kappa}^{m_i}}(\boldsymbol{\phi}_l^i; \boldsymbol{\phi}_l^{i+1}),
    \qquad
    B_\mu(\boldsymbol{\phi}_l; \mathbf{x}) = g_j(\boldsymbol{\phi}_l)
      + \langle \nabla_{\boldsymbol{\phi}_l} g_j(\boldsymbol{\phi}_l), \mathbf{x} - \boldsymbol{\phi}_l \rangle
      - \frac{1}{\mu}\|\mathbf{x} - \boldsymbol{\phi}_l\|_2^2,$$
  using $+\mu_i \nabla g_j$, a quadratic *minorant* test $\ge$, and omitting the factor $2\,\mathrm{Re}(\cdot)$ on the Wirtinger inner product.
- **Nature of the discrepancy**:
  Because $(\mathcal{P}2.2)$ minimizes $\sum_{i=1}^K g_i(\boldsymbol{\phi}_l)$ (equivalently
  maximizing the WMMSE objective), stepping in the ascent direction $+\mu_i \nabla g_j$ and testing
  against the minorant $B_\mu$ can *increase* the minimization objective $\sum_i g_i$ and thereby
  *decrease* the WMMSE objective `weightedWmmseObj`. The minimization update requires projected
  gradient *descent* $\boldsymbol{\phi}_l^{i+1} = P_{\Phi_l}(\boldsymbol{\phi}_l^i - \mu \nabla g)$
  with the quadratic majorant
  $Q_\mu(\boldsymbol{\phi}_l; \mathbf{x}) = g(\boldsymbol{\phi}_l) + 2\,\mathrm{Re}\langle \nabla g(\boldsymbol{\phi}_l), \mathbf{x} - \boldsymbol{\phi}_l \rangle + \frac{1}{\mu}\|\mathbf{x} - \boldsymbol{\phi}_l\|_2^2$
  and descent test $g(\boldsymbol{\phi}_l^{i+1}) \le Q_\mu(\boldsymbol{\phi}_l^i; \boldsymbol{\phi}_l^{i+1})$.
- **Lean counterexample and amended theorems (`Papers/arxiv_2408_01684/PhaseGradient.lean`)**:
  - `Papers.arxiv_2408_01684.eq25_ascent_increases_phaseObj_counterexample` constructs a concrete
    non-degenerate $K = 2, M = 2, N = 2, L = 2$ near-field SIM-MIMO instance where the literal
    ascent update `projAscentStep` satisfies `armijoConditionPaper` (Eq. (26)) while strictly
    increasing `layerPhaseObjSum` and strictly decreasing `weightedWmmseObj`.
  - `Papers.arxiv_2408_01684.projDescentStep`, `Papers.arxiv_2408_01684.quadMajorant`,
    `Papers.arxiv_2408_01684.armijoDescentCondition`,
    `Papers.arxiv_2408_01684.exists_armijoDescent_backtracking`, and
    `Papers.arxiv_2408_01684.weightedWmmseObj_le_projDescentStep` prove finite backtracking
    termination and monotone non-decrease of `weightedWmmseObj` for the repaired update (which is
    then wired into `IsSimWmmseAlgoSeq` via `exists_simWmmseAlgoSeq_armijo` in
    `Papers/arxiv_2408_01684/AlgorithmConvergence.lean`).

---

### 3. Omitted Linear Term in the Closed-Form Complex Gradient of Lemma 1

- **Source location**: `NearFieldSIM.tex`, Section IV.A.4 ("Optimization with respect to
  $\Phi$"), Lemma 1 (lines 303–308, Eq. (28)) and the final line of its
  proof (lines 309–324, Eqs. (30)–(31)) in `arXiv:2408.01684v1`.
- **Statement in `arXiv:2408.01684v1`**:
  For fixed auxiliary matrices $\mathbf{C}_i$, $\mathbf{D}$, and $\mathbf{E}_i$, the per-user
  phase-shift objective in Eq. (24) (line 280) is
  $$g_i(\boldsymbol{\phi}_l) = \mathrm{tr}\!\left(\mathbf{G}^{\mathsf{H}} \mathbf{C}_i \mathbf{G}
    \mathbf{D} - 2\,\mathrm{Re}(\mathbf{E}_i \mathbf{G})\right),$$
  where $\mathbf{G} = \mathbf{R}_l \mathbf{\Phi}_l \mathbf{J}_l$ with
  $\mathbf{\Phi}_l = \mathrm{diag}(\boldsymbol{\phi}_l)$.
  In the proof of Lemma 1, Eq. (30) (lines 314–316) derives the differential
  $$d(g_i(\boldsymbol{\phi}_l)) = \mathrm{tr}\!\left(
    \mathbf{J}_l^{\mathsf{H}} d(\mathbf{\Phi}_l^{\mathsf{H}}) \mathbf{R}_l^{\mathsf{H}}
    \mathbf{C}_i \mathbf{G} \mathbf{D}
    + \mathbf{G}^{\mathsf{H}} \mathbf{C}_i \mathbf{R}_l d(\mathbf{\Phi}_l) \mathbf{J}_l \mathbf{D}
    - 2\,\mathrm{Re}(\mathbf{E}_i \mathbf{R}_l d(\mathbf{\Phi}_l) \mathbf{J}_l)\right).$$
  Lemma 1 (Eq. (28)) and Eq. (31) then write
  $$\nabla_{\boldsymbol{\phi}_l} g_i(\boldsymbol{\phi}_l)
    = \mathrm{diag}\!\left(\mathbf{J}_l^* \mathbf{D}^{\mathsf{T}} \mathbf{G}^{\mathsf{T}}
      \mathbf{C}_i^{\mathsf{T}} \mathbf{R}_l^*\right).$$
- **Nature of the discrepancy**:
  In Eq. (30), the third term
  $-2\,\mathrm{Re}\,\mathrm{tr}(\mathbf{E}_i \mathbf{R}_l d(\mathbf{\Phi}_l) \mathbf{J}_l)
  = -\mathrm{tr}(\mathbf{E}_i \mathbf{R}_l d(\mathbf{\Phi}_l) \mathbf{J}_l)
  - \mathrm{tr}(\mathbf{J}_l^{\mathsf{H}} d(\mathbf{\Phi}_l^{\mathsf{H}}) \mathbf{R}_l^{\mathsf{H}}
  \mathbf{E}_i^{\mathsf{H}})$
  depends linearly on $d(\mathbf{\Phi}_l^{\mathsf{H}}) = \mathrm{diag}(d\boldsymbol{\phi}_l^*)$
  and contributes $-\mathrm{diag}(\mathbf{J}_l^* \mathbf{E}_i^* \mathbf{R}_l^*)$ to
  $\frac{\partial g_i}{\partial \boldsymbol{\phi}_l^*}$. That linear term was dropped when passing
  from Eq. (30) to Eq. (31).
- **Lean counterexample and amended theorems (`Papers/arxiv_2408_01684/PhaseGradient.lean`)**:
  - `Papers.arxiv_2408_01684.lemmaGradient_paperFormula_counterexample` constructs a non-degenerate
    $K = 2, M = 2, N = 2, L = 2$ near-field SIM-MIMO instance satisfying all standing assumptions for
    which `lemmaGradientPaperFormula` disagrees with both `layerPhaseDifferential` and
    `lemmaGradientRepaired`.
  - `Papers.arxiv_2408_01684.layerPhaseDifferential_eq_inner_paperFormula_of_zero` proves that
    `lemmaGradientPaperFormula` is the exact Wirtinger conjugate gradient of the quadratic trace
    term when $\mathbf{E}_i = \mathbf{0}$.
  - `Papers.arxiv_2408_01684.layerPhaseDifferential_eq_inner_repaired` and
    `Papers.arxiv_2408_01684.conjWirtingerDeriv_layerPhaseObj_eq_repaired` (and sum-form
    `conjWirtingerDeriv_layerPhaseObjSum_eq_repaired`) prove that the repaired gradient
    $$\nabla_{\boldsymbol{\phi}_l} g_i(\boldsymbol{\phi}_l)
      = \mathrm{diag}\!\left(\mathbf{J}_l^* \mathbf{D}^{\mathsf{T}} \mathbf{G}^{\mathsf{T}}
        \mathbf{C}_i^{\mathsf{T}} \mathbf{R}_l^*\right)
      - \mathrm{diag}\!\left(\mathbf{J}_l^* \mathbf{E}_i^* \mathbf{R}_l^*\right)$$
    (`lemmaGradientRepaired`) coincides with `TauCeti.conjWirtingerDeriv` and satisfies the exact
    real differential identity for all Hermitian $\mathbf{C}_i, \mathbf{D}$ and arbitrary
    $\mathbf{E}_i$.

---

### 4. Minor Notational Normalizations

The following routine typographical variations in `arXiv:2408.01684v1` are handled transparently:

1. **Presence of $\mathbf{G}$ in Eqs. (12), (19), and (21) vs. Eqs. (10), (13), and (18)**:
   In Eqs. (10), (13), and (18), signals pass through $\mathbf{G}$ via
   $\mathbf{H}_k \mathbf{G} \mathbf{W}_i^1 \mathbf{P}_i$, whereas Eqs. (12), (19), and (21) omit
   $\mathbf{G}$. In `DownlinkModel.lean` and `WmmseEquivalence.lean`, `achievableRateFromCov`,
   `mseMatrixFromCov`, `optCombiningFromCov`, `optMseFromCov`, `optWeightFromCov`, and
   `wmmseUserObjFromCov` take an arbitrary effective channel $\mathbf{F}$ covering both
   $\mathbf{F}_k = \mathbf{H}_k \mathbf{G} \mathbf{W}_k^1 \mathbf{P}_k$ and
   $\mathbf{G} = \mathbf{I}_N$.
2. **Receive signal vector notation $\mathbf{y}_k$ vs. $\mathbf{r}_k$ (Eqs. (10) vs. (15))**:
   Eq. (10) writes $\mathbf{y}_k$ and Eq. (15) writes $\mathbf{r}_k$; `DownlinkModel.lean`
   unifies both through `downlinkReceivedSignal` and `estimatedSignal`.
3. **Section II.B coordinate and array-dimension notation (`NearFieldSIM.tex:129–162`)**:
   The text uses $(y_s, z_s)$ vs. $z_f$, $y_z$ vs. $y_k$, $\bar{d_m}$ vs. $d_m$, $N_y \times N_z$
   vs. $N_x \times N_y$ in Eq. (9), and $\lfloor n - 1 / N_y \rfloor$ for
   $\lfloor (n - 1) / N_y \rfloor$. These are normalized cleanly in `simElementPos`,
   `userAntennaPos`, `userAntennaPosPolar`, `simRowCoord` (`ChannelModel.lean`), and
   `farFieldLoSMatrixFromAngles` (`FarFieldAndGeometry.lean`).
4. **Subscript indexing in $(\mathcal{P}2.1)$ and $(\mathcal{P}2.2)$ (`NearFieldSIM.tex:267, 282, 289–299`)**:
   In Section IV.A.3 (line 267), $\mathbf{A}_i$ is formalized per user (`powerQuadMatrixUser`),
   reducing to common $\mathbf{A}$ (`powerQuadMatrixCommon`) via `powerQuadMatrixUser_eq_common`
   when $\mathbf{W}_i^1$ is shared. In Section IV.A.4 (line 282), $\mathbf{C}_i$, $\mathbf{D}$,
   and $\mathbf{E}_i$ use consistent user indices in `phaseQuadLeftMatrix`,
   `phaseQuadRightMatrix`, and `phaseLinMatrix` (`Subproblems.lean`), yielding exact equality in
   `weightedMseTrace_eq_sum_phaseSubproblemUserObj_add_const`; Eqs. (25)–(26) write $g_j$ in place
   of the sum objective $\sum_i g_i$ (`layerPhaseObjSum` in `PhaseGradient.lean`).
5. **Section V distance and path-loss formulas (`NearFieldSIM.tex:352, 357`, Eq. (33))**:
   Eq. (33) prints $\lambda_2 / 4$ for $(\lambda / 2)^2 = \lambda^2 / 4$ and $N_t$ for
   $M_{\mathrm{BS}}$, normalized in `bsToFirstLayerDist` (`ChannelModel.lean`), and line 357 prints
   $C_0 = \lambda_2 / (4\pi \hat{d})$, kept symbolic via $C_0$ in `distancePathLoss`.

## Source & Attribution

- **Title**: *Near-Field Beamforming for Stacked Intelligent Metasurfaces-assisted MIMO Networks*
- **Author(s)**: Anastasios Papazafeiropoulos, Pandelis Kourtessis, Symeon Chatzinotas, Dimitra I. Kaklamani, Iakovos S. Venieris
- **Copyright**: Copyright © 2024 Anastasios Papazafeiropoulos, Pandelis Kourtessis, Symeon Chatzinotas, Dimitra I. Kaklamani, Iakovos S. Venieris (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.01684 (`arXiv:2408.01684v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

Every mathematical definition, model, remark, proposition, lemma, optimization reformulation, and
convergence/stationarity result in Sections II through V of `arXiv:2408.01684v1` is formalized and
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Stacked Intelligent Metasurface (SIM) & Near-/Far-Field Geometry (Sections II & V)**:
   - Unit-modulus phase shifts $\phi_n^l = e^{i\theta_n^l}$, unitary diagonal matrices
     $\mathbf{\Phi}^l \in \mathrm{U}(N)$, compact unit torus `unitModulusTorus`,
     Rayleigh-Sommerfeld diffraction coefficients $w_{n,\tilde{n}}^l$ (Eq. (1)), multi-layer SIM
     transfer matrix $\mathbf{G}$ (Eq. (2)), layer-$l$ factorization $\mathbf{G} = \mathbf{R}_l
     \mathbf{\Phi}_l \mathbf{J}_l$, and Frobenius bounds (`ChannelModel.lean`).
   - Three-dimensional Euclidean geometry (`EuclideanSpace ℝ (Fin 3)`) of the SIM UPA and user ULAs
     (Eqs. (3)–(6)), spherical-wave near-field LoS channel $\mathbf{H}_k$, inline/angular user
     discrimination (Remark 1), and Section V inter-layer distances, obliquity cosines,
     BS-to-layer-1 distances (Eq. (33)), and path-loss decay (`ChannelModel.lean`).
   - Far-field planar-wave LoS channel $\mathbf{H}_k^{\mathrm{far}}$ (Remark 2, Eqs. (7)–(9)),
     rank-one equality ($\mathrm{rank}(\mathbf{H}_k^{\mathrm{far}}) = 1$ for $\beta_k > 0$,
     $M, N_x, N_y \ge 1$), and an explicit rank-two $2 \times 2$ spherical-wave near-field LoS
     channel witness realized from 3D antenna coordinates (Remark 3, `FarFieldAndGeometry.lean`).
2. **Downlink Transmission, Stochastic MSE & WMMSE Equivalence (Sections III & IV.A–IV.A.2)**:
   - BS-to-layer-1 matrix slicing, square-root diagonal power allocation, downlink received signal
     (Eq. (10)), compact convex power budget set (Eq. (11)), positive-definite interference-plus-noise
     covariance $\mathbf{Q}_k \succ \mathbf{0}$ (Eq. (13)), and user achievable rate $R_k$ connected
     directly to `InformationTheory.mimoInstCapacityNats` (`DownlinkModel.lean`).
   - Linear receive combining $\tilde{\mathbf{x}}_k = \mathbf{U}_k^{\mathsf{H}} \mathbf{r}_k$
     (Eq. (15)), Bochner expectation derivation of $\mathbf{E}_k$ (Eq. (18)) from proper complex
     Gaussian noise and signal vectors (`exists_properComplexGaussian_downlink_model`), and strict
     positive definiteness $\mathbf{E}_k(\mathbf{U}_k) \succ \mathbf{0}$ (`DownlinkModel.lean`).
   - Optimal combining $\mathbf{U}_k^{\mathrm{opt}}$ (Eq. (19)), optimal WMMSE weight
     $\mathbf{Z}_k^{\mathrm{opt}} = (\mathbf{E}_k^{\mathrm{opt}})^{-1}$ (Eq. (20)), Woodbury and
     Weinstein-Aronszajn determinant identities (Eq. (21)), canonical `Matrix.logDetDiv` variational
     equivalence between $(\mathcal{P}1)$ and maximizing $(\mathcal{P}2)$, and a formal witness that
     the printed $\min$ sense of Eq. (16a) is unbounded below (`WmmseEquivalence.lean`).
3. **Subproblems, Wirtinger Phase Gradient & Algorithm 1 Stationarity (Sections IV.A.3–IV.A.5)**:
   - Exact algebraic reduction of weighted MSE trace to $(\mathcal{P}2.1)$ (Eq. (22)), PSD/PD
     quadratic matrices, strict convexity, uniqueness of the power minimizer, and trace reduction to
     $(\mathcal{P}2.2)$ (Eqs. (23)–(24)) (`Subproblems.lean`).
   - Layer-$l$ differential (Eq. (30)) and `TauCeti.conjWirtingerDeriv` Wirtinger conjugate gradient
     formulas for Lemma 1 (Eqs. (28)–(31)), concrete $K=2,M=2,N=2,L=2$ counterexamples refuting
     both the omitted linear term in Lemma 1 and the literal ascent sign / minorant test of
     Eqs. (25)–(27), and repaired Armijo-Goldstein projected gradient descent with guaranteed
     backtracking termination and monotone non-decrease of `weightedWmmseObj` (`PhaseGradient.lean`).
   - Diagonal and nonnegative square-root diagonal power feasibility sets (`diagPowerFeasibleSet`,
     `nonnegDiagPowerFeasibleSet`) with minimizer existence/uniqueness, and a finite capacity upper
     bound `simMimoRateUpperBound` (`PowerFeasibilityAndBounds.lean`).
   - Realized Algorithm 1 sequences (`IsSimWmmseAlgoSeq`) for both repaired Armijo descent and exact
     $(\mathcal{P}2.2)$ updates, monotone objective convergence, finite-time $\epsilon$-stopping, and
     complexity scaling (`AlgorithmConvergence.lean`).
   - Compact four-block feasible product `simBlockSet`, globally $C^1$ objective `smoothNegWmmseObj`
     (`SmoothWmmseObjective.lean`), and Grippo-Sciandrone accumulation-point blockwise optimality,
     $\mathbf{U}$-gradient vanishing, and Fréchet / Mordukhovich limiting normal-cone KKT
     stationarity across all four blocks without convexity or uniqueness assumptions on
     $(\mathbf{P}, \mathbf{\Phi})$ (`AlgorithmStationarity.lean`).

Three mathematical discrepancies in `arXiv:2408.01684v1` (Eq. (16a), Eqs. (25)–(27), and Lemma 1)
are formalized with both standing-assumption counterexamples and amended theorems in
`## Formalization Notes`. Note that the CVX software invocation remark in Section IV.A.3
(Grant, Boyd, and Ye, 2015), the empirical Monte Carlo curves plotted in Figs. 2–3 (`Graph2.eps` and
`Graph3.eps` in Section V), and the narrative summary in Section VI are
numerical/implementation illustrations rather than mathematical theorem statements.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section II, Eqs. (1)–(6), Remark 1, & Section V Eqs. (32)–(33) | `Papers/arxiv_2408_01684/ChannelModel.lean` | `phaseShiftVec`, `phaseShiftMatrix`, `IsUnitModulus`, `unitModulusTorus`, `rayleighSommerfeldCoeff`, `simChain`, `simLeftFactor`, `simRightFactor`, `simChain_eq_mul_layer`, `frobenius_norm_simChain_le`, `simElementPos`, `userAntennaPos`, `nearFieldLoSMatrix`, `inline_users_distinct_nearFieldLoS_norm`, `interLayerMetaAtomDist`, `interLayerObliquityCos`, `bsToFirstLayerDist`, `distancePathLoss` |
| Section II.B, Remarks 2–3, Eqs. (7)–(9) | `Papers/arxiv_2408_01684/FarFieldAndGeometry.lean` | `waveNumber`, `ulaSteeringVec`, `colVecKronecker`, `upaSteeringVecFlat`, `farFieldLoSMatrix`, `farFieldLoSMatrixFromAngles`, `norm_sq_farFieldLoSMatrix`, `rank_farFieldLoSMatrix_le_one`, `rank_farFieldLoSMatrix_eq_one`, `exists_nearFieldLoSMatrix_rank_two` |
| Section III, Eqs. (10)–(13) & Section IV.A, Eqs. (14)–(15), (18) | `Papers/arxiv_2408_01684/DownlinkModel.lean` | `bsLayerSlice`, `powerAllocMatrix`, `effectiveUserChannel`, `downlinkReceivedSignal`, `SatisfiesPowerConstraint`, `powerFeasibleSet`, `interferenceNoiseCov`, `posDef_interferenceNoiseCov`, `achievableRateFromCov`, `achievableRateFromCov_eq_mimoInstCapacityNats`, `userAchievableRate`, `weightedSumRate`, `mseMatrixFromCov`, `userMseMatrix`, `integral_estimationErrorVec_eq_userMseMatrix`, `exists_properComplexGaussian_downlink_model` |
| Section IV.A–IV.A.2, Eqs. (16a), (19)–(21) | `Papers/arxiv_2408_01684/WmmseEquivalence.lean` | `optCombiningFromCov`, `optMseFromCov`, `optWeightFromCov`, `optWeightFromCov_eq`, `det_optWeightFromCov_eq`, `log_det_sub_trace_add_le`, `wmmseUserObjFromCov_le_achievableRate`, `wmmseUserObjFromCov_eq_achievableRate_iff`, `weightedWmmseObj_max_eq_weightedSumRate`, `isMaxOn_weightedSumRate_iff_isMaxOn_weightedWmmseObj`, `weightedWmmseObj_unbounded_below` |
| Section IV.A.3–IV.A.4, Eqs. (22)–(24) | `Papers/arxiv_2408_01684/Subproblems.lean` | `powerLinMatrix`, `powerQuadMatrixUser`, `powerQuadMatrixCommon`, `powerSubproblemObj`, `unique_isMinOn_powerSubproblemObj`, `weightedMseTrace_eq_powerSubproblemObj_add_const`, `isMaxOn_weightedWmmseObj_P_iff_isMinOn_powerSubproblemObj`, `phaseQuadLeftMatrix`, `phaseQuadRightMatrix`, `phaseLinMatrix`, `phaseSubproblemSumObj`, `weightedMseTrace_eq_sum_phaseSubproblemUserObj_add_const` |
| Section IV.A.4, Eqs. (25)–(31), Lemma 1 | `Papers/arxiv_2408_01684/PhaseGradient.lean` | `layerSimMatrix`, `layerPhaseDifferential`, `lemmaGradientPaperFormula`, `lemmaGradientRepaired`, `conjWirtingerDeriv_layerPhaseObj_eq_repaired`, `lemmaGradient_paperFormula_counterexample`, `projUnitCircle`, `projUnitModulusVec`, `projAscentStep`, `eq25_ascent_increases_phaseObj_counterexample`, `projDescentStep`, `quadMajorant`, `armijoDescentCondition`, `exists_armijoDescent_backtracking`, `weightedWmmseObj_le_projDescentStep` |
| Section III.A, IV.A & IV.A.5 Power Sets & Rate Bounds | `Papers/arxiv_2408_01684/PowerFeasibilityAndBounds.lean` | `bsLayerSlice_mul`, `simChain_mul_bsLayerSlice`, `diagPowerFeasibleSet`, `unique_isMinOn_powerSubproblemObj_diag`, `nonnegDiagPowerFeasibleSet`, `unique_isMinOn_powerSubproblemObj_nonnegDiag`, `simMimoRateUpperBound`, `weightedSumRate_le_simMimoRateUpperBound`, `weightedWmmseObj_le_simMimoRateUpperBound` |
| Section IV.A.5, Algorithm 1, Convergence & Complexity | `Papers/arxiv_2408_01684/AlgorithmConvergence.lean` | `bcd_step_le`, `bcd_iterate_monotone`, `bcd_iterate_tendsto`, `bcd_stopping_criterion_reached`, `IsSimWmmseAlgoSeq`, `IsSimWmmseAlgoSeq.monotone`, `IsSimWmmseAlgoSeq.tendsto`, `IsSimWmmseAlgoSeq.stopping_criterion_reached`, `exists_simWmmseAlgoSeq_armijo`, `exists_simWmmseAlgoSeq_exact`, `bcdComplexityTerm` |
| Section IV.A.5 Smooth Objective & Compact Product Set | `Papers/arxiv_2408_01684/SmoothWmmseObjective.lean` | `SimBlockSpace`, `simBlockVec`, `optCombiningNormBound`, `optWeightNormBound`, `norm_userOptCombining_le`, `norm_userOptWeight_le`, `simBlockSet`, `isCompact_pi_simBlockSet`, `logExt`, `contDiff_one_logExt`, `smoothNegWmmseObj`, `smoothNegWmmseObj_eq_neg_weightedWmmseObj`, `contDiff_one_smoothNegWmmseObj` |
| Section IV.A.5 Four-Block Grippo–Sciandrone KKT Stationarity | `Papers/arxiv_2408_01684/AlgorithmStationarity.lean` | `IsSimWmmseCyclicBCDSeq`, `isSimWmmseCyclicBCDSeq_of_exactAlgoSeq`, `exists_mapClusterPt_isSimWmmseCyclicBCDSeq`, `isBlockwiseMinOn_of_clusterPt_isSimWmmseCyclicBCDSeq`, `limitingStationarity_of_clusterPt_isSimWmmseCyclicBCDSeq`, `exists_exactAlgoSeq_clusterPt_stationary` |
| End-to-End Integration & Non-Vacuity | `Papers/arxiv_2408_01684.lean` | `simChain_eq_layerSimMatrix`, `simChain_phaseSubproblemUserObj_differential_eq`, `nearFieldSimMimo_joint_nonvacuity`, `nearFieldSimMimo_endToEnd_convergence_nonvacuity` |
