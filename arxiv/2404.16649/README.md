# Online Estimation of Bioreactor Dynamics from Fluorescent Reporter Measurements (`arXiv:2404.16649`)

Formalization in Lean 4 of Rand Asswad, Eugenio Cinquemani, and Jean-Luc Gouzé, *Kalman-based approaches for online estimation of bioreactor dynamics from fluorescent reporter measurements*, `arXiv:2404.16649` (`math.OC`, submitted `2024-04-25`, single version on arXiv).

## Scope

- **Complete unconditional formalization**: Every mathematical definition, lemma, proposition, and theorem in the compiled source (`main.tex`) is formalized and proved with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) only.
- **Namespace isolation**: All declarations live inside `namespace Papers.arxiv_2404_16649` and are re-exported by [`Papers/arxiv_2404_16649.lean`](Papers/arxiv_2404_16649/).
- **Formalization notes**: Two minor technical discrepancies in Subsection 4.3 (`main.tex:604–606`) are documented and verified with compiling counterexamples in `## Formalization Notes`.

## Formalization Notes

The notes below record two minor technical discrepancies identified in the compiled LaTeX source (`main.tex`, `arXiv:2404.16649`, submitted `2024-04-25`) during formalization in [`ObserverStabilityAndBKF.lean`](Papers/arxiv_2404_16649/ObserverStabilityAndBKF.lean). Both items occur in the proof of observer convergence in Subsection 4.3 (, `main.tex:604–606`) and admit direct corrections that preserve the main convergence conclusion of the subsection.

### 1. Spurious `\Delta t` Factor in the Stabilizability Feedback Gain (`main.tex:604–605`)

- **Source statement (`main.tex:604–605`)**:
  For the discrete-time linearized system $x_{k+1} = F_k x_k + b_k + N w_k$ (`main.tex:575`) with $F = F_k = \exp(A \Delta t)$ (`main.tex:577, 580`), $N = (-1/\gamma, 1 - \alpha, \alpha)^{\top}$ (`main.tex:154`), and $G = \sqrt{Q} > 0$, the proof chooses
  $$K = \begin{pmatrix} 0 & \frac{1}{G(1-\alpha)\Delta t} & 0 \end{pmatrix}^{\top}$$
  and states that $\operatorname{Sp}(F - N G K^{\top}) = \{e^{-d\Delta t}, 0\}$.

- **Note**:
  In the continuous-time model $\dot{x}(t) = A x(t) + b + N w(t)$ (`main.tex:568`), the process error enters through $N$, and the discrete-time model in (`main.tex:575, 601–605`) likewise uses $N$ directly without multiplying by $\Delta t$. Expanding $F - N G K^{\top}$ with $K_{\mathrm{paper}} = (0, \frac{1}{g(1-\alpha)\Delta t}, 0)^{\top}$ (`ckfPaperStabilizabilityGain`) yields the characteristic polynomial
  $$\det\bigl(\mu I - (F - N G K_{\mathrm{paper}}^{\top})\bigr) = \bigl(\mu - e^{-d\Delta t}\bigr)^2 \Bigl(\mu - \Bigl(1 - \frac{1}{\Delta t}\Bigr)\Bigr),$$
  so the third eigenvalue is $1 - 1/\Delta t$ rather than $0$. Whenever $0 < \Delta t \le 1/2$ (including the 5-minute sampling step $\Delta t = 1/12\text{ h}$ used in Section 6, `main.tex:687`), $|1 - 1/\Delta t| \ge 1$, so $F - N G K_{\mathrm{paper}}^{\top}$ is not Schur stable.

- **Lean verification and repair**:
  - **Disproof of literal gain**: `ckf_paperGain_not_isSchurStable` (`Papers/arxiv_2404_16649/ObserverStabilityAndBKF.lean`) proves `¬ (F - (N G) K_paperᵀ).IsSchurStable` for all $g \ne 0$, $1 - \alpha \ne 0$, $\gamma \ne 0$, $d \ne 0$, and $0 < \Delta t \le 1/2$.
  - **Corrected gain**: Dropping the factor $1/\Delta t$ gives $K_{\mathrm{corr}} = (0, \frac{1}{g(1-\alpha)}, 0)^{\top}$ (`ckfStabilizabilityGain`), for which
    $$\det\bigl(\mu I - (F - N G K_{\mathrm{corr}}^{\top})\bigr) = \bigl(\mu - e^{-d\Delta t}\bigr)^2 \mu$$
    (`ckf_closedLoop_stabilizability_det`), so $\operatorname{Sp}(F - N G K_{\mathrm{corr}}^{\top}) = \{e^{-d\Delta t}, 0\} \subset \{|\mu| < 1\}$ for all $d > 0$, $\Delta t > 0$, $\alpha < 1$, $\gamma \ne 0$, and $g \ne 0$ (`ckf_closedLoop_stabilizability_isSchurStable`, `ckf_isStabilizable`).

### 2. Stabilizability vs. Complete Controllability of `[F, N G]` (`main.tex:605–606`)

- **Source statement (`main.tex:605–606`)**:
  Immediately after computing $\operatorname{Sp}(F - N G K^{\top})$, the text states *"which proves complete controllability."*

- **Note**:
  Existence of a feedback gain $K$ making $F - N G K^{\top}$ Schur stable proves **complete stabilizability** of the pair $[F, N G]$, which is the exact hypothesis required by the discrete-time Riccati convergence theorem cited in `main.tex:589–596`. The pair $[F, N G]$ is **not** completely controllable: because $A N = 0$ (`ckfAsympMat_mul_fluoStoichMat`, `main.tex:572`), we have $F N = e^{A\Delta t} N = N$ (`exp_smul_ckfAsympMat_mul_fluoStoichMat`), so $F^k (N G) = N G$ for every $k \ge 0$. Hence the controllability matrix $[N G, F N G, F^2 N G]$ has rank $1 < 3$, and the nonzero vector $w = (\gamma(1-\alpha), 1, 0)^{\top}$ is orthogonal to $\operatorname{range}(F^k N G)$ for all $k \ge 0$.

- **Lean verification and repair**:
  - **Disproof of controllability**: `ckf_not_isControllable` (`Papers/arxiv_2404_16649/ObserverStabilityAndBKF.lean`) proves `¬ Matrix.IsControllable F (N G)` for all $1 - \alpha \ne 0$, $\gamma \ne 0$, and $d \ne 0$.
  - **Formalization**: Replacing *"complete controllability"* with **complete stabilizability** (`ckf_isStabilizable`) preserves the remainder of the proof without change.

## Source & Attribution

- **Title**: *Kalman-based approaches for online estimation of bioreactor dynamics from fluorescent reporter measurements*
- **Author(s)**: Rand Asswad, Eugenio Cinquemani, Jean-Luc Gouzé
- **Copyright**: Copyright © 2024 Rand Asswad, Eugenio Cinquemani, Jean-Luc Gouzé (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.16649 (`arXiv:2404.16649`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Inventory

| Module | Paper Section(s) | Main Formalized Results |
|:--- |:--- |:--- |
| [`BioreactorModel.lean`](Papers/arxiv_2404_16649/BioreactorModel.lean) | Section 2 | General CSTR ODE `cstrRhs` (`\eqref{eq:chemostat}`), invariant conservation manifold `conservationManifold` (`\eqref{eq:conservation_dyn}`), exponential convergence to `\Sigma`, 3-state fluorescent-reporter bioreactor `fluoRhs` (`\eqref{eq:fluo}`), conservation matrix `fluoConsMat` with `\Pi N = 0` (`\eqref{eq:cons_fluo}`), and forward invariance of `\Omega = \mathbb{R}_+^3`. |
| [`MonodAndEquilibria.lean`](Papers/arxiv_2404_16649/MonodAndEquilibria.lean) | Section 2 & Subsection 2.2 | Monod growth rate `monodRate` (`\eqref{eq:monod}`), inverse `monodInv`, strict monotonicity and global Lipschitz bound, washout and coexistence equilibria, algebraic state elimination `fluoSolution_state_elim`, and convergence of `(s(t), f(t))` from `e(t)` (`tendsto_state_of_tendsto_biomass`). |
| [`ConservationKalmanFilter.lean`](Papers/arxiv_2404_16649/ConservationKalmanFilter.lean) | Section 3 & Subsections 4.1–4.2 | Discrete Kalman filter recursion (`kfInnovation`, `kfInnovationCov`, `kfGain`, `kfPredictState`), Gaussian ML log-likelihood (`mlLogLikelihood`, `mlNegLogLikelihood`, `\eqref{eq:ML_pb}`), `\sigma_1` consistency detector (`sigma1Detector`, `tendsto_sigma1Detector`, `\eqref{eq:sig1}`), pre-smoothing filter (`presmoothDriftMat`, `exp_smul_presmoothDriftMat`, `\eqref{eq:presmooth}`, `substratePreEstimate_error`), and exact ZOH transition matrix `ckfTransitionMat_eq` (`\eqref{eq:sigma_model}`). |
| [`AsymptoticStabilityAndObservability.lean`](Papers/arxiv_2404_16649/AsymptoticStabilityAndObservability.lean) | Subsection 2.2 & Section 3 | Global asymptotic attractivity of washout (`tendsto_washout_of_ge`) and coexistence via logarithmic Lyapunov analysis (`tendsto_coexistence_of_lt`, ), instability of washout in the coexistence regime (`not_tendsto_washout_of_lt`), continuous observer definitions (`IsContinuousObserver`, `IsGlobalContinuousObserver`, ), and Lie-derivative observability Jacobian (`lieObservabilityDet_eq`, `lieObservabilityDet_ne_zero`, ). |
| [`ObserverStabilityAndBKF.lean`](Papers/arxiv_2404_16649/ObserverStabilityAndBKF.lean) | Subsection 4.3, Section 5, Section 6 | Complete detectability (`ckf_isDetectable`) and stabilizability (`ckf_isStabilizable`), counterexamples for `main.tex:604–606` (`ckf_paperGain_not_isSchurStable`, `ckf_not_isControllable`), convergence of discrete Riccati iterations (`tendsto_ckfRiccatiIter`) to the unique stabilizing DARE solution (`ckf_existsUnique_dare`), asymptotic error convergence (`tendsto_ckfNoiselessError`, `\eqref{eq:kalman_error}`), Ornstein–Uhlenbeck prior (`ouStationaryVar_lyapunov`, `\eqref{eq:prior}`), BKF augmentation (`bkfTransitionMat_isSchurStable`, `bkf_isDetectable`, `\eqref{eq:augmented}`), and non-vacuity parameter witnesses (`paperSim_washout_regime`, `coexistence_witness_joint`, ). |
