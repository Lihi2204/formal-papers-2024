# Beyond Diagonal RIS: Key to Next-Generation Integrated Sensing and Communications?

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2402.14157v2`:

> Tara Esmaeilbeig, Kumar Vijay Mishra, and Mojtaba Soltanalian,
> *Beyond Diagonal RIS: Key to Next-Generation Integrated Sensing and Communications?*,
> `arXiv:2402.14157v2` (2024).

## Formalization Notes

The notes below record minor statement and formula discrepancies encountered while formalizing `arXiv:2402.14157v2` (*Beyond Diagonal RIS: Key to Next-Generation Integrated Sensing and Communications?* by Tara Esmaeilbeig, Kumar Vijay Mishra, and Mojtaba Soltanalian), together with the corresponding Lean 4 counterexamples and amended statements.

---

### 1. Discrete Phase-Angle Set $\Pi_M$ in Eq. (2) and Eq. (26)

- **Source location**: `arXiv:2402.14157v2`, Section II, Eq. (2) (`main.tex`, lines 78–80) and Section IV, Eq. (26) (`main.tex`, line 271).
- **Description**: In Eq. (2) and Eq. (26), the discrete phase-angle alphabet is written as
  $$\Pi_M = \left\{1, \frac{2\pi}{M}, \cdots, \frac{2\pi(M-1)}{M}\right\},$$
  with $\mathbf{\Omega}_M = \{s = e^{\mathrm{j}\omega} : \omega \in \Pi_M\}$. The first element is written as $1$ (the complex root of unity $e^{\mathrm{j}\cdot 0} = 1$) rather than the phase angle $0 = 2\pi \cdot 0 / M$. Later, in Section IV, Eq. (27) (`main.tex`, lines 275–282), the exhaustive search indexes $m \in \{0, \ldots, M-1\}$ with phase angle $2\pi m / M$ and sets $\phi_{1,l}^{(r)} = e^{\mathrm{j} 2\pi m_l^{(r)} / M}$, where $m = 0$ corresponds to the angle $\omega = 0$ and phase $e^{\mathrm{j}\cdot 0} = 1$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2402_14157.zero_not_mem_discretePhaseAnglesLiteral` and `Papers.arxiv_2402_14157.one_not_mem_discretePhaseSetLiteral_two` in `Papers/arxiv_2402_14157/SystemModel.lean` prove that $0 \notin \Pi_{M,\mathrm{lit}}$ for all $M$ and $1 \notin \mathbf{\Omega}_{2,\mathrm{lit}}$.
  - `Papers.arxiv_2402_14157.discretePhaseAngles` and `Papers.arxiv_2402_14157.discretePhaseSet` define the $0$-indexed angle set $\{2\pi m / M : m \in \{0, \ldots, M-1\}\}$ consistent with Eq. (27).

---

### 2. Entrywise Unimodularity vs. Unscaled Unitarity in Problems $\mathcal{P}_1$ and $\mathcal{P}_2$

- **Source location**: `arXiv:2402.14157v2`, Section III, Eq. (7) (`main.tex`, lines 134–136) and Eqs. (15)–(17) (`main.tex`, lines 201–206).
- **Description**: Problem $\mathcal{P}_1$ (and similarly Problem $\mathcal{P}_2$) optimizes over $\mathbf{\Phi} \in \mathbf{\Omega}_M^{L \times L}$ (so every entry satisfies $|\Phi_{kl}| = 1$) subject to unscaled unitarity $\mathbf{\Phi}^{\mathrm{H}}\mathbf{\Phi} = \mathbf{I}_L$ and $\mathbf{\Phi} = \mathbf{\Phi}^{\top}$. For any $L \ge 2$ and any matrix $\mathbf{\Phi} \in \mathbb{C}^{L \times L}$ with unit-modulus entries, every diagonal entry of $\mathbf{\Phi}^{\mathrm{H}}\mathbf{\Phi}$ is
  $$(\mathbf{\Phi}^{\mathrm{H}}\mathbf{\Phi})_{ll} = \sum_{k=1}^{L} |\Phi_{kl}|^2 = L \neq 1,$$
  so no matrix with entries in $\mathbf{\Omega}$ or $\mathbf{\Omega}_M$ can satisfy $\mathbf{\Phi}^{\mathrm{H}}\mathbf{\Phi} = \mathbf{I}_L$ when $L \ge 2$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2402_14157.not_unitary_of_unimodular_entries` and `Papers.arxiv_2402_14157.not_isFeasibleP1Literal_of_two_le` in `Papers/arxiv_2402_14157/QuadraticQuarticSNR.lean` prove that for $L \ge 2$, $\mathbf{\Phi}^{\mathrm{H}}\mathbf{\Phi} \neq \mathbf{I}_L$ for every entrywise unimodular matrix $\mathbf{\Phi}$, making the literal feasible set `IsFeasibleP1Literal` empty.
  - `Papers.arxiv_2402_14157.IsFeasibleP1` and `Papers.arxiv_2402_14157.IsFeasibleP2` normalize the unitarity condition for unimodular-entry matrices to $\mathbf{\Phi}^{\mathrm{H}}\mathbf{\Phi} = L \mathbf{I}_L$ (equivalently, $\frac{1}{\sqrt{L}}\mathbf{\Phi}$ is unitary, which coincides with $\mathbf{\Phi}^{\mathrm{H}}\mathbf{\Phi} = \mathbf{I}_L$ when $L = 1$ and admits complex symmetric Hadamard matrices such as $\begin{bmatrix} 1 & \mathrm{j} \\ \mathrm{j} & 1 \end{bmatrix}$ for $L = 2$), and `Papers.arxiv_2402_14157.isOptimalP1_iff_isOptimalP2` proves the equivalence between $\mathcal{P}_1$ and $\mathcal{P}_2$, inhabited on a non-diagonal $2 \times 2$ BD-RIS matrix in `Papers.arxiv_2402_14157.intendedDomain_bdRIS_isac_nonvacuous`.
  - Correspondingly, in `Papers/arxiv_2402_14157/AlternatingOptimization.lean`, the $\mathbf{U}$-update subproblem is formalized both for the literal unscaled constraint $\mathbf{U}^{\mathrm{H}}\mathbf{U} = \mathbf{I}_L$ (`unitaryPolarUpdate`) and for the repaired scaled-unitarity constraint $\mathbf{U}^{\mathrm{H}}\mathbf{U} = L\mathbf{I}_L$ matching `IsFeasibleP2` (`scaledUnitaryPolarUpdate`, $\sqrt{L}\,\mathbf{U}_1 \mathbf{U}_2^{\mathrm{H}}$).

---

### 3. Kronecker Transpose vs. Conjugate Transpose in Lemma 1

- **Source location**: `arXiv:2402.14157v2`, Section III, Lemma 1, Eqs. (8)–(9) (`main.tex`, lines 144 and 151–154).
- **Description**: In the statement and proof of Lemma 1, the vectorization identity for $\mathbf{C} = \mathbf{F} + \mathbf{H}\mathbf{\Phi}\mathbf{G}$ is written as $\mathrm{vec}(\mathbf{C}) = \mathrm{vec}(\mathbf{F}) + (\mathbf{G}^{\mathrm{H}} \otimes \mathbf{H})\mathrm{vec}(\mathbf{\Phi})$, and $\widetilde{\mathbf{Q}}$ and $\mathbf{q}$ are defined using $\mathbf{G}^{\mathrm{H}} \otimes \mathbf{H}$ (additionally, line 151 writes $\mathbf{f}^{\mathrm{H}}\mathbf{Q}\mathbf{f}$ for $\mathbf{f}^{\mathrm{H}}\widehat{\mathbf{P}}\mathbf{f}$ and omits $\mathbf{D}_L$ before substituting it in line 154). By the standard Kronecker product vectorization identity (which the paper applies with $\mathbf{G}^{\top}$ in Lemma 2, line 182), $\mathrm{vec}(\mathbf{H}\mathbf{\Phi}\mathbf{G}) = (\mathbf{G}^{\top} \otimes \mathbf{H})\mathrm{vec}(\mathbf{\Phi})$. When $\mathbf{G}$ has non-real complex entries (as in Section V, where $\mathbf{G} \sim \mathcal{CN}(0, p_{\mathrm{RD}}\mathbf{I})$), $\mathbf{G}^{\mathrm{H}} \neq \mathbf{G}^{\top}$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2402_14157.snrComm_ne_quadratic_literal_counterexample` in `Papers/arxiv_2402_14157/QuadraticQuarticSNR.lean` constructs complex matrices $\mathbf{F} = [\mathrm{j}]$, $\mathbf{H} = [1]$, $\mathbf{\Phi} = [1]$, $\mathbf{G} = [\mathrm{j}]$, $\mathbf{P} = [1]$ with $\sigma_c^2 = 1$, satisfying all BD-RIS constraints, for which the true communications SNR is $4$ while the literal formula with $\mathbf{G}^{\mathrm{H}} \otimes \mathbf{H}$ evaluates to $0$.
  - `Papers.arxiv_2402_14157.snrComm_eq_quadratic` proves the general complex identity with $\mathbf{G}^{\top} \otimes \mathbf{H}$, and `Papers.arxiv_2402_14157.snrComm_eq_quadratic_literal_of_conj_eq` proves that the literal formula holds whenever $\mathbf{G}$ has real entries ($\overline{\mathbf{G}} = \mathbf{G}$).

---

### 4. Duplicated Scalar Factor and Omitted Duplication Matrices in Eq. (22)

- **Source location**: `arXiv:2402.14157v2`, Section IV, Eq. (22) (`main.tex`, lines 242–248) and Eq. (18) (`main.tex`, line 214).
- **Description**: To rewrite $\boldsymbol{\phi}^{(r)\mathrm{H}}\bar{\mathbf{Q}}(\mathbf{\Phi}_0)\boldsymbol{\phi}^{(r)}$ as a quadratic form $\boldsymbol{\phi}_0^{\mathrm{H}}\bar{\bar{\mathbf{Q}}}(\mathbf{\Phi}^{(r)})\boldsymbol{\phi}_0$ in $\boldsymbol{\phi}_0 = \mathrm{vech}(\mathbf{\Phi}_0) \in \mathbb{C}^{L(L+1)/2}$, Eq. (22) defines
  $$\bar{\bar{\mathbf{Q}}}(\boldsymbol{\phi}^{(r)}) = \frac{|\alpha_T|^2}{\sigma_r^2}\left(\mathbf{G}^{\top}\mathbf{\Phi}^{(r)\top}\mathbf{a}\mathbf{a}^{\top} \otimes \mathbf{G}^{\top}\right)^{\mathrm{H}} \bar{\mathbf{P}} \left(\mathbf{G}^{\top}\mathbf{\Phi}^{(r)\top}\mathbf{a}\mathbf{a}^{\top} \otimes \mathbf{G}^{\top}\right).$$
  Because $\bar{\mathbf{P}}$ in Eq. (12) already includes the scalar factor $\frac{|\alpha_T|^2}{\sigma_r^2}$, multiplying by $\frac{|\alpha_T|^2}{\sigma_r^2}$ again squares the factor; moreover, the outer duplication matrices $\mathbf{D}_L^{\top}$ and $\mathbf{D}_L$ needed to match the dimension $L(L+1)/2$ of $\boldsymbol{\phi}_0$ are omitted. Similarly, Eq. (18) (line 214) and line 224 write $\mathrm{vec}(\mathbf{U}) - \boldsymbol{\phi}$ without $\mathbf{D}_L$ or $\mathrm{vech}(\mathbf{U})$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2402_14157.doubleBarQLiteral_counterexample` in `Papers/arxiv_2402_14157/QuadraticUpdates.lean` shows on $1 \times 1$ BD-RIS matrices with $\alpha_T = 2, \sigma_r^2 = 1$ that $\boldsymbol{\phi}^{\mathrm{H}}\bar{\mathbf{Q}}(\mathbf{\Phi}_0)\boldsymbol{\phi} = 4$ whereas the expression with the duplicated $\frac{|\alpha_T|^2}{\sigma_r^2}$ factor gives $16$.
  - `Papers.arxiv_2402_14157.doubleBarQ` and `Papers.arxiv_2402_14157.star_dotProduct_barQ_eq_doubleBarQ` prove the exact role-reversal identity $\boldsymbol{\phi}^{\mathrm{H}}\bar{\mathbf{Q}}(\mathbf{\Phi}_0)\boldsymbol{\phi} = \boldsymbol{\phi}_0^{\mathrm{H}}\bar{\bar{\mathbf{Q}}}(\mathbf{\Phi})\boldsymbol{\phi}_0$. Both the half-vectorized (`lagrangianP2`, covering the $\boldsymbol{\phi}$, $\boldsymbol{\phi}_0$, and $\boldsymbol{\phi}_1$ updates) and full-vectorized (`lagrangianP2FullVec`, covering all four $\boldsymbol{\phi}$, $\boldsymbol{\phi}_0$, $\boldsymbol{\phi}_1$, and $\mathbf{U}$ updates) penalized Lagrangian formulations are formalized.

---

### 5. Order of SVD Unitary Factors in the Procrustes Update Eq. (29)

- **Source location**: `arXiv:2402.14157v2`, Section IV, Eqs. (28)–(29) (`main.tex`, lines 286–296).
- **Description**: Given the singular value decomposition $\mathbf{\Phi}^{(r)} = \mathbf{U}_1 \mathbf{\Sigma} \mathbf{U}_2^{\mathrm{H}}$, Eq. (29) writes the unitary minimizer of $\|\mathbf{\Phi}^{(r)} - \mathbf{U}\|$ subject to $\mathbf{U}^{\mathrm{H}}\mathbf{U} = \mathbf{I}$ as $\mathbf{U}^{(r)} = \mathbf{U}_2 \mathbf{U}_1^{\mathrm{H}}$ rather than the polar factor $\mathbf{U}_1 \mathbf{U}_2^{\mathrm{H}}$ (which maximizes $\mathrm{Re}\,\mathrm{Tr}(\mathbf{U}^{\mathrm{H}}\mathbf{\Phi}^{(r)}) = \mathrm{Re}\,\mathrm{Tr}(\mathbf{U}^{\mathrm{H}}\mathbf{U}_1 \mathbf{\Sigma} \mathbf{U}_2^{\mathrm{H}})$).
- **Counterexample and formalization**:
  - `Papers.arxiv_2402_14157.unitaryUpdateLiteral_counterexample` in `Papers/arxiv_2402_14157/AlternatingOptimization.lean` shows that for any $L > 0$, taking the complex symmetric unitary BD-RIS matrix $\mathbf{\Phi}^{(r)} = \mathrm{j}\mathbf{I}_L$ with SVD $\mathbf{U}_1 = \mathrm{j}\mathbf{I}_L$, $\mathbf{\Sigma} = \mathbf{I}_L$, $\mathbf{U}_2 = \mathbf{I}_L$ gives $\|\mathbf{\Phi}^{(r)} - \mathbf{U}_1 \mathbf{U}_2^{\mathrm{H}}\|_F^2 = 0$, whereas the literal formula $\mathbf{U}_2 \mathbf{U}_1^{\mathrm{H}} = -\mathrm{j}\mathbf{I}_L$ yields $\|\mathbf{\Phi}^{(r)} - \mathbf{U}_2 \mathbf{U}_1^{\mathrm{H}}\|_F^2 = 4L > 0$.
  - `Papers.arxiv_2402_14157.unitaryPolarUpdate_minimizes_frobeniusDistSq` and `Papers.arxiv_2402_14157.unitaryPolarUpdate_minimizes_lagrangianP2FullVec` prove that $\mathbf{U}^{(r)} = \mathbf{U}_1 \mathbf{U}_2^{\mathrm{H}}$ is unitary and globally minimizes the squared Frobenius distance and `lagrangianP2FullVec` over all unscaled unitary matrices $\mathbf{U}^{\mathrm{H}}\mathbf{U} = \mathbf{I}_L$; `Papers.arxiv_2402_14157.scaledUnitaryPolarUpdate_minimizes_frobeniusDistSq` and `Papers.arxiv_2402_14157.scaledUnitaryPolarUpdate_minimizes_lagrangianP2FullVec` prove the corresponding global optimality of $\sqrt{L}\,\mathbf{U}_1 \mathbf{U}_2^{\mathrm{H}}$ over all scaled-unitary matrices $\mathbf{U}^{\mathrm{H}}\mathbf{U} = L\mathbf{I}_L$ matching `IsFeasibleP2`.

## Source & Attribution

- **Title**: *Beyond Diagonal RIS: Key to Next-Generation Integrated Sensing and Communications?*
- **Author(s)**: Tara Esmaeilbeig, Kumar Vijay Mishra, Mojtaba Soltanalian
- **Copyright**: Copyright © 2024 Tara Esmaeilbeig, Kumar Vijay Mishra, Mojtaba Soltanalian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.14157 (`arXiv:2402.14157v2`); arXiv eess.SP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers the mathematical definitions, lemmas, optimization problem reformulations, and alternating subproblem solutions in `arXiv:2402.14157v2` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms:

- **Section I (Introduction & Matrix Vectorization)**: inverse vectorization $\mathrm{vec}_{K,L}^{-1}$, lower-triangular half-vectorization $\mathrm{vech}(\mathbf{A})$ of dimension $n(n+1)/2$, and the unique $n^2 \times n(n+1)/2$ duplication matrix $\mathbf{D}_n$ satisfying $\mathrm{vec}(\mathbf{A}) = \mathbf{D}_n \mathrm{vech}(\mathbf{A})$ for every symmetric $n \times n$ matrix $\mathbf{A}$.
- **Section II (System Model)**: uniform planar array (UPA) steering vectors $\mathbf{a}(\theta_h, \theta_v) = \mathbf{a}_x(\theta_h, \theta_v) \otimes \mathbf{a}_y(\theta_h, \theta_v)$, continuous and $M$-ary discrete phase alphabets $\mathbf{\Omega}$ and $\mathbf{\Omega}_M$, fully-connected Beyond Diagonal RIS (BD-RIS) complex symmetric unitary scattering constraints $\mathbf{\Phi} = \mathbf{\Phi}^{\top}$ and $\mathbf{\Phi}^{\mathrm{H}}\mathbf{\Phi} = \mathbf{I}$ (along with the diagonal D-RIS special case), received communications and radar signals $\mathbf{y}_c$ and $\mathbf{y}_r$, and output communications, radar, and weighted sum SNRs ($\mathrm{SNR}_c$, $\mathrm{SNR}_r$, $\mathrm{SNR}_T$).
- **Section III (BD-RIS Design for ISAC)**: Problem $\mathcal{P}_1$, Lemma 1 (quadratic representation of $\mathrm{SNR}_c$ in $\boldsymbol{\phi} = \mathrm{vech}(\mathbf{\Phi})$), Lemma 2 (quartic representation of $\mathrm{SNR}_r$ in $\boldsymbol{\phi}$), the latent-variable quadratic surrogate objective $f(\boldsymbol{\phi}, \boldsymbol{\phi}_0)$, and the equivalence between Problem $\mathcal{P}_1$ and the auxiliary-variable Problem $\mathcal{P}_2$.
- **Section IV (Optimization Framework & Algorithm 1)**: the penalized Lagrangian $\mathcal{L}(\boldsymbol{\phi}, \boldsymbol{\phi}_0, \boldsymbol{\phi}_1, \mathbf{U})$, reduction and homogenization of the unimodular quadratic $\boldsymbol{\phi}$ and $\boldsymbol{\phi}_0$ updates, monotonic non-increasing objective descent of the diagonally loaded power-like iteration, the role-reversal quadratic identity $\boldsymbol{\phi}^{\mathrm{H}}\bar{\mathbf{Q}}(\mathbf{\Phi}_0)\boldsymbol{\phi} = \boldsymbol{\phi}_0^{\mathrm{H}}\bar{\bar{\mathbf{Q}}}(\mathbf{\Phi})\boldsymbol{\phi}_0$, global optimality of the coordinatewise exhaustive-search discrete phase update for $\boldsymbol{\phi}_1$, global optimality of the SVD polar factor $\mathbf{U}_1 \mathbf{U}_2^{\mathrm{H}}$ (and scaled $\sqrt{L}\,\mathbf{U}_1 \mathbf{U}_2^{\mathrm{H}}$) for the Procrustes $\mathbf{U}$ update, Algorithm 1 output reconstruction $\mathbf{\Phi}^* = \mathrm{vec}_{L,L}^{-1}(\mathbf{D}_L\boldsymbol{\phi}^{(r)})$, and Remark 1 (continuous-phase specialization).
- **Section V (Concrete Multi-Element BD-RIS ISAC Witness)**: a concrete multi-element ($L = 2, N = 2, K = 2, M = 4$) non-diagonal BD-RIS ISAC system verifying joint satisfiability of all hypotheses and strict positivity of the communications, radar, and total SNRs (the empirical Monte Carlo curves in Fig. 2 are numerical simulation plots rather than formal theorems).

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section I (Notation: $\mathrm{vec}^{-1}$, $\mathrm{vech}$, $\mathbf{D}_n$) | `Papers.arxiv_2402_14157.SystemModel` | `vecInv`, `vecEquiv`, `LowerTriIdx`, `card_lowerTriIdx`, `vech`, `duplicationMatrix`, `duplicationMatrix_mulVec_vech`, `duplicationMatrix_unique` |
| Section II (BD-RIS ISAC System Model, Eqs. (1)–(6)) | `Papers.arxiv_2402_14157.SystemModel` | `upaSteeringVecX`, `upaSteeringVecY`, `upaSteeringVec`, `unitCirclePhaseSet`, `discretePhaseAngles`, `discretePhaseSet`, `IsBDRISScattering`, `IsDRISScattering`, `commChannel`, `commRxSignal`, `radarRespMatrix`, `radarRxSignal`, `snrComm`, `snrRadar`, `snrTotal` |
| Section III (Lemmata 1–2, Surrogate Objective, $\mathcal{P}_1 \leftrightarrow \mathcal{P}_2$, Eqs. (7)–(17)) | `Papers.arxiv_2402_14157.QuadraticQuarticSNR` | `hatP`, `tildeQ`, `qVec`, `snrComm_eq_quadratic`, `barP`, `barQ`, `snrRadar_eq_quartic`, `surrogateObj`, `quarticObj`, `snrTotal_eq_surrogateObj_add_const`, `IsFeasibleP1`, `IsFeasibleP2`, `isOptimalP1_iff_isOptimalP2`, `snrTotal_dRIS_le_of_isBDRISOptimal` |
| Section IV ($\mathcal{L}$, $\boldsymbol{\phi}$ and $\boldsymbol{\phi}_0$ Updates, Eqs. (18)–(24)) | `Papers.arxiv_2402_14157.QuadraticUpdates` | `lagrangianP2`, `lagrangianP2FullVec`, `phiUpdateR`, `phiUpdateC`, `phiUpdateCFullVec`, `lagrangianP2_eq_phiUpdateObj_add_const`, `lagrangianP2FullVec_eq_phiUpdateObj_add_const`, `homogenizedMatrix`, `homogenized_quadratic_eq`, `diagLoadedMatrix`, `powerMethodStep`, `powerMethodStep_quadratic_le`, `doubleBarQ`, `star_dotProduct_barQ_eq_doubleBarQ`, `phi0UpdateR`, `phi0UpdateC`, `lagrangianP2_eq_phi0UpdateObj_add_const`, `lagrangianP2FullVec_eq_phi0UpdateObj_add_const` |
| Section IV–V ($\boldsymbol{\phi}_1$ and $\mathbf{U}$ Updates, Algorithm 1, Remark 1, Eqs. (25)–(29)) | `Papers.arxiv_2402_14157.AlternatingOptimization` | `phi1UpdateC`, `lagrangianP2_eq_neg_phi1Linear_add_const`, `lagrangianP2FullVec_eq_neg_phi1Linear_add_const`, `re_star_mul_exp_I_eq_norm_mul_cos`, `quantizedPhaseUpdate`, `quantizedPhaseUpdate_maximizes_linear`, `quantizedPhaseUpdate_minimizes_lagrangianP2`, `quantizedPhaseUpdate_minimizes_lagrangianP2FullVec`, `frobeniusDistSq`, `unitaryPolarUpdate`, `unitaryPolarUpdate_minimizes_frobeniusDistSq`, `unitaryPolarUpdate_minimizes_lagrangianP2FullVec`, `scaledUnitaryPolarUpdate`, `scaledUnitaryPolarUpdate_minimizes_frobeniusDistSq`, `scaledUnitaryPolarUpdate_minimizes_lagrangianP2FullVec`, `reconstructScatteringMatrix`, `lagrangianContinuous`, `lagrangianContinuousFullVec`, `intendedDomain_bdRIS_isac_nonvacuous` |
