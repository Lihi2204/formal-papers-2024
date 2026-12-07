# On an Inequality of Lin, Kim and Hsieh and Strong Subadditivity

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization under standard Lean axioms of Eric A. Carlen and Michael P. Loss,
*"On an inequality of Lin, Kim and Hsieh and Strong Subadditivity"* (`arXiv:2402.15920v2`).

## Formalization Notes

See [Formalization Notes](#formalization-notes) for two minor statement notes in `arXiv:2402.15920v2` (the projection
subspace $P_\perp$ onto $\mathcal{H}_2^\perp$ in Remark 1.1, and the domain of $\log \sigma_{23}$
and $\log \sigma_3$ in (9) prior to the continuity step).

This file records two minor statement notes encountered while formalizing Eric A. Carlen and
Michael P. Loss, *"On an inequality of Lin, Kim and Hsieh and Strong Subadditivity"*
(`arXiv:2402.15920v2`). Neither affects the validity of Theorem 1.1, Strong Subadditivity, or
Theorem 2.2.

### 1. Projection Subspace in Remark 1.1 (`main.tex` lines 611–613)

- **Source passage (`arXiv:2402.15920v2`, Remark 1.1, `main.tex` lines 611–613)**:
  To reduce Theorem 1.1 to the case $d_2 \ge \max\{d_1, d_3\}$, Remark 1.1 embeds $\mathcal{H}_2$
  as a proper subspace of $\widetilde{\mathcal{H}}_2$, lets $P$ be the projection onto
  $\mathcal{H}_2$ in $\widetilde{\mathcal{H}}_2$, and writes that if $\rho_{12}$ is invertible on
  $\mathcal{H}_1 \otimes \mathcal{H}_2$, then
  $\rho_{12}(\epsilon) := \rho_{12} + \epsilon (1_1 \otimes P)$ is invertible on
  $\mathcal{H}_1 \otimes \widetilde{\mathcal{H}}_2$ for all $\epsilon > 0$.
- **Note**:
  When $\rho_{12}$ on $\mathcal{H}_1 \otimes \mathcal{H}_2$ is extended by zero on
  $\mathcal{H}_1 \otimes \mathcal{H}_2^\perp$ inside
  $\mathcal{H}_1 \otimes \widetilde{\mathcal{H}}_2$, both $\rho_{12}$ and $1_1 \otimes P$ vanish on
  the nonzero complement $\mathcal{H}_1 \otimes \mathcal{H}_2^\perp$. Consequently,
  $\rho_{12} + \epsilon (1_1 \otimes P)$ has nontrivial kernel
  $\mathcal{H}_1 \otimes \mathcal{H}_2^\perp$ and is not invertible for any $\epsilon \in \mathbb{R}$.
  This is witnessed on $d_1 = \mathrm{Fin}\ 2$, $d_2 = \mathrm{Fin}\ 2$, and
  $\widetilde{d}_2 = \mathrm{Fin}\ 2 \oplus \mathrm{Fin}\ 2$ (for the invertible density matrix
  $\rho_{12} = \frac{1}{4} 1$ on $d_1 \times d_2$, whose zero-padded extension
  $\widetilde{\rho}_{12}$ is a density matrix on $d_1 \times \widetilde{d}_2$) by
  `Papers.arxiv_2402_15920.remark1_proj_not_invertible_counterexample` in
  `Papers/arxiv-2402.15920/LinKimHsiehMain.lean`.
- **Resolution**:
  Taking $P_\perp$ to be the orthogonal projection onto $\mathcal{H}_2^\perp$ in
  $\widetilde{\mathcal{H}}_2$ makes
  $\rho_{12}(\epsilon) = \widetilde{\rho}_{12} + \epsilon (1_1 \otimes P_\perp)$ positive definite
  (hence invertible) on $\mathcal{H}_1 \otimes \widetilde{\mathcal{H}}_2$ for all $\epsilon > 0$
  (`Papers.arxiv_2402_15920.remark1_orthCompl_proj_invertible`), with block inverse
  $\rho_{12}^{-1} \oplus \epsilon^{-1} 1$ restricting to $\rho_{12}^{-1}$ on
  $\mathcal{H}_1 \otimes \mathcal{H}_2$ and partial trace
  $\rho_1(\epsilon) = \rho_1 + |\mathcal{H}_2^\perp|\,\epsilon\, 1_1 \to \rho_1$ as
  $\epsilon \to 0^+$. Using this perturbation completes the dimension-embedding step for
  `Papers.arxiv_2402_15920.linKimHsieh_ineq_pos` and `Papers.arxiv_2402_15920.linKimHsieh_ineq`.

### 2. Invertibility of $\sigma_{23}$ in Equation (9) (`main.tex` lines 580–595)

- **Source passage (`arXiv:2402.15920v2`, Section 1, `main.tex` lines 580–595)**:
  Immediately after Theorem 1.1 (which assumes $\rho_{12}$ is invertible and $\sigma_{23}$ is any
  density matrix), equation (9) applies operator monotonicity of $\log$ to (8)
  to write
  $$\log \rho_{12} + \log \sigma_{23} - \log \rho_1 - \log \sigma_3 \le 0,$$
  and line 595 notes only that *"The condition that $\rho_{12}$ be invertible is removed by a simple
  continuity argument."*
- **Note**:
  Because the finite operator logarithm maps positive definite operators into Hermitian operators
  (and every matrix in the image of $\exp$ is invertible), a singular density matrix $\sigma_{23}$
  admits no finite operator logarithm $L$ with $\exp(L) = \sigma_{23}$ — even when $\rho_{12}$ and
  the reduced state $\sigma_3 = \mathrm{tr}_2[\sigma_{23}]$ are both invertible. On
  $d_1 = d_2 = d_3 = \mathrm{Fin}\ 2$ with the invertible density matrix
  $\rho_{12} = \frac{1}{2} 1_2 \otimes \mathrm{diag}(\frac{3}{4}, \frac{1}{4})$ and the singular
  maximally entangled Bell state $\sigma_{23} = |\Phi_{\mathrm{Bell}}\rangle\langle
  \Phi_{\mathrm{Bell}}|$ (whose reduced state is $\sigma_3 = \frac{1}{2} 1_2 > 0$),
  `Papers.arxiv_2402_15920.log_linKimHsieh_singular_counterexample` in
  `Papers/arxiv-2402.15920/StrongSubadditivity.lean` proves that no finite matrix $L$ satisfies
  $\exp(L) = \sigma_{23}$.
- **Resolution**:
  Assuming both $\rho_{12}$ and $\sigma_{23}$ are invertible density matrices places all four
  operators $\rho_{12}, \sigma_{23}, \rho_1, \sigma_3$ in the domain $(0, \infty)$ of the finite
  operator logarithm (matching [LKH23]), yielding `Papers.arxiv_2402_15920.log_linKimHsieh_ineq`.
  In `Papers.arxiv_2402_15920.arakiLieb_ineq`, perturbing $\rho_{123}$ to
  $(1 - t)\rho_{123} + t\mu$ ($t \in (0, 1)$, $\mu$ maximally mixed) makes $\rho_{123}(t)$ — and
  hence both reduced states $\rho_{12}(t)$ and $\rho_{23}(t)$ — simultaneously positive definite,
  so both (2) (`arakiLieb_ineq`) and (1) (`strongSubadditivity`) hold
  unconditionally for arbitrary tripartite density matrices by continuity as $t \to 0^+$.

## Source & Attribution

- **Title**: *On an inequality of Lin, Kim and Hsieh and Strong Subadditivity*
- **Author(s)**: Eric A. Carlen, Michael P. Loss
- **Copyright**: Copyright © 2024 Eric A. Carlen, Michael P. Loss (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.15920 (`arXiv:2402.15920v2`); arXiv quant-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every theorem, lemma, remark, and displayed mathematical identity of `arXiv:2402.15920v2` is
proved in full under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
external `megatheorem` axioms and zero conditional conjecture hypotheses. Results are stated
universe-polymorphically over any `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`) on canonical matrix
quantum-information carriers:

- `Matrix.IsDensityMatrix` and `Matrix.vonNeumannEntropy` (`TauCeti.Analysis.Matrix.Entropy`,
  `PaperLib.InformationTheory.QuantumEntropy.Gibbs`),
- `Matrix.partialTraceRight` and `Matrix.partialTraceLeft`
  (`TauCeti.LinearAlgebra.Matrix.Trace.Partial`),
- Kronecker products `⊗ₖ`, Loewner matrix order `≤`, positive definiteness `Matrix.PosDef`,
  positive semidefiniteness `Matrix.PosSemidef`, and functional calculus `cfc Real.log` /
  `CFC.sqrt`.

## Module Overview & Source Correspondence

All declarations live in `namespace Papers.arxiv_2402_15920` and are exported by
`Papers/arxiv-2402.15920.lean`.

### 1. `Papers/arxiv-2402.15920/SchmidtPurification.lean`

- **Schmidt decomposition and reduced-state spectra** ((3), (4),
  (5), `main.tex` lines 548–564):
  - `exists_schmidt_decomposition`: every unit vector $\Phi \in \mathbb{k}^{d_1 \times d_2}$
    admits a finite support subtype $S \subseteq d_1$ with positive weights
    $\lambda : S \to \mathbb{R}$ summing to $1$ and orthonormal families $u, v$ such that
    $\Phi = \sum_j \sqrt{\lambda_j}\, u_j \otimes v_j$,
    $\mathrm{tr}_2[|\Phi\rangle\langle\Phi|] = \sum_j \lambda_j |u_j\rangle\langle u_j|$, and
    $\mathrm{tr}_1[|\Phi\rangle\langle\Phi|] = \sum_j \lambda_j |v_j\rangle\langle v_j|$.
  - `vonNeumannEntropy_partialTraceRight_pureState_eq_partialTraceLeft` ((5)):
    $S(\rho_{\mathcal{H}}) = S(\rho_{\mathcal{K}})$ for every bipartite vector state.
  - `rank_partialTraceRight_pureState_eq_rank_partialTraceLeft` and
    `card_le_card_of_isUnit_partialTraceLeft_pureState`: Remark 2.1 (`main.tex` lines
    635–636), showing $\mathrm{rank}(\sigma_2) = \mathrm{rank}(\sigma_3)$ and $|d_3| \le |d_2|$
    whenever $\sigma_3$ is invertible.
- **Tripartite purification and Araki–Lieb equivalence** ((1), (2),
  (6), (7), `main.tex` lines 530–578):
  - `partialTrace3`, `partialTrace1`, `marginal1`, `marginal2`, `marginal3`, `purifyVec`, and
    `purification_identities` ((6)): canonical purification of any tripartite density
    matrix $\rho_{123}$ on $d_1 \times d_2 \times d_3$ with $S(\rho_{123}) = S(\rho_4)$ and
    $S(\rho_{23}) = S(\rho_{14})$.
  - `forall_strongSubadditivity_iff_forall_arakiLieb`: Strong Subadditivity ((1)) holds
    for all tripartite density matrices if and only if the Araki–Lieb inequality ((2))
    holds for all tripartite density matrices.
- **Regularized pure state** ((10), `main.tex` lines 625–628):
  - `orthComplProj`, `regPureState`, `IsUnitVec.posDef_regPureState`, and
    `IsUnitVec.inv_regPureState`: $X_{23}(\epsilon) = |\Phi\rangle\langle\Phi| + \epsilon P > 0$
    and $X_{23}(\epsilon)^{-1} = |\Phi\rangle\langle\Phi| + \epsilon^{-1} P$.

### 2. `Papers/arxiv-2402.15920/LinKimHsieh.lean`

- **Lemma 2.1** ((11), (16), `main.tex` lines 623–633,
  648–722):
  - `linKimHsieh_quadForm_le` ((16)): quadratic-form contraction estimate
    $\langle w_1 \otimes \Phi, (|\Psi\rangle\langle\Psi| \otimes \sigma_3^{-1})(w_1 \otimes \Phi)
    \rangle \le \langle w_1, \rho_1 w_1\rangle$.
  - `linKimHsieh_pureState_reg_of_le` and `linKimHsieh_pureState_reg`: for any vector
    $\Psi : d_1 \times d_2 \to \mathbb{k}$ (with $\rho_{12} = |\Psi\rangle\langle\Psi|$ and
    $\rho_1 = \mathrm{tr}_2[\rho_{12}]$) and any unit vector $\Phi : d_2 \times d_3 \to \mathbb{k}$
    with invertible $\sigma_3 = \mathrm{tr}_2[|\Phi\rangle\langle\Phi|]$ (least eigenvalue
    $\mu > 0$),
    $$\rho_{12} \otimes \sigma_3^{-1} \le
      (1 + \sqrt{\epsilon})\, \rho_1 \otimes X_{23}(\epsilon)^{-1}$$
    for all $0 < \epsilon \le (\mu / |d_2|)^2$, proved via the basis-free projection decomposition
    $Q = 1_{d_1} \otimes |\Phi\rangle\langle\Phi|$ and $Q_\perp = 1_{d_1} \otimes P$, operator
    Cauchy–Schwarz splitting ((14)–(15)), and the sandwiched projection
    estimate ((16)).

### 3. `Papers/arxiv-2402.15920/LinKimHsiehMain.lean`

- **Proof of Theorem 1.1 and Remark 1.1** ((8),
  (12), `main.tex` lines 580–585, 607–615, 640–646):
  - `linKimHsieh_density_reg_of_le`: convex extension of (11) to all positive
    semidefinite matrices $\rho_{12} \ge 0$ with uniform threshold
    $\epsilon \le (\mu / |d_2|)^2$.
  - `linKimHsieh_pureState_of_isUnit`: operator-inverse step (12) and $\epsilon \to 0^+$
    limit for pure states $\sigma_{23}$ with invertible $\sigma_3$.
  - `exists_tendsto_isUnitVec_isUnit_partialTraceLeft` and `linKimHsieh_ineq_of_card_le`:
    polynomial-determinant density of pure states with invertible $\sigma_3$ when
    $|d_3| \le |d_2|$, yielding (8) under $|d_3| \le |d_2|$.
  - `remark1_proj_not_invertible_counterexample` and `remark1_orthCompl_proj_invertible`:
    formalization of the Remark 1.1 projection subspace note (see [Formalization Notes](#formalization-notes)).
  - `linKimHsieh_ineq_pos` and `linKimHsieh_ineq`: **Remark 1.1** ($X > 0$, $Y \ge 0$) and
    **Theorem 1.1** ((8), $\rho_1^{-1} \otimes \sigma_{23} \le \rho_{12}^{-1} \otimes
    \sigma_3$) across arbitrary finite index types $d_1, d_2, d_3$.

### 4. `Papers/arxiv-2402.15920/StrongSubadditivity.lean`

- **Logarithmic inequality, contraction reformulation, Araki–Lieb, and Strong Subadditivity**
  ((9), (2), (1), `main.tex` lines 533–539, 589–604):
  - `log_linKimHsieh_ineq` ((9)) and `log_linKimHsieh_singular_counterexample`:
    operator-logarithm inequality for invertible density matrices $\rho_{12}$ and $\sigma_{23}$,
    together with a `Fin 2` witness showing that a pure bipartite state $\sigma_{23}$ (Bell state)
    can have invertible $\sigma_3$ while failing to admit any matrix logarithm
    $L$ with $\exp(L) = \sigma_{23}$ (see [Formalization Notes](#formalization-notes)).
  - `linKimHsieh_contraction_equiv`: Section 1 twisted-factorization identity and contraction
    equivalence (`main.tex` lines 596–604), proving for invertible $\rho_{12}$ and $\sigma_3$,
    with $T = (\rho_{12}^{1/2} \otimes \sigma_3^{-1/2})(\rho_1^{-1/2} \otimes \sigma_{23}^{1/2})$,
    $A = \rho_{12} \otimes \sigma_3^{-1}$, and $B = \rho_1^{-1} \otimes \sigma_{23}$, that
    (1) $(\rho_{12}^{1/2} \rho_1^{-1/2})(\sigma_{23}^{1/2} \sigma_3^{-1/2})^* = T$,
    (2) $T^* T \le 1 \iff B^{1/2} A B^{1/2} \le 1$, and
    (3) $B^{1/2} A B^{1/2} \le 1 \iff \rho_1^{-1} \otimes \sigma_{23} \le \rho_{12}^{-1} \otimes
    \sigma_3$ ((8)).
  - `arakiLieb_ineq` ((2)): $S(\rho_{12}) + S(\rho_{23}) - S(\rho_1) - S(\rho_3) \ge 0$
    for every tripartite density matrix $\rho_{123}$.
  - `strongSubadditivity` ((1)):
    $S(\rho_{123}) + S(\rho_2) \le S(\rho_{12}) + S(\rho_{23})$ for every tripartite density matrix
    $\rho_{123}$.
- **Equality rigidity and one-dimensional sharpness** (**Theorem 2.2**, (18),
  `main.tex` lines 733–749):
  - `no_equality_linKimHsieh` (**Theorem 2.2**): when $|d_2| > 1$, no invertible density matrix
    $\rho_{12}$ and density matrix $\sigma_{23}$ achieve equality in (8).
  - `equality_linKimHsieh_of_subsingleton`: equality holds identically whenever $|d_2| \le 1$
    (`[Subsingleton d₂]`).
