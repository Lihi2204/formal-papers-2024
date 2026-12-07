# Cauchy Matrix Approach to Novel Extended Semi-Discrete KP-Type Systems (`arXiv:2406.18101v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Hong-juan Tian** and **Abdselam Silem**, *"Cauchy matrix approach to novel extended semi-discrete KP-type systems"* (`arXiv:2406.18101v1`), carried out inside `namespace Papers.arxiv_2406_18101` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source (`main.tex`, `arXiv:2406.18101v1`) of Hong-juan Tian and Abdselam Silem, *"Cauchy matrix approach to novel extended semi-discrete KP-type systems"*, together with their adjusted formulations and compiling counterexamples on genuine Cauchy-matrix carriers in `Papers/arxiv_2406_18101/ErrataCounterexamples.lean`.

### 1. Missing transpose on $\mathbf{L}$ in the continuous dispersion relation (`Section 2.1, Eq. (2.5b)`)

- **Source statement**: Eq. (2.5b) writes $\mathbf{s}_x = \mathbf{L}\mathbf{s}$, whereas Section 2.2 (`Eq. (2.15)`) writes $\mathbf{s}_x = \mathbf{L}^T \mathbf{s} + C^T(x)\mathbf{s}$ and the Sylvester equation (`Eq. (2.1)`) requires $\mathbf{K}\mathbf{M} + \mathbf{M}\mathbf{L} = \mathbf{r}\mathbf{s}^T$.
- **Note**: Differentiating Eq. (2.1) gives $\mathbf{K}\mathbf{M}_x + \mathbf{M}_x\mathbf{L} = \mathbf{r}_x\mathbf{s}^T + \mathbf{r}\mathbf{s}_x^T$. Substituting $\mathbf{r}_x = \mathbf{K}\mathbf{r}$ and $\mathbf{M}_x = \mathbf{r}\mathbf{s}^T$ yields $\mathbf{r}\mathbf{s}_x^T = \mathbf{r}\mathbf{s}^T\mathbf{L} = \mathbf{r}(\mathbf{L}^T\mathbf{s})^T$, which holds for general non-symmetric $\mathbf{L}$ (such as a Jordan block $\mathbf{J}^{[N]}(l_1)$ with $N \ge 2$) if and only if $\mathbf{s}_x = \mathbf{L}^T \mathbf{s}$.
- **Counterexample and formalization**: `erratum_2dpKP_m_counterexample` (`ErrataCounterexamples.lean`) exhibits $N = 2$, $\mathbf{L} = \mathbf{J}^{[2]}(1)$ where $\mathbf{s}_x = \mathbf{L}^T\mathbf{s}$ holds while $\mathbf{L}\mathbf{s} \ne \mathbf{L}^T\mathbf{s}$ at $(n, m, x) = (0, 0, 0)$. Formalized with $\mathbf{s}_x = \mathbf{L}^T\mathbf{s}$ in `hasDerivAt_cauchyMatrix_base` (`SemiDiscreteKP.lean`).

### 2. Sign discrepancy in the logarithmic $\mathrm{D}\Delta^2\mathrm{KP}$ equation (`Section 2.1, Eq. (2.10)`)

- **Source statement**: For $Q = \widehat{\mathrm{u}} - \widetilde{\mathrm{u}}$ with $[\ln Q]_x = \mathrm{u} + \widehat{\widetilde{\mathrm{u}}} - \widetilde{\mathrm{u}} - \widehat{\mathrm{u}}$, Eq. (2.10) writes
  $$(\ln \widetilde{Q} - \ln \widehat{Q})_x = \widehat{\widetilde{Q}} - \widetilde{Q} - \widehat{Q} + Q.$$
- **Note**: Expanding $[\ln \widetilde{Q}]_x - [\ln \widehat{Q}]_x$ from $[\ln Q]_x = \mathrm{u} + \widehat{\widetilde{\mathrm{u}}} - \widetilde{\mathrm{u}} - \widehat{\mathrm{u}}$ gives
  $$(\widetilde{\mathrm{u}} + \widetilde{\widehat{\widetilde{\mathrm{u}}}} - \widetilde{\widetilde{\mathrm{u}}} - \widehat{\widetilde{\mathrm{u}}}) - (\widehat{\mathrm{u}} + \widehat{\widehat{\widetilde{\mathrm{u}}}} - \widetilde{\widehat{\mathrm{u}}} - \widehat{\widehat{\mathrm{u}}}) = -(\widehat{\widetilde{Q}} - \widetilde{Q} - \widehat{Q} + Q),$$
  with an overall minus sign.
- **Counterexample and formalization**: `erratum_2dkp_logDeriv_counterexample` (`ErrataCounterexamples.lean`) evaluates both sides on the $N = 1$ soliton ($p = 2, q = 3, k_0 = l_0 = 1$) at $(0, 0, 0)$ and verifies inequality. Amended in `semiDiscreteKP_logDeriv_eq` and `semiDiscreteKP_log_hasDerivAt` (`SemiDiscreteKP.lean`).

### 3. Omitted $-(p - q)\widetilde{\tau}\widehat{\tau}$ term and exponential gauge in Bilinear $\mathrm{D}\Delta^2\mathrm{KP}$ (`Section 2.1, Eqs. (2.13) and (2.14)`)

- **Source statement**: Eq. (2.13) and Eq. (2.14) write
  $$(p - q)\widehat{\widetilde{\tau}}\tau + \widehat{\tau}\widetilde{\tau}_x - \widetilde{\tau}\widehat{\tau}_x = 0 \quad\text{and}\quad \widehat{\widetilde{\tau}}\tau + \widehat{\tau}\widetilde{\tau}_x - \widetilde{\tau}\widehat{\tau}_x = 0.$$
- **Note**: Using $\widetilde{\tau}_x / \widetilde{\tau} = \widetilde{u}$, $\widehat{\tau}_x / \widehat{\tau} = \widehat{u}$, and $(p - q)\widehat{\widetilde{\tau}}\tau = (p - q + \widehat{u} - \widetilde{u})\widetilde{\tau}\widehat{\tau}$, we have
  $$\widehat{\tau}\widetilde{\tau}_x - \widetilde{\tau}\widehat{\tau}_x = (\widetilde{u} - \widehat{u})\widetilde{\tau}\widehat{\tau} = (p - q)\widetilde{\tau}\widehat{\tau} - (p - q)\widehat{\widetilde{\tau}}\tau.$$
  Thus the unnormalized bilinear identity is $(p - q)(\widehat{\widetilde{\tau}}\tau - \widetilde{\tau}\widehat{\tau}) + \widehat{\tau}\widetilde{\tau}_x - \widetilde{\tau}\widehat{\tau}_x = 0$ (missing $-(p - q)\widetilde{\tau}\widehat{\tau}$ in Eq. (2.13)), and under $\tau \mapsto \exp((m - n)(p - q)x/2)(p - q)^{mn + m + n}\tau$ ($p \ne q$) the normalized equation is
  $$\widehat{\widetilde{\tau}}\tau + \widehat{\tau}\widetilde{\tau}_x - \widetilde{\tau}\widehat{\tau}_x = 0.$$
- **Counterexample and formalization**: `erratum_bilinear_DKP_sign_counterexample` (`ErrataCounterexamples.lean`) demonstrates that the literal Eq. (2.13) LHS is nonzero on the $N = 1$ soliton at $(0, 0, 0)$. Amended in `bilinearSemiDiscreteKP_eq`, `bilinearSemiDiscreteKP_normalized_eq`, and `bilinearSemiDiscreteKP_gaugeNormalized_eq` (`SemiDiscreteKPBilinear.lean`).

### 4. Omitted trace term in Eq. (2.21) and source/sign discrepancies in extended bilinear $\mathrm{D}\Delta^2\mathrm{KP}$ (`Section 2.2, Eqs. (2.21)–(2.24)`)

- **Source statement**: Eq. (2.21) writes $\tau_x / \tau = u$; Eq. (2.22) writes
  $$(p - q)\widehat{\widetilde{\tau}}\tau + \widehat{\tau}\widetilde{\tau}_x - \widetilde{\tau}\widehat{\tau}_x = (\widehat{\tau}\widetilde{\mathbf{s}}^T - \widetilde{\tau}\widehat{\mathbf{s}}^T)(\mathbf{I} + \mathbf{M})^{-1}[C(x) - \mathbf{M}C(x)]\mathbf{u}^{(0)}\tau$$
  (followed by an unnumbered rewrite with $\tau_x$ in place of $\tau$); and Eq. (2.24a) writes $\widehat{\widetilde{\tau}}\tau + \widehat{\tau}\widetilde{\tau}_x - \widetilde{\tau}\widehat{\tau}_x = \widehat{\widetilde{\rho}}^*\sigma$.
- **Note**: Under Eq. (2.16) (in Proposition 2.2), $\tau_x / \tau = u + 2\,\mathrm{tr}(C(x)\mathbf{M}(\mathbf{I} + \mathbf{M})^{-1})$ carries the trace term $2\,\mathrm{tr}(C(x)\mathbf{M}(\mathbf{I} + \mathbf{M})^{-1})$; Eq. (2.22) omits $-(p - q)\widetilde{\tau}\widehat{\tau}$ on the LHS, has $2C(x)$ instead of $[C(x) - \mathbf{M}C(x)]$ (and $\tau$ instead of $\tau_x$) on the RHS, and equals $-(p - q)\widehat{\widetilde{\rho}}^*\sigma$; and under $\tau \mapsto \exp((m - n)(p - q)x/2)(p - q)^{mn + m + n}\tau$ ($p \ne q$) the normalized Eq. (2.24a) has RHS $-\widehat{\widetilde{\rho}}^*\sigma$.
- **Counterexample and formalization**: `erratum_extFirst_bilinear_counterexample` (`ErrataCounterexamples.lean`) verifies $\tau_x / \tau \ne u$ on $N = 1$ with $c_0(x) = 1$ at $(0, 0, 0)$. Amended in `hasDerivAt_cauchyTau_ext1`, `extFirst_bilinear_tau_eq`, and `extFirst_bilinear_gaugeNormalized_eq` (`ExtendedFirstTypeSystems.lean`).

### 5. Shift, sign, and derivative discrepancies in second-type extended systems (`Section 2.3, Eqs. (2.29) and (2.30)`)

- **Source statement**:
  1. In Eq. (2.29a), the source writes the RHS as $(\frac{1}{\widehat{\widetilde{v}}} - \frac{1}{\widehat{v}})\Phi\widehat{\Psi}$, and in Eq. (2.29b) writes $(\Phi - \widetilde{\Phi}_x)\widetilde{v} = \widetilde{\Phi}(\widetilde{v}_x + pv)$.
  2. In Eq. (2.30a), the source writes $q(z - \widehat{z}) + \Phi\widehat{\Psi}$ and $q(\widetilde{z} - \widehat{\widetilde{z}}) + \widetilde{\Phi}\widehat{\widetilde{\Psi}}$, and in Eq. (2.30b) writes $\partial_x \Phi$ on the LHS and $z_\xi$ for $z_x$.
- **Note**:
  1. From Eq. (2.25) at $(\alpha, \beta) = (-1, 0)$, the $m$-shift relation yields the RHS $\frac{\widetilde{\Phi}\cdot\widehat{\widetilde{\Psi}}}{\widehat{\widetilde{v}}} - \frac{\Phi\cdot\widehat{\Psi}}{\widehat{v}}$ in Eq. (2.29a) (shifting $\Phi\widehat{\Psi}$ in the first term), while the second equation Eq. (2.29b) has $+\widetilde{\Phi}_x$, i.e., $(\Phi + \widetilde{\Phi}_x)\widetilde{v} = \widetilde{\Phi}(\widetilde{v}_x + pv)$.
  2. In Eq. (2.30a), the numerator and denominator carry minus signs on the source terms, $q(z - \widehat{z}) - \Phi\widehat{\Psi}$ and $q(\widetilde{z} - \widehat{\widetilde{z}}) - \widetilde{\Phi}\widehat{\widetilde{\Psi}}$ (retaining parameter $q$ and $z - \widehat{z}$), while Eq. (2.30b) differentiates $\widetilde{\Phi}$ ($\partial_x \widetilde{\Phi}$) and uses $z_x$ rather than $z_\xi$.
- **Counterexample and formalization**: `erratum_extSecond_counterexample` (`ErrataCounterexamples.lean`) verifies on $N = 1$ ($p = 2, q = 3, k_0 = l_0 = 1, c(m) = m$) at $(0, 0, 0)$ that the true Eq. (2.29a) identity holds with RHS $\frac{\widetilde{\Phi}\cdot\widehat{\widetilde{\Psi}}}{\widehat{\widetilde{v}}} - \frac{\Phi\cdot\widehat{\Psi}}{\widehat{v}}$ while differing from the source RHS $(\frac{1}{\widehat{\widetilde{v}}} - \frac{1}{\widehat{v}})\Phi\cdot\widehat{\Psi}$. Amended in `extSecond_pmKP_eq` and `extSecond_SKP_eq` (`ExtendedSecondTypeSystems.lean`).

### 6. Jordan vs. scalar block for $C(x)$ in first-type Jordan/mixed solutions (`Section 3, Cases 2 and 3`)

- **Source statement**: Section 3 Cases 2 and 3 write $C(x) = \mathbf{J}^{[N]}(c_1(x))$ (and $\mathbf{J}^{[N_j]}(c_{N_1+j-1}(x))$) alongside $\eta_i = k_i x + \int_0^x C(z)\,dz + \eta_i^{(0)}$ (`Eq. (3.2)`).
- **Note**: Differentiating $r_i = \partial_{k_1}^{i-1}\rho_1 / (i - 1)!$ with respect to $x$ under Eq. (3.2) yields $\mathbf{r}_x = (\mathbf{J}^{[N]}(k_1) + c_1(x)\mathbf{I}_N)\mathbf{r}$ and $\mathbf{s}_x = (\mathbf{J}^{[N]}(l_1) + c_1(x)\mathbf{I}_N)^T \mathbf{s}$. Adding a non-zero subdiagonal $1$ in $C(x) = \mathbf{J}^{[N]}(c_1(x))$ doubles the subdiagonal action of $\mathbf{K}$ for $N \ge 2$ and violates Eq. (2.15). (By contrast, for the second-type dressed system $\mathbf{M}^+ = \mathbf{M} + C(m)$, a full Jordan block $C(m) = \mathbf{J}^{[N]}(c_1(m))$ commutes with $\mathbf{J}^{[N]}(k_1)$ and $\mathbf{J}^{[N]}(l_1)$.)
- **Counterexample and formalization**: `erratum_jordan_CX_counterexample` (`ErrataCounterexamples.lean`) proves that for $N = 2, k_1 = 1, c_1 = 0$, $\mathbf{r}_x = \mathbf{J}^{[2]}(1)\mathbf{r}$ whereas $(\mathbf{J}^{[2]}(1) + \mathbf{J}^{[2]}(0))\mathbf{r} \ne \mathbf{J}^{[2]}(1)\mathbf{r}$ at index $1$. Amended in `hasDerivAt_jordanVecR`, `hasDerivAt_jordanVecS`, and `jordan_dispersion_ext1` (`JordanSolutions.lean`).

### 7. Duplicated $\rho_i \sigma_j$ factor in block $\mathbf{G}_{1,1}$ of Case 3 (`Section 3, Case 3, display after Eq. (3.8)`)

- **Source statement**: In Case 3, the paper writes $\mathbf{M} = \mathbf{F}\mathbf{G}\mathbf{H}$ with $\mathbf{F} = \mathrm{Diag}\{\mathbf{D}^{[N_1]}(\{r_i\}), \dots\}$ (`Eq. (3.7)`), $\mathbf{H} = \mathrm{Diag}\{\mathbf{D}^{[N_1]}(\{s_j\}), \dots\}$ (`Eq. (3.8)`), and $\mathbf{G}_{1,1} = \bigl(\frac{\rho_i\sigma_j}{k_i + l_j}\bigr)_{N_1 \times N_1}$ in the unnumbered display immediately following Eq. (3.8).
- **Note**: Because $\mathbf{F}$ and $\mathbf{H}$ already multiply on the left by $\mathrm{diag}(r_i) = \mathrm{diag}(\rho_i)$ and on the right by $\mathrm{diag}(s_j) = \mathrm{diag}(\sigma_j)$, setting $\mathbf{G}_{1,1} = (\rho_i\sigma_j / (k_i + l_j))$ yields $(\mathbf{F}\mathbf{G}\mathbf{H})_{i,j} = \rho_i^2 \sigma_j^2 / (k_i + l_j)$, violating the Sylvester equation (`Eq. (2.1)`) unless $\rho_i \sigma_j = 1$. The $(1,1)$ Cauchy block of $\mathbf{G}$ must be $\mathbf{G}_{1,1} = \bigl(\frac{1}{k_i + l_j}\bigr)_{N_1 \times N_1}$.
- **Counterexample and formalization**: `erratum_mixed_G11_counterexample` (`ErrataCounterexamples.lean`) shows that for $N_1 = 1, S = 0, p = 2, q = 3, k_0 = l_0 = 1$ at $(n, m, x) = (1, 0, 0)$, using $\mathbf{G}_{1,1} = \rho_0\sigma_0/(k_0 + l_0)$ violates $\mathbf{K}\mathbf{M} + \mathbf{M}\mathbf{L} = \mathbf{r}\mathbf{s}^T$. Amended in `mixedBlockG` and `mixedSylvester_eq` (`MixedSolutions.lean`).

### 8. Parameter swap in the first-type extended $\mathrm{D}\Delta^2\mathrm{SKP}$ auxiliary equation (`Section 2.2, Eq. (2.20b)`)

- **Source statement**: Eq. (2.20b) writes
  $$(\widehat{\Phi} - p\widehat{\widetilde{\Phi}})p(\widehat{z} - \widehat{\widetilde{z}}) = q(\widetilde{z} - \widehat{\widetilde{z}})(\widetilde{\Phi} - q\widehat{\widetilde{\Phi}}).$$
- **Note**: From the shift relations for $\mathbf{w}^{(-1)}$ and $p(z - \widetilde{z}) = \widetilde{v} w$, $q(z - \widehat{z}) = \widehat{v} w$, we have $\widehat{\Phi} - p\widehat{\widetilde{\Phi}} = -\widehat{w}\widehat{\widetilde{\Phi}}_0$ and $\widetilde{\Phi} - q\widehat{\widetilde{\Phi}} = -\widetilde{w}\widehat{\widetilde{\Phi}}_0$, while $p(\widehat{z} - \widehat{\widetilde{z}}) = \widehat{\widetilde{v}}\widehat{w}$ and $q(\widetilde{z} - \widehat{\widetilde{z}}) = \widehat{\widetilde{v}}\widetilde{w}$. Consequently, the factors $p$ and $q$ multiplying $(\widehat{z} - \widehat{\widetilde{z}})$ and $(\widetilde{z} - \widehat{\widetilde{z}})$ are swapped relative to the source:
  $$q(\widetilde{z} - \widehat{\widetilde{z}})(\widehat{\Phi} - p\widehat{\widetilde{\Phi}}) = p(\widehat{z} - \widehat{\widetilde{z}})(\widetilde{\Phi} - q\widehat{\widetilde{\Phi}}).$$
- **Formalization**: Formalized with the repaired factor placement in `extFirst_SKP_eq` (`ExtendedFirstTypeSystems.lean`).

## Source & Attribution

- **Title**: *Cauchy matrix approach to novel extended semi-discrete KP-type systems*
- **Author(s)**: Hong-juan Tian, Abdselam Silem
- **Copyright**: Copyright © 2024 Hong-juan Tian, Abdselam Silem (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.18101 (`arXiv:2406.18101v1`); arXiv nlin.SI (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every proposition, differential-difference system, dispersion relation, spectral solution family, end-to-end solution theorem, joint intended-domain witness, and formalization note counterexample in `arXiv:2406.18101v1` is formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- Section 4 of `arXiv:2406.18101v1` consists solely of concluding narrative prose and future-work remarks with no numbered claims or equations.
- Several displayed formulas in `arXiv:2406.18101v1` contain minor sign, factor, transpose, or index discrepancies under the paper's own standing definitions; each discrepancy is documented with a compiling counterexample and adjusted formulation in `## Formalization Notes` and `Papers/arxiv_2406_18101/ErrataCounterexamples.lean`.

## Module Architecture

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2406_18101/CauchyKernel.lean` | §2 (Eqs. (2.1)–(2.4)) | Lattice shift operators (`shiftN`, `shiftM`, `shiftNM`), matrix inverse/determinant calculus, Sherman–Morrison rank-1 identities, Sylvester uniqueness (`sylvester_unique`), auxiliary vectors `cauchyAuxU`/`cauchyAuxW`, and scalar potentials `cauchyScalar` |
| `Papers/arxiv_2406_18101/SemiDiscreteKP.lean` | §2.1 (Prop. 2.1, Eqs. (1.1), (2.9), (2.10)) | Base evolution relations for $\mathbf{M}$ and $S^{(i,j)}$, unextended $\mathrm{D}\Delta^2\mathrm{pKP}$, potential $\mathrm{D}\Delta^2\mathrm{KP}$, and logarithmic $\mathrm{D}\Delta^2\mathrm{KP}$ |
| `Papers/arxiv_2406_18101/SemiDiscreteKPBilinear.lean` | §2.1 (Eqs. (2.11)–(2.14)) | Unextended $\mathrm{D}\Delta^2\mathrm{pmKP}$ ($v$ and $w$ forms), $\mathrm{D}\Delta^2\mathrm{SKP}$, $\tau = \det(\mathbf{I}+\mathbf{M})$, $Y(a)$, $V(a)$, and Bilinear $\mathrm{D}\Delta^2\mathrm{KP}$ |
| `Papers/arxiv_2406_18101/ExtendedFirstType.lean` | §2.2 (Prop. 2.2, Eqs. (2.15)–(2.18)) | First-type extended $x$-evolution with commuting source $C(x)$, extended $\mathrm{D}\Delta^2\mathrm{pKP}$, and potential extended $\mathrm{D}\Delta^2\mathrm{KP}$ |
| `Papers/arxiv_2406_18101/ExtendedFirstTypeSystems.lean` | §2.2 (Eqs. (2.19)–(2.24)) | First-type extended $\mathrm{D}\Delta^2\mathrm{pmKP}$, $\mathrm{D}\Delta^2\mathrm{SKP}$, $\tau_x$ identity, and normalized extended Bilinear $\mathrm{D}\Delta^2\mathrm{KP}$ |
| `Papers/arxiv_2406_18101/ExtendedSecondType.lean` | §2.3 (Prop. 2.3, Eqs. (2.25), (2.26)) | Second-type dressed Cauchy matrix $\mathbf{M}^+ = \mathbf{M} + C(m)$ and evolution relations for $U_{\alpha,\beta}$ |
| `Papers/arxiv_2406_18101/ExtendedSecondTypeSystems.lean` | §2.3 (Eqs. (2.27)–(2.30)) | Second-type extended $\mathrm{D}\Delta^2\mathrm{pKP}$, potential $\mathrm{D}\Delta^2\mathrm{pKP}$, $\mathrm{D}\Delta^2\mathrm{pmKP}$, and $\mathrm{D}\Delta^2\mathrm{SKP}$ |
| `Papers/arxiv_2406_18101/PlaneWaveSolutions.lean` | §3 (Eqs. (3.1)–(3.4), Cases 1–2) | Semi-discrete plane-wave factors (`pwfRho`, `pwfSigma`, `pwfRhoExt`, `pwfSigmaExt`), Case 1 diagonal Cauchy matrices & dispersion relations, and Case 2 Jordan/Toeplitz matrices (`jordanBlock`, `lowerToeplitz`, `skewLowerToeplitz`, `cauchyJordanMatrix`) |
| `Papers/arxiv_2406_18101/JordanSolutions.lean` | §3 (Eq. (3.4), Case 2) | Generalized eigenvector columns/rows (`jordanVecR`, `jordanVecS`), lattice shifts, $x$-derivatives, and full Case 2 dispersion relations |
| `Papers/arxiv_2406_18101/MixedSolutions.lean` | §3 (Eqs. (3.5)–(3.8), Case 3) | Block-diagonal + multi-Jordan spectral matrices (`mixedBlockK`, `mixedBlockL`, `mixedBlockM`), Sylvester identity, coprimality of characteristic polynomials, and full Case 3 dispersion relations |
| `Papers/arxiv_2406_18101/EndToEndSolutions.lean` | §§2–3 | End-to-end solution theorems linking Cases 1, 2, and 3 to the Section 2 systems, plus explicit joint intended-domain witnesses (`N = 2` diagonal, `N = 2` Jordan, `N = 3` mixed) |
| `Papers/arxiv_2406_18101/ErrataCounterexamples.lean` | §§2–3 | Compiling counterexamples on genuine Cauchy-matrix carriers for every source discrepancy in `## Formalization Notes` |

## Key Formalized Results

- **Proposition 2.1**: `shiftN_cauchyMatrix_base`, `shiftM_cauchyMatrix_base`, `hasDerivAt_cauchyMatrix_base`, `hasDerivAt_cauchyScalar_base`, `shiftN_cauchyScalar_base`, `shiftM_cauchyScalar_base` (`SemiDiscreteKP.lean`).
- **Unextended Semi-Discrete KP Systems (§2.1)**:
  - $\mathrm{D}\Delta^2\mathrm{pKP}$ (Eq. (2.9)): `semiDiscretePKP_eq` (`SemiDiscreteKP.lean`).
  - Potential $\mathrm{D}\Delta^2\mathrm{KP}$ (Eq. (1.1)): `potentialSemiDiscreteKP_eq` (`SemiDiscreteKP.lean`).
  - $\mathrm{D}\Delta^2\mathrm{KP}$ (Eq. (2.10), amended sign): `semiDiscreteKP_logDeriv_eq`, `semiDiscreteKP_log_hasDerivAt` (`SemiDiscreteKP.lean`).
  - $\mathrm{D}\Delta^2\mathrm{pmKP}$ (Eq. (2.11)): `semiDiscretePMKP_v_eq`, `semiDiscretePMKP_w_eq` (`SemiDiscreteKPBilinear.lean`).
  - $\mathrm{D}\Delta^2\mathrm{SKP}$ (Eq. (2.12)): `semiDiscreteSKP_eq` (`SemiDiscreteKPBilinear.lean`).
  - Bilinear $\mathrm{D}\Delta^2\mathrm{KP}$ (Eqs. (2.13), (2.14), amended sign): `bilinearSemiDiscreteKP_eq`, `bilinearSemiDiscreteKP_normalized_eq`, `bilinearSemiDiscreteKP_gaugeNormalized_eq` (`SemiDiscreteKPBilinear.lean`).
- **Proposition 2.2 & First-Type Extended Systems (§2.2)**:
  - Evolution laws (Eq. (2.16)): `hasDerivAt_cauchyMatrix_ext1`, `hasDerivAt_cauchyScalar_ext1`, `hasDerivAt_cauchyScalar_ext1_transpose` (`ExtendedFirstType.lean`).
  - Extended $\mathrm{D}\Delta^2\mathrm{pKP}$ (Eqs. (2.17), (2.18)): `extFirst_pKP_eq`, `extFirst_potentialKP_eq` (`ExtendedFirstType.lean`).
  - Extended $\mathrm{D}\Delta^2\mathrm{pmKP}$ (Eq. (2.19)): `extFirst_pmKP_eq` (`ExtendedFirstTypeSystems.lean`).
  - Extended $\mathrm{D}\Delta^2\mathrm{SKP}$ (Eq. (2.20)): `extFirst_SKP_eq` (`ExtendedFirstTypeSystems.lean`).
  - Extended Bilinear $\mathrm{D}\Delta^2\mathrm{KP}$ (Eqs. (2.21)–(2.24)): `hasDerivAt_cauchyTau_ext1`, `extFirst_bilinear_sigma_eq`, `extFirst_bilinear_rhoStar_eq`, `extFirst_bilinear_tau_eq`, `extFirst_bilinear_gaugeNormalized_eq` (`ExtendedFirstTypeSystems.lean`).
- **Proposition 2.3 & Second-Type Extended Systems (§2.3)**:
  - Dressed Cauchy matrix evolution (Eq. (2.25)): `hasDerivAt_dressedScalar`, `shiftN_dressedScalar`, `shiftM_dressedScalar` (`ExtendedSecondType.lean`).
  - Second-type extended $\mathrm{D}\Delta^2\mathrm{pKP}$, $\mathrm{D}\Delta^2\mathrm{pmKP}$, and $\mathrm{D}\Delta^2\mathrm{SKP}$ (Eqs. (2.27)–(2.30)): `extSecond_pKP_eq`, `extSecond_potentialKP_eq`, `extSecond_pmKP_eq`, `extSecond_SKP_eq` (`ExtendedSecondTypeSystems.lean`).
- **Exact Solution Families & Joint Non-Vacuity (§3)**:
  - Case 1 (diagonal): `diagSylvester_eq`, `diagIsCoprime_charpoly`, `diag_dispersion_ext1`, `diag_dispersion_base` (`PlaneWaveSolutions.lean`), `diag_solves_semiDiscreteKP_and_bilinear`, `diag_solves_extFirst_systems`, `diag_solves_extSecond_pKP`, `intendedDomain_diag_N2_inhabited` (`EndToEndSolutions.lean`).
  - Case 2 (Jordan): `jordanSylvester_eq`, `jordanIsCoprime_charpoly` (`PlaneWaveSolutions.lean`), `jordan_dispersion_ext1`, `jordan_dispersion_base` (`JordanSolutions.lean`), `jordan_solves_semiDiscreteKP_and_bilinear`, `intendedDomain_jordan_N2_inhabited` (`EndToEndSolutions.lean`).
  - Case 3 (mixed diagonal + multiple Jordan blocks): `mixedSylvester_eq`, `mixedIsCoprime_charpoly`, `mixed_dispersion_ext1`, `mixed_dispersion_base` (`MixedSolutions.lean`), `mixed_solves_semiDiscreteKP_and_bilinear`, `intendedDomain_mixed_N3_inhabited` (`EndToEndSolutions.lean`).
