# Spectral Analysis and Best Decay Rate of the Wave Propagator on the Tadpole Graph (`arXiv:2404.18295v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kaïs Ammari, Rachid Assel, and Mouez Dimassi,
*Spectral analysis and best decay rate of the wave propagator on the tadpole graph*
(`arXiv:2404.18295v1`).

## Source & Attribution

- **Title**: *Spectral analysis and best decay rate of the wave propagator on the tadpole graph*
- **Author(s)**: Kaïs Ammari, Rachid Assel, Mouez Dimassi
- **Copyright**: Copyright © 2024 Kaïs Ammari, Rachid Assel, Mouez Dimassi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.18295 (`arXiv:2404.18295v1`); arXiv math.AP
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This package formalizes the full mathematical content of `main.tex`
(`arXiv:2404.18295v1`), constructing the tadpole metric graph $\mathcal{R}_L = R_1 \cup R_2$
(tail $R_1 = (0, \infty)$ and loop $R_2 = (0, L)$ joined at a single vertex $\mathcal{O}$ with
dissipative Kirchhoff transmission condition $(A_\alpha)$), the genuine quotient homogeneous
Sobolev energy space $\mathcal{H}_L = \widehat{H}^1(\mathcal{R}_L) \times L^2(\mathcal{R}_L)$, the
unbounded damped wave generator $(\mathcal{A}_\alpha, \mathcal{D}(\mathcal{A}_\alpha))$ as a
`LinearPMap`, its complete spectral decomposition (including point, continuous, discrete, and
essential spectra), the explicit left-half-plane resolvent and uniform bound, the Riesz basis
property on the discrete spectral subspace $\mathcal{H}_{p,\alpha}$ for
$\alpha \in (1, 3) \cup (3, +\infty)$, the Lumer–Phillips $C_0$-contraction semigroup and energy
identity, and the optimal exponential decay rate $2\omega_\alpha$.

Several repairable algebraic and statement discrepancies in the compiled preprint (in Appendix
Lemmas 6.1–6.3, Proposition 4.2, and Theorems 2.2(3)/5.2(2)) are documented in
[Formalization Notes](#formalization-notes), accompanied by formal counterexamples on the paper's true carriers and
complete proofs of the sharp repaired statements.

## Module Structure

All declarations live in `namespace Papers.arxiv_2404_18295` and are re-exported by
[`Papers/arxiv_2404_18295.lean`](Papers/arxiv_2404_18295/):

| Module | Contents |
|---|---|
| `EdgeSpaces.lean` | Tadpole `MetricGraph`, edge $L^2(R_k)$, $H^m(R_k)$, $\dot{H}^m(R_k)$, $\widehat{H}^m(R_k)$, continuous representatives, vertex traces, FTC, and integration by parts |
| `GraphSpaces.lean` | $L^2(\mathcal{R}_L)$, $\dot{H}^1(\mathcal{R}_L)$, quotient $\widehat{H}^1(\mathcal{R}_L) = \dot{H}^1(\mathcal{R}_L)/\mathcal{P}_0$, $H^1(\mathcal{R}_L)$, $H^{-1}(\mathcal{R}_L)$, $\mathcal{H}_L$, and Lemma 3.1 |
| `Convolution.lean` | Helmholtz kernels $K_z, T_z$, boundary functionals $\beta, \gamma_\pm$, Appendix Lemmas 6.1–6.3, and 6 erratum counterexamples |
| `Operator.lean` | Transmission condition $(A_\alpha)$, domain $\mathcal{D}(\mathcal{A}_\alpha)$, unbounded operator $\mathcal{A}_\alpha$, domain density, and Proposition 3.2(1)–(2) |
| `AdjointResolvent.lean` | Proposition 3.2(3) ($\mathcal{A}_\alpha^* = -\mathcal{A}_{-\alpha}$), Lax–Milgram operator $\mathbb{G}_\alpha(z)$ and Lemma 3.3, and Corollary 3.4 |
| `CharMatrix.lean` | Eigenvalue sets $\Sigma_p$, $\Sigma_{p,\alpha}$, decay rate $\omega_\alpha$, characteristic matrices $\mathcal{M}_\alpha(z)$, and first-order ODE classification on $R_1, R_2$ |
| `WeylSequence.lean` | Weyl sequence construction proving $i\mathbb{R} \subseteq \sigma(\mathcal{A}_\alpha)$ |
| `PointSpectrum.lean` | Theorem 3.5, explicit eigenfunctions on $\Sigma_p$ and $\Sigma_{p,\alpha}$, and geometric/algebraic simplicity |
| `LeftCoeffs.lean` | $\mathbb{C}^-_{p,\alpha}$, $\mathbb{H}_\alpha(z)$, and boundary coefficient solver $(A, B, C)$ with uniform bounds |
| `Resolvent.lean` | Theorem 3.6 (eq. `(3.22)`): left-half-plane resolvent existence and uniform norm estimate |
| `Spectrum.lean` | Theorem 2.1: $\sigma(\mathcal{A}_\alpha)$, $\sigma_c(\mathcal{A}_\alpha)$, $\sigma_d(\mathcal{A}_\alpha)$, and $\sigma_{\mathrm{ess}}(\mathcal{A}_\alpha)$ |
| `RieszBasis.lean` | Remark 4.1, Proposition 4.2 (repaired normalization/Gram matrix + 2 counterexamples), and Theorem 4.3 with sharp Riesz bounds |
| `EnergyDecay.lean` | Lumer–Phillips $C_0$-contraction semigroup, Corollary 5.1, energy identity `(2.3)`, Theorems 5.2 & 2.2 (eq. `(5.1)`), rate optimality, 2 counterexamples, and 3 non-degenerate witnesses |

## Paper-to-Lean Result Map

| Paper Result (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2404_18295.*`) |
|---|---|
| Theorem 2.1 (L317) | `spectrum_eq`, `spectrum_eq_imAxis_union_pointSpectrum`, `continuousSpectrum_eq`, `discreteSpectrum_eq`, `nonDiscreteSpectrum_eq` (`Spectrum.lean`), `pointSpectrum_eq` (`PointSpectrum.lean`) |
| Theorem 2.2 (L326) | `isRieszBasis_discreteSpectralSubspace` (`RieszBasis.lean`), `orthogonal_discreteSpectralSubspace_embeddedSpectralSubspace`, `sup_re_sigmaPAlpha_eq`, `energy_decay_repaired`, `state_decay_repaired`, `energy_decay_rate_optimal`, `erratum_thm52_static_limit_false`, `erratum_thm52_constant_free_decay_false` (`EnergyDecay.lean`) |
| Lemma 3.1 (L377) | `h1Graph_dense_in_hatH1Graph`, `h1Graph_prod_l2Graph_dense` (`GraphSpaces.lean`) |
| Proposition 3.2 (L392) | `inner_tadpoleOp_self`, `isClosed_tadpoleOp`, `dense_tadpoleOpDomain` (`Operator.lean`), `tadpoleOp_adjoint_eq`, `tadpoleOp_adjoint_domain`, `inner_tadpoleOp_adjoint_self` (`AdjointResolvent.lean`) |
| Lemma 3.3 (L515) | `opG`, `opGEquiv`, `opGEquiv_symm_helmholtz`, `opGEquiv_symm_tadpoleOp` (`AdjointResolvent.lean`) |
| Corollary 3.4 (L578) | `mem_resolventSet_of_re_pos`, `norm_resolvent_le_of_re_pos` (`AdjointResolvent.lean`) |
| Theorem 3.5 (L591) | `imAxis_subset_spectrum` (`WeylSequence.lean`), `pointSpectrum_eq`, `imAxis_union_pointSpectrum_subset_spectrum`, `eigenvector_eq_smul_sigmaP`, `eigenvector_eq_smul_sigmaPAlpha`, `no_jordan_chain_sigmaPAlpha` (`PointSpectrum.lean`) |
| Theorem 3.6 (L753) | `mem_resolventSet_left`, `norm_resolvent_le_left_sharp`, `norm_resolvent_le_left` (`Resolvent.lean`) |
| Remark 4.1 (L1007) | `zPAlpha_conj_symm`, `eigenvectorSigmaPAlphaFun1_conj_symm`, `eigenvectorSigmaPAlphaFun2_conj_symm` (`RieszBasis.lean`) |
| Proposition 4.2 (L1015) | `norm_sq_eigenvectorSigmaPAlpha`, `inv_normConstSigmaPAlpha_sq`, `norm_eigenvectorSigmaPAlphaNorm`, `inner_eigenvectorSigmaPAlphaNorm`, `norm_inner_eigenvectorSigmaPAlphaNorm_le`, `erratum_prop42_normConst_counterexample`, `erratum_prop42_gram_counterexample` (`RieszBasis.lean`) |
| Theorem 4.3 (L1049) | `isRieszSequence_eigenvectorSigmaPAlphaNorm`, `isRieszBasis_discreteSpectralSubspace` (`RieszBasis.lean`) |
| Corollary 5.1 (L1095) & eq. `(2.3)` (L313) | `tadpoleSemigroup`, `corollary5_1_mild`, `corollary5_1_classical`, `energy_identity` (`EnergyDecay.lean`) |
| Theorem 5.2 (L1102) | `orthogonal_discreteSpectralSubspace_embeddedSpectralSubspace`, `sup_re_sigmaPAlpha_eq`, `energy_decay_repaired`, `state_decay_repaired`, `energy_decay_rate_optimal`, `erratum_thm52_static_limit_false`, `erratum_thm52_constant_free_decay_false` (`EnergyDecay.lean`) |
| Appendix Lemma 6.1 (L1287) | `integral_norm_expKernel`, `norm_convExpR1L2_le`, `norm_convExpR2L2_le`, `lemma6_1_literal_false`, `lemma6_1_factor_one_false` (`Convolution.lean`) |
| Appendix Lemma 6.2 (L1292) | `convH2R1_derivHmOne_contRep_left`, `convH2R1_deriv_traceZero`, `convH2R2_derivHmOne_contRep_right`, `convH2R2_deriv_traceL`, `lemma6_2_eq63_literal_false` (`Convolution.lean`) |
| Appendix Lemma 6.3 (L1307) | `hasDerivAt_convKzR1_dotH1R1`, `helmholtz_identity_R1`, `helmholtz_identity_R2`, `convKzR2_deriv_eq`, `gammaPlus_smul_eq`, `gammaMinus_smul_eq`, `betaOp_smul_eq`, `lemma6_3_eq64_literal_false`, `lemma6_3_eq65_literal_false`, `lemma6_3_eq66_literal_false` (`Convolution.lean`) |

## Non-Degenerate Witnesses

Concrete parameter and state instantiations verifying joint hypothesis satisfiability across the
spectral and dynamical regimes are proved unconditionally in `EnergyDecay.lean`:
- `Papers.arxiv_2404_18295.witness_semigroup_and_spectrum`
- `Papers.arxiv_2404_18295.witness_energy_decay_subOneThree` ($\alpha = 2 \in (1, 3)$, $L = 1$)
- `Papers.arxiv_2404_18295.witness_energy_decay_gtThree` ($\alpha = 4 \in (3, \infty)$, $L = 1$)

## Formalization Notes

This document records verified discrepancies identified in the compiled LaTeX source
`main.tex` of Kaïs Ammari, Rachid Assel, and Mouez Dimassi,
*Spectral analysis and best decay rate of the wave propagator on the tadpole graph*
(`arXiv:2404.18295v1`). Every discrepancy below is repairable; for each item we provide both a
formal counterexample refuting the literal source statement on the paper's actual Hilbert/Sobolev
carriers (proved under standard Lean axioms) and the corresponding repaired theorem used
throughout the formalization.

### 1. Appendix Lemma 6.1 (`main.tex:1287–1289`, `arXiv:2404.18295v1`)

- **Compiled statement**: For $z \in \mathbb{C}^-$ and $f_k \in L^2(R_k)$,
  $$\|T_z * f_k\|_{L^2(R_k)} \le \|T_z * f_k\|_{L^2(\mathbb{R})} \le \|T_z\|_{L^1(\mathbb{R})} \|f_k\|_{L^2(R_k)} \le \frac{1}{\Re z} \|f_k\|_{L^2(R_k)}.$$
- **Discrepancy**: On $\mathbb{C}^-$ we have $\Re z < 0$, so $\frac{1}{\Re z} < 0$. Even after
  replacing $\frac{1}{\Re z}$ by $\frac{1}{|\Re z|}$, the $L^1(\mathbb{R})$ norm of
  $T_z(y) = e^{z|y|}$ is $\int_{-\infty}^{+\infty} e^{(\Re z)|y|}\,dy = \frac{2}{|\Re z|}$ rather
  than $\frac{1}{|\Re z|}$.
- **Formal counterexamples**:
  - `Papers.arxiv_2404_18295.lemma6_1_literal_false` (refutes the literal $\frac{1}{\Re z}$ bound
    at $z = -1$).
  - `Papers.arxiv_2404_18295.lemma6_1_factor_one_false` (refutes the missing factor of $2$ at
    $z = -1$ and $f_1 = \mathbf{1}_{(0, 10)}$).
- **Sharp repair**: $\|T_z\|_{L^1(\mathbb{R})} = \frac{2}{|\Re z|}$ and
  $\|T_z * f_k\|_{L^2(R_k)} \le \frac{2}{|\Re z|} \|f_k\|_{L^2(R_k)}$, proved in
  `Papers.arxiv_2404_18295.integral_norm_expKernel`,
  `Papers.arxiv_2404_18295.norm_convExpR1L2_le`, and
  `Papers.arxiv_2404_18295.norm_convExpR2L2_le`.

### 2. Appendix Lemma 6.2, eq. `(6.3)` (`main.tex:1297–1298`, `arXiv:2404.18295v1`)

- **Compiled statement**:
  $$(K_z * f_2)'(x) = z K_z * f_2(x) - \int_x^L e^{z(x-y)} f_1(y)\,dy.$$
- **Discrepancy**: The second integrand writes $e^{z(x-y)} f_1(y)$ instead of $e^{z(y-x)} f_2(y)$
  (compare the proof line `main.tex:1303`, which has $e^{z(y-x)} f_k(y)$).
- **Formal counterexample**: `Papers.arxiv_2404_18295.lemma6_2_eq63_literal_false`.
- **Sharp repair**: $(K_z * f_2)'(x) = z K_z * f_2(x) - \int_x^L e^{z(y-x)} f_2(y)\,dy$, proved in
  `Papers.arxiv_2404_18295.convH2R2_derivHmOne_contRep_right`.

### 3. Appendix Lemma 6.3, eqs. `(6.4)–(6.6)` (`main.tex:1309–1315`, `arXiv:2404.18295v1`)

- **Compiled statements**:
  - `(6.4)` (`main.tex:1310`): $(K_z * f_1)'(x) = K_z * f_1'(x) - \frac{f(0)}{2z} e^{zx}$.
  - `(6.5)` (`main.tex:1312`):
    $f_1(x) + z^2 K_z * f_1(x) = -K_z * f_1'(x) + \frac{f(0)}{2} e^{zx} + z \int_0^x e^{z|x-y|} f_1'(y)\,dy$.
  - `(6.6)` (`main.tex:1314–1315`):
    $f_2(x) + z^2 K_z * f_2(x) = -K_z * f_2'(x) + \frac{f(0)}{2} e^{zx} + z \int_0^x e^{z|x-y|} f_2'(y)\,dy + \frac{f(0)}{2}(e^{zx} + e^\nu e^{-zx})$.
- **Discrepancies**:
  - In `(6.4)`, integration by parts yields $+\frac{f(0)}{2z} e^{zx}$, not $-\frac{f(0)}{2z} e^{zx}$.
  - In `(6.5)`, the factor $z$ belongs on $-z(K_z * f_1')(x)$ rather than on the Volterra term
    $\int_0^x e^{z(x-y)} f_1'(y)\,dy$.
  - In `(6.6)`, the factor $z$ is similarly misplaced and the term $+\frac{f(0)}{2} e^{zx}$ is
    duplicated.
  - Note also that in the internal proof of Theorem 3.6 (`main.tex:822, 845, 867`), the sign of
    $\gamma_-(g_2) e^\nu$ is written as $-\gamma_-(g_2) e^\nu$ instead of $+\gamma_-(g_2) e^\nu$;
    the statement of Theorem 3.6 (eq. `(3.22)`) itself is unaffected and holds
    as stated.
- **Formal counterexamples**:
  - `Papers.arxiv_2404_18295.lemma6_3_eq64_literal_false`
  - `Papers.arxiv_2404_18295.lemma6_3_eq65_literal_false`
  - `Papers.arxiv_2404_18295.lemma6_3_eq66_literal_false`
- **Sharp repairs**:
  - `(6.4)`: $(K_z * f_1)'(x) = K_z * f_1'(x) + \frac{f(0)}{2z} e^{zx}$
    (`Papers.arxiv_2404_18295.hasDerivWithinAt_convKzR1_dotH1R1`,
    `Papers.arxiv_2404_18295.hasDerivAt_convKzR1_dotH1R1`).
  - `(6.5)`: $f_1(x) + z^2 K_z * f_1(x) = -z K_z * f_1'(x) + \frac{f(0)}{2} e^{zx} + \int_0^x e^{z(x-y)} f_1'(y)\,dy$
    (`Papers.arxiv_2404_18295.helmholtz_identity_R1`).
  - `(6.6)`: $f_2(x) + z^2 K_z * f_2(x) = -z K_z * f_2'(x) + \frac{f(0)}{2}(e^{zx} + e^\nu e^{-zx}) + \int_0^x e^{z(x-y)} f_2'(y)\,dy$
    (`Papers.arxiv_2404_18295.helmholtz_identity_R2`).

### 4. Proposition 4.2 & Gram Matrix eq. `(4.2)` (`main.tex:1015–1023, 1039–1043`, `arXiv:2404.18295v1`)

- **Compiled statements**:
  - Normalization (`main.tex:1017`):
    $$C_n^{-2} = \left(\omega_\alpha + \left(\frac{\nu}{\omega_\alpha}\right)^2 n^2\right)(1 + K).$$
  - Gram matrix `(4.2)` (`main.tex:1039–1042`): denominator $\omega_\alpha + i(n-m)\nu$ for
    $n \neq -m$, and a separate branch with $1 + K - \frac{(1+\alpha)(3-\alpha)L}{8}$ and
    denominator $\omega_\alpha + i\nu$ for $n = -m$.
- **Discrepancies**:
  - From $\|u_{1,n}'\|^2 = \frac{\omega_\alpha^2 + \nu^2 n^2}{2\omega_\alpha}$ and the identical
    factor on $R_2$, the squared $\mathcal{H}$-norm of the unnormalized eigenfunction is
    $$\|U_n(\alpha)\|_{\mathcal{H}}^2 = \left(\omega_\alpha + \frac{\nu^2}{\omega_\alpha} n^2\right)(1 + K) = \frac{\alpha}{\omega_\alpha} |z_n(\alpha)|^2,$$
    with $\frac{\nu^2}{\omega_\alpha} n^2$ rather than $(\frac{\nu}{\omega_\alpha})^2 n^2$.
  - Evaluating the exact integrals on $R_1$ and $R_2$ shows that the cross terms cancel identically
    even when $n = -m$, yielding the uniform Gram formula (in Mathlib's first-argument
    conjugate-linear inner product convention)
    $$\langle \Psi_n, \Psi_m \rangle_{\mathcal{H}} = \frac{\overline{z_n(\alpha)}}{|z_n(\alpha)|} \frac{z_m(\alpha)}{|z_m(\alpha)|} \frac{\omega_\alpha}{\omega_\alpha + i\frac{\pi(n-m)}{L}} \qquad \forall n, m \in \mathbb{Z},$$
    with imaginary denominator term $\frac{n-m}{2}\nu = \frac{\pi(n-m)}{L}$ rather than
    $(n-m)\nu = \frac{2\pi(n-m)}{L}$.
  - Related minor typos in Section 2/4 prose: `main.tex:331` and `main.tex:984` print
    $\alpha \in ]0,1[ \cup ]3,+\infty[$ where the theorem headers (`main.tex:327, 1050, 1103`)
    correctly state $\alpha \in ]1,3[ \cup ]3,+\infty[$; `main.tex:1003–1005` omits the variable $x$
    in $e^{\pm in\nu x}$ and swaps $\pm z_n(\alpha)$ signs in $u_{2,n}$; and `main.tex:1061` bounds
    the off-diagonal Gram sum via the divergent series $\sum 1/n$, whereas the exact Parseval
    representation on $[0, 2L]$ directly yields sharp Riesz bounds for all
    $\alpha \in (1, 3) \cup (3, +\infty)$.
- **Formal counterexamples**:
  - `Papers.arxiv_2404_18295.erratum_prop42_normConst_counterexample` ($L = 1, \alpha = 2, n = 1$).
  - `Papers.arxiv_2404_18295.erratum_prop42_gram_counterexample` ($L = 1, \alpha = 2, n = 1, m = 0$).
- **Sharp repairs**:
  - Exact normalization: `Papers.arxiv_2404_18295.norm_sq_eigenvectorSigmaPAlpha`,
    `Papers.arxiv_2404_18295.inv_normConstSigmaPAlpha_sq`, and
    `Papers.arxiv_2404_18295.norm_eigenvectorSigmaPAlphaNorm`.
  - Exact Gram matrix and $O(|n-m|^{-1})$ decay:
    `Papers.arxiv_2404_18295.inner_eigenvectorSigmaPAlphaNorm` and
    `Papers.arxiv_2404_18295.norm_inner_eigenvectorSigmaPAlphaNorm_le`.
  - Sharp Riesz basis Theorem 4.3:
    `Papers.arxiv_2404_18295.isRieszBasis_discreteSpectralSubspace`.

### 5. Theorem 2.2(3) & Theorem 5.2(2), eq. `(5.1)` (`main.tex:334–336, 1110–1115`, `arXiv:2404.18295v1`)

- **Compiled statements**:
  1. For $(u_0, u_1) \in \mathcal{H}_{p,\alpha} \oplus \mathcal{H}_p$ with orthogonal projection
     $(u_0^p, u_1^p)$ onto $\mathcal{H}_p$, `main.tex:334–336` and `main.tex:1110–1111` state that
     the solution $(u(t), u'(t))$ decreases exponentially in $\mathcal{H}$ to the static vector
     $(u_0^p, u_1^p)$ as $t \to +\infty$.
  2. Equation `(5.1)` (`main.tex:1114`) states the constant-free energy bound
     $$E(t) = E^p(t) + E^{p,\alpha}(t) = E^p(0) + E^{p,\alpha}(t) \le E^p(0) + e^{-2\omega t} E^{p,\alpha}(0).$$
- **Discrepancies**:
  1. Any nonzero $U_0^p \in \mathcal{H}_p$ evolves along a nontrivial unitary periodic orbit
     $e^{t\mathcal{A}_\alpha} U_0^p$ (since the eigenvalues $z_n = \frac{2\pi n}{L} i$ for
     $n \in \mathbb{Z}^*$ are nonzero purely imaginary), so $U(t)$ converges exponentially in
     $\mathcal{H}$ to the oscillating orbit $e^{t\mathcal{A}_\alpha} U_0^p$ rather than to the
     static vector $U_0^p$ (while the scalar energy $E(t)$ does converge exponentially to $E^p(0)$).
  2. In the proof (`main.tex:1223`), the norm squared of a linear combination of the discrete
     eigenfunctions $\{\Psi_n\}$ is written as $\sum |U_0^{p,\alpha}(\lambda)|^2 |e^{\lambda t}|^2$
     as if $\{\Psi_n\}$ were orthonormal. Because the Riesz basis $\{\Psi_n\}$ is non-orthogonal
     ($\langle \Psi_0, \Psi_1 \rangle_{\mathcal{H}} \neq 0$), a condition-number prefactor
     $M_\alpha = B_\alpha / A_\alpha = \left(\frac{1+\alpha}{|3-\alpha|}\right)^2 > 1$ is
     unavoidable in the uniform energy estimate on $\mathcal{H}_{p,\alpha}$.
- **Formal counterexamples**:
  - `Papers.arxiv_2404_18295.erratum_thm52_static_limit_false` ($L = 1, \alpha = 2$,
    $U_0 = U_1 \in \mathcal{H}_p \setminus \{0\}$ gives $\|U(k + 1/2) - U_0^p\|_{\mathcal{H}} = 2\|U_0\|_{\mathcal{H}} > 0$ for all $k \in \mathbb{N}$).
  - `Papers.arxiv_2404_18295.erratum_thm52_constant_free_decay_false` ($L = 1, \alpha = 2$,
    $U_0 = \Psi_0 - \overline{\langle \Psi_0, \Psi_1 \rangle}\Psi_1 \in \mathcal{H}_{p,2}$
    strictly violates $E^{p,\alpha}(1/2) \le e^{-\omega_2} E^{p,\alpha}(0)$).
- **Sharp repairs**:
  - Energy estimate with sharp Riesz condition-number prefactor
    $E^{p,\alpha}(t) \le \left(\frac{1+\alpha}{|3-\alpha|}\right)^2 e^{-2\omega_\alpha t} E^{p,\alpha}(0)$
    and $\lim_{t \to +\infty} E(t) = E^p(0)$: `Papers.arxiv_2404_18295.energy_decay_repaired`.
  - State convergence $\|U(t) - e^{t\mathcal{A}_\alpha} U_0^p\|_{\mathcal{H}} \le \frac{1+\alpha}{|3-\alpha|} e^{-\omega_\alpha t} \|U_0 - U_0^p\|_{\mathcal{H}} \to 0$:
    `Papers.arxiv_2404_18295.state_decay_repaired`.
  - Sharp optimality of the exponential decay rate $2\omega_\alpha$ (achieved identically along
    $\Psi_0$ and unbeatable by any $\mu > 2\omega_\alpha$):
    `Papers.arxiv_2404_18295.energy_decay_rate_optimal`.
