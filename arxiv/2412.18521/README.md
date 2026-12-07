# Weyl-Heisenberg Covariant Quantization for the Discrete Torus (`arXiv:2412.18521v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Romain Murenzi, Aidan Zlotak, and Jean Pierre Gazeau, *Weyl-Heisenberg covariant quantization for the discrete torus* (`arXiv:2412.18521v1`, source file `Discrete_Torus_Sub_ijgmmp-2e_JPG_29_10_24.tex`). Every item below refers strictly to compiled LaTeX in `arXiv:2412.18521v1`, includes a compiling Lean 4 counterexample on canonical carriers in `Papers/arxiv_2412_18521/Errata.lean` satisfying all standing assumptions of the cited section, and points to the amended statement formalized in the main modules.

---

### 1. Non-associativity of the unreduced real central coordinate in the Heisenberg group law
- **Source location**: `arXiv:2412.18521v1`, Section 3, line 492 (`Discrete_Torus_Sub_ijgmmp-2e_JPG_29_10_24.tex`).
- **Source statement**: The multiplication law on $\mathbb{R} \times \mathbb{Z}_d \times \mathbb{Z}_d$ is written as
  $$(s, m, n)(s', m', n') = \left(s + s' + \frac{m n' - m' n}{2},\; m + m' \bmod d,\; n + n' \bmod d\right)$$
  with the central coordinate in $\mathbb{R}$ evaluated from modulo-$d$ representatives.
- **Note**: Because $(m + m') \bmod d$ wraps modulo $d$ while the central cocycle $\frac{1}{2}(m n' - m' n)$ is evaluated in $\mathbb{R}$ (where wrapping shifts the central coordinate by half-integer multiples of $d$), the 2-cocycle identity fails on $\mathbb{Z}_d \times \mathbb{Z}_d$ and the multiplication is not associative. Lifting the phase-space shifts $(m, n)$ to $\mathbb{Z} \times \mathbb{Z}$ (`DiscreteHeisenbergZ`, $\mathbb{R} \times \mathbb{Z} \times \mathbb{Z}$, whose unitary representation $V(s, m, n)$ acts directly on $L^2(\mathbb{Z}_d)$) or, when $d$ is odd, replacing $1/2$ by the modular inverse $2^{-1} \equiv \frac{d+1}{2} \pmod d$ on $\mathbb{Z}_d^3$ (`DiscreteHeisenbergOdd`, isomorphic via `discreteHeisenbergOddMulEquiv` to `TauCeti.HeisenbergGroup (ZMod d)`) yields a genuine associative group and group homomorphism.
- **Lean counterexample**: `Papers.arxiv_2412_18521.erratum_intlaw_not_assoc` (`paperGroupMul 2` fails associativity on `(0, 1, 0)`, `(0, 1, 0)`, `(0, 0, 1)`).
- **Amended formalization**: `DiscreteHeisenbergZ`, `heisenbergRepZ_mul`, `DiscreteHeisenbergOdd`, `discreteHeisenbergOddMulEquiv`, and `heisenbergRepOdd_mul` in `Papers/arxiv_2412_18521/WeylGroup.lean`.

### 2. Modular wrap-around signs in Weyl operator adjoints, compositions, ket matrix elements, and integral kernels
- **Source location**: `arXiv:2412.18521v1`, Section 3, lines 530, 538, and 562; Section 4.1, line 762; Section 4.2, line 882.
- **Source statement**: Under the canonical `s = 0` section $U(m, n) = e^{-i \pi m n / d} E_m T_n$ using canonical representatives $m, n \in \{0, \dots, d-1\}$, the paper writes $U^\dagger(m, n) = U(-m, -n)$ (line 530), $U(m, n) U(m', n') = e^{i \pi (m n' - n m') / d} U(m + m', n + n')$ (line 538), ket matrix elements $\langle \hat{e}^d_k | U(m, n)\hat{e}^d_{k'} \rangle = e^{i\pi m(k + k')/d}\delta_{k, k' + n}$ (line 562), and integral kernels $\mathcal{M}^{\mathfrak{w}}(l, l') = \frac{1}{d}\sum_m \mathfrak{w}(m, l - l') e^{i\pi m(l + l')/d}$ (lines 762 and 882) without modular wrap-around sign factors.
- **Note**: Because $e^{-i\pi m n / d}$ changes by $(-1)$-powers under shifts of $m$ or $n$ by $d$, modular wrap-around in $\mathbb{Z}_d$ introduces explicit $(-1)$-power sign factors: $(-1)^{d + m_{\mathrm{val}} + n_{\mathrm{val}}}$ in $U(m, n)^\dagger$ when $m \neq 0$ and $n \neq 0$; $(-1)^{((m+m')/d)(n+n')_{\mathrm{val}} + ((n+n')/d)(m+m')_{\mathrm{val}} + ((m+m')/d)((n+n')/d)d}$ in $U(m, n) U(m', n')$; $(-1)^{m_{\mathrm{val}}}$ in $\langle \hat{e}^d_k | U(m, n)\hat{e}^d_{k'} \rangle$ when $d \le k'_{\mathrm{val}} + n_{\mathrm{val}}$; and $(-1)^{m_{\mathrm{val}}}$ in $\mathcal{M}^{\mathfrak{w}}(l, l')$ when $l_{\mathrm{val}} < l'_{\mathrm{val}}$. For integer lifts (`weylZ`) and odd-$d$ modular operators (`weylOdd`, `quantKernelOdd`), the formulas hold without wrap-around signs.
- **Lean counterexamples**: `erratum_weylOp_mul_not_naive`, `erratum_weylOp_adjoint_not_naive`, `erratum_ket_matrix_element_wrap`, and `erratum_quantKernel_wrap`.
- **Amended formalization**: `weylOp_adjoint_eq`, `weylOp_mul_eq`, `inner_basisFun_weylOp_basisFun`, `weylOdd_adjoint`, `weylOdd_mul`, and `inner_basisFun_weylOdd_basisFun` in `Papers/arxiv_2412_18521/WeylGroup.lean`; `quantKernel_eq_wrap_exp` and `quantKernelOdd` in `Papers/arxiv_2412_18521/QuantizationOperators.lean`.

### 3. Squared vs. linear inner-product pairing for transported density operators
- **Source location**: `arXiv:2412.18521v1`, Section 3, line 603.
- **Source statement**: Following the identity resolution $\frac{1}{d}\sum_{(m,n)\in\Gamma_d} \rho(m, n) = \mathbbm{1}$ (line 598) for a transported density operator $\rho(m, n) = U(m, n)\rho U^\dagger(m, n)$, line 603 writes
  $$\frac{1}{d} \sum_{(m, n) \in \Gamma_d} |\langle \phi | \rho(m, n) | \phi' \rangle|^2 = \|\phi\|^2 \|\phi'\|^2.$$
- **Note**: Taking matrix elements of $\frac{1}{d}\sum_{(m,n)} \rho(m, n) = \mathbbm{1}$ yields the linear pairing $\frac{1}{d}\sum_{(m,n)} \langle \phi | \rho(m, n) | \phi' \rangle = \langle \phi | \phi' \rangle$ (which for pure $\rho = |\psi\rangle\langle\psi|$ and $\phi = \phi'$ gives Moyal's identity $\frac{1}{d}\sum_{(m,n)} |\langle \phi | \psi_{(m,n)} \rangle|^2 = \|\phi\|^2 \|\psi\|^2$), whereas squaring $|\langle \phi | \rho(m, n) | \phi' \rangle|^2$ fails for $d \ge 2$: at $d = 2$, both $\rho = \frac{1}{2}\mathbbm{1}_2$ (with $|\phi\rangle = |\phi'\rangle = |0\rangle$) and $\rho = |0\rangle\langle 0|$ (with $|\phi\rangle = |\phi'\rangle = \frac{1}{\sqrt{2}}(|0\rangle + |1\rangle)$) evaluate to $\frac{1}{2} \neq 1$.
- **Lean counterexamples**: `erratum_density_sq_sum_mixed` and `erratum_density_sq_sum_pure`.
- **Amended formalization**: `sum_inner_transportOp_eq` and `moyal_identity` in `Papers/arxiv_2412_18521/CoherentStates.lean`.

### 4. Reproducing kernel exponents for the constant and Kronecker fiducial vectors
- **Source location**: `arXiv:2412.18521v1`, Section 3, lines 670 and 679.
- **Source statement**: For the constant fiducial vector $\phi(l) = d^{-1/2}$, line 670 writes $\langle \phi_{m,n} | \phi_{m',n'} \rangle = \delta_{m, m'} e^{-i \pi m (n - n') / d}$; for the Kronecker fiducial vector $\phi_{k_0}(l) = \delta_{l, k_0}$, line 679 writes $\langle \phi_{m,n} | \phi_{m',n'} \rangle = \delta_{n, n'} e^{-i \frac{2\pi}{d}\frac{k_0 + n}{2}(m - m')}$.
- **Note**: With the inner product conjugate-linear in its first argument (line 435), computing $\langle \phi_{(m, n)} | \phi_{(m', n')} \rangle$ gives $+i\pi m(n - n')/d$ (opposite sign) for the constant fiducial vector, and $-i\pi (m - m')(2k_0 + n)/d$ (with $2k_0 + n$ rather than $k_0 + n$) for the Kronecker fiducial vector.
- **Lean counterexamples**: `erratum_constFiducial_kernel_sign` and `erratum_kroneckerFiducial_kernel_factor`.
- **Amended formalization**: `reproducingKernel_constFiducial` and `reproducingKernel_kroneckerFiducial` in `Papers/arxiv_2412_18521/CoherentStates.lean`.

### 5. Summability hypothesis for periodization of sequences on $\mathbb{Z}$
- **Source location**: `arXiv:2412.18521v1`, Section 3, lines 689–691.
- **Source statement**: Periodization $\phi(l) = \sum_{m=-\infty}^{+\infty} g(l + m d)$ is stated for $g \in \ell^2(\mathbb{Z})$.
- **Note**: Unconditional convergence of $\sum_{m \in \mathbb{Z}} g(l + m d)$ on $\mathbb{Z}_d$ requires $g \in \ell^1(\mathbb{Z})$ (`Summable g`) rather than $g \in \ell^2(\mathbb{Z})$, as witnessed on $\mathbb{Z}_3$ at $l = 0$ by $g(m) = (|m| + 1)^{-1} \in \ell^2(\mathbb{Z}) \setminus \ell^1(\mathbb{Z})$.
- **Lean counterexample**: `erratum_harmonic_l2_not_l1` (on $\mathbb{Z}_3$ at $l = 0$).
- **Amended formalization**: `periodizeSeq` and `summable_periodize_shift` in `Papers/arxiv_2412_18521/CoherentStates.lean`.

### 6. Normalization prefactor and reproducing kernel of the periodized Gaussian fiducial vector
- **Source location**: `arXiv:2412.18521v1`, Section 3, lines 696 and 700–701.
- **Source statement**: Line 696 normalizes the periodized Gaussian sum $\sum_{n \in \mathbb{Z}} e^{2\pi i n l / d} e^{-\pi n^2 / (\kappa d)}$ by $\vartheta_3(0, 2i/(\kappa d))^{-1/2}$, and lines 700–701 display its reproducing kernel with prefactor $d / \sqrt{\vartheta_3(0, 2i/(\kappa d))}$ (alongside $e^{i\frac{\pi}{d}(mn - m')}$ and an unbound symbol $q'$).
- **Note**: Summing $|\sum_{n \in \mathbb{Z}} e^{2\pi i n l / d} e^{-\pi n^2 / (\kappa d)}|^2$ over $l \in \mathbb{Z}_d$ yields $d \sum_{n \equiv n' \pmod d} e^{-\pi(n^2 + n'^2)/(\kappa d)} > d\,\vartheta_3(0, 2i/(\kappa d)) \ge \vartheta_3(0, 2i/(\kappa d))$ (both missing the Parseval factor $d$ and omitting off-diagonal $n \equiv n' \pmod d$, $n \neq n'$ terms; at $d = 3, \kappa = 1$, $\|g_1\|_{L^2(\mathbb{Z}_3)}^2 \ge \vartheta_3(0, i/3)^2 > \vartheta_3(0, 2i/3)$). Likewise, at $d = 3, \kappa = 1, (m, n) = (m', n') = (0, 0)$ (where $m' - m = 0$ eliminates $q'$), lines 700–701 evaluate to $3\sqrt{\vartheta_3(0, 2i/3)} \ge 3 > 1 = \|\phi\|^2$. Dividing by the exact $L^2(\mathbb{Z}_d)$-norm produces a unit-norm fiducial vector and exact reproducing kernel for all $d \ge 1$ and $\kappa > 0$.
- **Lean counterexamples**: `erratum_gaussianPaperScaled_norm_ne_one` and `erratum_gaussian_kernel_diag` (at $d = 3, \kappa = 1$).
- **Amended formalization**: `gaussianFiducial`, `norm_gaussianFiducial`, and `reproducingKernel_gaussianFiducial` in `Papers/arxiv_2412_18521/CoherentStates.lean`.

### 7. Normalization constant of the discrete von Mises fiducial vector
- **Source location**: `arXiv:2412.18521v1`, Section 3, line 721.
- **Source statement**: The discrete von Mises vector $e^{\lambda \cos(2\pi l / d)}$ is normalized by $(d I_0(2\lambda))^{-1/2}$.
- **Note**: The discrete sum $\sum_{l \in \mathbb{Z}_d} e^{2\lambda \cos(2\pi l / d)}$ approaches $d I_0(2\lambda)$ only asymptotically as $d \to \infty$ (at $d = 3, \lambda = 1$, $3 I_0(2) \le 7 < e^2 \le \sum_{l \in \mathbb{Z}_3} e^{2\cos(2\pi l / 3)}$). Dividing by the exact $L^2(\mathbb{Z}_d)$-norm gives unit norm for every $d \ge 1$ and $\lambda \in \mathbb{R}$.
- **Lean counterexample**: `erratum_vonMisesPaperScaled_norm_ne_one` (at $d = 3, \lambda = 1$).
- **Amended formalization**: `vonMisesFiducial` and `norm_vonMisesFiducial` in `Papers/arxiv_2412_18521/CoherentStates.lean`.

### 8. Modular wrap-around sign in the weight symmetry condition for $\mathsf{M}^{\mathfrak{w}}$
- **Source location**: `arXiv:2412.18521v1`, Section 4.1, line 768.
- **Source statement**: Symmetry of $\mathsf{M}^{\mathfrak{w}}$ is stated as $\overline{\mathfrak{w}(-m, n)} = \mathfrak{w}(m, -n)$ without modular wrap-around sign factors.
- **Note**: Under canonical $U(m, n)$, $U(m, n)^\dagger = (-1)^{d + m_{\mathrm{val}} + n_{\mathrm{val}}} U(-m, -n)$ when $m \neq 0$ and $n \neq 0$, so self-adjointness of $\mathsf{M}^{\mathfrak{w}}$ requires the wrap-around sign factor $(-1)^{d + m_{\mathrm{val}} + n_{\mathrm{val}}}$ when $m \neq 0 \wedge n \neq 0$ (whereas for odd-$d$ `quantOpOdd`, $\overline{\mathfrak{w}(-m, n)} = \mathfrak{w}(m, -n)$ holds verbatim).
- **Lean counterexample**: `erratum_quantOp_symmetry_wrap` (at $d = 3$ for $\mathfrak{w} = \mathbf{1}_{(1,1)} + \mathbf{1}_{(2,2)}$).
- **Amended formalization**: `quantOp_isSymmetric_iff` and `quantOpOdd_isSymmetric_iff` in `Papers/arxiv_2412_18521/QuantizationOperators.lean`.

### 9. Adjoint placement in the transported quantization operator resolution of the identity
- **Source location**: `arXiv:2412.18521v1`, Section 4.1, lines 816–819.
- **Source statement**: Line 816 writes the transported operator as $\mathsf{M}^{\mathfrak{w}}(p, q) = U^\dagger(p, q)\mathsf{M}^{\mathfrak{w}} U(p, q)^\dagger$ and line 819 states that $\sum_{(p, q) \in \Gamma} \frac{1}{d}\mathsf{M}^{\mathfrak{w}}(p, q) = \mathbbm{1}$ (for $\mathfrak{w}(0, 0) = 1$).
- **Note**: With $U^\dagger(p, q)$ on both sides instead of $U(p, q)\mathsf{M}^{\mathfrak{w}} U(p, q)^\dagger$, the sum $\frac{1}{d}\sum_{(p, q)} U^\dagger(p, q)\mathsf{M}^{\mathfrak{w}} U(p, q)^\dagger$ fails to resolve the identity: at $d = 3$ for $\mathfrak{w} = \mathbf{1}_{(0, 0)}$ ($\mathfrak{w}(0, 0) = 1$), its trace is $\frac{1}{3} \neq 3 = \mathrm{Tr}(\mathbbm{1}_3)$. Using $\mathsf{M}^{\mathfrak{w}}(p, q) = U(p, q)\mathsf{M}^{\mathfrak{w}} U(p, q)^\dagger$ (matching Eq. 379 and Section 5, line 1075) gives $\frac{1}{d}\sum_{(p, q)} \mathsf{M}^{\mathfrak{w}}(p, q) = \mathfrak{w}(0, 0)\mathbbm{1}_d$.
- **Lean counterexample**: `erratum_transport_formula_trace`.
- **Amended formalization**: `sum_transportQuantOp_eq_one` and `sum_transportQuantOpOdd_eq_one` in `Papers/arxiv_2412_18521/QuantizationOperators.lean`.

### 10. Prefactor $d^{-1}$ in the Husimi distribution expectation value
- **Source location**: `arXiv:2412.18521v1`, Section 4.1, lines 836 and 839.
- **Source statement**: With $A^{\mathfrak{w}_\phi}(m, n) = \frac{1}{d}\mathsf{M}^{\mathfrak{w}_\phi}(m, n)$, line 836 writes $\langle \psi | A^{\mathfrak{w}_\phi}(m, n) \psi \rangle = |\langle U(m, n)\phi | \psi \rangle|^2$ (and line 839 states that $\frac{1}{d}\mathsf{M}^{\mathfrak{w}_\phi}$ and $\frac{1}{d}\mathsf{M}^{\mathfrak{w}_\phi}(p, q)$ are density operators).
- **Note**: Because $\mathsf{M}^{\mathfrak{w}_\phi} = |\phi\rangle\langle\phi|$ and $\mathsf{M}^{\mathfrak{w}_\phi}(m, n) = |U(m, n)\phi\rangle\langle U(m, n)\phi|$ already have unit trace when $\|\phi\| = 1$, they are the density operators (not $\frac{1}{d}\mathsf{M}^{\mathfrak{w}_\phi}$), and the expectation of $A^{\mathfrak{w}_\phi}(m, n) = \frac{1}{d}\mathsf{M}^{\mathfrak{w}_\phi}(m, n)$ equals $\frac{1}{d}|\langle U(m, n)\phi | \psi \rangle|^2$ (matching the Husimi definition $|\langle \psi_{(m,n)} | \phi \rangle|^2 / d$ on line 613).
- **Lean counterexample**: `erratum_husimi_prefactor` (at $d = 2$, $(m, n) = (0, 0)$).
- **Amended formalization**: `isDensityOperator_quantOp_csWeight`, `isDensityOperator_transportQuantOp_csWeight`, `husimi_eq_inner_transportQuantOp`, and `husimi_eq_gaborTransform` in `Papers/arxiv_2412_18521/QuantizationOperators.lean`.

### 11. Prefactor $d^{-1/2}$ in position-only quantizations
- **Source location**: `arXiv:2412.18521v1`, Section 4.3, line 1033; Section 6.1, lines 1149–1150; Conclusion, line 1300.
- **Source statement**: For a position-only observable $f(m, n) = h(n)$, line 1033 writes the diagonal kernel $\mathcal{A}^{\mathfrak{w}}_h(l, l')$ with prefactor $\sqrt{d}$ in front of $\sum_{m \in \mathbb{Z}_d} \hat{h}(m)\mathfrak{w}(m, l - l') e^{i\pi m(l + l')/d}$, while lines 1149–1150 and 1300 omit the $d^{-1/2}$ prefactor (and write $\sum_{m \in \mathbb{Z}}$ and $e^{iml}$) in the coherent-state position quantization.
- **Note**: Since $\hat{h}(m) = d^{-1/2} \sum_n e^{-2\pi i m n / d} h(n)$ already carries one factor of $d^{-1/2}$, the inverse Fourier sum over $m \in \mathbb{Z}_d$ carries prefactor $d^{-1/2}$ (matching line 1038), neither $\sqrt{d}$ nor $1$.
- **Lean counterexamples**: `erratum_position_kernel_prefactor` and `erratum_csWeight_position_prefactor`.
- **Amended formalization**: `quantMap_position_kernel`, `quantMap_position_apply`, and `quantMap_position_eq_cyclicConv` in `Papers/arxiv_2412_18521/QuantizationMap.lean`; `quantMap_csWeight_position_apply` in `Papers/arxiv_2412_18521/PortraitAndWeights.lean`.

### 12. Normalization factor $d^{-1}$ vs. $d^{-2}$ in the semi-classical portrait overlap trace
- **Source location**: `arXiv:2412.18521v1`, Section 5, lines 1105–1107.
- **Source statement**: Under Section 5's standing assumption that $\mathfrak{w}(0, 0) = 1$ and $\mathsf{M}^{\mathfrak{w}}$ is a density operator, lines 1105–1107 write
  $$\mathrm{Tr}(\mathsf{M}^{\mathfrak{w}}(m, n)\mathsf{M}^{\mathfrak{w}}) = \frac{1}{d}\sum_{k \in \mathbb{Z}_d} \langle e_k | \mathsf{M}^{\mathfrak{w}}(m, n)\mathsf{M}^{\mathfrak{w}} e_k \rangle = \frac{1}{d^2}\sum_{(m', n') \in \mathbb{Z}_d \times \mathbb{Z}_d} |\mathfrak{w}(m', n')|^2 e^{2\pi i(m n' - m' n)/d}.$$
- **Note**: The trace in an orthonormal basis is $\sum_k \langle e_k | \cdot | e_k \rangle$ without $\frac{1}{d}$, so $\mathrm{Tr}(\mathsf{M}^{\mathfrak{w}}(m, n)\mathsf{M}^{\mathfrak{w}})$ has prefactor $\frac{1}{d}$ on the right-hand side, while the normalized transition probability distribution $\frac{1}{d}\mathrm{Tr}(\mathsf{M}^{\mathfrak{w}}(m, n)\mathsf{M}^{\mathfrak{w}})$ has prefactor $\frac{1}{d^2}$ and sums over $\mathbb{Z}_d \times \mathbb{Z}_d$ to $\mathfrak{w}(0, 0)^2 = 1$ (at $d = 3$ for $\phi = \mathrm{constFiducial}(3)$ and $\mathfrak{w} = \mathfrak{w}_\phi$, $\mathrm{Tr}(\mathsf{M}^{\mathfrak{w}}(0, 0)\mathsf{M}^{\mathfrak{w}}) = 1 \neq \frac{1}{3}$).
- **Lean counterexample**: `erratum_portraitKernel_prefactor` (at $d = 3$, $(m, n) = (0, 0)$, with `IsDensityOperator (quantOp 3 w)`).
- **Amended formalization**: `portraitKernel_eq_sum_of_isSymmetric` and `inv_mul_portraitKernel_eq_sum_of_isSymmetric` in `Papers/arxiv_2412_18521/PortraitAndWeights.lean`.

### 13. Fourier conjugation order for parity-weight momentum quantization
- **Source location**: `arXiv:2412.18521v1`, Section 6.2, lines 1249–1251, and Conclusion, line 1285.
- **Source statement**: In odd dimension $d$ for the parity weight $\mathfrak{w}_{\mathsf{P}} \equiv 1$ (where $\mathsf{M}_{\mathrm{odd}}^1 = \mathsf{P}$ is self-adjoint) and a momentum-only function $f(m, n) = g(m)$, lines 1249–1251 and 1285 write $A^1_g = \mathcal{F} g \mathcal{F}^{-1}$ (specializing to $A^1_m = \mathcal{F} m \mathcal{F}^{-1}$ on line 1285).
- **Note**: Under the paper's DFT convention $(\mathcal{F}\psi)(k) = d^{-1/2}\sum_l e^{-2\pi i k l / d}\psi(l)$, the operator with kernel $\mathcal{A}^1_g(l, l') = d^{-1/2}\hat{g}(l' - l)$ (line 1243) is $\mathcal{F}^{-1} g \mathcal{F}$ rather than $\mathcal{F} g \mathcal{F}^{-1}$.
- **Lean counterexample**: `erratum_parity_momentum_order` (at odd $d = 3$ for $g(m) = m$, giving a counterexample to $\mathcal{F} g \mathcal{F}^{-1}$ for both `quantMapOdd 3 (parityWeight 3)` and `quantMap 3 (parityWeight 3)`).
- **Amended formalization**: `quantMap_parityWeight_momentum_eq` and `quantMapOdd_parityWeight_momentum_eq` in `Papers/arxiv_2412_18521/PortraitAndWeights.lean`.

### 14. Fourier mode sign $e^d_k$ vs. $e^d_{-k}$ in momentum-only cyclic convolution expansions
- **Source location**: `arXiv:2412.18521v1`, Section 4.2.3, lines 1001, 1008, 1016, and 1020; Section 6.1, lines 1139 and 1143; Conclusion, line 1296.
- **Source statement**: Expanding $\hat{g}(l' - l)$ for $g(k) = k^L$, line 1001 writes $d^{-1/2}\sum_k k^L e^{+2\pi i k(l' - l)/d}$, leading in lines 1008, 1139, 1143, and 1296 to the cyclic convolution $\frac{1}{\sqrt{d}}\sum_{k=0}^{d-1} k^L (\mathfrak{w}(0, \cdot) e^d_{-k} * \psi)(l)$.
- **Note**: By definition of $\mathcal{F}$ (line 474), $\hat{g}(l' - l) = d^{-1/2}\sum_k g(k) e^{-2\pi i k(l' - l)/d} = \sum_k g(k) e^d_k(l - l')$, so the cyclic convolution kernel uses $e^d_k$ (`fourierVec d k`) rather than $e^d_{-k}$.
- **Lean counterexample**: `erratum_momentum_conv_sign` (at $d = 3$ for $g(m) = m^1$, $\phi = \mathrm{constFiducial}(3)$, and coherent-state density weight $\mathfrak{w} = \mathfrak{w}_\phi$).
- **Amended formalization**: `quantMap_momentum_eq_sum_cyclicConv` and `quantMap_momentum_pow_eq_sum_cyclicConv` in `Papers/arxiv_2412_18521/QuantizationMap.lean`; `quantMap_csWeight_momentum_pow` in `Papers/arxiv_2412_18521/PortraitAndWeights.lean`.

## Source & Attribution

- **Title**: *Weyl-Heisenberg covariant quantization for the discrete torus*
- **Author(s)**: Romain Murenzi, Aidan Zlotak, Jean Pierre Gazeau
- **Copyright**: Copyright © 2024 Romain Murenzi, Aidan Zlotak, Jean Pierre Gazeau (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.18521 (`arXiv:2412.18521v1`); arXiv quant-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository formalizes the mathematical definitions, propositions, lemmas, and theorems of `arXiv:2412.18521v1` (`Discrete_Torus_Sub_ijgmmp-2e_JPG_29_10_24.tex`) inside `namespace Papers.arxiv_2412_18521` (Appendix Figures 1–3, `Gabor_discrete{1,2,3}.jpg`, are numerical time-frequency plots illustrating the analytic Restrepo–Chacon signals formalized in `PortraitAndWeights.lean`). All proofs are checked in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems or additional axioms.

## Canonical Carriers Reused

- **Hilbert space, groups & linear operators**: `EuclideanSpace ℂ (ZMod d)`, standard position basis `EuclideanSpace.basisFun (ZMod d) ℂ`, rank-one projectors `InnerProductSpace.rankOne`, adjoints `LinearMap.adjoint`, symmetry `LinearMap.IsSymmetric`, positivity `LinearMap.IsPositive`, operator trace `LinearMap.trace ℂ _`, subgroup centers `Subgroup.center`, and polarized Heisenberg group `TauCeti.HeisenbergGroup (ZMod d)`.
- **Discrete Fourier analysis**: `ZMod.stdAddChar`, `ZMod.dft`, `ZMod.dft.symm`, unitary DFT `ZMod.unitaryDFT`, cyclic shifts `ZMod.cyclicTranslate`, frequency modulation `ZMod.freqModulate`, and cyclic convolution `ZMod.cyclicConv`.
- **Quantum states & special functions**: `QuantumInformation.IsDensityOperator`, `jacobiTheta₂`, `Real.besselI`, and `Function.Periodic`.

## Module Overview

| Module | Source Coverage (`arXiv:2412.18521v1`) | Main Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2412_18521.lean` | Full paper | Public re-export of all seven submodules |
| `Papers/arxiv_2412_18521/Defs.lean` | Section 3 (lines 423–548) | Position/Fourier bases, $T_{l_0}$, $E_{k_0}$, Weyl operators $U(m, n)$, unitarity, conjugation, trace orthogonality |
| `Papers/arxiv_2412_18521/WeylGroup.lean` | Section 3 (lines 492–581) | Weyl–Heisenberg groups on $\mathbb{R} \times \mathbb{Z} \times \mathbb{Z}$ and $\mathbb{Z}_d^3$ (odd $d$), centers, representations, matrix elements, $d = 2$ Pauli matrices |
| `Papers/arxiv_2412_18521/CoherentStates.lean` | Section 3 (lines 585–745) | Coherent states $\|m, n\rangle$, identity resolution, Moyal identity, irreducibility, Gabor transform, reproducing kernels, Gaussian/von Mises/Dirichlet fiducials |
| `Papers/arxiv_2412_18521/QuantizationOperators.lean` | Sections 4.1–4.2 (lines 752–925) | Operators $\mathsf{M}^{\mathfrak{w}}$, kernels, trace/injectivity/self-adjointness, transported operators, Husimi weights, odd-$d$ Wigner/parity |
| `Papers/arxiv_2412_18521/QuantizationMap.lean` | Sections 4.2–4.4 (lines 930–1068) | Symplectic Fourier transform $\mathcal{F}_s$, quantization map $A^{\mathfrak{w}}_f$, covariance, separable/momentum/position reductions, positivity |
| `Papers/arxiv_2412_18521/PortraitAndWeights.lean` | Sections 5–6 & Appendix (lines 1075–1330) | Semi-classical portraits $\check{A}(m, n)$, transition distributions, moment generating derivatives, parity quantization, Restrepo–Chacon signals on $\mathbb{Z}_{60}$ |
| `Papers/arxiv_2412_18521/Errata.lean` | All sections | Twenty-one compiling counterexamples witnessing the source discrepancies cataloged in `## Formalization Notes` |
