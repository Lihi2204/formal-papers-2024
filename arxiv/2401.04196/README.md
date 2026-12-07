# Symmetric-Conjugate Splitting Methods for Evolution Equations of Parabolic Type

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2401.04196v1`, verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero additional axioms or conditional conjecture assumptions.
All declarations reside in `namespace Papers.arxiv_2401_04196` and are exported through
`Papers/arxiv_2401_04196.lean`.

## Formalization Notes

The notes below record mathematical statement discrepancies encountered while formalizing
Sergio Blanes, Fernando Casas, Cesáreo González, and Mechthild Thalhammer,
*Symmetric-conjugate splitting methods for evolution equations of parabolic type*,
`arXiv:2401.04196v1` (`CCParabolic.tex`), under standard Lean
axioms. Each item states the compiled source passage, the mathematical discrepancy, a concrete
counterexample formalized in Lean on intended-domain operators, and the amended theorem.

---

### 1. Exponential Prefactor in the Uniform-Grid Global Error Bound (Section 2, p. 8)

- **Source location (`arXiv:2401.04196v1`)**: Section 2 (*Local and global errors*),
  `CCParabolic.tex`, lines 498–504.
- **Source statement**: For a uniform time grid $t_n = t_0 + n h$ ($h = (T - t_0) / N > 0$,
  $n \in \{1, \dots, N\}$) on $[t_0, T]$, combining the single-step stability bounds
  $\|\mathcal{E}_h^{(F)}\| \le \mathrm{e}^{C h}$ and $\|\mathcal{S}_h^{(F)}\| \le \mathrm{e}^{C h}$
  with the telescopic identity
  $$u_n - u(t_n) = (\mathcal{S}_h^{(F)})^n (u_0 - u(t_0))
    + \sum_{k=0}^{n-1} (\mathcal{S}_h^{(F)})^{n-1-k} \mathcal{L}_h^{(F)}
      (\mathcal{E}_h^{(F)})^k u(t_0)$$
  is stated to yield
  $$\|u_n - u(t_n)\|_X \le \mathrm{e}^{C t_n}
    \Bigl(\|u_0 - u(t_0)\|_X + n \|\mathcal{L}_h^{(F)}\|_{X \leftarrow X} \|u(t_0)\|_X\Bigr).$$
- **Note**: Each summand in the telescopic identity contains $(n - 1 - k) + k = n - 1 \le n$
  single-step factors, producing the elapsed-time growth factor
  $\mathrm{e}^{C n h} = \mathrm{e}^{C (t_n - t_0)}$ rather than $\mathrm{e}^{C t_n}$. When
  $t_0 \ge 0$, $\mathrm{e}^{C (t_n - t_0)} \le \mathrm{e}^{C t_n}$ holds; however, the paper places
  no sign restriction on the initial time $t_0$ (`\label{eq:Method}`, line 200). On a negative time
  interval $t_0 < T < 0$ with $C > 0$, $\mathrm{e}^{C t_n} < 1$ decays exponentially as $t_n$
  becomes more negative and fails to bound the one-step local error even at $N = n = 1$ with
  $u_0 = u(t_0)$.
- **Formalized counterexample**: `Papers.arxiv_2401_04196.not_unshifted_globalError_bound_neg_initial`
  (`Papers/arxiv_2401_04196/Defs.lean`), using the Strang splitting scheme `strangScheme`,
  negative-definite real symmetric $2 \times 2$ operators `counterexampleOpA` and
  `counterexampleOpB` on `EuclideanSpace ℂ (Fin 2)`, $t_0 = -11 < T = -10 < 0$, $N = n = 1$
  ($h = 1$, $t_1 = -10$), and $u_0 = u(t_0) = (1, 0)^{\mathsf{T}}$.
- **Amended formalization**:
  - `Papers.arxiv_2401_04196.norm_globalError_le` and
    `Papers.arxiv_2401_04196.norm_globalError_uniformGrid_le` prove the unconditional bound with
    prefactor $\mathrm{e}^{C n h} = \mathrm{e}^{C (t_n - t_0)}$ for any $t_0 \le T$.
  - `Papers.arxiv_2401_04196.norm_globalError_uniformGrid_le_of_nonneg` recovers the literal
    $\mathrm{e}^{C t_n}$ bound under the explicit hypothesis $0 \le t_0$.

---

### 2. Necessity of Simple Spectrum for Smooth Unitary Eigenbasis Perturbation (Section 3, p. 11)

- **Source location (`arXiv:2401.04196v1`)**: Section 3 (*Spectral decompositions*),
  `CCParabolic.tex`, lines 686–702.
- **Source statement**: For real symmetric matrices $A, B \in \mathbb{R}^{M \times M}$ with
  orthogonal spectral decomposition $H_0 = A + B = U_0 D_0 U_0^{\mathsf{T}}$
  ($U_0 \in \mathbb{R}^{M \times M}$) and a symmetric-conjugate splitting method of classical order
  $p$ whose self-adjoint effective generator satisfies $H_h = H_0 + \mathcal{O}(h^p)$, the unitary
  spectral diagonalization $H_h = U_h D_h U_h^{\mathsf{H}}$ is stated to satisfy
  $U_h = U_0 + \mathcal{O}(h^p)$ and $\mathrm{Im}(U_h) = \mathcal{O}(h^p)$ without a simple-spectrum
  assumption on $A + B$.
- **Note**: While Weyl's inequality gives $D_h = D_0 + \mathcal{O}(h^p)$ unconditionally and
  multi-step finite-horizon imaginary-part superconvergence holds without simple spectrum, the
  eigenvector perturbation relation $U_h = U_0 + \mathcal{O}(h^p)$ (and even
  $\mathrm{Im}(U_h) = \mathcal{O}(h^p)$) requires $A + B$ to have distinct eigenvalues (or benign
  degenerate-subspace symmetry). For an odd-order ($p = 3$) symmetric-conjugate scheme, the real
  symmetric perturbation $H_h^{(\mathbb{R}, \mathrm{sym})}$ is $\mathcal{O}(h^4)$ by even time
  parity while the purely imaginary skew-symmetric perturbation
  $\mathrm{i} H_h^{(\mathbb{R}, \mathrm{skew})}$ enters at $\mathcal{O}(h^3)$. On a two-dimensional
  repeated eigenspace of $A + B$, this leading skew-Hermitian term mixes the real basis vectors into
  complex combinations $\frac{1}{\sqrt{2}}(e_1 \pm \mathrm{i} e_2) + \mathcal{O}(h)$, forcing
  $\mathrm{Im}(U_h) = \Theta(1)$ as $h \to 0$.
- **Formalized counterexamples**:
  - `Papers.arxiv_2401_04196.not_exists_unitary_diag_imPart_isBigO_degenerateSpectrum` and
  - `Papers.arxiv_2401_04196.not_exists_unitary_diag_perturbation_degenerateSpectrum`
  (`Papers/arxiv_2401_04196/DegenerateSpectrum.lean`), using the $4$-stage third-order
  positive-real-part symmetric-conjugate scheme `orderThreeFourStageSCScheme` on the $3 \times 3$
  strictly negative-definite real symmetric matrices `degenerateSpectrumMatA` and
  `degenerateSpectrumMatB` with $A + B = \mathrm{diag}(-10, -10, -2)$.
- **Amended formalization**:
  - `Papers.arxiv_2401_04196.SplittingScheme.exists_unitary_diag_perturbation_of_injective`
    (`Papers/arxiv_2401_04196/SpectralSuperconvergence.lean`) proves $U_h - U_0 = \mathcal{O}(h^p)$,
    $\mathrm{Im}(U_h) = \mathcal{O}(h^p)$, and $\mathrm{Im}(U_h) = \mathcal{O}(h^{p+1})$ (for even
    $p$) under `Function.Injective hAB.eigenvalues`.
  - `Papers.arxiv_2401_04196.SplittingScheme.exists_imPart_bound_of_odd` and
    `Papers.arxiv_2401_04196.SplittingScheme.exists_imPart_superconvergence_of_even` prove the
    finite-horizon trajectory imaginary-part bounds **without** assuming simple spectrum, and
    `Papers.arxiv_2401_04196.SplittingScheme.exists_allTime_relImPart_bound`,
    `Papers.arxiv_2401_04196.SplittingScheme.exists_allTime_relImPart_superconvergence_of_even`,
    and `Papers.arxiv_2401_04196.SplittingScheme.exists_longTime_rayleighQuotient_groundState_bound`
    (`Papers/arxiv_2401_04196/GroundStateAsymptotics.lean`) prove the infinite-time ground-state
    bounds assuming only simplicity of the dominant ground-state eigenvalue (witnessed on
    `(degenerateSpectrumMatA, degenerateSpectrumMatB)` in
    `fourthOrderSymmConjScheme_degenerateExcited_groundState_benchmark`).

---

### 3. Sufficiency of the Triple-Jump Algebraic Equations for Classical Order Four (Section 4, p. 14)

- **Source location (`arXiv:2401.04196v1`)**: Section 4 (`\label{sec:Section5}`, *Fourth-order
  splitting methods*), `CCParabolic.tex`, lines 832–843, equation `\label{eq:alphas}`.
- **Source statement**: For the triple-jump composition of the second-order Strang method,
  $$\mathcal{S}_h^{[4]} = \mathcal{S}_{\alpha_3 h}^{[2]} \circ \mathcal{S}_{\alpha_2 h}^{[2]}
    \circ \mathcal{S}_{\alpha_1 h}^{[2]},$$
  the text states that whenever the complex jump weights satisfy
  $$\sum_{j=1}^3 \alpha_j = 1, \qquad \sum_{j=1}^3 \alpha_j^3 = 0,$$
  this leads to splitting methods of nonstiff classical order four.
- **Note**: In $\mathbb{C}^3$, the two equations $\alpha_1 + \alpha_2 + \alpha_3 = 1$ and
  $\alpha_1^3 + \alpha_2^3 + \alpha_3^3 = 0$ cut out a one-dimensional algebraic curve rather than
  isolated fourth-order points. Along this curve, the degree-three error term $X_3$ cancels (giving
  classical order three), while the degree-four local error term equals
  $\kappa(\alpha_1, \alpha_2, \alpha_3) [A + B, X_3]$, where `tripleJumpOrderFourCoeff` satisfies
  the polynomial identity
  $$6 (1 - \alpha_2) \, \kappa(\alpha_1, \alpha_2, \alpha_3)
    = (\alpha_3 - \alpha_1) (2 \alpha_2 - 1)$$
  with $1 - \alpha_2 \ne 0$ (`Papers.arxiv_2401_04196.tripleJumpOrderFourCoeff_factor`,
  `Papers.arxiv_2401_04196.tripleJump_one_sub_mid_ne_zero`). Consequently, vanishing of the
  fourth-order commutator error requires the additional symmetry or midpoint condition
  $\alpha_3 = \alpha_1$ (palindromically symmetric triple jump) or $\alpha_2 = 1 / 2$ (including the
  symmetric-conjugate triple jump with $\alpha_3 = \overline{\alpha_1}$). All three concrete schemes
  displayed in `\label{eq:SchemesOrder4}` satisfy one of these two extra conditions.
- **Formalized counterexample**:
  `Papers.arxiv_2401_04196.not_tripleJumpAlphasCounterexampleScheme_hasClassicalOrderOn`
  (`Papers/arxiv_2401_04196/CompositionOrder.lean`), showing that the symmetric-conjugate,
  positive-real-part triple-jump scheme `tripleJumpAlphasCounterexampleScheme` with
  $\alpha_1 = \frac{1}{3} - \frac{\mathrm{i}\sqrt{2}}{6}$, $\alpha_2 = \frac{1}{3}$, and
  $\alpha_3 = \frac{1}{3} + \frac{\mathrm{i}\sqrt{2}}{6} = \overline{\alpha_1}$ satisfies
  $\sum_{j=1}^3 \alpha_j = 1$ and $\sum_{j=1}^3 \alpha_j^3 = 0$ yet fails to attain classical order
  four on the $2 \times 2$ negative-definite real symmetric matrices `tripleJumpCounterexampleMatA`
  and `tripleJumpCounterexampleMatB`.
- **Amended formalization**:
  - `Papers.arxiv_2401_04196.tripleJumpStrangScheme_hasClassicalOrderOn_three` proves that
    $\sum_{j=1}^3 \alpha_j = 1$ and $\sum_{j=1}^3 \alpha_j^3 = 0$ guarantee classical order three in
    any complete normed $\mathbb{C}$-algebra.
  - `Papers.arxiv_2401_04196.tripleJumpOrderFourCoeff_eq_zero_iff` proves that on this curve the
    fourth-order coefficient vanishes if and only if $\alpha_3 = \alpha_1 \lor \alpha_2 = 1 / 2$.
  - `Papers.arxiv_2401_04196.tripleJumpStrangScheme_hasClassicalOrderOn_four` proves classical
    order four under $\alpha_1 + \alpha_2 + \alpha_3 = 1$,
    $\alpha_1^3 + \alpha_2^3 + \alpha_3^3 = 0$, and $\alpha_3 = \alpha_1 \lor \alpha_2 = 1 / 2$,
    from which `yoshidaRealScheme_hasClassicalOrderOn`,
    `yoshidaComplexSymmScheme_hasClassicalOrderOn`, and
    `fourthOrderSymmConjScheme_hasClassicalOrderOn` follow directly.

---

### 4. Potential Sign $\beta = 1$ in the 1D Harmonic Gaussian Test Equation (Section 4, p. 16)

- **Source location (`arXiv:2401.04196v1`)**: Section 4 (*Local and global errors*),
  `CCParabolic.tex`, lines 916–934 (referencing `\eqref{eq:PDE}` on lines 374–379 and
  `\eqref{eq:LinearP}` on lines 383–384).
- **Source statement**: Referring to the model linear evolution equation `\eqref{eq:PDE}`
  ($\partial_t U(x, t) = \alpha \Delta U(x, t) + \beta V(x) U(x, t)$), line 917 sets
  $\alpha = 1 = \beta$ for the quadratic potential $V(x) = x^2$ on $\Omega = [-10, 10]$ over
  $t \in [0, T]$ with $T \in \{1, 10\}$ and initial state
  $U_0(x) = \mathrm{e}^{-x^2/2}$ (line 929), asserting that on the whole real line the exact
  solution is known and makes domain truncation and periodic boundary conditions on $[-10, 10]$
  insignificant (lines 927–933).
- **Note**: With literal $\alpha = 1$ and $\beta = 1$ ($\partial_t U = \Delta U + x^2 U$,
  an inverted harmonic potential), the exact whole-line evolution starting from
  $U_0(x) = \mathrm{e}^{-x^2/2}$ is
  $$U(t, x) = \bigl(\sqrt{2}\cos(\tfrac{\pi}{4} - 2t)\bigr)^{-1/2}
    \exp\Bigl(-\tfrac{1}{2}\tan(\tfrac{\pi}{4} - 2t)\, x^2\Bigr)$$
  for $t \in (-\pi/8, 3\pi/8)$. Already at $t = \pi/4 \in (0, 1)$ this turns into the spatially
  unbounded anti-Gaussian $\mathrm{e}^{x^2/2}$ (attaining $\mathrm{e}^{50}$ at the domain boundary
  $x = 10$, violating negligible truncation/periodic-boundary error), and as $t \to (3\pi/8)^-$
  (with $3\pi/8 < 10$) the solution blows up in finite time everywhere. Moreover, the split potential
  subproblem $\partial_t w = b \beta V w$ with $\beta = 1$, $\mathrm{Re}(b) > 0$, $h > 0$ has
  pointwise multiplier $\exp(b h x^2)$ with modulus $> 1$ for $x \ne 0$ and $\to +\infty$ as
  $x \to +\infty$, rather than parabolic contractivity. The globally localized decaying Gaussian
  $U(t, x) = \mathrm{e}^{-t}\mathrm{e}^{-x^2/2}$ corresponds instead to the confining parabolic sign
  convention $\beta < 0$ of `\eqref{eq:LinearP}` ($\alpha = 1$, $\beta = -1$,
  $\partial_t U = \Delta U - x^2 U$).
- **Formalized counterexamples**:
  - `Papers.arxiv_2401_04196.invertedHarmonicGaussianSol`,
    `Papers.arxiv_2401_04196.invertedHarmonicGaussianSol_zero`, and
    `Papers.arxiv_2401_04196.hasDerivAt_invertedHarmonicGaussianSol_unifyingSpatialOp`
    (`Papers/arxiv_2401_04196/FourierModel.lean`) establish the exact whole-line solution to
    `\eqref{eq:PDE}` with $\alpha = 1 = \beta$ and $V(x) = x^2$ on $(-\pi/8, 3\pi/8)$.
  - `Papers.arxiv_2401_04196.invertedHarmonicGaussianSol_pi_div_four`,
    `Papers.arxiv_2401_04196.tendsto_invertedHarmonicGaussianSol_pi_div_four_atTop`,
    `Papers.arxiv_2401_04196.tendsto_invertedHarmonicGaussianSol_blowup`, and
    `Papers.arxiv_2401_04196.subproblemB_pos_beta_harmonic_gt_one_and_unbounded` prove
    unbounded spatial growth at $t = \pi/4 < 1$, finite-time blowup as $t \to (3\pi/8)^- < 10$, and
    unbounded potential-step amplification for $\beta = 1$.
- **Amended formalization**:
  - `Papers.arxiv_2401_04196.harmonicGaussianSol`,
    `Papers.arxiv_2401_04196.hasDerivAt_harmonicGaussianSol`, and
    `Papers.arxiv_2401_04196.hasDerivAt_harmonicGaussianSol_unifyingSpatialOp` prove that under
    the confining parabolic sign $\alpha = 1$, $\beta = -1$ (`unifyingSpatialOp 1 (-1)`),
    `harmonicGaussianSol t x = Real.exp (-t) * Real.exp (-(x ^ 2) / 2)` is an exact globally
    decaying classical solution of $\partial_t U = \Delta U - x^2 U$.

## Source & Attribution

- **Title**: *Symmetric-conjugate splitting methods for evolution equations of parabolic type*
- **Author(s)**: Sergio Blanes, Fernando Casas, Cesáreo González, Mechthild Thalhammer
- **Copyright**: Copyright © 2024 Sergio Blanes, Fernando Casas, Cesáreo González, Mechthild Thalhammer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.04196 (`arXiv:2401.04196v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint `arXiv:2401.04196v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, proposition, theorem, concrete splitting method, and mathematical counterexample in
this directory is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
without custom axioms, external literature megatheorems, or assumed open conjectures.

The source paper combines rigorous algebraic, spectral, and functional-analytic derivations (Sections
1–4) with numerical floating-point experiments and plots (`Figures 1–5`, `Tables 1–2`). All
analytical results, model PDE propagators, spectral perturbation estimates, composition-order
theorems, fourth-order scheme properties, adaptive step-size formulas, and ground-state asymptotic
bounds are formalized in Lean 4; empirical floating-point runtime curves are represented through
their exact analytical counterparts (certified error-constant enclosures, spectral benchmarks, and
discretized test-problem operators).

## Module Guide

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2401_04196/Defs.lean` | Iterated commutators and formal Lie-bracket words (`LieBracketWord`) with transpose/Hermitian parity laws; multi-stage complex-coefficient splitting schemes (`SplittingScheme`), consistency, palindromic symmetry, symmetric-conjugate symmetry, and positive real-part stability conditions; Lie–Trotter, Strang, and third-order Bandrauk–Shen schemes; Banach-space telescopic local-to-global error bounds (`telescopic_error_eq`, `norm_globalError_le`, `exists_globalError_bound_of_hasClassicalOrderOn`) and negative-initial-time counterexample (`not_unshifted_globalError_bound_neg_initial`). |
| `Papers/arxiv_2401_04196/FourierModel.lean` | Periodic box $[-a, a]^d$, Gaussian initial profiles, Fourier modes and Euclidean Laplacian eigenfunction/orthogonality relations (`laplacian_fourierMode`, `integral_fourierMode_mul_neg`), exact subproblem A and B flows (`subproblemAFourierSol`, `subproblemBPotentialSol`), parabolic multiplier contractivity iff $\Re w \ge 0$ versus Schrödinger unitarity for $\Re w = 0$, unifying spatial operator $\alpha \Delta + \beta V$ (`unifyingSpatialOp`), exact confining ($\beta = -1$, `harmonicGaussianSol`) and inverted-harmonic ($\alpha = 1 = \beta$, `invertedHarmonicGaussianSol`) Gaussian solutions with finite-time blowup (`tendsto_invertedHarmonicGaussianSol_blowup`) and unbounded subproblem B amplification (`subproblemB_pos_beta_harmonic_gt_one_and_unbounded`), and quartic test potential (`quarticTestPotential`). |
| `Papers/arxiv_2401_04196/FourierDiscretization.lean` | Quartic double-well ground-state potential (`quarticDoubleWellPotential`, `quarticDoubleWellPotential_pos_of_rat`), shifted unit-$L^2$ Gaussian initial state (`testProblemInitialState`, `integral_sq_testProblemInitialState`), uniform periodic grid (`periodicGridPoint`), unitary discrete Fourier collocation basis (`fourierCollocationUnitary`, `fourierCollocationUnitary_mem_unitaryGroup`), real symmetric Fourier spectral collocation Laplace matrix (`fourierLaplaceMatrix`, `fourierLaplaceMatrix_eq_spectral`, `posSemidef_neg_fourierLaplaceMatrix`), and non-commuting negative-definite discretized operators (`testProblemMatrixA`, `testProblemMatrixB`, `eigenvalues_testProblemMatrixA_add_testProblemMatrixB_neg`, `testProblemMatrixA_mul_testProblemMatrixB_ne`). |
| `Papers/arxiv_2401_04196/SymmetricConjugate.lean` | Exact real-symmetric propagator $\mathcal{E}_h = \mathrm{e}^{h(A+B)}$ and complex matrix splitting propagator $\mathcal{S}_h$ (`SplittingScheme.matStepOp`); Cholesky-type $Q^* Q$ factorization, Hermitian symmetry, and strict positive definiteness of $\mathcal{S}_h$ for symmetric-conjugate schemes on real symmetric matrices (plus counterexample `exists_isSymmetric_not_isHermitian_matStepOp` for palindromic complex-symmetric schemes); matrix logarithm $\Omega_h = \log \mathcal{S}_h$, effective Hermitian generator $H_h = h^{-1}\Omega_h$, real-analyticity near $h = 0$, and even/odd parity asymptotics for $H_h^{(\mathbb{R}, \mathrm{sym})}$ and $H_h^{(\mathbb{R}, \mathrm{skew})}$. |
| `Papers/arxiv_2401_04196/SpectralSuperconvergence.lean` | Spectral power decompositions of $(\mathcal{E}_h)^k$ and $(\mathcal{S}_h)^k$; Weyl $\mathcal{O}(h^p)$ eigenvalue perturbation (`diagonal_eigenvalues_effectiveGenerator_sub_isBigO`); uniform multi-step spectral approximation over $[0, T]$; simple-spectrum Lagrange eigenprojector unitary perturbation $U_h = U_0 + \mathcal{O}(h^p)$ with $\mathrm{Im}(U_h) = \mathcal{O}(h^{p+1})$ for even $p$ (`exists_unitary_diag_perturbation_of_injective`); and finite-horizon imaginary-part superconvergence $\|\mathrm{Im}((\mathcal{S}_h)^k u_0)\| \le C h^{p+1} \|u_0\|$ (`exists_imPart_superconvergence_of_even`) vs. $\mathcal{O}(h^p)$ for odd $p$ (`exists_imPart_bound_of_odd`). |
| `Papers/arxiv_2401_04196/CompositionOrder.lean` | Classical nonstiff orders $p \in \{1, 2, 3, 4\}$ in complete normed $\mathbb{C}$-algebras for consistent schemes, Strang, Bandrauk–Shen, and triple-jump Strang compositions (`tripleJumpStrangScheme`); polynomial factorization of the fourth-order triple-jump obstruction (`tripleJumpOrderFourCoeff_factor`, `tripleJumpOrderFourCoeff_eq_zero_iff`); and counterexample `not_tripleJumpAlphasCounterexampleScheme_hasClassicalOrderOn`. |
| `Papers/arxiv_2401_04196/FourthOrderSchemes.lean` | Concrete fourth-order triple-jump schemes (`yoshidaRealScheme`, `yoshidaComplexSymmScheme`, `fourthOrderSymmConjScheme`), symmetry/positivity classifications, classical order four, and certified enclosures for their fifth-order principal error constants (`yoshidaRealGamma_err5_bounds`, `yoshidaComplexGamma_err5_bounds`, `fourthOrderSymmConjAlpha1_err5_bounds`). |
| `Papers/arxiv_2401_04196/MatrixFlowAdaptive.lean` | Matrix evolution initial-value problems and negative-time inverses; nonautonomous linear differential equation $\mathcal{S}'(t) = G(t)\mathcal{S}(t)$ (`hasDerivAt_matStepOp_nonautonomousGenerator`) and Banach `dexp` / adjoint-exponential relations $(\exp(\mathrm{ad}_{\Omega(t)}) - I)(\Omega'(t)) = \mathrm{ad}_{\Omega(t)}(G(t))$ (`nonautonomousGenerator_eq_banachDexpFactor`, `exp_ad_sub_one_deriv_eq_ad_nonautonomousGenerator`, `eventually_omegaOp_dexp_nonautonomousGenerator`); real-coefficient zero-imaginary-part preservation and general complex-coefficient $\mathcal{O}(h^p)$ imaginary-part bounds (`exists_imPart_bound_of_hasClassicalOrderOn`); and adaptive step-size selection (`adaptiveOptimalStep`) from $L^\infty$ and $L^2$ imaginary-part local error estimators. |
| `Papers/arxiv_2401_04196/DegenerateSpectrum.lean` | Four-stage third-order positive-real-part symmetric-conjugate scheme `orderThreeFourStageSCScheme` and $3 \times 3$ strictly negative-definite real symmetric matrices `(degenerateSpectrumMatA, degenerateSpectrumMatB)` proving that without simple spectrum of $A + B$, both $\mathrm{Im}(U_h) = \mathcal{O}(h^p)$ and $U_h = U_0 + \mathcal{O}(h^p)$ can fail (`not_exists_unitary_diag_imPart_isBigO_degenerateSpectrum`, `not_exists_unitary_diag_perturbation_degenerateSpectrum`). |
| `Papers/arxiv_2401_04196/GroundStateAsymptotics.lean` | Continuous imaginary-time ground-state eigenvector and Rayleigh-quotient convergence as $T \to +\infty$ (`tendsto_normalized_exactRealMatOp_groundState`, `tendsto_rayleighQuotient_exactRealMatOp_groundState`); uniform all-time ($k \in \mathbb{N}$) relative imaginary-part bounds of order $\mathcal{O}(h^p)$ and $\mathcal{O}(h^{p+1})$ (`exists_allTime_relImPart_bound`, `exists_allTime_relImPart_superconvergence_of_even`); and discrete long-time absolute and relative Rayleigh-quotient ground-state eigenvalue error bounds $\mathcal{O}(h^p + \mathrm{e}^{-\gamma k h})$ (`exists_longTime_rayleighQuotient_groundState_bound`, `exists_longTime_relRayleighQuotient_groundState_bound`). |
| `Papers/arxiv_2401_04196/GroundStateBenchmarks.lean` | Joint intended-domain benchmark theorems on $2 \times 2$ non-commuting negative-definite matrices (`fourthOrderSymmConjScheme_allTime_groundState_benchmark`, `bandraukShenScheme_allTime_relImPart_benchmark`), $3 \times 3$ matrices with degenerate excited spectrum (`fourthOrderSymmConjScheme_degenerateExcited_groundState_benchmark`), and the $M = 256$ Fourier spectral collocation quartic double-well PDE test problem (`fourthOrderSymmConjScheme_testProblem1_superconvergence`). |
