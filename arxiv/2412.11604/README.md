# The Hecke-Baxter Operators via Heisenberg Group Extensions (`arXiv:2412.11604v1`)

Lean 4 formalization of A. A. Gerasimov, D. R. Lebedev, and S. V. Oblezin,
*The Hecke-Baxter operators via Heisenberg group extensions* (`arXiv:2412.11604v1`, submitted
2024-12-16), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s and zero external megatheorems, inside `namespace Papers.arxiv_2412_11604`.

## Scope & Summary

- **Sections 2–4** (the `GL(ℓ+1, ℝ)` Hecke-Baxter kernel `Q_{s,c}`, Archimedean local `L`-factors,
  the `GL₁(ℝ)` convolution eigenfunction theorem and rank-one oscillator realization, the matrix
  Heisenberg Lie algebra `ℋ^{(ℓ+1)}`, the semidirect sum `𝔥𝔤𝔩_{ℓ+1}`, **Lemma 4.1**
  (eq. (4.6)), the matrix Schwartz realization and integrated
  `GL_{ℓ+1}(ℝ) × GL_{ℓ+1}(ℝ)` action, and **Theorem 4.1** (eqs. (4.22)–(4.23)))
  are formalized in full, with compiling counterexamples and repairs for the minor sign/exponent
  discrepancies at `main.tex:885, 1232–1233, 1243, 1265` (see `## Formalization Notes`).
- **Section 5** (symplectic lifting) contains irreparable obstructions in its literal two-sided
  formulation: the claimed two-sided Lie algebra `(𝔰𝔭_{2ℓ+2} ⊕ 𝔰𝔭_{2ℓ+2}) ⋊ ℋ^{(ℓ+1)}`
  (`main.tex:1361–1390`) fails the Jacobi identity, the Gaussian spherical vector acquires a
  nonzero diagonal metaplectic eigenvalue `∓ i(ℓ+1)` under `b^{L,R}_{ii} - c^{L,R}_{ii}`
  (`main.tex:1582–1607`), and the symplectic Whittaker equations of Definition 5.2 (eq. (5.23),
  `main.tex:1610–1636`) are algebraically inconsistent and fail analytically on `δ_I`.
  Every sound algebraic and analytic component of Section 5 is formalized — including the repaired
  single-sided extensions `𝔥𝔰𝔭^L_{2ℓ+2}` and `𝔥𝔰𝔭^R_{2ℓ+2}`, the Howe-dual pair
  `(𝔰𝔭_{2ℓ+2} ⊕ 𝔰𝔬_{ℓ+1}) ⋊ ℋ^{(ℓ+1)}`, the Weyl-ordered metaplectic oscillator homomorphisms and
  single-sided UEA factorizations for **Lemma 5.1** (eq. (5.8)), the two-sided compact unitary
  extension `(𝔲_{ℓ+1} ⊕ 𝔲_{ℓ+1}) ⋊ ℋ^{(ℓ+1)}_ℂ` and **Lemma 5.2** (eqs. (5.13)–(5.14)), and the
  `𝔥𝔰𝔭^L_{2ℓ+2}` Schwartz differential-operator representation — together with formal disproofs
  of the refuted Section 5 claims (listed below). The strictly dependent two-sided `ℋSp_{2ℓ+2}`
  matrix-element lifting formula eq. (5.25) (`main.tex:1642–1650`) is omitted.

## Refuted Key Results

All disproofs below are proved under standard Lean axioms in `Papers/arxiv_2412_11604/Errata.lean`
and detailed under `## Formalization Notes`:

- **Two-sided symplectic Heisenberg extension `(𝔰𝔭_{2ℓ+2} ⊕ 𝔰𝔭_{2ℓ+2}) ⋊ ℋ^{(ℓ+1)}`**
  (`main.tex:1361–1390`, `arXiv:2412.11604v1`) and literal two-sided **Lemma 5.1**
  (eq. (5.8), `main.tex:1417–1470`, `arXiv:2412.11604v1`): disproved by
  `Papers.arxiv_2412_11604.hsp_two_sided_jacobi_obstruction_aL_bR`,
  `Papers.arxiv_2412_11604.hsp_two_sided_jacobi_obstruction_bL_bR`,
  `Papers.arxiv_2412_11604.hsp_two_sided_no_lie_algebra`,
  `Papers.arxiv_2412_11604.sp_oscillator_unsymmetrized_commutator_counterexample`, and
  `Papers.arxiv_2412_11604.sp_right_oscillator_sign_counterexample` (standing-hypothesis
  non-vacuity witness for the repaired single-sided, Howe-dual, and compact unitary extensions:
  `Papers.arxiv_2412_11604.hsp_repaired_extensions_nonempty`; repaired single-sided UEA
  factorizations: `Papers.arxiv_2412_11604.hspLeftUEAFactorizationEquiv`,
  `Papers.arxiv_2412_11604.hspRightUEAFactorizationEquiv`).
  Downstream results not formalized (depend on refuted two-sided `𝔥𝔰𝔭_{2ℓ+2}` and
  Definitions 5.1–5.2): two-sided `ℋSp_{2ℓ+2}` matrix-element lifting formula
  eq. (5.25) (`main.tex:1642–1650`).
- **Gaussian spherical-vector vanishing in Definition 5.1**
  (eqs. (5.20), (5.22), `main.tex:1582–1607`, `arXiv:2412.11604v1`): disproved by
  `Papers.arxiv_2412_11604.sp_spherical_gaussian_metaplectic_shift` and
  `Papers.arxiv_2412_11604.sp_spherical_gaussian_right_metaplectic_shift`.
  Downstream results not formalized (depend on refuted Definition 5.1): two-sided `ℋSp_{2ℓ+2}`
  matrix-element lifting formula eq. (5.25) (`main.tex:1642–1650`).
- **Symplectic Whittaker covector equations in Definition 5.2**
  (eqs. (5.23)–(5.24), `main.tex:1610–1636`, `arXiv:2412.11604v1`): disproved by
  `Papers.arxiv_2412_11604.sp_whittaker_algebraic_inconsistency`,
  `Papers.arxiv_2412_11604.sp_whittaker_delta_counterexample`, and
  `Papers.arxiv_2412_11604.sp_whittaker_delta_counterexample_corrected`.
  Downstream results not formalized (depend on refuted Definition 5.2): two-sided `ℋSp_{2ℓ+2}`
  matrix-element lifting formula eq. (5.25) (`main.tex:1642–1650`).

## Formalization Notes

Every item below records a mathematical discrepancy confirmed in
`main.tex` (`arXiv:2412.11604v1`), backed by compiling
genuine-carrier counterexamples or structural disproofs in `Papers/arxiv_2412_11604/Errata.lean`
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with the
corresponding repaired statements where applicable.

### 1. Sign in the rank-one decoupling generator `H̃` (Section 3, `main.tex:885`, `arXiv:2412.11604v1`)

- **Compiled statement**: With `[X, Y] = C`, `[H, X] = X`, and `[H, Y] = -Y` (`main.tex:842, 850`),
  `main.tex:885` defines
  $$\tilde{H} = H - \frac{1}{2} C^{-1}(XY + YX)$$
  and claims $[\tilde{H}, X] = [\tilde{H}, Y] = 0$ (`main.tex:879`).
- **Discrepancy**: Because $[XY + YX, X] = -2 C X$, the minus sign doubles rather than cancels
  $[H, X] = X$, yielding $[\tilde{H}_{\mathrm{lit}}, X] = 2 X \neq 0$.
- **Formal counterexamples**:
  - `Papers.arxiv_2412_11604.gl1_oscillator_sign_counterexample_uea` (in the localized UEA
    `LocalizedHgl1UEA K` for any commutative ring `K` with `2` invertible).
  - `Papers.arxiv_2412_11604.gl1_oscillator_sign_counterexample` (on the paper's rank-one
    Schwartz space `𝓢(ℝ, ℂ)` for every `κ : ℝ` and `c > 0`).
- **Repair**: The commuting generator is $\tilde{H} = H + \frac{1}{2} C^{-1}(XY + YX)$, proved in
  `Papers.arxiv_2412_11604.hgl1HTilde_comm_X`, `Papers.arxiv_2412_11604.hgl1HTilde_comm_Y`
  (`UEAFactorization.lean`), and `Papers.arxiv_2412_11604.schwartzH1Tilde_eq_scalar`
  (`HeckeBaxter.lean`), and yielding the full rank-one UEA factorization equivalence
  `Papers.arxiv_2412_11604.hgl1UEAFactorizationEquiv` (`RankOneFactorization.lean`,
  eq. (3.12)).

### 2. Inverted argument and omitted Jacobian in `W_{γ,c}` (Section 4, `main.tex:1232–1233, 1243`, `arXiv:2412.11604v1`)

- **Compiled statement**:
  - Evaluating `(1231)` at $x = I$ (`main.tex:1232–1233`) prints
    $\exp(-\frac{1}{2c}\mathrm{Tr}[(g_1 g_2^{-1})^\top (g_1 g_2^{-1})])$ instead of
    $\exp(-\frac{1}{2c}\mathrm{Tr}[(g_1^{-1} g_2)^\top (g_1^{-1} g_2)])$.
  - Both `(1231)–(1233)` and `(1243)` omit the unitary Jacobian factor
    $|\det(g_1^{-1} g_2)|^{(\ell+1)/2}$ (resp. $|\det g|^{(\ell+1)/2}$) produced by integrating
    the $\pm\frac{\ell+1}{2}\delta_{ij}$ shift in `(1106)` and `(1110)`, although this factor is
    restored in the proof of Theorem 4.1 at `main.tex:1300`.
- **Formal counterexamples**:
  - `Papers.arxiv_2412_11604.matrixElement_exponent_inversion_counterexample` (for $\ell = 0$,
    $g_1 = 1$, $g_2 = 2 \cdot I$, $c = 1$: $e^{-2} \neq e^{-1/8}$).
  - `Papers.arxiv_2412_11604.matrixElement_missing_jacobian_counterexample` (for $\ell = 0$,
    $\Phi \equiv 1$, $c = 1$, $g = 2 \cdot I$: $\sqrt{2}\,e^{-2} \neq e^{-2}$).
- **Repair**: `Papers.arxiv_2412_11604.hglMatrixElement_eval` and
  `Papers.arxiv_2412_11604.hglMatrixElement_one_left` (`MatrixElement.lean`) evaluate
  `W_{Φ,c}(g₁, g₂)` with argument `g₁⁻¹ g₂` and Jacobian `|det(g₁⁻¹ g₂)|^{(ℓ+1)/2}`.

### 3. Exponent `s + s/2` in Theorem 4.1 (Section 4, eq. (4.23), `main.tex:1265`, `arXiv:2412.11604v1`)

- **Compiled statement**: Equation (4.23) (`main.tex:1265`) inside Theorem 4.1 (eqs. (4.22)–(4.23))
  prints $Q_{s,c}(g) = |\det(g)|^{s + s/2} e^{-\frac{1}{2c}\mathrm{Tr}(g^\top g)}$, whereas
  the definition of $Q_{s,c}$ in eq. (2.16) (`main.tex:703`) and the theorem's own proof at
  `main.tex:1300` have exponent $s + \ell/2$ (giving $i\kappa + (\ell+1)/2$ at $s = i\kappa + 1/2$).
- **Formal counterexample**:
  `Papers.arxiv_2412_11604.theorem_ubo12_exponent_typo_counterexample` (for $\ell = 0$,
  $\kappa = 0$, $s = 1/2$, $c = 1$, $g = 2 \cdot I$: $2^{1/2} \neq 2^{3/4}$).
- **Repair**: Theorem 4.1 is proved with the paper's defining kernel (eq. (2.16), exponent $s + \ell/2$)
  in `Papers.arxiv_2412_11604.theorem_ubo12_heckeBaxter_eq_matrixElement` (`MatrixElement.lean`).

### 4. Non-existence of the two-sided semidirect sum `(𝔰𝔭_{2ℓ+2} ⊕ 𝔰𝔭_{2ℓ+2}) ⋊ ℋ^{(ℓ+1)}` (Section 5, `main.tex:1361–1390`, Lemma 5.1, `main.tex:1417–1470`, `arXiv:2412.11604v1`)

- **Compiled statement**: `main.tex:1361–1390` defines a semidirect sum Lie algebra
  $\mathfrak{hsp}_{2\ell+2} = (\mathfrak{sp}_{2\ell+2} \oplus \mathfrak{sp}_{2\ell+2}) \ltimes
  \mathcal{H}^{(\ell+1)}$ combining the commutation relations eqs. (5.2), (4.2), (4.4), (4.5),
  (5.3), and (5.4), and asserts that the
  left and right copies of $\mathfrak{sp}_{2\ell+2}$ commute while acting on $\mathcal{H}^{(\ell+1)}$.
  Lemma 5.1 (eq. (5.8), `main.tex:1417–1470`) states a UEA Ore-localization
  factorization and representation correspondence for this two-sided Lie algebra.
- **Discrepancy**: The left and right symplectic derivations on $\mathcal{H}^{(\ell+1)}$ do not
  commute, so the Jacobi identity fails in every rank $\ell \ge 0$ (`n = ℓ + 1 ≥ 1`). Specifically,
  from $[a^L_{00}, b^R_{00}] = 0$, $[a^L_{00}, X_{00}] = -X_{00}$, $[a^L_{00}, Y_{00}] = Y_{00}$,
  $[b^R_{00}, X_{00}] = 0$, and $[b^R_{00}, Y_{00}] = -2 X_{00}$, the Jacobi identity for
  $(a^L_{00}, b^R_{00}, Y_{00})$ forces $4 X_{00} = 0$ (hence $X_{00} = 0$ over $\mathbb{R}$ or
  $\mathbb{C}$). Likewise, as derivations on `MatrixHeisenberg R n`,
  $[a^L_{00}, b^R_{00}](Y_{00}) = 4 X_{00} \neq 0$ and
  $[b^L_{00}, b^R_{00}](Y_{00}) = -4 Y_{00} \neq 0$.
- **Formal disproofs and non-vacuity witness**:
  - `Papers.arxiv_2412_11604.hsp_two_sided_jacobi_obstruction_aL_bR`
  - `Papers.arxiv_2412_11604.hsp_two_sided_jacobi_obstruction_bL_bR`
  - `Papers.arxiv_2412_11604.hsp_two_sided_no_lie_algebra` (representation-independent Jacobi
    disproof valid in any `R`-Lie algebra)
  - `Papers.arxiv_2412_11604.hsp_repaired_extensions_nonempty` (non-vacuity witness for the
    repaired extensions below)
- **Repaired extensions and downstream scope**: Each single-sided extension
  $\mathfrak{hsp}^L_{2n} = \mathfrak{sp}_{2n} \ltimes \mathcal{H}^{(n)}$ and
  $\mathfrak{hsp}^R_{2n} = \mathfrak{sp}_{2n} \ltimes \mathcal{H}^{(n)}$, the Howe-dual pair
  $(\mathfrak{sp}_{2n} \oplus \mathfrak{so}_n) \ltimes \mathcal{H}^{(n)}$, and the two-sided
  compact unitary extension $(\mathfrak{u}_n \oplus \mathfrak{u}_n) \ltimes \mathcal{H}^{(n)}_\mathbb{C}$
  are genuine Lie algebras (`SymplecticExtension.lean`, `SymplecticSpherical.lean`), and the UEA
  factorization of Lemma 5.1 holds for both single-sided extensions (`SymplecticFactorization.lean`).
  The strictly dependent two-sided $\mathcal{H}Sp_{2\ell+2}$ matrix-element lifting formula
  eq. (5.25) (`main.tex:1642–1650`) is not formalized.

### 5. Omitted Weyl-ordering shift and right-action signs in Lemma 5.1 proof (Section 5, `main.tex:1448–1460`, `arXiv:2412.11604v1`)

- **Compiled statement**: The proof of Lemma 5.1 (`main.tex:1448–1460`) identifies
  $\hat{a}^{L,R}_{ij}$ with the unshifted $\hat{e}^{L,R}_{ij}$ from `(1063)–(1067)` and defines
  $\hat{b}^R_{ij} = b^R_{ij} - C^{-1} \sum_k X_{ki} X_{kj}$ and
  $\hat{c}^R_{ij} = c^R_{ij} + C^{-1} \sum_k Y_{ki} Y_{kj}$.
- **Discrepancy**:
  1. Without the Weyl-ordering shift $\pm \frac{\ell+1}{2} \delta_{ij}$ in $\hat{a}^{L,R}_{ij}$,
     the commutator $[\hat{b}^L_{00}, \hat{c}^L_{00}]$ equals $4 \hat{a}^L_{\mathrm{lit},00} + 2$
     rather than $4 \hat{a}^L_{\mathrm{lit},00}$.
  2. With `[b^R_{00}, Y_{00}] = -2 X_{00}` (`main.tex:1379`), the minus sign in
     $\hat{b}^R_{\mathrm{lit},00} = b^R_{00} - C^{-1} X_{00}^2$ gives
     $[\hat{b}^R_{\mathrm{lit},00}, Y_{00}] = -4 X_{00} \neq 0$ (and analogously for $\hat{c}^R$).
- **Formal counterexamples**:
  - `Papers.arxiv_2412_11604.sp_oscillator_unsymmetrized_commutator_identity`
  - `Papers.arxiv_2412_11604.sp_oscillator_unsymmetrized_commutator_counterexample`
  - `Papers.arxiv_2412_11604.sp_right_oscillator_sign_counterexample`
- **Repair**: The Weyl-ordered metaplectic oscillator homomorphisms (`spLeftOscillatorLieHom`,
  `spRightOscillatorLieHom` in `SymplecticOscillator.lean`) and single-sided UEA factorizations
  (`hspLeftUEAFactorizationEquiv`, `hspRightUEAFactorizationEquiv` in `SymplecticFactorization.lean`)
  include the exact $\pm \frac{n}{2} \delta_{ij}$ shift and corrected right-action signs.

### 6. Signs and repeated-index typo in right symplectic differential operators (Section 5, `main.tex:1489–1497`, `arXiv:2412.11604v1`)

- **Compiled statement**: `main.tex:1489–1497` defines
  $b^R_{ij} = \frac{i}{c}\sum_k x_{ki} x_{kj}$ and
  $c^R_{ij} = i c \sum_k \frac{\partial^2}{\partial x_{ki}\partial x_{ki}}$ (note the typo
  $x_{ki}, x_{ki}$ for $x_{ki}, x_{kj}$).
- **Discrepancy**: With $X_{kl} = i x_{kl}$ and $Y_{kl} = -c \partial_{kl}$ (`main.tex:1101–1102`),
  the literal $b^R_{00} = \frac{i}{c} x_{00}^2$ satisfies $[b^R_{00}, Y_{00}] = +2 X_{00}$ instead
  of $-2 X_{00}$ required by `(1379)`.
- **Formal counterexample**:
  `Papers.arxiv_2412_11604.sp_right_schwartz_sign_counterexample` (proving both the failure of
  `schwartzMatBR` and the exact bracket of the sign-corrected `schwartzMatBRCorrected`).

### 7. Metaplectic zero-point shift on the Gaussian spherical vector (Section 5, Definition 5.1, `main.tex:1582–1607`, `arXiv:2412.11604v1`)

- **Compiled statement**: Definition 5.1 (eq. (5.20), `main.tex:1582–1588`) defines the spherical vector
  $\phi$ by $\pi_{\gamma_L, \gamma_R, c}(\mathfrak{k}) \cdot \phi = 0$, and `main.tex:1598–1607`
  asserts that $\phi(x) = \varphi_{\gamma_L} \otimes \varphi_{\gamma_R} \otimes
  e^{-\frac{1}{2c}\mathrm{Tr}(x^\top x)}$ (eq. (5.22)) solves this equation.
- **Discrepancy**: On the matrix Schwartz factor `matrixGaussian n c hc`, the off-diagonal
  generators $b^{L,R}_{ij} - c^{L,R}_{ij}$ ($i \neq j$) do annihilate $\phi$, but the diagonal
  generators act by a nonzero metaplectic zero-point eigenvalue:
  $$(b^L_{ii} - c^L_{ii}) \phi = -i n\,\phi \neq 0, \qquad
    (b^R_{ii} - c^R_{ii}) \phi = +i n\,\phi \neq 0 \qquad (n = \ell + 1 \ge 1).$$
- **Formal disproofs**:
  - `Papers.arxiv_2412_11604.sp_spherical_gaussian_metaplectic_shift`
  - `Papers.arxiv_2412_11604.sp_spherical_gaussian_right_metaplectic_shift`
  (backed by the full matrix computations `schwartzMatBL_sub_CL_matrixGaussian` and
  `schwartzMatBR_sub_CR_matrixGaussian` in `SymplecticSchwartz.lean`).

### 8. Algebraic inconsistency and analytic failure of the symplectic Whittaker equations (Section 5, Definition 5.2, `main.tex:1610–1636`, `arXiv:2412.11604v1`)

- **Compiled statement**: Definition 5.2 (eq. (5.23), `main.tex:1610–1621`) defines the Whittaker
  covector $\psi$ by $\pi^\vee(X_{ij})\psi = i\delta_{ij}\psi$ and
  $\pi^\vee(a^L_{ij} + a^R_{ij})\psi = \pi^\vee(b^L_{ij} - c^R_{ij})\psi =
  \pi^\vee(b^R_{ij} - c^L_{ij})\psi = 0$, and `main.tex:1622–1636` claims these relations are
  consistent by `(1370)–(1382)` and solved by $\psi(x) = \mathrm{Id}_{\mathrm{End}(\mathcal{V}_\gamma)}
  \otimes \prod_{i,j} \delta(x_{ij} - \delta_{ij})$ (eq. (5.24)).
- **Discrepancy**:
  1. **Algebraic inconsistency**: From `[b^L_{00}, X_{00}] = 2 Y_{00}` (`main.tex:1372`),
     `[c^R_{00}, X_{00}] = -2 Y_{00}` (`main.tex:1381`), and `[X_{00}, Y_{00}] = C`
     (`main.tex:1389`), any simultaneous solution of $X_{00}\psi = \mu \psi$ and
     $(b^L_{00} - c^R_{00})\psi = 0$ satisfies $4 Y_{00}\psi = 0$ and $4 C \psi = 0$, forcing
     $\psi = 0$ whenever $C$ acts invertibly over $\mathbb{C}$.
  2. **Analytic failure on $\delta_I$**: While $\langle \delta_I, (b^R_{ij} - c^L_{ij}) f\rangle = 0$
     holds identically (`matrixWhittakerDist_BR_sub_CL` in `SymplecticSchwartz.lean`), the
     second-order differential operator $b^L_{ij} - c^R_{ij}$ does not annihilate $\delta_I$ (for
     either the literal or sign-corrected $c^R$).
- **Formal disproofs**:
  - `Papers.arxiv_2412_11604.sp_whittaker_algebraic_inconsistency` (representation-independent
    disproof in any `R`-module)
  - `Papers.arxiv_2412_11604.sp_whittaker_delta_counterexample` (literal `schwartzMatCR` in
    rank $n = 2$: $\langle \delta_I, (b^L_{01} - c^R_{01}) f\rangle = i c\,\phi(I) \neq 0$)
  - `Papers.arxiv_2412_11604.sp_whittaker_delta_counterexample_corrected` (sign-corrected
    `schwartzMatCRCorrected` even in rank $n = 1$:
    $\langle \delta_I, (b^L_{00} - c^R_{00,\mathrm{corr}}) g\rangle = -\frac{i c}{2} e^{-1/4} \neq 0$)

## Module Map

- `Papers/arxiv_2412_11604.lean`: Top-level umbrella re-exporting all modules below.
- `Papers/arxiv_2412_11604/HeckeBaxter.lean`: Sections 2–3 — `O(ℓ+1)`-biinvariant Hecke-Baxter
  kernel `heckeBaxterKernel`, Archimedean local `L`-factors `archimedeanLFactor` and
  `normalizedArchimedeanLFactor`, `GL₁(ℝ)` convolution eigenfunction proof
  `gl1_heckeBaxter_convolution_eq`, and rank-one Schwartz realization reproducing `Q_{1/2+iκ,c}`
  (`gl1WhittakerMatrixElement_eq_heckeBaxterKernel`).
- `Papers/arxiv_2412_11604/HeisenbergExtension.lean`: Sections 3–4 — matrix symplectic form
  `matrixSymplecticForm`, matrix Heisenberg Lie algebra `MatrixHeisenberg`, semidirect sums
  `HglLieAlgebra` and `Hgl1LieAlgebra`, spherical `𝔰𝔬_n` relations, and central Ore localizations
  `LocalizedHeisUEA`, `LocalizedHglUEA`, `LocalizedHgl1UEA`.
- `Papers/arxiv_2412_11604/OscillatorCommutators.lean`: Section 4 — quadratic Heisenberg oscillator
  commutator identities in `LocalizedHglUEA`.
- `Papers/arxiv_2412_11604/UEAFactorization.lean`: Section 4 — **Lemma 4.1** (eq. (4.6))
  UEA Ore-localization isomorphism `hglUEAFactorizationEquiv`, representation
  correspondence (`hglTensorRep`, `hglDecomposeRep`), and repaired rank-one decoupling generator
  `hgl1HTilde`.
- `Papers/arxiv_2412_11604/RankOneFactorization.lean`: Section 3 — rank-one UEA Ore-localization
  factorization equivalence `hgl1UEAFactorizationEquiv` (eq. (3.12)) and induced
  representation correspondence (`hgl1TensorRep`, `hgl1DecomposeRep`).
- `Papers/arxiv_2412_11604/MatrixElement.lean`: Section 4 — matrix Schwartz realization of
  `𝔥𝔤𝔩_{ℓ+1}` on `𝓢(Mat_{ℓ+1}(ℝ), ℂ)`, Gaussian spherical vector `matrixGaussian`, Dirac-delta
  Whittaker distribution `matrixWhittakerDist`, integrated `GL_{ℓ+1}(ℝ) × GL_{ℓ+1}(ℝ)` action
  `matrixGroupAction`, and **Theorem 4.1** (eqs. (4.22)–(4.23),
  `theorem_ubo12_heckeBaxter_eq_matrixElement`).
- `Papers/arxiv_2412_11604/SymplecticExtension.lean`: Section 5 — symplectic Lie algebra
  generators `spA`, `spB`, `spC` in `LieAlgebra.Symplectic.sp`, embedding `glToSpLieHom`,
  single-sided extensions `HspLeftLieAlgebra` and `HspRightLieAlgebra`, Howe-dual extension
  `HspSoLieAlgebra`, and central Ore localizations.
- `Papers/arxiv_2412_11604/SymplecticOscillator.lean`: Section 5 — left and right Weyl-ordered
  metaplectic oscillator homomorphisms `spLeftOscillatorLieHom` and `spRightOscillatorLieHom`.
- `Papers/arxiv_2412_11604/SymplecticFactorization.lean`: Section 5 — repaired single-sided
  **Lemma 5.1** (eq. (5.8)) UEA factorization equivalences `hspLeftUEAFactorizationEquiv` and
  `hspRightUEAFactorizationEquiv` and induced representation correspondences.
- `Papers/arxiv_2412_11604/SymplecticSpherical.lean`: Section 5 — unitary realification
  `uToSpLieHom : 𝔲_n →ₗ⁅ℝ⁆ 𝔰𝔭_{2n}(ℝ)`, two-sided compact unitary extension `HuLieAlgebra`,
  **Lemma 5.2** (eqs. (5.13)–(5.14), `splemSphericalSubalgebraEquiv`, `splemLeftSubalgebraEquiv`,
  `splemRightSubalgebraEquiv`), and spherical intersection
  `mem_sphericalSubalgebraHspLeft_inf_hglLeft_iff`.
- `Papers/arxiv_2412_11604/SymplecticSchwartz.lean`: Section 5 — quadratic symplectic differential
  operators on `𝓢(Mat_n(ℝ), ℂ)`, genuine `ℝ`-Lie algebra representation `schwartzHspLeftRep`,
  exact Gaussian metaplectic eigenvalues (`schwartzMatBL_sub_CL_matrixGaussian`,
  `schwartzMatBR_sub_CR_matrixGaussian`), and Whittaker quadratic identity
  `matrixWhittakerDist_BR_sub_CL`.
- `Papers/arxiv_2412_11604/Errata.lean`: Compiling genuine-carrier counterexamples, structural
  disproofs, and non-vacuity witnesses for all discrepancies documented under
  `## Formalization Notes`.

## Source & Attribution

- **Title**: *The Hecke-Baxter operators via Heisenberg group extensions*
- **Author(s)**: A. A. Gerasimov, D. R. Lebedev, S. V. Oblezin
- **Copyright**: Copyright © 2024 A. A. Gerasimov, D. R. Lebedev, S. V. Oblezin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.11604 (`arXiv:2412.11604v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
