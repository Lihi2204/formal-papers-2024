# Formalization of *Flows in the Space of Interacting Chiral Boson Theories* (`arXiv:2403.18242v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Stephen Ebert, Christian Ferko,
Cian Luke Martin, and Gabriele Tartaglino-Mazzucchelli, *Flows in the Space of Interacting Chiral
Boson Theories* (`arXiv:2403.18242v3`; *Phys. Rev. D* 110 (2024), 046005). All declarations live
inside `namespace Papers.arxiv_2403_18242` and all proofs depend strictly on standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

## Formalization Notes

Verified mathematical discrepancies found in the compiled source `v3.tex` of Stephen Ebert,
Christian Ferko, Cian Luke Martin, and Gabriele Tartaglino-Mazzucchelli, *Flows in the Space of
Interacting Chiral Boson Theories* (`arXiv:2403.18242v3`). Each entry below is backed by a
compiling counterexample on genuine domain carriers in
`Papers/arxiv_2403_18242/ErrataCounterexamples.lean` (or the corresponding section module)
alongside the amended theorem proved under standard Lean axioms.

### 1. Sign of $\partial_\gamma V$ in the root-$T\overbar{T}$ flow equations

- **Location in `arXiv:2403.18242v3`**: Section 2.1, Eq. (`two_nice_flows`, `v3.tex:656`) and
  Section 2.2, Eq. (`root_TT_flow_V`, `v3.tex:827`), compared with Section 1, Eq.
  (`root_TT_flow`, `v3.tex:355`), Eq. (`scalar_modified_nambu_goto`, `v3.tex:650`), and
  Eq. (`general_solution_root_TT`, `v3.tex:833`).
- **Note**: Equations (`two_nice_flows`) and (`root_TT_flow_V`) write
  $\partial_\gamma V = -\mathcal{R}$, whereas the closed-form solutions (`scalar_modified_nambu_goto`)
  and (`general_solution_root_TT`) carry $+\sinh(\gamma)\sqrt{S^2 - P^2}$, which satisfies
  $\partial_\gamma V = +\mathcal{R}$ (matching Eq. (`root_TT_flow`) in the Introduction) whenever
  $\sinh(\gamma) S + \cosh(\gamma)\sqrt{S^2 - P^2} \ge 0$ and $\partial_S V_0 \ge 0$.
- **Counterexample**: `erratum_rootTT_flow_sign_modMax` and `erratum_rootTT_flow_sign_general` in
  `Papers/arxiv_2403_18242/ErrataCounterexamples.lean` evaluate at $(\gamma, \lambda, S, P) = (1, 0, 2, 1)$
  and show $\mathcal{R} > 0$ and $\partial_\gamma V = +\mathcal{R} \neq -\mathcal{R}$.
- **Formalization**: `modMaxBornInfeldV_hasDerivAt_gamma` (`ClassicalLorentz.lean`) and
  `rootTTFlowV_hasDerivAt_gamma` (`StressTensorAndSelfDuality.lean`) prove $\partial_\gamma V = +\mathcal{R}$.

### 2. Factor-of-$4$ normalization in Euclidean vielbein-coupled Chern-Simons invariants

- **Location in `arXiv:2403.18242v3`**: Section 3.3, Eq. (`v3.tex:1543`–`1544`), compared with
  Section 3.1, Eq. (`v3.tex:1029`) and flat Euclidean vielbeins Eq. (`euclidean_flat`, `v3.tex:1524`–`1525`).
- **Note**: At $E^+_w = E^-_{\overbar{w}} = 1/\sqrt{2}$ and $E^+_{\overbar{w}} = E^-_w = 0$,
  the denominator $D(E) = E^+_w E^-_{\overbar{w}} + E^-_w E^+_{\overbar{w}} + E^+_w E^-_w + E^+_{\overbar{w}} E^-_{\overbar{w}}$
  equals $1/2$. Consequently, the printed prefactor $\frac{1}{4 D(E)}$ in Eq. (`v3.tex:1543`)
  evaluates to $1/2$, giving $S_{\text{printed}} = \frac{1}{2}(k^{ij} A_{iw} A_{j\overbar{w}} + \cdots)$,
  whereas Eq. (`v3.tex:1029`) with $g^{w\overbar{w}} = g^{\overbar{w}w} = 2$ gives
  $S = 2(k^{ij} A_{iw} A_{j\overbar{w}} + \cdots)$ — a factor of $4$ larger.
- **Counterexample**: `erratum_cs_eucl_vielbein_norm` in
  `Papers/arxiv_2403_18242/ErrataCounterexamples.lean` verifies $S_{\text{flat}} = 2 \neq 1/2 = S_{\text{printed}}$
  for $N = \overbar{N} = 1$, $k = \overbar{k} = 1$, $A_w = A_{\overbar{w}} = 1$,
  $\overbar{A}_w = \overbar{A}_{\overbar{w}} = 0$.
- **Formalization**: `csVielbeinS` and `csVielbeinP` in `ChernSimonsDeformations.lean` use $1/D(E)$,
  reducing to Eq. (`v3.tex:1029`) at flat space and reproducing Eqs. (`v3.tex:1558`–`1568`).

### 3. Quadratic background expansion $\mathcal{Q}_2$ and $P_{\mu\nu}^{ij}$

- **Location in `arXiv:2403.18242v3`**: Section 5.1, Eqs. (`v3.tex:2213`) and
  (`P_tensor`, `v3.tex:2236`–`2239`).
- **Note**: Expanding $\sqrt{2 P^2 - S^2} = \sqrt{A + L_{\text{lin}} + 2\mathcal{Q}_1 + O(Q^3)}$
  to second order in $Q$ requires $\mathcal{Q}_2 = L_{\text{lin}}^2 / 4$, where
  $L_{\text{lin}} = -4 S_C (C\cdot Q) + 8 (C^3 \cdot Q)$, yielding
  $\mathcal{Q}_2^{\mathrm{corr}} = 4 S_C^2 (C\cdot Q)^2 - 16 S_C (C\cdot Q)(C^3\cdot Q) + 16 (C^3\cdot Q)^2$.
  Equation (`v3.tex:2213`) omits the factor $2$ on the middle cross term, printing $(4, -8, 16)$.
  Equation (`P_tensor`, `v3.tex:2236`–`2239`) inherits $(4, -8, 16)$ and additionally places an
  extraneous overall minus sign in front of the bracketed expression, negating the $\sinh(\gamma)$
  term in $\mathcal{L}_Q$.
- **Counterexample**: `quadFormQ2_paper_counterexample` (`BackgroundFieldExpansion.lean`) and
  `erratum_background_Q2_and_P_tensor` (`ErrataCounterexamples.lean`) exhibit an $N = 2$
  non-degenerate background with $2 P_C^2 - S_C^2 = 25 > 0$ where
  $\mathcal{Q}_2^{\mathrm{corr}} = 2500 \neq 3724$ and the printed $P_{\mu\nu}^{ij}$ disagrees
  with $\frac{1}{2}\left.\frac{\mathrm{d}^2}{\mathrm{d}\varepsilon^2}\right|_{\varepsilon=0}
  \mathcal{L}(C + \varepsilon Q)$.
- **Formalization**: `quadFormQ2Corr`, `bgTensorPCorr`, and `hasDerivAt_modifiedScalarLagrangian_second`
  in `BackgroundFieldExpansion.lean`.

### 4. One-loop $2$-vertex $1/\epsilon$ pole coefficient and $\Gamma(-1 - \epsilon)$ constant term

- **Location in `arXiv:2403.18242v3`**: Section 5.2, Eq. (`divergent_final_body`, `v3.tex:2401`)
  and Appendix B.1, Eqs. (`v3.tex:2912`–`2914`), (`first_anselmi`, `v3.tex:2938`),
  (`v3.tex:2951`–`2952`), (`v3.tex:2991`), and (`two_vertex`, `v3.tex:2996`–`2998`).
- **Note**:
  1. In Eq. (`v3.tex:2914`), $(x^2 - x) = -x(1 - x)$ from Eq. (`v3.tex:2912`) is rewritten
     with the opposite sign as $+x(1 - x)$, and in Eqs. (`v3.tex:2951`–`2952`) the factor
     $(-1)^{\alpha + \beta} = (-1)^{2+1} = -1$ from Eq. (`first_anselmi`, `v3.tex:2938`) is
     omitted for the $\beta = 1$ ($\ell^2$) terms. The two sign discrepancies cancel on the four-term
     middle bracket (leaving $+2$ intact), but leave the opposite sign on the
     $(g^{\mu\rho} q^\nu q^\tau + g^{\nu\tau} q^\mu q^\rho)$ bracket: its exact $1/\epsilon$ pole
     coefficient is $-4$ rather than $+4$. The printed $(+1, +2, +4)$ tensor also violates the
     scaleless trace identity $g_{\mu\rho} \mathcal{I}_2^{\mu\nu\rho\tau} = 0$.
  2. In Eq. (`v3.tex:2991`), the $O(1)$ constant in the Laurent expansion of
     $\Gamma(-1 - \epsilon)$ as $\epsilon \to 0$ is printed as $-\gamma_{\mathrm{EM}} + 1$,
     whereas $\Gamma(-1 - \epsilon) = \frac{\Gamma(1 - \epsilon)}{\epsilon(1 + \epsilon)} =
     \frac{1}{\epsilon} + (\gamma_{\mathrm{EM}} - 1) + O(\epsilon)$.
- **Counterexample**: `erratum_I2_pole_coeff_and_trace` and `erratum_gamma_neg_one_constant_term`
  in `Papers/arxiv_2403_18242/ErrataCounterexamples.lean` verify at $D = 2$, $g = \delta$,
  $q = (1, 0)$ that the true $(0, 0, 0, 0)$ residue tensor evaluates to $3$ (with vanishing
  $\mu = \rho$ trace), whereas the printed tensor gives $19 \neq 3$ (with trace $24 \neq 0$), and
  prove $\gamma_{\mathrm{EM}} - 1 \neq -\gamma_{\mathrm{EM}} + 1$.
- **Formalization**: `I2_dimReg_eq_closed_form`, `I2_dimReg_trace_mu_rho_eq_zero`,
  `tendsto_mul_I2_dimReg`, and `tendsto_Gamma_neg_one_sub_sub_inv` in `FeynmanDimReg.lean`.

### 5. Sign discrepancies in $n$-vertex shift vector $f^\mu(x, q, a)$ and $L_{m, 2}$ Feynman denominator

- **Location in `arXiv:2403.18242v3`**: Appendix B.2, Eqs. (`loop_momentum_shift`, `v3.tex:3067`),
  (`v3.tex:3093`), and (`cursed_defn`, `v3.tex:3104`–`3105`), and Appendix B.3, Eqs.
  (`v3.tex:3196`–`3198`) and (`v3.tex:3204`).
- **Note**:
  1. Following the loop-momentum shift Eq. (`loop_momentum_shift`, `v3.tex:3067`), the vertex
     expansion Eq. (`v3.tex:3093`) contains $-\sum_{i=0}^{n-1}\sum_{j=0}^{i} x_i q_j^\mu +
     \sum_{j=0}^{k-1} q_j^\mu$, whereas Eq. (`cursed_defn`, `v3.tex:3104`–`3105`) drops the minus
     sign on the first sum.
  2. In Eqs. (`v3.tex:3197`–`3198`), expanding $(1 - x)\ell_m^2 + x(\ell_m - \ell_{m-1})^2$
     produces $\ell_m^2 + x(-2\ell_m\cdot\ell_{m-1} + \ell_{m-1}^2) = (\ell_m - x\ell_{m-1})^2 +
     x(1 - x)\ell_{m-1}^2$, whereas the printed lines flip the signs inside the parenthesis to
     $2\ell_m\cdot\ell_{m-1} - \ell_{m-1}^2$ and $(\ell_m + x\ell_{m-1})^2$.
- **Counterexample**: `erratum_n_vertex_shift_sign` and `erratum_Lm2_denom_signs` in
  `Papers/arxiv_2403_18242/ErrataCounterexamples.lean`.
- **Formalization**: `shiftVecCorr`, `shiftVecCorr_eq_shifted_momentum`, and `feynman_denom_Lm2` in
  `FeynmanDimReg.lean`.

### 6. Overall minus sign in twist-operator transpose / barred-unbarred exchange

- **Location in `arXiv:2403.18242v3`**: Section 3.2, prose following Eq. (`linear_projectors`,
  `v3.tex:1371`–`1377`).
- **Note**: The text states that $\mathcal{T}^{(i)}$ is obtained from $\overbar{\mathcal{T}}^{(\overline{i})}$
  by transposing in Lorentz indices and exchanging barred and unbarred quantities (sending
  $P \to -P$ and $f_P \to -f_P$), omitting the overall minus sign. Since the diagonal entries of
  $\overbar{\mathcal{T}}$ are $+i$ while those of $\mathcal{T}$ are $-i$ (matching the linear limit
  $\mathcal{T} = -\overbar{\mathcal{T}}$ noted at `v3.tex:1389`), the exact identity on the regular
  locus is $(\overbar{\mathcal{T}}_{\text{swapped}})^\top = -\mathcal{T}$.
- **Counterexample**: `erratum_twistOp_transpose_sign` in
  `Papers/arxiv_2403_18242/ErrataCounterexamples.lean`.
- **Formalization**: `twistOp_transpose_bar_swap` in `ChernSimonsBoundary.lean`.

### 7. Factor of $2$ and index order in the trivalent vertex $g_{ij}(p, q)$

- **Location in `arXiv:2403.18242v3`**: Section 5.1, Eq. (`vertex_value`, `v3.tex:2271`–`2276`) and
  Eq. (`uncontracted_vertex_factor`, `v3.tex:2280`–`2283`).
- **Note**: Substituting $r^\mu = -p^\mu - q^\mu$ into the four-term vertex expansion (`v3.tex:2272`–`2273`)
  cancels the $q^\mu q^\nu$ and $p^\mu p^\nu$ terms and yields
  $g_{ij}(p, q) = -i\sinh(\gamma) P_{\mu\nu}^{mn}(\delta^{mj}\delta^{ni} p^\mu q^\nu + \delta^{mi}\delta^{nj} q^\mu p^\nu)$
  without an overall factor of $2$; line (`v3.tex:2274`) prints an extraneous factor of $2$ in front
  of the two-term sum. Applying $P_{\mu\nu}^{ij} = P_{\nu\mu}^{ji}$ then combines the two equal
  terms into $-2 i \sinh(\gamma) P_{\mu\nu}^{ji} p^\mu q^\nu = -2 i \sinh(\gamma) P_{\mu\nu}^{ij} q^\mu p^\nu$,
  whereas (`v3.tex:2275`) and (`v3.tex:2282`) swap the flavor indices $(i, j)$ (or momenta $(p, q)$)
  and print $-2 i \sinh(\gamma) P_{\mu\nu}^{ij} p^\mu q^\nu$ /
  $-2 i \sinh(\gamma) \delta^m_i \delta^n_j p^\mu q^\nu$.
- **Counterexample**: `erratum_vertex_value_factor_and_index` in
  `Papers/arxiv_2403_18242/ErrataCounterexamples.lean` evaluates on the paper's symmetric tensor
  `bgTensorPCorr C` ($N = 2$, $D = 2$, $\gamma = 1$, $C_0 = (1, 0)$, $C_1 = (0, 2)$,
  $p = (1, 0)$, $q = (0, 1)$, $r = -p - q$, $i = 0$, $j = 1$), where `vertexGRaw` and `vertexG`
  both equal $-\frac{4}{5} i \sinh(1) \neq 0$, whereas the double-counted line (`v3.tex:2274`)
  evaluates to $-\frac{8}{5} i \sinh(1)$ and the index-swapped line (`v3.tex:2275`, `2282`)
  evaluates to $0$.
- **Formalization**: `vertexGRaw`, `vertexG`, `vertexGRaw_of_momentum_conservation`,
  `vertexG_eq_transpose_sum`, `vertexG_eq_two_mul_of_symm`, `uncontractedVertexGtilde`,
  `sum_mul_uncontractedVertexGtilde`, and `sum_mul_uncontractedVertexGtilde_single_of_symm` in
  `BackgroundFieldExpansion.lean`.

### 8. Trace derivative $\partial_z f(0, x)$ in the general $f(T^\alpha{}_\alpha, T^{\alpha\beta} T_{\alpha\beta})$ perturbative flow

- **Location in `arXiv:2403.18242v3`**: Appendix A.5, Eqs. (`eq:coeffsttgeneral`,
  `v3.tex:2829`–`2833`) and (`eq:generalperturbative action`, `v3.tex:2845`–`2848`).
- **Note**: While `v3.tex:2826` introduces the flow driven by an arbitrary function
  $f(z, x) = f(T^\alpha{}_\alpha, T^{\alpha\beta} T_{\alpha\beta})$, Eqs. (`eq:coeffsttgeneral`)
  and (`eq:generalperturbative action`) specialize to $f(x)$ (valid whenever $\partial_z f(0, x) = 0$,
  which holds for every function of $(T^\alpha{}_\alpha)^2$ and $T^{\alpha\beta} T_{\alpha\beta}$,
  including all three concrete table entries $\sqrt{T\overbar{T}}$, $T\overbar{T}$, and
  $T\overbar{T}^{1/3}$). For a general differentiable $f(z, x)$ with $\partial_z f(0, x) \neq 0$,
  the $\mathcal{O}(g)$ coefficient receives the additional trace contribution
  $\partial_z f(0, x) \cdot (4 x \partial_x f(0, x) - 2 f(0, x))$.
- **Counterexample**: `erratum_general_TTf_trace_dependence` in
  `Papers/arxiv_2403_18242/ErrataCounterexamples.lean` evaluates $f(z, x) = z + x$ on $N = 1$ boson
  at $(\dot{\varphi}, \varphi') = (1, 0)$ ($y = -1$, $x = 1/2$), yielding $f_1|_{\text{flat}} = -1$
  whereas $4 x y (\partial_x f)^2 = -2 \neq -1$.
- **Formalization**: `opTTf`, `generalTTfCoeffs`, `generalTTfActionTrunc`,
  `generalTTf_order0_order1_flat`, `generalTTf_order2_expansion`,
  `generalTTf_order0_order1_flat_of_dz_zero`, and `generalTTf_table_examples` in
  `PerturbativeTTn.lean`.

## Source & Attribution

- **Title**: *Flows in the Space of Interacting Chiral Boson Theories*
- **Author(s)**: Stephen Ebert, Christian Ferko, Cian Luke Martin, Gabriele Tartaglino-Mazzucchelli
- **Copyright**: Copyright © 2024 Stephen Ebert, Christian Ferko, Cian Luke Martin, Gabriele Tartaglino-Mazzucchelli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.18242 (`arXiv:2403.18242v3`); DOI: https://doi.org/10.1103/PhysRevD.110.046005; Phys. Rev. D 110 (2024), 046005
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers all analytical sections and appendices of `arXiv:2403.18242v3`
(Sections 2–5 and Appendices A–B), built on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers (`EuclideanSpace ℝ (Fin N)`, `Matrix (Fin 2) (Fin 2) ℝ`/`ℂ`, `MvPolynomial`,
`TauCeti.SmoothForm`, `ContDiffAt.implicitFunction`, `MeasureTheory.integral_divergence_*`,
`Complex.Gamma`, `Complex.betaIntegral`, `Real.simplexBetaIntegral`, `riemannZeta`, and
`Int.doubleFactorial`). Verified sign and normalization discrepancies in `arXiv:2403.18242v3` are
recorded with compiling counterexamples and amended theorems in `## Formalization Notes` and
`Papers/arxiv_2403_18242/ErrataCounterexamples.lean`.

## Module Map

- `Papers/arxiv_2403_18242/Defs.lean`: 2D Lorentzian/Euclidean/light-cone metrics and flat
  vielbeins, $O(N) \times O(\overbar{N})$ invariants $(S, P)$, Lorentz-invariance PDE predicates
  (with explicit partial-differentiability regularity), chiral stress-tensor operators, closed-form
  solutions (`modMaxBornInfeldV`, `rootTTFlowV`), and non-chiral Modified Scalar invariants.
- `Papers/arxiv_2403_18242/ClassicalLorentz.lean`: Section 2.1 — Floreanini-Jackiw off-shell boost
  variation and gauge fixing, interacting chiral/anti-chiral EOM boost invariance and gradient
  integration, $O(N) \times O(\overbar{N})$ PDE reduction, purely chiral/anti-chiral collapse to the
  free theory, ModMax-Born-Infeld solution and commuting $T\overbar{T}$/root-$T\overbar{T}$ flows,
  Lorentz-invariant observables, and linearized/all-orders flow equivalence.
- `Papers/arxiv_2403_18242/StressTensorAndSelfDuality.lean`: Sections 2.2 and 2.3 — vielbein
  coupling and stress-tensor derivation (both direct and inverse vielbein variations), Euler
  homogeneity and trace vanishing, PDE preservation for $\mathrm{Tr}(T)$ and $\mathrm{Tr}(T^2)$,
  Jacobian vanishing and Implicit Function Theorem local functional dependence, general
  root-$T\overbar{T}$ flow solution, purely chiral fixed point, auxiliary-field self-duality, and
  the 2D Poincaré lemma.
- `Papers/arxiv_2403_18242/ChernSimonsBoundary.lean`: Sections 3.1 and 3.2 — bulk $U(1)$
  Chern-Simons differential-form variation and 3D box boundary localization, boundary invariants and
  currents, holomorphic limit, self-duality rotation PDE, complexified 2D Hodge star, non-linear
  twist operators $\mathcal{T}^{(i)}$ and $\overbar{\mathcal{T}}^{(\overline{i})}$, four orthogonal
  projectors, non-commutativity with the Hodge star, and 2-form wedge compatibility.
- `Papers/arxiv_2403_18242/ChernSimonsDeformations.lean`: Section 3.3 — $J\overbar{J}$ Bogoliubov
  rotation, $2 \times 2$ Cayley-Hamilton identities and higher-trace polynomial reduction, Hilbert
  stress tensor on $(S_1, S_2)$, non-chiral repackaging, and Euclidean vielbein stress tensor
  matching $\mathrm{Tr}(T)$ and $\mathrm{Tr}(T^2)$.
- `Papers/arxiv_2403_18242/FirstOrderQuantization.lean`: Section 4.1 — first-order particle
  mechanics symmetric/antisymmetric decomposition, Legendre transform, Euler-Lagrange vs.
  Heisenberg CCR equivalence, factor-of-2 discrepancy with concrete representation witness, 1D
  Green's function integration by parts, $S^1$ Fourier mode expansion, multi-mode Fock ladder
  operators, and $\zeta(-1) = -1/12$ Casimir energy.
- `Papers/arxiv_2403_18242/RootTTSpectrum.lean`: Section 4.2 — $(1, 1)$ particle-on-a-ring
  spectrum, $R = e^{-\gamma/2}$ radius rescaling, periodic classical solutions, Bogoliubov
  diagonalization of the oscillator sector with Casimir cancellation, zero-mode energy formula
  counterexample on excited oscillator states, $(2, 1)$ large-momentum expansion and Fock
  eigenstate-mixing no-go theorem, and formal $(1, 1)$ and $(2, 2)$ polar field redefinitions.
- `Papers/arxiv_2403_18242/BackgroundFieldExpansion.lean`: Section 5.1 — non-chiral/chiral
  equivalence, background-quantum field split $\varphi = C + Q$, exact second-order Taylor
  expansion ($\mathcal{Q}_1$, $\mathcal{Q}_2^{\mathrm{corr}}$, $P_{\mu\nu}^{ij,\mathrm{corr}}$),
  integration-by-parts quantum Lagrangian, and momentum-space Feynman rules.
- `Papers/arxiv_2403_18242/FeynmanDimReg.lean`: Section 5.2 and Appendix B — Euclidean
  $\mathbb{R}^D$ rotational tensor symmetrization, Schwinger-Beta master integral and analytic
  continuation in dimensional regularization, constant-background scaleless vanishing, 1-loop
  2-vertex $\mathcal{I}_2$ closed form, $D$-dimensional trace-vanishing identity, and $1/\epsilon$
  pole at $d = 2 + 2\epsilon$, 1-loop $n$-vertex $\mathcal{I}_n$ finiteness and poles, and
  2-vertex $m$-loop recursive scaling $L_{m, 2}$.
- `Papers/arxiv_2403_18242/PerturbativeTTn.lean`: Appendix A — general stress-tensor operators
  `opTTf` and `opTTn` and vielbein mixed stress tensor, plus order-by-order perturbative
  derivations and closed-form Taylor matches for all five examples (root-$T\overbar{T}$ for $N$
  bosons to $\gamma^6$, root-$T\overbar{T}$ for $U(1)$ Chern-Simons to $\gamma^4$, $T\overbar{T}$
  for one boson to $\lambda^3$, $T\overbar{T}^{1/3}$ for $N$ bosons to $\lambda^3$, power-law
  $T\overbar{T}^n$, and arbitrary differentiable $f(T^\alpha{}_\alpha, T^{\alpha\beta} T_{\alpha\beta})$
  to $g^2$ recovering all three concrete table entries).
- `Papers/arxiv_2403_18242/ErrataCounterexamples.lean`: compiling genuine-carrier counterexamples
  for the verified source discrepancies listed in `## Formalization Notes`.
