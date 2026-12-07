# Dynamics of a Model of Polluted Lakes via Fractal-Fractional Operators

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (proved under standard Lean axioms `propext`, `Classical.choice`,
`Quot.sound`) of:

- **Title**: *Dynamics of a Model of Polluted Lakes via Fractal-Fractional Operators with Two
  Different Numerical Algorithms*
- **Authors**: Tanzeela Kanwal, Azhar Hussain, İbrahim Avcı, Sina Etemad, Shahram Rezapour, and
  Delfim F. M. Torres
- **Publication**: *Chaos, Solitons & Fractals* **181** (2024), Article 114653, 21 pp.
  ([DOI:10.1016/j.chaos.2024.114653](https://doi.org/10.1016/j.chaos.2024.114653))
- **arXiv ID**: `arXiv:2406.12856v1` (staged source:
  `Kanwal_Hussain_Avci_Etemad_Rezapour_Torres-rv.tex`)

## Formalization Notes

All references cite the compiled LaTeX source
`Kanwal_Hussain_Avci_Etemad_Rezapour_Torres-rv.tex`
(`arXiv:2406.12856v1`). Every item below includes a compiling Lean counterexample on genuine
carriers satisfying the standing assumptions of the paper, together with the corresponding
amended theorem proved under standard Lean axioms.

### 1. Boundary singularity at $s = 0$ and reversed bound when $0 < \theta, \sigma < 1$

- **Source location**: Section 3, Eq. (11) (line 373), Eq. (16) (lines 433–442),
  Theorem 4 and Eqs. (18)/(17) (lines 469–530); Section 4,
  Theorem 6 (lines 683–695).
- **Note**: The paper permits $\theta, \sigma \in (0, 1]$ jointly and defines
  $F : \mathbb{X} \to \mathbb{X}$ on $\mathbb{X} = C([0, S], \mathbb{R}^3)$ via Eq. (16),
  whose non-integral term carries the factor $s^{\sigma - 1}$. In Eqs. (18) and (17),
  this factor is bounded above by $S^{\sigma - 1}$. When $0 < \theta < 1$ and $0 < \sigma < 1$,
  we have $\sigma - 1 < 0$, so $s^{\sigma - 1}$ is decreasing on $(0, S]$ and blows up as
  $s \to 0^+$. Whenever $\mathbb{Q}(0, \mathbb{K}(0)) \neq 0$, $F(\mathbb{K})$ is unbounded near
  $0$ and fails to lie in $C([0, S], \mathbb{R}^3)$, and no continuous solution with $K(0) = 0$
  satisfies Eq. (15) on $(0, S]$ under $c \equiv 1$.
- **Lean counterexamples**:
  - `Papers.arxiv_2406_12856.not_continuousOn_ffmlRaw_biazar` (`Operators.lean`) shows `ffmlRaw` fails to
    be continuous on $[0, S]$ for `biazarLakeNetwork` with $c \equiv 1$, $K_0 = 0$, $K = 0$
    whenever $0 < \theta < 1$, $0 < \sigma < 1$, $S > 0$.
  - `Papers.arxiv_2406_12856.ffmlIntegral_half_gt_ffmlCoeff` (`Operators.lean`) shows
    `ffmlCoeff (1 / 2) (1 / 2) 2 < ffmlIntegral (1 / 2) (1 / 2) 0 (fun _ ↦ 1) 1`.
  - `Papers.arxiv_2406_12856.not_exists_fixedPoint_ffmlRaw_biazar_of_componentwise_bound` (`Uniqueness.lean`)
    shows that for $\theta = \sigma = 1 / 2$, $S = 1$, $c \equiv 1$, and $K_0 = 0$ on
    `biazarLakeNetwork`, Eq. (23) holds for all $j \in \{1, 2, 3\}$, yet no continuous path
    $K \in C([0, 1], \mathbb{R}^3)$ with $K(0) = 0$ solves the integral equation on $(0, 1]$.
- **Formalized statement**: Restricting to the non-singular boundary condition
  $\theta = 1 \lor \sigma = 1$ guarantees that `Papers.arxiv_2406_12856.ffmlMap` maps `LakePath S`
  continuously into `LakePath S` and obeys `Papers.arxiv_2406_12856.norm_ffmlIntegral_le_ffmlCoeff`. Note
  also that when $0 < \theta < 1$ and $\sigma = 1$, evaluating Eq. (16) at $s = 0$ gives
  $F(\mathbb{K})(0) = \mathbb{K}_0 + \frac{1 - \theta}{\mathcal{AB}(\theta)}
  \mathbb{Q}(0, \mathbb{K}(0))$ (`Papers.arxiv_2406_12856.ffmlMap_zero_of_one_right`), so a fixed point
  of Eq. (16) satisfies $K(0) = K_0$ only if $\theta = 1$ or $\mathbb{Q}(0, K(0)) = 0$
  (`Papers.arxiv_2406_12856.expModel_zero_ne_of_lt_one_right` in `Applications.lean`).

### 2. Non-compact boundary term in Theorem 4 when $0 < \theta < 1$, $\sigma = 1$

- **Source location**: Section 3, Theorem 4 and Eq. (19) (lines 469–569).
- **Note**: The equicontinuity bound Eq. (19) omits the difference
  $\mathbb{Q}(v, \mathbb{K}(v)) - \mathbb{Q}(s, \mathbb{K}(s))$ in the non-integral boundary term
  $\frac{(1 - \theta)\sigma s^{\sigma - 1}}{\mathcal{AB}(\theta)} \mathbb{Q}(s, \mathbb{K}(s))$.
  When $\sigma = 1$ and $0 < \theta < 1$, this term is a non-compact Nemytskii operator on
  $C([0, S], \mathbb{R}^3)$, so an arbitrary continuous kernel $\mathbb{Q}$ satisfying `(P1)`
  and `(P2)` (Eq. (17)) need not admit a fixed point.
- **Lean counterexample**: `Papers.arxiv_2406_12856.exists_counterexample_thm33_literal` (`Existence.lean`)
  constructs an explicit jointly continuous kernel $\mathbb{Q}$ on $[0, 10^{-4}] \times
  \mathbb{R}^3$ with $\theta = 1 / 2$, $\sigma = 1$, $K_0 = 0$, $\varphi \equiv 1$,
  $A \equiv 1$, and $\omega = 10$ satisfying `(P1)` and `(P2)` for which `generalFfmlMap` has no
  fixed point in `LakePath (1 / 10000)`.
- **Formalized statement**:
  - **Regime A ($\theta = 1$, $\sigma > 0$, arbitrary continuous $\mathbb{Q}$)**: the non-integral
    term vanishes and Arzelà–Ascoli applies verbatim
    (`Papers.arxiv_2406_12856.exists_fixedPoint_generalFfmlMap_one_left`,
    `Papers.arxiv_2406_12856.exists_fixedPoint_ffmlMap_one_left` in `Existence.lean`).
  - **Regime B ($\sigma = 1$, $\theta \in (0, 1]$, compartmental affine system Eq. (8))**:
    rewriting $F(\mathbb{K}) = \mathbb{K}$ via the Neumann-series inverse
    $(I - \frac{1 - \theta}{\mathcal{AB}(\theta)} L_{\mathrm{net}})^{-1}$ yields a compact
    Volterra resolvent `Papers.arxiv_2406_12856.ffmlResolventMap` under
    $\frac{1 - \theta}{\mathcal{AB}(\theta)} \cdot 2\max(\alpha_1, \alpha_2, \alpha_3) < 1$
    (`Papers.arxiv_2406_12856.exists_fixedPoint_ffmlMap_one_right`), satisfied unconditionally for all
    $\theta \in (0, 1]$ on `biazarLakeNetwork` (`Papers.arxiv_2406_12856.exists_fixedPoint_biazar_one_right`).

### 3. Decoupled cross-compartment estimate and Eq. (23) in Theorem 6

- **Source location**: Section 4, Theorem 6 and Eq. (23) (lines 683–795;
  Eq. (22) at lines 644–645 also omits a minus sign).
- **Note**: Lemma 5 varies one compartment while holding the other two fixed,
  but the proof of Theorem 6 bounds
  $|\mathbb{Q}_1(s, L_1(s), L_2(s), L_3(s)) - \mathbb{Q}_1(s, L_1^*(s), L_2^*(s), L_3^*(s))|$
  by $\alpha_1 \|L_1 - L_1^*\|$, omitting the coupling term $\frac{F_{13}}{V_3}(L_3 - L_3^*)$
  (and symmetrically in $\mathbb{Q}_2, \mathbb{Q}_3$). Even at $\theta = \sigma = 1$ on
  `biazarLakeNetwork`, the componentwise hypothesis Eq. (23) alone does not make the
  fixed-point operator a contraction.
- **Lean counterexamples**:
  - `Papers.arxiv_2406_12856.not_abs_rhs₁_sub_le_lip₁` (`Uniqueness.lean`) refutes the decoupled estimate
    for $\mathbb{Q}_1$ on `biazarLakeNetwork` at $x = (0, 0, 0)^T$ and $y = (0, 0, 1)^T$.
  - `Papers.arxiv_2406_12856.not_contraction_ffmlMap_of_componentwise_bound` (`Uniqueness.lean`) shows that
    on `biazarLakeNetwork` with $\theta = \sigma = 1$, $S = 20$, $c \equiv 0$, and $K_0 = 0$,
    $\Lambda(1, 1, 20)\alpha_j < 1$ holds for every $j \in \{1, 2, 3\}$ while
    $\mathrm{dist}(F(K), F(0)) > \mathrm{dist}(K, 0)$ for $K \equiv (0, 0, 1)^T$.
- **Formalized statement**: Replacing $\alpha_j$ by the coupled $\ell^1$ Lipschitz constant
  $2\max(\alpha_1, \alpha_2, \alpha_3)$ gives Banach contraction and uniform Picard convergence
  under $\Lambda(\theta, \sigma, S) \cdot 2\max\alpha_j < 1$
  (`Papers.arxiv_2406_12856.contractingWith_ffmlMap`,
  `Papers.arxiv_2406_12856.existsUnique_fixedPoint_ffmlMap_of_contracting`,
  `Papers.arxiv_2406_12856.tendsto_iterate_ffmlMap`), and fractional Gronwall gives global uniqueness for
  all $S \ge 0$ in Regimes A and B (`Papers.arxiv_2406_12856.existsUnique_fixedPoint_ffmlMap_one_left`,
  `Papers.arxiv_2406_12856.existsUnique_fixedPoint_ffmlMap_one_right`).

### 4. Initial-value agreement and decoupled bounds in Section 5 stability

- **Source location**: Section 5, Definitions 7, 8, 10, and 12, Lemmas
  14–15, and Theorems 16–17 (lines 837–1466).
- **Discrepancies**:
  1. Eqs. (24) and (25) place no constraint on $L^*(0)$, whereas Lemmas
     14–15 and Theorems 16–17 compare $L^*$ against
     the IVP solution with initial data $K_0$. On `biazarLakeNetwork` with $\theta = \sigma = 1$,
     $S = 1$, $K_0 = 0$, and $c \equiv 0$, the nonzero equilibrium $L^*(s) \equiv
     (2900, 850, 1180)^T$ satisfies Eqs. (24) and (25) with zero residual for
     every $r_j > 0$, violating Eq. (26), Eq. (30), and literal stability.
  2. Even when $L^*(0) = K_0 = 0$ and the perturbed integral representation holds, the decoupled
     componentwise bounds $|L_j^*(s) - L_j(s)| \le a_j r_j$ and
     $|L_j^*(s) - L_j(s)| \le r_j a_j \hbar_j(s)$ fail because perturbations in Lake 3 propagate
     into Lake 1 with zero Lake 1 residual.
  3. Definition 12 prints $<\hbar_j(s)$ without $r_j$ while using
     $a_{(\mathbb{Q}_j, \hbar_j)}(r_j)\hbar_j(s)$ in the conclusion (lines 978–997), and
     Theorem 17 cites Definitions 7–8 rather than
     Definitions 10 and 12 while omitting the contraction inequality used in its proof
     (lines 1353, 1434).
- **Lean counterexamples**:
  - `Papers.arxiv_2406_12856.not_lem57_literal`, `Papers.arxiv_2406_12856.not_lem58_literal`, and
    `Papers.arxiv_2406_12856.not_thm47_literal` (`Stability.lean`).
  - `Papers.arxiv_2406_12856.not_thm47_componentwise_of_init_eq` and
    `Papers.arxiv_2406_12856.not_thm48_componentwise_of_init_eq` (`Stability.lean`), using the exact
    polynomial perturbation $L^*(s) = (s^2, 0, \frac{1180}{38}(2s + \frac{38}{2900}s^2))^T$.
- **Formalized statement**: Formulating perturbations via `IsUHIntegral` / `IsUHRIntegral`
  (recovered from `IsUHDiff` / `IsUHRDiff` plus $L^*(0) = K_0$ via
  `Papers.arxiv_2406_12856.isUHIntegral_of_hasFractalDerivAt` /
  `Papers.arxiv_2406_12856.isUHRIntegral_of_hasFractalDerivAt` at $\theta = 1$) yields repaired residual
  estimates (`Papers.arxiv_2406_12856.norm_sub_ffmlMap_le_of_isUHIntegral`,
  `Papers.arxiv_2406_12856.norm_sub_ffmlMap_le_of_isUHRIntegral`) and coupled UH/GUH/UHR/GUHR stability in
  both the contractive regime (`Stability.lean`) and globally for all $S \ge 0$ in Regimes A and
  B (`GlobalStability.lean`).

### 5. Omitted numerator factor $\theta$ in the Adams–Bashforth prefactor

- **Source location**: Section 6, Eqs. (33)–(35) (lines 1561, 1572, 1586).
- **Note**: Multiplying the fractal-fractional integral prefactor
  $\frac{\theta\sigma}{\mathcal{AB}(\theta)\Gamma(\theta)}$ by the Lagrange quadrature factor
  $\frac{\mathbf{h}^\theta}{\theta(\theta + 1)}$ equals
  $\frac{\theta\sigma\mathbf{h}^\theta}{\mathcal{AB}(\theta)\Gamma(\theta + 2)}$ via
  $\Gamma(\theta + 2) = (\theta + 1)\theta\Gamma(\theta)$. Equations (33)–(35)
  print $\frac{\sigma\mathbf{h}^\theta}{\mathcal{AB}(\theta)\Gamma(\theta + 2)}$, omitting
  $\theta$ in the numerator (which disagrees with the integral quadrature whenever $\theta \neq 1$).
- **Lean counterexamples**: `Papers.arxiv_2406_12856.not_abmPrefactor_literal` and
  `Papers.arxiv_2406_12856.not_eqq61_literal` (`Numerical.lean`, at $\theta = 1 / 2$, $\sigma = \mathbf{h}
  = 1$, $k = 1$).
- **Formalized statement**: `Papers.arxiv_2406_12856.abmPrefactor_eq`,
  `Papers.arxiv_2406_12856.abmStep_eq_discretized_integral`, and `Papers.arxiv_2406_12856.abmStepNetwork_comp`
  (`Numerical.lean`).

### 6. Misprinted power base in the second Newton polynomial weight

- **Source location**: Section 7, Eq. (40) (line 1753) and the second sum of
  Eq. (42) (line 1785).
- **Note**: In Eqs. (40) and (42), the second term of
  $\hat{\Psi}_2(k, \ell, \theta)$ is printed as
  $(k - \ell + 1)^\theta (k - \ell + 3 + 3\theta)$ rather than
  $(k - \ell)^\theta (k - \ell + 3 + 3\theta)$, whereas Eq. (44) prints the correct
  formula.
- **Lean counterexamples**: `Papers.arxiv_2406_12856.not_eq75_literal` and `Papers.arxiv_2406_12856.not_eq77_literal`
  (`Numerical.lean`, at $\theta = \sigma = \mathbf{h} = 1$, $k = \ell = 2$).
- **Formalized statement**: `Papers.arxiv_2406_12856.integral_sub_mul_sub_rpow_eq_npmWeight₂`,
  `Papers.arxiv_2406_12856.integral_newtonPoly_mul_rpow_eq`,
  `Papers.arxiv_2406_12856.npmStep_eq_discretized_integral`, and `Papers.arxiv_2406_12856.npmStepNetwork_comp`
  (`Numerical.lean`).

## Source & Attribution

- **Title**: *Dynamics of a Model of Polluted Lakes via Fractal-Fractional Operators with Two Different Numerical Algorithms*
- **Author(s)**: Tanzeela Kanwal, Azhar Hussain, İbrahim Avcı, Sina Etemad, Shahram Rezapour, Delfim F. M. Torres
- **Copyright**: Copyright © 2024 Tanzeela Kanwal, Azhar Hussain, İbrahim Avcı, Sina Etemad, Shahram Rezapour, Delfim F. M. Torres (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.12856 (`arXiv:2406.12856v1`); DOI: https://doi.org/10.1016/j.chaos.2024.114653; Chaos Solitons Fractals 181 (2024), Art. 114653, 21 pp
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Mathematical Boundaries

All definitions, analytical theorems, numerical quadrature derivations, concrete input models, and
statement-discrepancy counterexamples are formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.

Because several literal statements in the source preprint omit boundary or cross-compartment
hypotheses (documented with explicit Lean counterexamples in `## Formalization Notes`), the
qualitative existence, uniqueness, and stability theory is established faithfully across the valid
non-singular regimes:

1. **Fractal-fractional derivative at $\theta = 1$**: Definition 1 (Eq. (6)) and
   Eq. (13) contain $1 - \theta$ in the denominator; `Papers.arxiv_2406_12856.abrDeriv` and
   `Papers.arxiv_2406_12856.ffmlDeriv` extend the operator at $\theta = 1$ by its classical limit
   ${}^{\mathbf{ABR}}\mathcal{D}_{a,s}^1 f = f'$ and
   ${}^{\mathbf{FFML}}\mathcal{D}_{a,s}^{(1,\sigma)} f = \mathrm{d}f/\mathrm{d}s^\sigma$,
   matching the $\theta = 1$ integral equations and Section 8 simulations.
2. **Non-singular integral operator (`θ = 1 ∨ σ = 1`)**: When $0 < \theta < 1$ and
   $0 < \sigma < 1$, the factor $s^{\sigma - 1}$ in Eq. (16) diverges as $s \to 0^+$
   whenever $\mathbb{Q}(0, \mathbb{K}(0)) \neq 0$, so `ffmlRaw` does not map into
   $C([0, S], \mathbb{R}^3)$. Existence, uniqueness, and stability hold on `LakePath S` in
   **Regime A** ($\theta = 1$, $\sigma > 0$, for arbitrary continuous kernels or the
   compartmental system) and **Regime B** ($\sigma = 1$, $\theta \in (0, 1]$, for the
   compartmental affine system under $\frac{1-\theta}{\mathcal{AB}(\theta)} \cdot
   2\max(\alpha_1, \alpha_2, \alpha_3) < 1$, which holds unconditionally for every
   $\theta \in (0, 1]$ on `biazarLakeNetwork`).
3. **Numerical tables and figures**: The exact Adams–Bashforth and Newton polynomial quadrature
   derivations, update recurrences, and discrete conservation laws are proved symbolically for all
   parameters; MATLAB floating-point figures and decimal tables in Section 8 are not re-executed
   as floating-point runs.

## Section-to-Module Mapping

| Source section | Lean module | Contents |
|:--- |:--- |:--- |
| Sections 2–3, 8 | [`Operators.lean`](Papers/arxiv_2406_12856/Operators.lean) | $\ell^1$ state/path spaces (`LakeState`, `LakePath`), `LakeNetwork`, `biazarLakeNetwork`, `HasFractalDerivAt`, `abrDeriv`, `ffmlDeriv`, `ffmlIntegral`, `ffmlCoeff`, `ffmlMap`, Beta/Gamma kernel bounds, $0 < \theta, \sigma < 1$ singularity counterexamples |
| Section 3 | [`Existence.lean`](Papers/arxiv_2406_12856/Existence.lean) | Leray–Schauder nonlinear alternative (`leraySchauder_lakePath`), counterexample to literal Theorem 4 at $0 < \theta < 1$, $\sigma = 1$, Regime A existence via Arzelà–Ascoli + Gronwall, Regime B existence via compact resolvent `ffmlResolventMap` |
| Section 4 | [`Uniqueness.lean`](Papers/arxiv_2406_12856/Uniqueness.lean) | Boundedness condition `(C1)`, componentwise Lipschitz bounds (Lemma 5), counterexamples to decoupled contraction and $0 < \theta, \sigma < 1$ solvability, Banach contraction, Picard convergence, global uniqueness for all $S \ge 0$ |
| Section 5 | [`Stability.lean`](Papers/arxiv_2406_12856/Stability.lean) | Literal & coupled UH/GUH/UHR/GUHR stability definitions, `(C2)` witness `oneAddPath`, fractal-fractional FTC and differential-to-integral bridge (Remarks 9 and 13), Section 5 counterexamples, repaired Lemmas 14–15, contractive stability |
| Section 5 | [`GlobalStability.lean`](Papers/arxiv_2406_12856/GlobalStability.lean) | Monotone-forcing fractional Gronwall lemmas, global coupled UH/GUH/UHR/GUHR stability for all $S \ge 0$ in Regimes A and B, unconditional stability on `biazarLakeNetwork` |
| Sections 6–7 | [`Numerical.lean`](Papers/arxiv_2406_12856/Numerical.lean) | Uniform temporal grid, weighted star kernel `starRhs`, two-step Lagrange Adams–Bashforth scheme (`abmStepNetwork`, `abmTrajectory`), Newton polynomials scheme (`npmStepNetwork`, `npmTrajectory`), quadrature derivations, printed-formula counterexamples |
| Sections 2, 6–8 | [`Applications.lean`](Papers/arxiv_2406_12856/Applications.lean) | Compartmental concentrations and fluxes, Regime A differential equivalence & continuous mass conservation, discrete ABM/NPM conservation, linear (Eq. (48)), exponential (Eq. (49)), and periodic (Eq. (50)) input models, joint non-vacuity witness |
