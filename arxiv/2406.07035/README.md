# Random Centers of Localization for Random Operators (`arXiv:2406.07035v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Raphael Ducatez, *"Random centers of localization for random operators"*,
`arXiv:2406.07035v1` (*Electronic Communications in Probability*, DOI `10.1214/24-ecp649`).

## Formalization Notes

Source: Raphael Ducatez, *"Random centers of localization for random operators"*,
`arXiv:2406.07035v1` (`random_center_for_random_operator.tex`).

All core probabilistic and spectral results of `arXiv:2406.07035v1` (Theorem 3, Remarks 4–5,
Corollary 6(1), the Wegner estimate, Corollary 6(2) for antipodally symmetric events, and
Corollary 7) hold as stated under the standing assumptions of Section 2 once unit eigenvectors on
$\mathbb{S}^{\Lambda - 1}$ are understood up to sign $\pm 1$. During formalization, two minor
statement refinements were recorded and verified with explicit `2 × 2` random Schrödinger models in
`Papers/arxiv_2406_07035/StatementCounterexamples.lean` satisfying all three standing assumptions
of Section 2 ($T$ symmetric on a nonempty finite set $\Lambda$, independent absolutely continuous
single-site probability laws $\rho_x \ll \mathrm{Leb}$, $\mathrm{Spec}(T + V) \subseteq [0, 1]$
a.s., and non-degenerate eigenvalues of $T + V$ everywhere).

---

### 1. Lemma 2 (`random_center_for_random_operator.tex`, lines 127–135)

#### Compiled source statement
> For any $\lambda \in \mathbb{R}$, $x \in \Lambda$ and $(v_y) \in \mathbb{R}^{\Lambda \setminus \{x\}}$
> there exists at most a unique $v_x \in \mathbb{R}$ such that $\lambda$ is an eigenvalue of $T + V$
> with $\phi_\lambda(x) \neq 0$. Moreover
> $$v_x = -\frac{1}{(H_{v_x = 0} - \lambda)^{-1}_{xx}} \quad \text{and} \quad
>   \phi_\lambda = \frac{(H_{v_x = 0} - \lambda)^{-1} 1_x}{\|(H_{v_x = 0} - \lambda)^{-1} 1_x\|}.$$

#### Statement note
1. **Uniqueness vs. background invertibility at $v_x = 0$**: The first sentence (uniqueness of
   $v_x \in \mathbb{R}$) holds unconditionally for every symmetric $T$, $\lambda \in \mathbb{R}$,
   $x \in \Lambda$, and $(v_y)_{y \neq x}$ (`unique_coupling_of_eigenvalue`). In the deterministic
   second sentence (quantified over all $\lambda \in \mathbb{R}$ and $(v_y)_{y \neq x}$), inverting
   $H_{v_x = 0} - \lambda I$ requires $\lambda \notin \mathrm{Spec}(H_{v_x = 0})$, i.e.
   `IsUnit (zeroedMatrix T (extendPotential w 0) x - lam • 1)`. Under simple spectrum of $T + V$
   and $\phi_\lambda(x) \neq 0$, `isUnit_zeroedMatrix_sub_smul_of_simple` shows that
   $H_{v_x = 0} - \lambda I$ is automatically invertible whenever $v_x \neq 0$ (which holds
   $\rho_x$-a.e. under $\rho_x \ll \mathrm{Leb}$), whereas at $v_x = 0$ one has
   $H_{v_x = 0} = T + V$ and therefore $\lambda \in \mathrm{Spec}(H_{v_x = 0})$.
2. **Unit-sphere sign factor $-\mathrm{sign}(v_x \phi_\lambda(x)) \in \{\pm 1\}$**: As noted in
   Section 2 (lines 97–99), a simple real eigenvalue determines its unit eigenvector in
   $\mathbb{S}^{\Lambda - 1}$ up to a sign $\pm 1$. Normalizing
   $\phi_\lambda = -v_x \phi_\lambda(x) (H_{v_x = 0} - \lambda)^{-1} 1_x$ (line 146) gives
   $$\phi_\lambda = -\mathrm{sign}\bigl(v_x \phi_\lambda(x)\bigr)
     \frac{(H_{v_x = 0} - \lambda)^{-1} 1_x}{\|(H_{v_x = 0} - \lambda)^{-1} 1_x\|},$$
   which equals $-\frac{(H_{v_x = 0} - \lambda)^{-1} 1_x}{\|(H_{v_x = 0} - \lambda)^{-1} 1_x\|}$
   whenever $v_x \phi_\lambda(x) > 0$.

#### Counterexample & adjusted formulation in Lean
- **Counterexample** (`Papers/arxiv_2406_07035/StatementCounterexamples.lean`): On $\Lambda = \mathrm{Fin}\,2$
  with $T = \begin{pmatrix} 1/4 & -1/10 \\ -1/10 & 1/4 \end{pmatrix}$ (`errataHopping`) and
  $\rho_0 = \rho_1 = \mathrm{Unif}([1/5, 2/5])$ (`errataSiteLaw`), satisfying all standing
  assumptions of Section 2:
  - At $x = 0$, $v = (0, 0)$, and $\lambda = 3/20$ with unit eigenvector
    $\phi_+ = \frac{1}{\sqrt{2}}(1, 1)$ (`mulVec_errataRandomMatrix_zero_diagPlusUnitVec`,
    `diagPlusUnitVec_zero_ne_zero`), the matrix $H_{v_0 = 0} - \frac{3}{20} I$ is singular
    (`not_isUnit_zeroedMatrix_errataHopping_zero`).
  - At $x = 0$, $v = (3/10, 3/10) \in [1/5, 2/5]^2$, and $\lambda = 9/20$ with unit eigenvector
    $\phi_+ = \frac{1}{\sqrt{2}}(1, 1)$ (`mulVec_errataRandomMatrix_mid_diagPlusUnitVec`),
    $H_{v_0 = 0} - \frac{9}{20} I$ is invertible (`isUnit_zeroedMatrix_errataMidDeleted`) and
    $v_0 = 3/10$ matches the secular formula (`secularCoupling_zeroedMatrix_errataMidDeleted`),
    while the normalized resolvent column equals $-\phi_+ \neq \phi_+$
    (`resolventUnitVec_zeroedMatrix_errataMidDeleted_eq_neg`,
    `resolventUnitVec_zeroedMatrix_errataMidDeleted_ne`).
- **Adjusted formulation** (`Papers/arxiv_2406_07035/RadonNikodym.lean`): `unique_coupling_of_eigenvalue`,
  `isUnit_zeroedMatrix_sub_smul_of_simple`, and `coupling_and_eigenvector_of_eigenvalue`.

---

### 2. Corollary 6(2) (`random_center_for_random_operator.tex`, lines 254–259)

#### Compiled source statement
> For any subset $U \subset \mathbb{S}^{\Lambda - 1}$,
> $$\mathbb{P}(\phi_\lambda \in U \mid \lambda \in \mathrm{Spec}(H))
>   = \frac{1}{|\Lambda| \frac{d\nu}{d\lambda}(\lambda)} \sum_{x \in \Lambda}
>     \mathbb{E}_{\neq x}\!\left[
>       1_U\!\left(\frac{(H_{v_x = 0} - \lambda)^{-1} 1_x}{\|(H_{v_x = 0} - \lambda)^{-1} 1_x\|}\right)
>       \frac{d\rho_x}{dv_x}\!\left(\frac{1}{(\lambda - H_{v_x = 0})^{-1}_{xx}}\right)
>     \right].$$

#### Statement note
Because a simple real eigenvalue defines its unit eigenvector in $\mathbb{S}^{\Lambda - 1}$ up to
sign $\pm 1$ (`mu1` and `mu2` average uniformly over $\{\pm \phi_\lambda\}$), the single-branch
indicator $1_U(\psi_{x, \lambda})$ where
$\psi_{x, \lambda} = \frac{(H_{v_x = 0} - \lambda)^{-1} 1_x}{\|(H_{v_x = 0} - \lambda)^{-1} 1_x\|}$
agrees with the conditional eigenvector distribution whenever $U \subset \mathbb{S}^{\Lambda - 1}$
is antipodally symmetric ($-U = U$, which includes the localization event $U_{\mathrm{loc}}^\eta$
in Corollary 7). For a general measurable subset $U \subset \mathbb{S}^{\Lambda - 1}$ that is not
symmetric under $\phi \mapsto -\phi$, $1_U(\psi_{x, \lambda})$ must be phase-symmetrized to
$\frac{1}{2}\bigl(1_U(\psi_{x, \lambda}) + 1_U(-\psi_{x, \lambda})\bigr)$.

#### Counterexample & adjusted formulation in Lean
- **Counterexample** (`Papers/arxiv_2406_07035/StatementCounterexamples.lean`): For
  $(T, \rho) = (\text{`errataHopping`}, \text{`errataSiteLaw`})$ on $\Lambda = \mathrm{Fin}\,2$,
  let $U = \{\phi \in \mathbb{S}^1 : \phi(0) > 0 \text{ and } \phi(1) > 0\}$ (`posQuadrantSphere`)
  and $J = \{\lambda \in [0, 1] : 9/25 < \lambda < 2/5\}$ (`lowEnergyBand`). Then:
  - $J$ has strictly positive density-of-states measure (`dosMeasure_lowEnergyBand_pos`);
  - for every $\lambda \in J$ and every $x \in \mathrm{Fin}\,2$, both coordinates of
    $\psi_{x, \lambda}$ are strictly negative $\mathbb{P}_{\neq x}$-a.e.
    (`resolventUnitVec_neg_of_lowEnergyBand`), so the unsymmetrized numerator vanishes identically
    on $J$ (`unsymm_eigenvector_numerator_eq_zero`);
  - meanwhile, $\int_{\lambda \in J} \mathbb{P}(\phi_\lambda \in U \mid \lambda)\,d\nu(\lambda)
    = \frac{1}{2}\nu(J) > 0$ (`setLIntegral_condKernel_posQuadrantSphere_lowEnergyBand_pos`), so
    $\nu$-a.e. equality with the unsymmetrized right-hand side does not hold
    (`not_ae_condKernel_eq_unsymm_dosRnDeriv_formula`).
- **Adjusted formulation** (`Papers/arxiv_2406_07035/SpectralApplications.lean`):
  `condKernel_eigenpairLaw_apply_ae` (phase-symmetrized indicator valid for all measurable
  $U \subseteq \mathrm{UnitSphere}\,\Lambda$) and `condKernel_eigenpairLaw_apply_ae_of_symm`
  (original single-branch indicator valid for all antipodally symmetric measurable $U$, including
  Corollary 7's `locSet η`).

## Source & Attribution

- **Title**: *Random centers of localization for random operators*
- **Author(s)**: Raphael Ducatez
- **Copyright**: Copyright © 2025 Raphael Ducatez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.07035 (`arXiv:2406.07035v1`); DOI: https://doi.org/10.1214/24-ecp649; Electronic Communications in Probability
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers/arxiv_2406_07035/` are proved under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or external megatheorems:

- **Section 2 — Random-center constructions and Radon–Nikodym theorem**:
  - Canonical probability measures `mu1` and `mu2` (together with deterministic-sign counterparts
    `mu1Det` and `mu2Det`) on $\Omega = \mathbb{R}^\Lambda \times [0, 1] \times \mathbb{S}^{\Lambda - 1} \times \Lambda$.
  - **Lemma 2**: unconditional uniqueness of the single-site potential
    value $v_x$, automatic nonsingularity of $H_{v_x = 0} - \lambda I$ for nonzero $v_x$ under
    simple spectrum, and rank-one resolvent inversion with explicit unit-sphere sign factor.
  - **Theorem 3**: principal-submatrix Cauchy step-interlacing for
    $H|_{\Lambda \setminus \{x^*\}}$, single-site Hellmann–Feynman derivative
    $\partial \lambda_i / \partial v_{x^*} = |\phi_{\lambda_i}(x^*)|^2$, Stieltjes secular branch
    change of variables, measure identity $\mu_1 = \mu_2.\mathrm{withDensity}(\mathrm{rnWeight})$,
    and Radon–Nikodym derivative $\frac{d\mu_1}{d\mu_2}(V, \lambda, \phi_\lambda, x^*) = \frac{d\rho_{x^*}}{dv_{x^*}}(v_{x^*})$.
  - **Remarks 4 & 5**: extension to dependent diagonal potentials via regular conditional kernels
    (`Measure.condKernel`), and uniform event domination $\mu_1(A) \le \|\rho\|_\infty \mu_2(A)$
    for arbitrary subsets $A \subseteq \Omega$.
- **Section 3.1 & Section 3.2 — Spectral laws, Wegner estimate, and eigenvector localization**:
  - **Corollary 6**: density-of-states Radon–Nikodym identity,
    Wegner estimate $\bigl\|\frac{d\nu}{d\lambda}\bigr\|_\infty \le \|\rho\|_\infty$, and explicit
    disintegration of the regular conditional eigenvector distribution
    `((eigenpairLaw T ρ).condKernel lam)` given $\lambda \in \mathrm{Spec}(H)$ (both in general
    phase-symmetrized form and in the single-branch form for antipodally symmetric sets $-U = U$).
  - **Corollary 7**: resolvent-to-eigenvector delocalization bound
    bounding $\mathbb{P}(\phi_\lambda \notin U_{\mathrm{loc}}^\eta \mid \lambda \in \mathrm{Spec}(H))$
    by $(\frac{d\nu}{d\lambda}(\lambda))^{-1} \|\rho\|_\infty \alpha^\eta$.
- **Section 3.3 — One-dimensional discrete random Schrödinger operator**:
  - Exact $2 \times 2$ Schrödinger transfer matrices, universal simple-spectrum theorem for all
    symmetric tridiagonal Jacobi matrices (`Matrix.symTridiag`) with nonzero off-diagonal entries,
    critical 1D random Schrödinger operators $H_n = -\Delta_n + n^{-1/2} V_n$, and a concrete
    rescaled $n$-site 1D Anderson model instantiating all Section 2–3 results for every $n \ge 1$
    (with nontrivial nearest-neighbor coupling $-1/10$ for $n \ge 2$).
  - Finite-$n$ normalized Green's function profile identity (`resolventUnitVec_sq_eq_green_profile`,
    `eigenvector_sq_eq_green_profile`), uniform random-center marginal of $\mu_2$, Riemann-sum
    scaling limit of $x^* / n$ to $[0, 1]$, and positivity/normalization of the continuum
    Rifkind–Virág exponential profile density on $[0, 1]$ (the heuristic $n \to \infty$ asymptotic
    display `$\sim$` quoted from Rifkind–Virág (2018) at the end of Section 3.3 is an expository
    literature comparison not used in any proof of `arXiv:2406.07035v1`).

See `## Formalization Notes` for statement notes on background invertibility and unit-sphere sign
symmetrization in Lemma 2 and Corollary 6(2).

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2406_07035/Defs.lean` | `randomMatrix`, `zeroedMatrix`, `DeletedPotential`, `extendPotential`, `deletedLaw`, `Omega`, `mu1`, `mu2`, `rnWeight`, `supDensityNorm`, `dosMeasure`, `eigenpairLaw`, `locSet`, `resolventTailSup` |
| `Papers/arxiv_2406_07035/RadonNikodym.lean` | Lemma 2 (`unique_coupling_of_eigenvalue`, `coupling_and_eigenvector_of_eigenvalue`), Cauchy step-interlacing, Hellmann–Feynman derivative, Theorem 3 (`rnDeriv_mu1_mu2`), Remark 5 (`mu1_apply_le_supDensityNorm_mul_mu2`) |
| `Papers/arxiv_2406_07035/ConditionalRadonNikodym.lean` | Remark 4 (`condSiteKernel`, `condRnWeight`, `mu1Joint`, `mu2Joint`, `rnDeriv_mu1Joint_mu2Joint`) |
| `Papers/arxiv_2406_07035/SpectralApplications.lean` | Corollary 6 (`dosDensity`, `rnDeriv_dosMeasure`, `wegner_estimate`, `eigenvectorCondKernel`, `condKernel_eigenpairLaw_apply_ae`, `condKernel_eigenpairLaw_apply_ae_of_symm`) and Corollary 7 (`eigenvector_delocalization_le`) |
| `Papers/arxiv_2406_07035/RandomSchrodinger.lean` | `schrodingerTransferMatrix`, `strictMono_symmEigenvalueInc_symTridiag`, `criticalSchrodingerMatrix`, `andersonHoppingMatrix`, `andersonSiteLaw`, `eigenvector_sq_eq_green_profile`, `map_center_mu2`, `rifkindViragDensity` |
| `Papers/arxiv_2406_07035/AndersonScaling.lean` | Uniform center Riemann-sum scaling limit (`tendsto_integral_scaledCenter_mu2`, `tendsto_integral_scaledCenter_anderson`) and end-to-end 1D Anderson instantiations (`wegner_estimate_anderson`, `eigenvector_delocalization_anderson_le`, etc.) |
| `Papers/arxiv_2406_07035/StatementCounterexamples.lean` | Concrete `2 × 2` Section-2 witnesses accompanying `## Formalization Notes` |

General reusable matrix-spectral prerequisites developed for this formalization live in
`PaperLib/Analysis/Matrix/{MeasurableEigenvector,RankOneResolvent,SecularStieltjes,SecularSubstitution}.lean`.
