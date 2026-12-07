# Formalization of `arXiv:2405.04970v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical model, meshless RBF-FD discretization, return-mapping and Picard iteration algorithms, analytical thick-walled cylinder benchmarks, and perforated cylinder geometry from Filip Strniša, Mitja Jančič, and Gregor Kosec, *"Numerical analysis of small-strain elasto-plastic deformation using local Radial Basis Function approximation with Picard iteration"*.

## Formalization Notes

Source examined: `paper_plasticity_2d.tex` (`arXiv:2405.04970v1`, Filip Strniša, Mitja Jančič, and Gregor Kosec). Minor typographical and unit-label slips (such as lowercase `e` for $E$ or `MPa`/`GPa` labels in Sections 4.3 and 5) are noted in [`README.md`](README.md) rather than listed here.

Three statement discrepancies occur in the printed Section 4.2 closed-form expressions (`\label{eq: analytical tresca}`, lines 595–622, and `\label{eq: c determine}`, lines 624–627). Notably, the paper's own Footnote 2 (`p_lim ≈ 0.19209 GPa`, line 591) and Table 2 (`\label{tb: res perfect}`, line 722: $c = 182.89\text{ mm}$, $\sigma_{\mathrm{VMS}}(b) = 0.2060\text{ GPa}$, $\|u(a)\| = 0.3546\text{ mm}$, $\|u(b)\| = 0.2008\text{ mm}$) match the classical plane-strain perfectly-plastic cylinder solution of Hill (1998) rather than the printed formulas below.

### 1. Extra factor of $2$ in Section 4.2 stresses, displacement, and pressure–front relation

- **Source location**: `paper_plasticity_2d.tex` (`arXiv:2405.04970v1`), Section 4.2, `\label{eq: analytical tresca}` (lines 601–603, 612–614, 620) and `\label{eq: c determine}` (line 626).
- **Note**: The printed formulas carry $2\sigma_y/\sqrt{3}$ where Hill's cylindrical solution (with shear yield $k = \sigma_y/\sqrt{3}$ and yield difference $\sigma_\theta - \sigma_r = 2k = 2\sigma_y/\sqrt{3}$) has $\sigma_y/\sqrt{3}$, doubling $\sigma_r$, $\sigma_\theta$, elastic $\sigma_z$, $u_r$, and $p(c)$ (and quadrupling plastic $\sigma_z$ when combined with Discrepancy 3). On the paper's own benchmark parameters ($a = 100\text{ mm}$, $b = 200\text{ mm}$, $\sigma_y = 0.24\text{ GPa}$, $p = 0.19\text{ GPa}$), the printed pressure relation $p_{\mathrm{printed}}(c) = \frac{2\sigma_y}{\sqrt{3}}\left(1 - \frac{c^2}{b^2} + \ln\frac{c^2}{a^2}\right)$ strictly exceeds $0.19\text{ GPa}$ across the entire interval $c \in [100, 200]$ (and exceeds $0.38\text{ GPa}$ at $c = 200$), so no plastic-front radius $c \in [a, b]$ satisfies the printed pressure equation at $p = 0.19\text{ GPa}$. Moreover, at $r = c$, the printed stress difference satisfies $\sigma_\theta(c) - \sigma_r(c) = 4\sigma_y/\sqrt{3}$ instead of $2\sigma_y/\sqrt{3}$.
- **Formal Lean counterexamples** ([`ThickWalledCylinder.lean`](Papers/arxiv_2405_04970/ThickWalledCylinder.lean)):
  - `printedTrescaPressure_no_root_on_benchmark`: proves $\forall c \in [100, 200],\; 0.19 < \mathrm{printedTrescaPressure}(100, 200, 0.24, c)$ and $0.38 < \mathrm{printedTrescaPressure}(100, 200, 0.24, 200)$.
  - `printedTrescaSigmaR_eq_two_mul_hillSigmaR`, `printedTrescaDispR_eq_two_mul_hillDispR`, and `printedTrescaSigma_diff_at_interface`.
- **Repaired formalization** ([`ThickWalledCylinder.lean`](Papers/arxiv_2405_04970/ThickWalledCylinder.lean)):
  - `hillSigmaR`, `hillSigmaTheta`, `hillSigmaZElastic`, `hillDispR`, and `hillPressure`, with `existsUnique_hillPressure_eq`, `hillLimitPressure_benchmark_bounds` ($p_{\mathrm{lim}} \in (0.1920, 0.1922)\text{ GPa}$), `hillPressure_benchmark_front_bounds` ($c^* \in (182.88, 182.90)\text{ mm}$), and `hill_benchmark_table2_bounds` matching Table 2 (`0.2060`, `0.3546`, `0.2008`).

### 2. Sign of $\ln(c^2/r^2)$ in plastic-zone hoop stress $\sigma_\theta$

- **Source location**: `paper_plasticity_2d.tex` (`arXiv:2405.04970v1`), Section 4.2, line 613.
- **Note**: For $a \le r \le c$, the printed hoop stress
  $$\sigma_\theta = \frac{2}{\sqrt{3}}\left(1 + \frac{c^2}{b^2} + \ln\frac{c^2}{r^2}\right)\sigma_y$$
  prints $+\ln(c^2/r^2)$ instead of $-\ln(c^2/r^2)$. Together with the printed radial stress $\sigma_r$ on line 612, it fails the axisymmetric 1D radial equilibrium equation $r\,\frac{\mathrm{d}\sigma_r}{\mathrm{d}r} + \sigma_r - \sigma_\theta = 0$ on $(a, c)$, yielding $-(4\sigma_y/\sqrt{3})\ln(c^2/r^2) < 0$ for every $a < r < c$ and $\sigma_y > 0$.
- **Formal Lean counterexample** ([`ThickWalledCylinder.lean`](Papers/arxiv_2405_04970/ThickWalledCylinder.lean)):
  - `printedTrescaSigma_not_equilibrium`: proves that for $0 < a < r < c$ and $0 < \sigma_y$,
    $$r\,\frac{\mathrm{d}}{\mathrm{d}r}\mathrm{printedTrescaSigmaR}(r) + \mathrm{printedTrescaSigmaR}(r) - \mathrm{printedTrescaSigmaTheta}(r) = -\frac{4\sigma_y}{\sqrt{3}}\ln\frac{c^2}{r^2} < 0.$$
- **Repaired formalization** ([`ThickWalledCylinder.lean`](Papers/arxiv_2405_04970/ThickWalledCylinder.lean)):
  - `hillSigmaThetaPlastic` and `hillSigmaTheta`, proved to satisfy exact radial equilibrium in `hill_radial_equilibrium_plastic` on $(a, c)$ and `hill_radial_equilibrium_elastic` on $(c, \infty)$ (when $0 < a \le c$).

### 3. Extraneous factor $c^2$ in plastic-zone axial stress $\sigma_z$

- **Source location**: `paper_plasticity_2d.tex` (`arXiv:2405.04970v1`), Section 4.2, line 614.
- **Note**: For $a \le r \le c$, the printed axial stress
  $$\sigma_z = \frac{4\nu c^2}{\sqrt{3}}\left(\frac{c^2}{b^2} - \ln\frac{c^2}{r^2}\right)\sigma_y$$
  contains an extraneous factor $c^2$ outside the parentheses (in addition to the extra factor of $2$ in Discrepancy 1). At the elastic–plastic interface $r = c$, the plastic branch evaluates to $\frac{4\nu c^4}{\sqrt{3}\,b^2}\sigma_y$ whereas the elastic branch on line 603 evaluates to $\frac{4\nu c^2}{\sqrt{3}\,b^2}\sigma_y$, producing a jump discontinuity at $r = c$ for every $c \in (100, 200)$ (with $\nu = 0.3$, $\sigma_y = 0.24$, $b = 200$) and breaking the plane-strain axial relation $\sigma_z = \nu(\sigma_r + \sigma_\theta)$.
- **Formal Lean counterexample** ([`ThickWalledCylinder.lean`](Papers/arxiv_2405_04970/ThickWalledCylinder.lean)):
  - `printedTrescaSigmaZ_discontinuous_at_interface`: proves that for every $c \in (100, 200)$ under the benchmark material and geometric parameters, the plastic and elastic values of `printedTrescaSigmaZ` disagree at $r = c$ and `printedTrescaSigmaZ` fails `ContinuousAt` at $c$.
- **Repaired formalization** ([`ThickWalledCylinder.lean`](Papers/arxiv_2405_04970/ThickWalledCylinder.lean)):
  - `hillSigmaZPlastic` and `hillSigmaZ`, proved continuous across $r = c$ in `hill_continuousAt_interface` and consistent with plane strain $\sigma_z = \nu(\sigma_r + \sigma_\theta)$ in `hill_planeStrain_axial_eq`.

## Source & Attribution

- **Title**: *Numerical analysis of small-strain elasto-plastic deformation using local Radial Basis Function approximation with Picard iteration*
- **Author(s)**: Filip Strniša, Mitja Jančič, Gregor Kosec
- **Copyright**: Copyright © 2024 Filip Strniša, Mitja Jančič, Gregor Kosec (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.04970 (`arXiv:2405.04970v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

All definitions and theorems are formally proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero auxiliary axioms.

**Formalized scope:**
- **Continuum plane-strain elasticity & yield criterion (Sections 2–4)**: Lamé parameters and bulk modulus identities, 3D Hooke constitutive tensor and Navier–Cauchy PDE equivalence, 2D plane-strain reduction ($\sigma_{zz} = \nu(\sigma_{xx} + \sigma_{yy})$), boundary traction operators, six-component von Mises stress equivalence to $\sqrt{3 J_2(\sigma)}$, convexity, and concrete $C^2$ benchmark fields in the elastic and plastic-yielding regimes.
- **RBF-FD discretization & advancing-front node quality (Section 3.1–3.2, 3.4)**: connection between minimum spacing, separation radius, and fill distance; uniform 12-point annulus candidate separation bounds and BFS spacing preservation; 2D cubic polynomial space dimension ($\dim \Pi_3(\mathbb{R}^2) = 10 \le n = 20$); and cubic polyharmonic spline (PHS) RBF-FD first and second partial stencil weights with cardinal-basis identities, Schwarz symmetry, Laplacian trace consistency, and exact polynomial reproduction.
- **Global Navier–Cauchy sparse block assembly (Section 3.3–3.4)**: node classification (`InteriorNode`, `TractionNode`, `EssentialNode`, `RollerXFixedNode`, `RollerYFixedNode`), $2N \times 2N$ block assembly, row sparsity bounds, global polynomial exactness, discrete error equation, and explicit 10- and 20-node cubic-unisolvent PHS saddle-point invertibility witnesses.
- **Isotropic hardening, return mapping & constant-stiffness Picard iteration (Sections 2, 4.3, 5)**: rate-independent isotropic hardening class (ideal, linear, piecewise-linear multilinear interpolation with concavity), incremental elastic predictor, unique solvability of the scalar return-mapping residual, Newton–Raphson convergence and step bounds, $J_2$ KKT complementarity, continuum/matrix incremental equilibrium vs. Picard fixed-point equivalence, Banach $Q$-linear convergence, a posteriori residual error bounds, and concrete joint benchmark witnesses.
- **Thick-walled cylinder benchmarks & perforated geometry (Sections 4–5)**: quarter-cylinder domain and polar frame; full 2D/3D verification of the closed-form Lamé linear-elastic solution and strict von Mises admissibility at $p = 0.05\text{ GPa}$; repaired Hill perfectly-plastic solution (equilibrium, interface continuity, boundary conditions, Tresca–von Mises algebraic gap, unique plastic front solvability, and certified rational enclosures matching Footnote 2 and Table 2) alongside formal counterexamples to three Section 4.2 source discrepancies; IVT root enclosures for the four-parameter interface fits (Tables 1 & 4); angular sector partitioning; and interior/boundary/disjointness geometry of the perforated quarter cylinder (Section 5).

**Out of formal deductive scope:**
- Execution of the authors' C++ / Medusa / Eigen `SparseLU` solver, Abaqus `CPE8` finite-element benchmarks, sparse matrix eigenvalue/sparsity plots, empirical wall-clock timings, and large-$N$ ($N \le 95\,346$) scattered-node numerical simulation data.

## Module Structure

| Module | Source Sections & Labels | Key Contents |
|:--- |:--- |:--- |
| [`Papers.arxiv_2405_04970`](Papers/arxiv_2405_04970/) | Full paper (`arXiv:2405.04970v1`) | Umbrella module re-exporting all seven submodules |
| [`PlaneStrainElasticity`](Papers/arxiv_2405_04970/PlaneStrainElasticity.lean) | Sec. 2 (`eq: stress`–`eq: criterion`), Sec. 3.3 (`eq:navier-u`–`eq:trac2`), Sec. 4 | Lamé/Hooke laws, Navier–Cauchy PDE equivalence, plane-strain embedding, tractions, von Mises criterion, steel parameters |
| [`RbfFdDiscretization`](Papers/arxiv_2405_04970/RbfFdDiscretization.lean) | Sec. 3.1–3.2, 3.4 (`sec:domain_discretization`, `sec:rbffd`, `eq:ansatz`–`eq:rbf-system-aug`) | Separation/fill radii, 12-candidate annulus bounds, `filterAndInsertCandidates`, $\Pi_3(\mathbb{R}^2)$ dimension, cubic-PHS partial stencil weights |
| [`NavierCauchyAssembly`](Papers/arxiv_2405_04970/NavierCauchyAssembly.lean) | Sec. 3.2–3.4 (`eq:global-system`, `eq:u1`–`eq:t2`) | `NodeKind`, $2N \times 2N$ global sparse block matrix, sparsity & exactness theorems, 10-/20-node unisolvent PHS saddle witnesses |
| [`ReturnMapping`](Papers/arxiv_2405_04970/ReturnMapping.lean) | Sec. 2 (`eq: pred`–`eq: updated`, `alg:return_mapping`), Sec. 4.3, Sec. 5 (`tab:irregular`) | `IsIsotropicHardeningCurve`, piecewise-linear hardening, scalar return mapping, Newton–Raphson convergence, $J_2$ KKT optimality |
| [`ElastoPlasticPicard`](Papers/arxiv_2405_04970/ElastoPlasticPicard.lean) | Sec. 2 (`eq: div_free_iter`, `alg:adapt`), Sec. 4.1, 4.3, 5 | Incremental loading, Picard equivalence, $Q$-linear convergence, residual error bounds, benchmark return-mapping & Picard witnesses |
| [`ThickWalledCylinder`](Papers/arxiv_2405_04970/ThickWalledCylinder.lean) | Sec. 4–4.2 (`eq: analytical l-elastic`, `eq: analytical tresca`, `eq: c determine`, `tb: res perfect`) | Quarter-cylinder domain, Lamé PDE & admissibility, repaired Hill solution & Table 2 bounds, Section 4.2 formalization notes counterexamples |
| [`CylinderBenchmarks`](Papers/arxiv_2405_04970/CylinderBenchmarks.lean) | Sec. 4.2.2–4.3 (`tab:fit`, `sec:front_shape`, `tb: res linear`, `tab:fit_linear`), Sec. 5 | Certified interface-fit root enclosures, angular sector invariance, four-cavity perforated quarter cylinder |

## Formalization Context

- **Verified mathematical statement discrepancies**: Three discrepancies in Section 4.2 (`\label{eq: analytical tresca}`, lines 595–622, and `\label{eq: c determine}`, lines 624–627, of `paper_plasticity_2d.tex`, `arXiv:2405.04970v1`) are documented in `## Formalization Notes` with compiling Lean counterexamples and repaired Hill declarations in [`ThickWalledCylinder.lean`](Papers/arxiv_2405_04970/ThickWalledCylinder.lean).
- **Minor typographical and unit slips in the source LaTeX** (normalized transparently in the Lean formalization and not classified as formalization notes):
  1. **Lowercase `e` for Young's modulus $E$**: lines 191 and 548 print lowercase $e$ in $\mu = e / (2(1+\nu))$ and $u_r$.
  2. **Subscript shifts in local update and boundary assembly**: lines 254–255 print $\mathbf{s}_{i+1}^{j+1}$ and $p_{i+1}^{j+1}$ on the right-hand side instead of index $i$; line 264 writes $\vec{r}$ for $\delta\vec{r}$; lines 284 vs. 303 mix $I_{\mathrm{max}}$ and $k_{\mathrm{max}}$; line 431 prints $n_2$ for $n_y$; line 434 prints $\vec{t}_0 = ({t_0}_x, {t_0}_x)$ for $({t_0}_x, {t_0}_y)$; line 455 omits `x` in $\mathbf{w}_i^{\partial^2}$; line 465 prints $\boldsymbol{\chi}_i^{\partial^2 y}$ for $\mathbf{w}_i^{\partial^2 y}$; and line 476 prints $t_{0x,1}$ for $t_{0x,i}$.
  3. **Unit labels (`MPa` vs. `GPa`) in Sections 4.3 and 5**: Section 4.3 (line 761) writes $\sigma_y(\overline{\varepsilon}^p) = 0.24\text{ MPa} + 10\text{ MPa}\cdot\overline{\varepsilon}^p$ ($H = 10\text{ MPa}$ on line 763), while Section 4 (line 523) sets $\sigma_y = 0.24\text{ GPa}$ and Table 3 (`\label{tb: res linear}`, lines 778–800) reports $\sigma_{\mathrm{VMS}}$ in $\text{GPa}$ (`0.25589` at $r=a$). Likewise Section 5 prints $p = 0.13\text{ MPa}$ (line 827) and $\sigma\text{ [MPa]}$ starting at `0.240` in Table 5 (`\label{tab:irregular}`, line 840) for `GPa`-scale stresses. [`ReturnMapping.lean`](Papers/arxiv_2405_04970/ReturnMapping.lean) formalizes the unit-normalized curves (`benchmarkLinearHardening`, `benchmarkLinearHardeningGPa`, `benchmarkLinearHardeningMPa`, and `syntheticHardening`).

## Build & Verification

From the repository root, run:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2405_04970'
lake exe axioms --module 'Papers.arxiv_2405_04970'
```
