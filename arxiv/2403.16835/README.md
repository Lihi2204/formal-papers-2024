# Diffraction Tomography for a Generalized Incident Field (`arXiv:2403.16835v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Clemens Kirisits, Noemi Naujoks, and Otmar Scherzer, *Diffraction Tomography for a Generalized Incident Field* ([`arXiv:2403.16835v1`](https://arxiv.org/abs/2403.16835), 2024).

All theorems, lemmas, propositions, and definitions in this formalization are verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All numbered definitions, examples, lemmas, and theorems in Sections 2 and 3 of *Diffraction Tomography for a Generalized Incident Field* (`arXiv:2403.16835v1`) — `Example 1`, `Theorem 1`, `Definition 3.1`, `Lemma 3.1`, `Theorem 2`, `Theorem 3`, and `Lemma 3.2` — hold as stated under the standing assumptions of the paper ($k_0 > 0$ and $r_M > r_s$). Below we record two minor sign and quadrature-normalization discrepancies in auxiliary display equations of Sections 2.6 and 4, together with formal repairs and verified counterexamples.

### 1. Rotation vs. Transpose in the Rotated Incident Field (`arXiv:2403.16835v1`, `forward_model.tex:187`)

In Section 2.6 (`forward_model.tex:186-188`), for counterclockwise rotation
$R_\theta = \begin{pmatrix} \cos\theta & -\sin\theta \\ \sin\theta & \cos\theta \end{pmatrix}$ by
$\theta \in [-\pi, \pi]$, the rotated incident field is written as
$$
  u^{\mathrm{inc}}_\theta(\mathbf{r}) := u^{\mathrm{inc}}(R_\theta \mathbf{r})
  = \int_{\mathbb{S}^1} a(R_\theta^\intercal \mathbf{s})\,e^{i k_0 \mathbf{r} \cdot \mathbf{s}}\,ds.
$$
Because $\langle R_\theta \mathbf{r}, \mathbf{s}' \rangle = \langle \mathbf{r}, R_\theta^\intercal
\mathbf{s}' \rangle$, changing variables $\mathbf{s} = R_\theta^\intercal \mathbf{s}'$
($\mathbf{s}' = R_\theta \mathbf{s}$) in $u^{\mathrm{inc}}(R_\theta \mathbf{r}) = \int_{\mathbb{S}^1}
a(\mathbf{s}')\,e^{i k_0 (R_\theta \mathbf{r}) \cdot \mathbf{s}'}\,ds'$ yields
$a(R_\theta \mathbf{s})$, whereas the integral $\int_{\mathbb{S}^1} a(R_\theta^\intercal \mathbf{s})\,
e^{i k_0 \mathbf{r} \cdot \mathbf{s}}\,ds$ equals $u^{\mathrm{inc}}(R_\theta^\intercal \mathbf{r}) =
u^{\mathrm{inc}}(R_{-\theta} \mathbf{r})$ (physical counterclockwise rotation of the wave field by
angle $\theta$). All subsequent forward-model setup equations in Section 2.6
($a(R_\theta^\intercal \mathbf{s}(\varphi)) = a(\mathbf{s}(\varphi - \theta))$) use the
$a(R_\theta^\intercal \mathbf{s})$ convention corresponding to $u^{\mathrm{inc}}(R_{-\theta} \mathbf{r})$.

- **Formalized relations**: `Papers.arxiv_2403_16835.rotatedIncident_eq_generalizedIncident_comp_rotation`
  and `Papers.arxiv_2403_16835.rotatedIncident_neg_eq_generalizedIncident_rotatedBeamProfile` in
  `Papers/arxiv_2403_16835/RotatedScattering.lean`, with `rotatedBornScattered` defined using the
  `rotatedBeamProfile θ a` ($a(R_\theta^\intercal \mathbf{s})$) convention of the Section 2.6 setup
  equations.
- **Counterexample**: `Papers.arxiv_2403_16835.exists_rotatedIncident_ne_generalizedIncident_rotatedBeamProfile`
  in `Papers/arxiv_2403_16835/DiscreteBackprop.lean` ($k_0 = 1$, $\theta = \pi / 2$,
  $a(\mathbf{s}) = s_1 \in L^2(\mathbb{S}^1)$, $\mathbf{r} = (0, 1)$).

### 2. Complex Conjugation and $2\pi$ Prefactors in Discrete Quadrature (`arXiv:2403.16835v1`, `experiments.tex:34, 45, 49, 110`)

In Section 3.1 (`inversion.tex:39, 49, 55, 110`), with $e_n(\varphi) = e^{-i n \varphi}$ and
$\langle g, h \rangle = \frac{1}{2\pi} \int_{-\pi}^\pi g(\varphi)\,\overline{h(\varphi)}\,d\varphi$,
the Fourier coefficients appearing in `Lemma 3.1` and the TSVD formula in Section 3.1 are
$a_n = \langle a, \overline{e_n} \rangle = \frac{1}{2\pi} \int_{-\pi}^\pi a(\varphi)\,e_n(\varphi)\,d\varphi$
and $\langle m, e_n \rangle = \frac{1}{2\pi} \int_{-\pi}^\pi m(\theta)\,\overline{e_n(\theta)}\,d\theta$.
In Section 4.2 (`experiments.tex:45, 49`), the discrete quadrature displays write
$a_n = \frac{2\pi}{D} \sum_{\varphi \in S_D} a(\varphi)\,\overline{e_n(\varphi)}$ and
$\mathbf{m}_n(k) = \frac{2\pi}{D} \sum_{\theta \in S_D} \mathbf{m}^\delta(k, \theta)\,e_n(\theta)$,
interchanging the conjugation bar between the two sums and thereby reflecting the reconstructed
angle $\varphi \mapsto -\varphi$ in the discrete TSVD pseudoinverse formula (`experiments.tex:53`,
`rawDiscreteTsvd_eq_discreteTsvd_neg_angle`).
In addition, substituting the 2D NDFT formula (`experiments.tex:30`, which carries a $(2\pi)^{-1}$
prefactor) into the discrete Fourier-data measurement relation (`experiments.tex:26`) differs from
the expanded discrete measurement display (`experiments.tex:34`) by a factor of $2\pi$
(`simulatedMeasurement_eq_two_pi_mul_discreteMeasFromFourier_ndft2D`), and the discrete TSVD step
in `Algorithm 1` (`experiments.tex:110`) omits the $(2\pi)^{-1}$ prefactor present in the discrete
pseudoinverse display (`experiments.tex:53`).

- **Formalization**: `Papers.arxiv_2403_16835.discreteBeamCoeff`,
  `Papers.arxiv_2403_16835.discreteMeasCoeff`, `Papers.arxiv_2403_16835.discreteTsvd`, and
  exact discrete trigonometric recovery `Papers.arxiv_2403_16835.discreteTsvd_exact_recovery` in
  `Papers/arxiv_2403_16835/DiscreteBackprop.lean`.
- **Counterexample**: `Papers.arxiv_2403_16835.rawDiscreteTsvd_counterexample` in
  `Papers/arxiv_2403_16835/DiscreteBackprop.lean` ($D = 4$, $N = 1$, strictly nonvanishing beam
  coefficients on $\{-1, 0, 1\}$, and $g(\varphi) = e_1(\varphi) = e^{-i \varphi}$ evaluated at
  $\varphi = \pi / 2$).

## Source & Attribution

- **Title**: *Diffraction Tomography for a Generalized Incident Field*
- **Author(s)**: Clemens Kirisits, Noemi Naujoks, Otmar Scherzer
- **Copyright**: Copyright © 2024 Clemens Kirisits, Noemi Naujoks, Otmar Scherzer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.16835 (`arXiv:2403.16835v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

The formalization covers all analytical, operator-theoretic, and discrete-reconstruction mathematics of Sections 2–4 of `arXiv:2403.16835v1`:

1. **Forward model & Born scattering (`Defs.lean`, `RotatedScattering.lean`)**: scattering potential $f = k_0^2(n^2 - 1)$ supported in $\mathcal{B}_{r_s}(0)$, plane-wave and angular-spectrum generalized incident fields $u^{\mathrm{inc}}(\mathbf{r}) = \int_{\mathbb{S}^1} a(\mathbf{s}) e^{i k_0 \mathbf{r} \cdot \mathbf{s}}\,ds$, Gaussian beam profile (`Example 1`), Helmholtz PDE verification, Sommerfeld radiation uniqueness, outgoing 2D Green convolution for the Born approximation, measurement-line smoothness and $(1 + |r_1|)^{-1/2}$ decay ($r_M > r_s$), plane-wave superposition, and rotated illumination.
2. **Generalized Fourier diffraction theorem (`FourierDiffraction.lean`)**: derived from a general 1D Weyl Fourier-slice identity for the 2D outgoing Helmholtz fundamental solution (`WeylSlice`), establishing both the classical plane-wave Fourier diffraction relation and the generalized relation (`Theorem 1`) in $\mathcal{S}'(\mathbb{R})$ with pointwise uniqueness on $(-k_0, k_0)$, together with the $k$-space rescaling $m(k, \theta)$ and the operator equation $\mathcal{A}(g_k) = m_k$.
3. **Two-step inverse problem (`SingularSystem.lean`, `BeamConvolution.lean`)**: singular systems of compact operators (`Definition 3.1`), normal equations, Picard solvability criterion, Moore–Penrose pseudoinverse bridge, normalized periodic $L^2([-\pi, \pi])$ Fourier basis $e_n(\varphi) = e^{-i n \varphi}$, compactness and singular system of the beam-convolution operator $\mathcal{A}$ (`Lemma 3.1`), diagonalization, Fourier pseudoinverse $\mathcal{A}^\dagger m$ (`Theorem 2`), and $C^\infty$ truncated SVD ($\mathcal{A}^\dagger_N m$).
4. **Frequency coverage & backpropagation (`FrequencyGeometry.lean`, `Backpropagation.lean`)**: vertical wavenumber $\kappa(k) = \sqrt{k_0^2 - k^2}$, wave vector $\mathbf{h}(k)$, coverage map $T(\mathcal{U})$, Jacobian determinant, Banach indicatrix trichotomy (`Lemma 3.2`), Bochner–Plancherel low-pass Fourier inversion (`Theorem 3`), uniform convergence on $\mathbb{R}^2$ of two-step TSVD backpropagation $f^{\mathrm{bp}}_N$ to the low-pass approximation `lowPassApprox` as $N \to \infty$, and end-to-end convergence from rotated Born measurement traces (`end_to_end_backpropagatedSolution_tendstoUniformly`).
5. **Discrete scheme (`DiscreteBackprop.lean`)**: equidistant grids $\mathcal{I}_M, \mathcal{R}_M, S_D, \mathcal{U}_{M,D}, \mathcal{Y}_{M,D}$, 2D NDFT, discrete quadrature TSVD, discrete backpropagation (`Algorithm 1`), peak signal-to-noise ratio (PSNR), and exact recovery of degree-$\le N$ trigonometric slices when $2N < D$. Empirical plots, random Gaussian noise realizations, and visual/numeric metrics reported in Section 5 figures are numerical simulation outputs rather than formal theorems.

## Module Structure

### Paper Modules (`Papers.arxiv_2403_16835`)

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv_2403_16835.lean](Papers/arxiv_2403_16835/) | Public umbrella exporting all eight paper modules |
| [Defs.lean](Papers/arxiv_2403_16835/Defs.lean) | Sections 2.1–2.5: planar geometry, scattering potential, generalized & Gaussian incident fields (`Example 1`), Born approximation, Sommerfeld uniqueness, trace decay, disk phantom, angular Fourier transforms |
| [SingularSystem.lean](Papers/arxiv_2403_16835/SingularSystem.lean) | Section 3.1: singular systems (`Definition 3.1`), normal equations, Picard criterion, best-approximate series, Moore–Penrose bridge |
| [BeamConvolution.lean](Papers/arxiv_2403_16835/BeamConvolution.lean) | Section 3.1: normalized $L^2([-\pi, \pi])$, Fourier basis, compact beam convolution $\mathcal{A}$, `Lemma 3.1`, `Theorem 2`, TSVD |
| [RotatedScattering.lean](Papers/arxiv_2403_16835/RotatedScattering.lean) | Sections 2.3, 2.5–2.6: local $L^2$ Green kernel, Born superposition, Schwartz Born PDE, rotated incident fields |
| [FrequencyGeometry.lean](Papers/arxiv_2403_16835/FrequencyGeometry.lean) | Sections 2.5, 3.2: $\kappa$, $\mathbf{h}$, coverage map $T$, Jacobian determinant, Banach indicatrix, `Lemma 3.2` |
| [Backpropagation.lean](Papers/arxiv_2403_16835/Backpropagation.lean) | Section 3.2: Bochner–Plancherel $L^2(\mathbb{R}^2)$ Fourier operator, low-pass approximation, `Theorem 3`, uniform two-step TSVD convergence |
| [FourierDiffraction.lean](Papers/arxiv_2403_16835/FourierDiffraction.lean) | Sections 2.5–2.6, 3.1: classical & generalized Fourier diffraction (`Theorem 1`), $m(k, \theta)$, $\mathcal{A}(g_k) = m_k$, end-to-end TSVD convergence |
| [DiscreteBackprop.lean](Papers/arxiv_2403_16835/DiscreteBackprop.lean) | Sections 4–5: discrete grids, NDFT, discrete TSVD, `Algorithm 1`, PSNR, exact trigonometric recovery, and the counterexamples documented in [Formalization Notes](#formalization-notes) |

### Reusable `PaperLib` Modules

| Module | Contents |
|:--- |:--- |
| [SommerfeldConvolution.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SpecialFunctions/HankelHelmholtz/SommerfeldConvolution.lean) | Hankel derivative bounds and Schwartz convolution Helmholtz/Sommerfeld solutions |
| [WeylPotential.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SpecialFunctions/HankelHelmholtz/WeylPotential.lean) | Weyl vertical wavenumber $\gamma$, slice kernel, and bandlimited slice potential |
| [WeylSlice.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SpecialFunctions/HankelHelmholtz/WeylSlice.lean) | Weyl's 1D Fourier-slice formula for the 2D outgoing Helmholtz fundamental solution |

## Verification

- **Lean toolchain**: `v4.36.0`
- **Build & verification commands**:
  - `lake build PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.SommerfeldConvolution PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.WeylPotential PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.WeylSlice`
  - `lake exe runLinter --no-build ...`
  - `lake exe module-system Papers.arxiv_2403_16835 ...`
  - `lake exe axioms --module Papers.arxiv_2403_16835`
