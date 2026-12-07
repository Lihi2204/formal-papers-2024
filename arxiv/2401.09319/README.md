# Formalization of arXiv:2401.09319v1 — *Positive solutions of a critical equation in sub-Finsler geometry*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two minor missing constant factors in the compiled LaTeX source
`main.tex` (`arXiv:2401.09319v1`, Nicola Garofalo and Paolo Salani,
*Positive solutions of a critical equation in sub-Finsler geometry*), together with compiling Lean
counterexamples and the amended statements.

### 1. Missing Dimension Factor $m$ in the Critical Yamabe Solution Amplitude

- **Source location**: `main.tex` (`arXiv:2401.09319v1`), Section 1,
  Theorem `\ref{T:yam}`, equation `\eqref{yam}` (line 434), and Section 2, proof of Theorem
  `\ref{T:yam}` (line 677).
- **Note**: Equation `\eqref{yammyammy}` (line 673) correctly establishes that
  $\rho = K^{1/4}$ satisfies
  $$\mathscr{L}_{\Phi, \Psi}(\rho^{-(2(k - 1) + m)}) = -m(m + 2(k - 1))\varepsilon^2 \rho^{-(2(k + 1) + m)}.$$
  Under the critical scaling $u = \lambda^{\frac{m + 2(k - 1)}{4}} \rho^{-(m + 2(k - 1))}$ for
  $\mathscr{L}_{\Phi, \Psi}(u) = -u^{\frac{m + 2(k + 1)}{m + 2(k - 1)}}$, matching the prefactor
  $\lambda$ in `\eqref{yammyammy}` requires $\lambda = m(m + 2(k - 1))\varepsilon^2$. In
  `\eqref{yam}` (line 434) and line 677, the factor $m$ is omitted from the numerator, yielding
  $$K_{\varepsilon, \sigma_0}^{\mathrm{unscaled}}(z, \sigma) = \left(\frac{(m + 2(k - 1))\varepsilon^2}{(\varepsilon^2 + \Phi^0(z)^2)^2 + 16\Psi^0(\sigma + \sigma_0)^2}\right)^{\frac{m + 2(k - 1)}{4}},$$
  which instead solves $\mathscr{L}_{\Phi, \Psi}(u) = -m u^{\frac{m + 2(k + 1)}{m + 2(k - 1)}}$
  whenever $m \neq 1$.
- **Compiling counterexample**: In [`ErrataWitnesses.lean`](Papers/arxiv_2401_09319/ErrataWitnesses.lean), on
  $\mathbb{R}^2 \times \mathbb{R}^1$ ($m = 2$, $k = 1$) equipped with the standard Euclidean
  Minkowski norms $\Phi(z) = \|z\|$ and $\Psi(\sigma) = \|\sigma\|$ and parameters $\varepsilon = 1$,
  $\sigma_0 = 0$, the unscaled function `yamabeSolutionUnscaled` satisfies
  $\mathscr{L}_{\Phi, \Psi}(u)(0, 0) = -4\sqrt{2}$ (`baouendiGrushinFinsler_yamabeSolutionUnscaled_origin`),
  whereas $-u(0, 0)^3 = -2\sqrt{2}$ (`not_yamabe_unscaled_formula`).
- **Formalized statement**: In [`Operators.lean`](Papers/arxiv_2401_09319/Operators.lean) (`yamabeSolution`) and
  [`YamabeSolution.lean`](Papers/arxiv_2401_09319/YamabeSolution.lean) (`yamabeSolution_solves_yamabe`), the numerator is
  $m(m + 2(k - 1))\varepsilon^2$, which satisfies
  $\mathscr{L}_{\Phi, \Psi}(K_{\varepsilon, \sigma_0}) = -K_{\varepsilon, \sigma_0}^{\frac{m + 2(k + 1)}{m + 2(k - 1)}}$
  everywhere on $\mathbb{R}^m \times \mathbb{R}^k$ for all $m, k \ge 1$ and $\varepsilon > 0$.

### 2. Missing Factor of $2$ in Euler's Identity for $M^2$ and Resulting Ellipticity Bounds

- **Source location**: `main.tex` (`arXiv:2401.09319v1`), Section 3, display equations on lines 732 and 736.
- **Note**: Because $M^2$ is positively homogeneous of degree $2$ (whereas $\frac{1}{2} M^2$
  is the squared-energy functional whose gradient satisfies $\langle \nabla(\frac{1}{2}M^2)(\xi), \xi \rangle = M(\xi)^2$),
  Euler's theorem for $M^2$ gives $\langle \nabla(M^2)(\xi), \xi \rangle = 2 M(\xi)^2$ rather than
  $M(\xi)^2$. Consequently, when $\alpha \|\xi\| \le M(\xi) \le \beta \|\xi\|$, the two-sided
  ellipticity inequality reads $2\alpha^2 \|\xi\|^2 \le \langle \nabla(M^2)(\xi), \xi \rangle \le 2\beta^2 \|\xi\|^2$
  rather than $\alpha^2 \|\xi\|^2 \le \langle \nabla(M^2)(\xi), \xi \rangle \le \beta^2 \|\xi\|^2$.
- **Compiling counterexample**: In [`ErrataWitnesses.lean`](Papers/arxiv_2401_09319/ErrataWitnesses.lean), for the
  Euclidean Minkowski norm $M(\xi) = \|\xi\|$ on $\mathbb{R}^1$ (with $\alpha = \beta = 1$) at the
  unit vector $\xi = e_0$, `inner_gradient_sq_norm_unit` proves $\langle \nabla(M^2)(e_0), e_0 \rangle = 2$,
  refuting both $\langle \nabla(M^2)(\xi), \xi \rangle = M(\xi)^2$ (`not_inner_gradient_sq_eq_sq`) and
  $\langle \nabla(M^2)(\xi), \xi \rangle \le \beta^2 \|\xi\|^2$ (`not_ellipticity_without_two`).
- **Formalized statement**: `minkowski_euler_sq_gradient` and `minkowski_ellipticity_bounds` in
  [`Operators.lean`](Papers/arxiv_2401_09319/Operators.lean) (proved via `FinslerGeometry.IsC2MinkowskiNorm.inner_gradient_sq_self`
  and `FinslerGeometry.IsC2MinkowskiNorm.inner_gradient_sq_bounds` in
  `PaperLib/Geometry/Finsler/DualCalculus.lean`) establish $\langle \nabla(M^2)(\xi), \xi \rangle = 2 M(\xi)^2$
  and $2\alpha^2 \|\xi\|^2 \le \langle \nabla(M^2)(\xi), \xi \rangle \le 2\beta^2 \|\xi\|^2$.

*(Note: Equation `\eqref{dual0}` on line 326 also contains a typographical slip writing $\Phi(\eta) = 1$ in place of $\Psi(\eta) = 1$ inside the supremum defining $\Psi^0(\sigma)$; the intended dual-norm formula is stated accurately in `\eqref{dual}` on line 699 and formalized via `FinslerGeometry.dualNorm`.)*

## Source & Attribution

- **Title**: *Positive solutions of a critical equation in sub-Finsler geometry*
- **Author(s)**: Nicola Garofalo and Paolo Salani
- **Copyright**: Copyright © 2025 Nicola Garofalo and Paolo Salani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.09319 (`arXiv:2401.09319v1`); DOI: https://doi.org/10.1090/proc/17072; *Proc. Amer. Math. Soc.* (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Root module**: [`Papers/arxiv_2401_09319.lean`](Papers/arxiv_2401_09319/) (`Papers.arxiv_2401_09319`)
- **Upstream modules**: `Mathlib` and `PaperLib.Geometry.Finsler.{DualCalculus,Laplacian}`
- **Scope**: Formalizes all mathematical definitions, propositions, lemmas, the main theorem (`Theorem \ref{T:yam}`), and Appendix Minkowski-norm identities in `main.tex` (`arXiv:2401.09319v1`). The open uniqueness and Sobolev-extremal conjecture mentioned in Section 1 (line 439) is noted for future work in the paper and is not assumed in any theorem.

## Mathematical Overview & Highlights

1. **Anisotropic Dilations, Gauges & Sub-Finsler Operators ([`Operators.lean`](Papers/arxiv_2401_09319/Operators.lean))**:
   - Defines the anisotropic Carnot-type dilations $\delta_t(z, \sigma) = (t z, t^{\alpha + 1} \sigma)$ (`anisotropicDilation`), homogeneous dimension $Q_\alpha = m + (\alpha + 1)k$ (`homogeneousDim`), primal and dual anisotropic Minkowski gauges $\Theta, \Theta^0$ (`anisotropicGauge`, `anisotropicDualGauge`), partial Finsler Laplacians $\Delta_\Phi, \Delta_\Psi$ (`partialFinslerLaplacianZ`, `partialFinslerLaplacianSigma`), and the sub-Finsler Baouendi–Grushin operators $\mathscr{L}_{\Phi, \Psi, \alpha}$ and $\mathscr{L}_{\Phi, \Psi}$ (`baouendiGrushinFinslerAlpha`, `baouendiGrushinFinsler`).
   - Proves dilation homogeneity (`anisotropicGauge_anisotropicDilation`, `anisotropicDualGauge_anisotropicDilation`), the primal-dual gauge symmetry of Remark 1.1 (`anisotropicDualGauge_eq_anisotropicGauge_dualNorm`), the anisotropic Legendre supremum representation of $\Theta^0(z, \sigma)^{\alpha + 1}$ (`anisotropicDualGauge_rpow_eq_sSup`), positive $1$-homogeneity and vertical translation invariance of $\mathscr{L}_{\Phi, \Psi}$ (`baouendiGrushinFinsler_const_mul_nonneg`, `baouendiGrushinFinsler_comp_add_sigma`), Euclidean collapse to $\Delta_z u + \frac{\|z\|^2}{4} \Delta_\sigma u$ (`baouendiGrushinFinsler_norm_eq_euclidean`), and all Appendix Minkowski-norm identities (`minkowskiNorm_equiv_bounds`, `minkowski_cauchy_schwarz`, `minkowski_gradient_dualNorm_unit`, `minkowski_dualNorm_gradient_unit`, `minkowski_euler_gradient`, `bellettini_paolini_inversion_one`, `bellettini_paolini_inversion_two`, `minkowski_euler_sq_gradient`, `minkowski_ellipticity_bounds`, `ferone_kawohl_radial`).
2. **Chain Rules & Intertwining Reduction ([`ChainRule.lean`](Papers/arxiv_2401_09319/ChainRule.lean))**:
   - Proves Lemma 2.1 (`baouendiGrushinGradSq_comp`, `baouendiGrushinFinslerAlpha_comp`, `baouendiGrushinFinslerAlpha_comp_of_ne_zero`), the radial power ODE $F''(t) + \frac{Q - 1}{t} F'(t) = 0$ (`intertwiningProfile_ode`), Lemma 2.2 (`baouendiGrushinGradSq_rpow_kernel`, `baouendiGrushinFinslerAlpha_rpow_kernel`), and Proposition 2.3 (`intertwining_of_magic_equation`), reducing the intertwining equation for $\rho = K^{1/(2(\alpha+1))}$ to the auxiliary nonlinear PDE for $K$.
3. **Explicit Positive Entire Yamabe Solutions ([`YamabeSolution.lean`](Papers/arxiv_2401_09319/YamabeSolution.lean))**:
   - Evaluates the anisotropic gradient energy (`baouendiGrushinGradSq_yamabeKernel`, Lemma 2.5) and sub-Finsler Baouendi–Grushin operator (`partialFinslerLaplacianZ_yamabeKernel`, `partialFinslerLaplacianSigma_yamabeKernel`, `baouendiGrushinFinsler_yamabeKernel`, Lemma 2.6) on $K(z, \sigma) = (\varepsilon^2 + \Phi^0(z)^2)^2 + 16\Psi^0(\sigma)^2$ globally on $\mathbb{R}^m \times \mathbb{R}^k$ (including across $\{z = 0\}$ and $\{\sigma = 0\}$).
   - Proves Theorem 2.4 (`yamabeKernel_solves_magicone`), the $\alpha = 1$ intertwining identity (`yamabeKernel_rpow_quarter_intertwining`), and Theorem 1.2 (`yamabeSolution_zero_solves_yamabe`, `yamabeSolution_solves_yamabe`), establishing that the two-parameter family
     $$K_{\varepsilon, \sigma_0}(z, \sigma) = \left(\frac{m(m + 2(k - 1))\varepsilon^2}{(\varepsilon^2 + \Phi^0(z)^2)^2 + 16\Psi^0(\sigma + \sigma_0)^2}\right)^{\frac{m + 2(k - 1)}{4}}$$
     is a positive entire solution of $\mathscr{L}_{\Phi, \Psi}(u) = -u^{\frac{m + 2(k + 1)}{m + 2(k - 1)}}$ on $\mathbb{R}^m \times \mathbb{R}^k$, verified on both the Euclidean Baouendi–Grushin operator (`yamabeSolution_solves_yamabe_euclidean`) and a non-Riemannian $\ell^4$ sub-Finsler operator (`yamabeSolution_solves_yamabe_ell4Norm2`).
4. **Counterexamples for Source Statement Discrepancies ([`ErrataWitnesses.lean`](Papers/arxiv_2401_09319/ErrataWitnesses.lean))**:
   - Provides compiling Lean counterexamples on genuine Euclidean and Minkowski carriers for the two missing constant factors documented in `## Formalization Notes`.

## Source-to-Lean Correspondence

| Paper Item (`main.tex`, `arXiv:2401.09319v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, Dilations & dimension `\eqref{dil}`, `\eqref{Q}` (lines 336–346) | `Operators.lean` | `anisotropicDilation`, `anisotropicDilation_one`, `anisotropicDilation_mul`, `homogeneousDim`, `homogeneousDim_one`, `two_lt_homogeneousDim` |
| Sec. 1, Gauges & Remark `\ref{R:ag}` `\eqref{theta}`, `\eqref{theta0}` (lines 363–388) | `Operators.lean` | `anisotropicGauge`, `anisotropicDualGauge`, `anisotropicGauge_anisotropicDilation`, `anisotropicDualGauge_anisotropicDilation`, `anisotropicDualGauge_eq_anisotropicGauge_dualNorm`, `anisotropicDualGauge_rpow_eq_sSup` |
| Sec. 1, Operators `\eqref{Fel2}`–`\eqref{bg}` (lines 392–402) | `Operators.lean` | `partialFinslerLaplacianZ`, `partialFinslerLaplacianSigma`, `baouendiGrushinFinslerAlpha`, `baouendiGrushinFinsler`, `baouendiGrushinFinsler_norm_eq_euclidean` |
| Sec. 1, Theorem `\ref{T:yam}` & `\eqref{yamme}`, `\eqref{yam}` (lines 426–437) | `Operators.lean`, `YamabeSolution.lean`, `ErrataWitnesses.lean` | `yamabeSolution`, `yamabeSolution_pos`, `yamabeSolution_solves_yamabe`, `yamabeSolutionUnscaled`, `baouendiGrushinFinsler_yamabeSolutionUnscaled`, `not_yamabe_unscaled_formula` |
| Sec. 2, Lemma `\ref{L:cra}` `\eqref{crgrada}`, `\eqref{cra}` (lines 465–474) | `ChainRule.lean` | `baouendiGrushinGradSq_comp`, `baouendiGrushinFinslerAlpha_comp`, `baouendiGrushinFinslerAlpha_comp_of_ne_zero` |
| Sec. 2, Profile ODE `\eqref{F}`, `\eqref{ode}` (lines 476–494) | `ChainRule.lean` | `intertwiningProfile`, `hasDerivAt_intertwiningProfile`, `hasDerivAt_deriv_intertwiningProfile`, `intertwiningProfile_ode` |
| Sec. 2, Lemma `\ref{L:yam1a}` `\eqref{rhoa}`–`\eqref{yam2a}` (lines 496–510) | `ChainRule.lean` | `baouendiGrushinGradSq_rpow_kernel`, `baouendiGrushinFinslerAlpha_rpow_kernel` |
| Sec. 2, Proposition `\ref{P:magic}` `\eqref{magic}`, `\eqref{gummy}` (lines 530–556) | `ChainRule.lean` | `intertwining_of_magic_equation` |
| Sec. 2, Theorem `\ref{T:main}` `\eqref{magicone}`, `\eqref{rho}` (lines 563–575, 654–667) | `Operators.lean`, `YamabeSolution.lean` | `yamabeKernel`, `yamabeKernel_pos`, `yamabeKernel_solves_magicone` |
| Sec. 2, Lemma `\ref{L:yam3}` (lines 585–621) | `YamabeSolution.lean` | `baouendiGrushinGradSq_yamabeKernel` |
| Sec. 2, Lemma `\ref{L:yam2}` `\eqref{delphiK}`, `\eqref{fBK}` (lines 623–650) | `YamabeSolution.lean` | `partialFinslerLaplacianZ_yamabeKernel`, `partialFinslerLaplacianSigma_yamabeKernel`, `baouendiGrushinFinsler_yamabeKernel` |
| Sec. 2, Proof of Theorem `\ref{T:yam}` `\eqref{yammyammy}` (lines 670–684) | `YamabeSolution.lean` | `yamabeKernel_rpow_quarter_intertwining`, `yamabeSolution_zero_solves_yamabe`, `yamabeSolution_solves_yamabe`, `yamabeSolution_solves_yamabe_euclidean`, `yamabeSolution_solves_yamabe_ell4Norm2` |
| Sec. 3, Appendix Minkowski-norm properties `\eqref{equinorm}`–`\eqref{hom}`, Lemma `\ref{L:BP}`, Proposition `\ref{P:fin}` (lines 691–750) | `Operators.lean`, `ErrataWitnesses.lean` | `minkowskiNorm_equiv_bounds`, `minkowski_cauchy_schwarz`, `minkowski_gradient_dualNorm_unit`, `minkowski_dualNorm_gradient_unit`, `minkowski_euler_gradient`, `bellettini_paolini_inversion_one`, `bellettini_paolini_inversion_two`, `minkowski_euler_sq_gradient`, `minkowski_ellipticity_bounds`, `ferone_kawohl_radial`, `not_inner_gradient_sq_eq_sq`, `not_ellipticity_without_two` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| [`Papers/arxiv_2401_09319/Operators.lean`](Papers/arxiv_2401_09319/Operators.lean) | 931 |
| [`Papers/arxiv_2401_09319/ChainRule.lean`](Papers/arxiv_2401_09319/ChainRule.lean) | 440 |
| [`Papers/arxiv_2401_09319/YamabeSolution.lean`](Papers/arxiv_2401_09319/YamabeSolution.lean) | 482 |
| [`Papers/arxiv_2401_09319/ErrataWitnesses.lean`](Papers/arxiv_2401_09319/ErrataWitnesses.lean) | 145 |
| [`Papers/arxiv_2401_09319.lean`](Papers/arxiv_2401_09319/) | 89 |
| **Total (`Papers/arxiv-2401.09319*`)** | **2,087** |
