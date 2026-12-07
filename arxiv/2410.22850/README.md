# Nearly Cosine Series and Generalized Trigonometric Functions (`arXiv:2410.22850v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of A. Curcio, G. Dattoli, E. Di Palma, P. Natalini, and P. E. Ricci, *"Nearly cosine series and generalized trigonometric functions"* (`arXiv:2410.22850v2`, 2024), covering every compiled definition, identity, integral representation, differential equation, figure property, Kramers–Kronig relation, and second-moment analysis in `main.tex` (with verified formal disproofs and adjusted formulations documented in `## Formalization Notes`), checked under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The items below record mathematical discrepancies found in the compiled LaTeX source `main.tex` (`arXiv:2410.22850v2`) during formalization, referenced by their compiled REVTeX equation numbers. Each entry includes a compiling disproof theorem verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) together with the corresponding amended statement.

1. **Equation (8)** (`main.tex:239`, `arXiv:2410.22850v2`)
   - *Statement discrepancy*: The compiled text writes
     $$\sin_m(x) = -x\,{}_m\hat{\chi}\sum_{r=0}^{\infty}(-1)^r\left({}_m\hat{\chi}^r x^r\right)^2\phi_0 = \sum_{r=0}^{\infty}\frac{(-1)^r}{(m+1)_{2r+2}}x^{2r+1}\cos_m(x).$$
     The middle umbral expression retains $(-1)^r$ inside the sum ($x\,{}_m\hat{\chi}\sum_{r=0}^{\infty}(-1)^r({}_m\hat{\chi}^r x^r)^2\phi_0$) but carries an extraneous leading minus sign `-` (evaluating to $-\sin_m(x)$ rather than $+\sin_m(x)$), while the right-hand expression shifts the Pochhammer denominator from $(m+1)_{2r+1}$ to $(m+1)_{2r+2}$ and multiplies by an extra factor $\cos_m(x)$. The intended odd series $\sin_m(x) = \sum_{r=0}^{\infty}\frac{(-1)^r}{(m+1)_{2r+1}}x^{2r+1}$ agrees with Eqs. (24), (25), (34), (A1), and Figs. 2, 3, and 6.
   - *Formal disproof*: `Papers.arxiv_2410_22850.eq10_literal_disproof` (and `Papers.arxiv_2410_22850.deriv_nearlySin_zero_ne_deriv_eq10LiteralRHS_zero` for all admissible `m`), proving `deriv (nearlySin 0) 0 = 1 ≠ 1 / 2 = deriv (eq10LiteralRHS 0) 0`, together with `Papers.arxiv_2410_22850.nearlySin_zero_ne_eq10LiteralRHS_zero` and `Papers.arxiv_2410_22850.nearlySin_zero_one_ne_eq10LiteralRHS_zero_one`.
   - *Repair*: `Papers.arxiv_2410_22850.nearlySin` and `Papers.arxiv_2410_22850.tendsto_umbralPair_umbralChiEGF_nearlySin`.

2. **Equation (12)** (`main.tex:296-297`, `arXiv:2410.22850v2`)
   - *Statement discrepancy*: Line 1 (`main.tex:296`) writes $\Gamma(1 + m + 2(r+k) - 2l + 1)$ in the denominator (carrying an extra $+1$), and line 2 (`main.tex:297`) places $(1+r)_{k-l}$ in the denominator rather than the numerator (compare Eq. (13) at `main.tex:306`, where $(1+r)_\alpha$ sits in the numerator).
   - *Formal disproofs*:
     - `Papers.arxiv_2410_22850.eq14_line1_disproof`: at `m = 0`, `k = 2`, `x = 0`, `iteratedDeriv 2 (nearlyCos 0) 0 = -1 ≠ -1 / 3 = eq14Line1RHS 0 2 0`.
     - `Papers.arxiv_2410_22850.eq14_line2_disproof`: at `m = 0`, `k = 4`, `x = 0`, `iteratedDeriv 4 (nearlyCos 0) 0 = 1 ≠ 1 / 4 = eq14Line2RHS 0 4 0`.
   - *Repair*: `Papers.arxiv_2410_22850.iteratedDeriv_nearlyCos_eq_sum`.

3. **Equation (15)** (`main.tex:327`, `arXiv:2410.22850v2`)
   - *Statement discrepancy*: The Taylor series $os_m^{(\nu)}(x) = \sum_{r=0}^{\infty} \frac{(-1)^r \nu_r x^{2r}}{(1+m)_{2r}}$ omits $r!$ in the denominator (compare the Borel/Laplace representation in Eq. (14), `main.tex:319`, whose integrand kernel requires $1/r!$).
   - *Formal disproof*: `Papers.arxiv_2410_22850.eq17_literal_disproof`, showing `eq17LiteralRHS 0 2 1 ≠ nearlyCosPower 0 2 1` (`eq17LiteralRHS 0 2 1 ≥ 13 / 60 > 1 / 8 ≥ nearlyCosPower 0 2 1`).
   - *Repair*: `Papers.arxiv_2410_22850.nearlyCosPower`, `Papers.arxiv_2410_22850.hasSum_nearlyCosPower`, and `Papers.arxiv_2410_22850.nearlyCosPower_eq_borel_integral`.

4. **Equation (16)** (`main.tex:332`, `arXiv:2410.22850v2`)
   - *Statement discrepancy*: The integral formula $\int_{-\infty}^{+\infty} os_m^{(\nu)}(x)\,dx = m\,\frac{\Gamma(\nu - 1/2)}{\Gamma(\nu)}\sqrt{\pi}$ omits the convergence condition $\nu < m + 1$ (in addition to $\nu > 1/2$ and $m > 0$). At $m = 1, \nu = 2$ (where $\nu = m + 1$), $os_1^{(2)}(x) = \frac{1}{2}(\frac{\sin x}{x} + \cos x)$ globally, so the symmetric improper integrals $\int_{-R}^{R} os_1^{(2)}(x)\,dx = \frac{1}{2}\int_{-R}^{R}\frac{\sin x}{x}\,dx + \sin R$ oscillate and fail to converge as $R \to \infty$.
   - *Formal disproofs*: `Papers.arxiv_2410_22850.nearlyCosPower_one_two_eq`, `Papers.arxiv_2410_22850.eq18_unrestricted_disproof`, and `Papers.arxiv_2410_22850.not_integrable_nearlyCosPower_one_two`.
   - *Repairs*: `Papers.arxiv_2410_22850.nearlyCosPower_eq_cos_integral` and `Papers.arxiv_2410_22850.tendsto_integral_nearlyCosPower_atTop` under `0 < m` and `1 / 2 < ν < m + 1` (plus `Papers.arxiv_2410_22850.tendsto_integral_nearlyCosPower_one_atTop` at `ν = 1`).

5. **Equation (19)** (`main.tex:371`, `arXiv:2410.22850v2`)
   - *Statement discrepancy*: The final expansion of $\cos_m(x)/m!$ writes $(m + 2r + 1)!$ in the denominator instead of $(m + 2r)! = \Gamma(m + 2r + 1)$.
   - *Formal disproof*: `Papers.arxiv_2410_22850.eq21_literal_disproof`, showing `nearlyCos 1 0 / Real.Gamma (1 + 1) = 1 ≠ 1 / 2 = eq21LiteralRHS 1 0`.
   - *Repairs*: `Papers.arxiv_2410_22850.hasSum_nearlyCos_div_gamma` and `Papers.arxiv_2410_22850.nearlyCos_div_gamma_eq_repaired_tsum`.

6. **Equation (20)** (`main.tex:379`, `arXiv:2410.22850v2`)
   - *Statement discrepancy*: The Gauss integral transform writes $e^{-b^2} = \frac{1}{\sqrt{\pi}}\int_{-\infty}^{+\infty} e^{-\xi^2} e^{2ib\xi x}\,d\xi$ with an extraneous factor $x$ in the exponent $2ib\xi x$.
   - *Formal disproof*: `Papers.arxiv_2410_22850.eq22_literal_disproof`, showing at `b = 1, x = 0` that `Complex.exp (-(1 : ℂ) ^ 2) = Real.exp (-1) ≠ 1 = eq22LiteralRHS 1 0`.
   - *Repair*: `Papers.arxiv_2410_22850.cexp_neg_sq_eq_gauss_integral`.

7. **Equation (22)** (`main.tex:390`, `arXiv:2410.22850v2`)
   - *Statement discrepancy*: The integral representation $\frac{\cos_m(x)}{m!} = \int_{-\infty}^{+\infty} e^{-\xi^2} e_m^{(1/2)}(2ix\xi)\,d\xi$ (and Eq. (21) at `main.tex:383`) omits the normalization prefactor $1/\sqrt{\pi}$.
   - *Formal disproof*: `Papers.arxiv_2410_22850.eq23b_literal_disproof`, showing at `m = 0, x = 0` that `(nearlyCos 0 0 : ℂ) / (Real.Gamma (0 + 1) : ℂ) = 1 ≠ √Real.pi = eq23bLiteralRHS 0 0`.
   - *Repair*: `Papers.arxiv_2410_22850.nearlyCos_div_gamma_eq_halfGauss_integral`.

8. **Equation (27), line 2** (`main.tex:454`, `arXiv:2410.22850v2`)
   - *Statement discrepancy*: The $m = 3$ differential equation writes $x\left[x^2 z'' + 6 z' + (6 + x^2) z - 6\right] = 0$, omitting the factor $x$ on $6 z'$ (compare the general $m$ equation at Eq. (41), `main.tex:577`, which has $2mx\,z' = 6x\,z'$).
   - *Formal disproof*: `Papers.arxiv_2410_22850.eq27_line2_literal_disproof`, proving the literal equation fails at $x = \pi / 2$.
   - *Repairs*: `Papers.arxiv_2410_22850.nearlyCos_three_ode_inner`, `Papers.arxiv_2410_22850.nearlyCos_three_ode`, and `Papers.arxiv_2410_22850.nearlyCos_three_ode_of_ode`.

9. **Equation (35)** (`main.tex:530`, `arXiv:2410.22850v2`)
   - *Statement discrepancy*: The compiled text writes $\cos_m^{(k)} = \left(\frac{d}{dx}\right)^k \exp_m(ix) = \mathrm{Re}\!\left[\sum_{r=0}^{\infty}(-i)^{k+r}\frac{(k)_r x^r}{(1+m)_{r+k}}\right]$. The middle expression omits $\mathrm{Re}[\cdot]$ (it is complex-valued), and the right-hand sum writes $(k)_r$ in place of $(1+r)_k$.
   - *Formal disproofs*:
     - `Papers.arxiv_2410_22850.eq33_middle_disproof`: at `m = 0, k = 1, x = 0`, `iteratedDeriv 1 (fun t ↦ complexNearlyExp 0 (Complex.I * t)) 0 = Complex.I ≠ 0 = iteratedDeriv 1 (nearlyCos 0) 0`.
     - `Papers.arxiv_2410_22850.eq33_literal_disproof`: at `m = 0, k = 2, x = 0`, `iteratedDeriv 2 (nearlyCos 0) 0 = -1 ≠ -1 / 2 = eq33LiteralRHS 0 2 0`.
   - *Repairs*: `Papers.arxiv_2410_22850.iteratedDeriv_nearlyCos_eq_re_complexNearlyExp`, `Papers.arxiv_2410_22850.iteratedDeriv_nearlyCos_eq_re_tsum`, and `Papers.arxiv_2410_22850.iteratedDeriv_nearlyCos_eq_re_tsum_neg_I`.

10. **Equation (A1), line 2** (`main.tex:590`, `arXiv:2410.22850v2`)
    - *Statement discrepancy*: The second Kramers–Kronig relation writes $\cos_m\omega = -\frac{1}{\pi}\mathrm{Re}\!\left[\int_{-\infty}^{+\infty} \frac{\sin_m(\omega')}{\omega' - \omega}\,d\omega'\right]$ with $-1/\pi$ instead of $+1/\pi$. Because the Hilbert transform is skew-involutive ($\mathcal{H}^2 = -\mathrm{Id}$), the inverse transform recovering $\cos_m$ from $\sin_m$ carries the opposite sign $+1/\pi$.
    - *Formal disproof*: `Papers.arxiv_2410_22850.eq40a_line2_literal_disproof`, proving for every `0 < m` at `ω = 0` that `(Complex.hilbertTransformPV (fun ω' ↦ (nearlySin m ω' : ℂ)) 0).re = -1 ≠ 1 = nearlyCos m 0`.
    - *Repairs*: `Papers.arxiv_2410_22850.neg_hilbertTransformPV_nearlySin` and `Papers.arxiv_2410_22850.tendsto_cauchyPV_nearlySin_repaired`.

## Source & Attribution

- **Title**: *Nearly cosine series and generalized trigonometric functions*
- **Author(s)**: A. Curcio, G. Dattoli, E. Di Palma, P. Natalini, P. E. Ricci
- **Copyright**: Copyright © 2024 A. Curcio, G. Dattoli, E. Di Palma, P. Natalini, P. E. Ricci (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.22850 (`arXiv:2410.22850v2`); arXiv math-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

### Paper Modules (`Papers/arxiv_2410_22850/`)

- `Papers/arxiv_2410_22850.lean` (`Papers.arxiv_2410_22850`): Top-level module re-exporting all six formalization modules.
- `Papers/arxiv_2410_22850/Defs.lean`: Core Pochhammer definitions, real/complex power series (`nearlyCos`, `nearlySin`, `nearlyExp`, `nearlyCosPower`, `nearlyGauss`, `nearlyHalfGauss`, `nearlyCosDerivAux`), `₁F₂` identities, smoothness and derivatives, Beta integral representations, and uniform/algebraic decay bounds (`abs_nearlyCos_le_of_pos`, `abs_nearlyCos_le_of_one_lt`, `abs_nearlySin_le_of_pos`).
- `Papers/arxiv_2410_22850/UmbralDerivatives.lean`: Section 2 (Eqs. 2–13) and Figures 1–3 — umbral operator image via `PowerSeries.umbralPair`, normalizability integral $I_m = m\pi$ (`tendsto_integral_nearlyCos_atTop`, `integral_nearlyCos_of_one_lt`, `m = 1/2` and `m = 3` specializations), Borel integral, first/higher derivative identities, and formal disproofs/repairs for Eqs. (8) and (12).
- `Papers/arxiv_2410_22850/GeneralizedFamilies.lean`: Section 3 (Eqs. 14–16) — power-umbral family `os_m^{(ν)}`, Borel integral (`nearlyCosPower_eq_borel_integral`), Eq. (15) disproof, global `m = 1, ν = 2` divergence refuting unrestricted Eq. (16) (`eq18_unrestricted_disproof`, `not_integrable_nearlyCosPower_one_two`), and repaired Beta–`₂F₁` cosine representation and improper integral (`tendsto_integral_nearlyCosPower_atTop`) for `0 < m` and `1 / 2 < ν < m + 1`.
- `Papers/arxiv_2410_22850/ExponentialRealization.lean`: Section 3 (Eqs. 17–22) and Figures 4–5 — umbral Gaussian `e_m(x)` (`nearlyGauss_one`, `nearlyGauss_pos_of_pos`, tail/sign comparisons, `integral_nearlyGauss_of_pos`), double-umbral exponential realization (`cMinusAction`, `cPlusAction`), Gauss integral transform, `nearlyHalfGauss` checks, and formal disproofs/repairs for Eqs. (19), (20), and (22).
- `Papers/arxiv_2410_22850/BesselHypergeometric.lean`: Section 4 (Eqs. 23–41) — elementary rational-trigonometric specializations for $m = 1, 2, 3$, Bessel-type ODEs (`nearlyCos_two_ode`, `nearlyCos_three_ode`, `nearlyCos_ode`), Gaussian convolution via `Polynomial.twoVarHermite` (`integral_nearlyCos_mul_gaussian`), complex exponential representation, `₁F₂`/Lommel bridge (`nearlyCos_eq_lommelS`), and formal disproofs/repairs for Eqs. (27) line 2 and (35).
- `Papers/arxiv_2410_22850/KramersKronigMoments.lean`: Appendices A–B and Figure 6 (Eqs. A1–A4, B1–B6) — elementary Lorentzian Hilbert-transform pair, Kramers–Kronig principal-value relations for `nearlyCos` and `nearlySin` (plus Eq. (A1) line 2 sign disproof/repair and $m = 0$ limits), second-moment divergence (`not_integrable_sq_mul_nearlyCos`, `tendsto_integral_sq_mul_nearlyCos_atTop`), and the formal umbral Gaussian second-moment calculation (`integral_sq_mul_exp_neg_sq`, `eq39_gamma_cancellation`).

### Supporting `PaperLib` Modules

- `PaperLib/Analysis/OrthogonalPolynomials/TwoVariableHermite.lean`: Two-variable Hermite polynomials `Polynomial.twoVarHermite`, heat equation, Gaussian iterated derivative identities (`Real.iteratedDeriv_exp_mul_sq`, `Real.iteratedDeriv_exp_sq_div`), and shifted Gaussian moments.
- `PaperLib/Analysis/SpecialFunctions/Lommel.lean`: Complex and real Lommel functions of the first kind (`Complex.lommelS`, `Real.lommelS`), power series, analyticity/smoothness, and inhomogeneous Lommel differential equations (`Complex.lommelS_ode`, `Real.lommelS_ode`).

## Typographical Notes on the Preprint

Besides the mathematical statement discrepancies recorded in `## Formalization Notes`, the compiled text of `main.tex` contains minor typographical slips handled directly in the formalization:

- `main.tex:232` (Eq. (7) intermediate line): omits `(-1)^r` and `\phi_0` (corrected on line 233).
- `main.tex:282` (Eq. (10) line 2): writes `H_m(x,y)` on the LHS with `n` on the RHS.
- `main.tex:260` (Fig. 2 caption): labels the continuous/dotted comparison curves `\cos^{(1)}_m(x)` vs. `-\frac{d \cos_m(x)}{dx}` rather than `\sin_m(x)` vs. `-\frac{d \cos_m(x)}{dx}` (as in `main.tex:250`).
- `main.tex:402` (Fig. 5 caption): writes `e^{(1/2)}_m(-x)` while the graph plots `e^{(1/2)}_m(x)` (`nearlyHalfGauss_zero_three_re_neg` witnesses the negative dip at positive `x = 3`).
- `main.tex:462` and `main.tex:479` (Eqs. (28) and (30)): internal LaTeX label indices in `main.tex` are out of order relative to the compiled REVTeX equation numbers.
- `main.tex:497` (Eq. (32) line 2): carries a factor `1/2` on an intermediate line that disappears on line 498.
- `main.tex:504`: omits the trailing `e^{kx^2}` in the inline restatement of Eq. (10).
- `main.tex:511` (Eq. (33)): writes `1 / (1 + i {}_m\hat{\chi} x)` in the resolvent denominator rather than `1 / (1 - i {}_m\hat{\chi} x)` before `\sum_{r=0}^\infty (i {}_m\hat{\chi} x)^r \phi_0 = \sum_{r=0}^\infty (ix)^r / (1+m)_r` (whereas `1 / (1 + i {}_m\hat{\chi} x)` expands with `(-1)^r` to `\exp_m(-ix)`).
