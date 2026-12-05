# Parameter Analysis in Continuous Data Assimilation for Various Turbulence Models

Lean 4 formalization of **arXiv:2409.03042v1** (*Parameter Analysis in Continuous Data Assimilation for Various Turbulence Models*, by Debora A. F. Albanez, Maicon Jose Benvenutti, Samuel Little, and Jing Tian).

## Formalization Notes

This document records mathematical and typographical discrepancies identified in `09-03.tex` (`arXiv:2409.03042v1`, <https://arxiv.org/abs/2409.03042>) during formalization, together with formalized witnesses in `Papers/arxiv-2409.03042/Errata.lean` and the amended statements proved in Lean 4 under standard Lean axioms.

### 1. Interpolant $L^2$ vs. $H^1$ Norm in Equation (6) (`09-03.tex:112` vs. `495`, `634`, `640`)

- **Compiled location**: Section 1, equation (6) (`09-03.tex:112`), versus the proofs of `Theorem 1` (`09-03.tex:495`) and `Theorem 2` (`09-03.tex:634`, `640`).
- **Issue**: Equation (6) (`09-03.tex:112`) states
  $$\|I_h(\varphi) - \varphi\|_{L^2}^2 \le c_1 h^2 \|\varphi\|_{L^2}^2 + c_2 h^4 \|\Delta \varphi\|_{L^2}^2,$$
  whereas the error estimates in `09-03.tex:495`, `634`, `640` apply
  $$\|I_h g - g\|^2 \le c_1 h^2 \|\nabla g\|^2 + c_2 h^4 \|A g\|^2$$
  so the $c_1 h^2$ term can be absorbed into $\nu \|\nabla g\|^2$ via $2\eta c_1 h^2 < \nu$ regardless of domain size $L$. When $L > 2\pi$ ($\lambda_1 < 1$), literal `09-03.tex:112` does not imply the gradient bound used in the proofs and admits counterexamples to both `Theorem 1` (`09-03.tex:464-465`) and `Theorem 2` (`09-03.tex:544-547`): on $\Omega = [0, 10\pi]^3$ ($\lambda_1 = 1/25$) with $I_h = -\mathrm{id}$, $u = 0$, $f = 0$, $\nu = \alpha = \beta = 1$, $\eta = 1/16$, $c_1 = 4$, $c_2 = 1/100$, and $h = 1$, all hypotheses of both theorems (under literal `09-03.tex:112`) hold while nonzero single-mode assimilated solutions grow exponentially ($w_B(t) = e^{(209/10400)t} w_0$, $w_N(t) = e^{(9/400)t} w_0$).
- **Counterexample and formalization**: Formalized as a genuine PDE-trajectory counterexample to both `Theorem 1` and `Theorem 2` in `erratum1_interpolant_L2_counterexample` (`Papers/arxiv-2409.03042/Errata.lean`), and repaired in `IsInterpolantApprox` (`Papers/arxiv-2409.03042/Systems.lean`) using $\|\nabla\varphi\|_{L^2}^2$ (`normVSq`) as applied in `09-03.tex:495`, `634`, `640`.

### 2. Helmholtz $D'$ Bound and Nonlinear Coefficient in `Lemma 4` (`09-03.tex:420-421`, `433-436`, `441`)

- **Compiled location**: `Lemma 4` (`09-03.tex:420-421`) and its proof (`09-03.tex:433-436`, `441`).
- **Issue**: Line `09-03.tex:433` writes
  $$\|(I + \alpha^2 A)^{-1} \tilde{B}(u, u + \alpha^2 Au)\|_{L^2} \le \frac{1}{4\pi^2 \alpha^2} \|\tilde{B}(u, u + \alpha^2 Au)\|_{H^{-2}},$$
  inserting a spurious factor $1/(4\pi^2)$ not present in equation (12) (`09-03.tex:257`, $\|(I + \alpha^2 A)^{-1} w\| \le \alpha^{-2} \|w\|_{D'}$). Line `09-03.tex:434` then propagates this $1/(4\pi^2)$ factor and omits a power of $c$ from equation (14) (`09-03.tex:278`, which has $c^2$), yielding $c^2 / (16\pi^4)$ in `09-03.tex:420-421` and `441`, whereas equation (12) and the trilinear Gagliardo–Nirenberg estimate yield $c^4$ without $16\pi^4$ as used in `Theorem 2` (`09-03.tex:550-552`, `665-667`, `682-684`).
- **Counterexample and formalization**: The intermediate proof step `09-03.tex:433` is disproved on a genuine periodic velocity field $w \in \dot{V}_0$ on $[0, 2\pi]^3$ at $\alpha = 1$ in `erratum2_nsAlpha_helmholtz_DPrime_counterexample` (`Papers/arxiv-2409.03042/Errata.lean`), and the resulting scalar coefficient gap $c^2 / (16\pi^4) < c^4$ is recorded in `erratum2_nsAlpha_lem7_coeff_gap` (an algebraic coefficient comparison; no `IsNSAlphaSol` trajectory violation is claimed for `Lemma 4`). `nsAlpha_time_deriv_integral_bound` (`Papers/arxiv-2409.03042/ReferenceEstimates.lean`) proves `Lemma 4` with the $c^4$ coefficient matching `Theorem 2`.

### 3. Formula Discrepancies in $M_2$ in `Theorem 1` (`09-03.tex:469`, `526-530`)

- **Compiled location**: `Theorem 1`, `M_2` definition (`09-03.tex:469`) and proof lines (`09-03.tex:526-530`).
- **Issue**: Three typographical discrepancies appear between the printed `M_2` formula (`09-03.tex:469`) and the proof derivation (`09-03.tex:520-530`):
  1. Line `09-03.tex:469` prints $\frac{81}{256}\frac{c^{16} M_1^5}{\nu^8 \alpha^2 \lambda_1}$ with $\alpha^2$ in the denominator, whereas the proof (`09-03.tex:520`, `526-528`) substitutes $\|\nabla u\|^8 \le (M_1 / \alpha^2)^4$ and derives $\alpha^8$.
  2. Proof lines `09-03.tex:526`, `528`, `530` omit the exponent on $M_1$ in that term, printing $M_1$ in place of $M_1^5$.
  3. Substituting `Lemma 3` (which holds verbatim with constants `6` and `2`, since squaring `09-03.tex:401` before Young's inequality directly yields $6\nu^2\|Au\|^2$ at `09-03.tex:405`) into `09-03.tex:520` and expanding at `09-03.tex:526` omits distributing the factor $3$ across $T(1 + \frac{2}{\alpha^2\lambda_1})$ (printing `1` and `2` before adding `1`, yielding `(1, 3)` at `09-03.tex:469` and `528` instead of `(3, 13/2)` when using the factor-$1/2$ bound on $\int_t^{t+T}\|Au\|^2$, while the leading coefficient `7` on $M_1 / \alpha^2$ holds).
- **Comparison & repair**: `erratum3_bardina_M2_formula_gap` (`Papers/arxiv-2409.03042/Errata.lean`) verifies on nonzero $u_0 \in \dot{V}_2$ that the literal printed `M_2` of `09-03.tex:469` is strictly smaller than the proof-derived `bardinaErrorConstM2` both at $\alpha = 1/2, F_\infty^2 = 0$ and at $\alpha = 1, F_\infty^2 = 1$ (an algebraic upper-bound comparison between the stated formula and the proof-derived bound, not a PDE-trajectory counterexample to `Theorem 1`). `bardinaErrorConstM2` (`Papers/arxiv-2409.03042/BardinaError.lean`) retains `7 * M_1 / α^2` and proves the `Theorem 1` error bound with $\alpha^8$, $M_1^5$, and `(3, 13/2)` on $F_\infty^2$.

### 4. Regularity, Integrability, and Minor Typographical Adjustments

- **Regularity and differentiability/integrability assumptions**:
  - Initial data are taken in $D(A) = \dot{V}_2$ (`u₀, w₀ : VVelField L 2`) rather than $V = \dot{V}_1$ (`09-03.tex:322, 456, 537`), and solutions are evaluated pointwise in time as `u(t), w(t) : VVelField L 2` (`\dot{V}_2`) for all $t \ge 0$ rather than in $C([0, T); V) \cap L^2([0, T]; D(A))$ (`09-03.tex:324`).
  - `gronwall_integral_bound` (`Lemma 1`) and the four PDE solution structures (`IsBardinaSol`, `IsNSAlphaSol`, `IsBardinaCDASol`, `IsNSAlphaCDASol`) assume everywhere `HasDerivAt` on $[t_0, \infty)$ (respectively $[0, \infty)$) and bundled `IntervalIntegrable` fields rather than general absolute continuity and $L^2$ weak time derivatives (`09-03.tex:324, 328`).
- **Typographical resolutions**:
  - $D(A) = \dot{V}_2$: `09-03.tex:231` prints $D(A) = \dot{V}_1$ alongside $\|u\|_{D(A)} = \|Au\|$ (`09-03.tex:234`) and $A : \dot{V}_{2s} \to \dot{V}_{2s-2}$ (`09-03.tex:225`); the formalization uses $D(A) = \dot{V}_2$.
  - Viscous term in the assimilated simplified Bardina equation (`09-03.tex:307`): printed as $\nu A v$, acting on the assimilated variable $z = w + \beta^2 A w$ per `09-03.tex:124` and `09-03.tex:475` (`IsBardinaCDASol`).
  - Exponent in $M_3$ (`09-03.tex:552`): printed as $\lambda^{\frac{1}{2}_1}$ and resolved to $\lambda_1^{1/2}$ (cf. `09-03.tex:660, 684`) in `nsAlphaErrorConstM3`.
  - Appendix Gronwall index (`Lemma 1`, `09-03.tex:948`): $(k_0 - 1)T \le t \le k_0 T$ assumes $t_0 = 0$; `gronwall_integral_bound` uses $t_0 + (k_0 - 1)T \le t \le t_0 + k_0 T$ so the inequality holds for every $t_0 \in \mathbb{R}$.

## Source & Attribution

- **Title**: *Parameter Analysis in Continuous Data Assimilation for Various Turbulence Models*
- **Author(s)**: Debora A. F. Albanez, Maicon Jose Benvenutti, Samuel Little, Jing Tian
- **Copyright**: Copyright © 2024 Debora A. F. Albanez, Maicon Jose Benvenutti, Samuel Little, Jing Tian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.03042 (`arXiv:2409.03042v1`); arXiv physics.flu-dyn (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all analytical definitions, inequalities, lemmas, and main synchronization theorems in Sections 2 and 3 of `arXiv:2409.03042v1` on the three-dimensional periodic box $\Omega = [0, L]^3$, verified entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Functional & Fourier setting (`Defs.lean`)**: periodic zero-mean divergence-free Sobolev spaces $\dot{V}_s$ (`VVelField L s`) built over `TauCeti.PDE.Mode3` and `TauCeti.PDE.fourierEval`, Stokes operator $A$ (`stokesOp`), Helmholtz inverse $(I + \alpha^2 A)^{-1}$ (`helmholtzInv`), Leray projection $\mathcal{P}$ (`lerayProjModes`), principal eigenvalue $\lambda_1 = (2\pi/L)^2$ (`lambda1`), Poincaré inequalities (`poincare_H_le_V`, `poincare_V_le_DA`), and the $D'$ smoothing bound (`normHSq_helmholtzInv_le_DPrime`).
- **Gronwall estimates (`Gronwall.lean`)**: the integral-average Gronwall lemma (`Lemma 1`, `gronwall_integral_bound`) and constant-forcing differential Gronwall decay (`differential_gronwall_decay`).
- **Nonlinear operators & PDE systems (`Systems.lean`)**: bilinear convective operator $B(u, v)$ (`bilinearBModes`), rotational convective operator $\tilde{B}(u, v)$ (`bilinearBTildeModes`), linear observational interpolant approximation (`IsInterpolantApprox`, using $\|\nabla\varphi\|_{L^2}^2$ per `09-03.tex:495`, `634`, `640`; see `## Formalization Notes` Item 1 for `09-03.tex:112`), forcing bound (`IsForceBound`), reference absorbing-ball bound $M_1$ (`refBoundM1`), and strong global solution structures (`IsBardinaSol`, `IsNSAlphaSol`, `IsBardinaCDASol`, `IsNSAlphaCDASol`).
- **Spectral truncation interpolants & explicit CDA witnesses (`ModelSolutions.lean`)**: concrete finite-mode Fourier truncation interpolant $P_N : \dot{V}_2 \to \dot{V}_0$ (`spectralTruncInterp`) satisfying `IsInterpolantApprox` (`spectralTruncInterp_approx`) while remaining strictly distinct from the $\dot{V}_2 \hookrightarrow \dot{V}_0$ inclusion (`spectralTruncInterp_ne_embed`), together with explicit nonzero time-dependent steady reference and exponentially decaying CDA solution families (`singleMode_cda_witness`) for arbitrary $\nu, \alpha, \beta, \eta > 0$.
- **Skew-symmetry & physical-space synthesis (`SkewSymmetry.lean`)**: Fourier-to-physical synthesis (`uCompPhys`, `duCompPhys`) and $L^2$-orthogonality $\langle B(u, v), v \rangle = 0$ (`bilinearBModes_skew`) and $\langle \tilde{B}(u, v), v \rangle = 0$ (`bilinearBTildeModes_skew`).
- **3D periodic Sobolev & Agmon embeddings (`SobolevEmbeddings.lean`)**: $L^6$, $L^4$, $L^3$, and Agmon $L^\infty$ embeddings on $\dot{V}_1$ and $\dot{V}_2$ (`setIntegral_pow_six_uCompPhys_le`, `setIntegral_pow_four_uCompPhys_le`, `setIntegral_cube_abs_duCompPhys_le`, `abs_uCompPhys_le_agmon`, `abs_uCompPhys_le_agmon_DA`).
- **Gagliardo–Nirenberg trilinear & Helmholtz bounds (`NonlinearBounds.lean`)**: explicit constant `gnConst` and trilinear bounds for $B$ and $\tilde{B}$ (`helmholtz_bilinearB_bound`, `abs_innerModesH_bilinearB_bound`, `helmholtz_bilinearBTilde_bound`, `abs_innerModesH_bilinearBTilde_self_bound`, `abs_innerModesH_bilinearBTilde_stokes_right_bound`, `abs_innerModesH_bilinearBTilde_stokes_left_bound`).
- **Reference a priori estimates (`ReferenceEstimates.lean`)**: exponential decay to the absorbing ball $M_1$ and local-in-time dissipation bounds for both turbulence models (`Lemma 2`, `bardina_energy_decay`, `bardina_dissipation_integral_bound`, `bardina_da_integral_bound`, `nsAlpha_energy_decay`, `nsAlpha_dissipation_integral_bound`, `nsAlpha_da_integral_bound`), together with integrated $L^2$ time-derivative estimates (`Lemma 3`, `bardina_time_deriv_integral_bound` matching `(6, 2)` verbatim; `Lemma 4`, `nsAlpha_time_deriv_integral_bound` with the $c^4$ coefficient of `Theorem 2`).
- **Simplified Bardina CDA error (`BardinaError.lean`)**: difference energy identity, pointwise Gagliardo–Nirenberg and interpolant absorption, asymptotic error constant $M_2$ (`bardinaErrorConstM2`, matching `7 M_1 / α^2` with proof-derived $\alpha^8$, $M_1^5$, and distributed `(3, 13/2)` forcing coefficients), and exponential synchronization up to parameter mismatch $|\beta^2 - \alpha^2|^2 / \beta^2$ (`Theorem 1`, `bardina_cda_long_time_error`).
- **Navier–Stokes-$\alpha$ CDA error & non-vacuity (`NSAlphaError.lean`)**: difference energy identity, trilinear rotational estimates, asymptotic error constant $M_3$ (`nsAlphaErrorConstM3`, matching `09-03.tex:550-552` verbatim with $c = \mathrm{gnConst}$), exponential synchronization up to parameter mismatch (`Theorem 2`, `nsAlpha_cda_long_time_error`), and an explicit nonzero joint satisfiability witness (`joint_hypotheses_inhabited`) with $\alpha \ne \beta$, $u_0 \ne 0$, $w_0 \ne u_0$, $f \ne 0$, and non-identity spectral truncation $I_h = P_N$.
- **Formalization notes witnesses (`Errata.lean`)**: a genuine PDE-trajectory counterexample on $[0, 10\pi]^3$ showing both main theorems fail under literal equation (6) (`09-03.tex:112`), a genuine `VVelField` counterexample to the intermediate proof step `09-03.tex:433`, and algebraic coefficient/upper-bound comparisons matching `## Formalization Notes`.

Section 4 of `arXiv:2409.03042v1` (*Numerical Simulation*) consists of Dedalus spectral numerical experiments and plots rather than mathematical theorem statements.

## Module Map

- `Papers/arxiv-2409.03042.lean` — root export module importing all submodules.
- `Papers/arxiv-2409.03042/Defs.lean` — periodic $\dot{V}_s$ spaces, Stokes and Helmholtz operators, Leray projection, and Poincaré inequalities.
- `Papers/arxiv-2409.03042/Gronwall.lean` — integral-average and differential Gronwall inequalities (`Lemma 1`).
- `Papers/arxiv-2409.03042/Systems.lean` — bilinear forms $B$, $\tilde{B}$, interpolant and forcing predicates, and PDE solution structures.
- `Papers/arxiv-2409.03042/ModelSolutions.lean` — finite-mode Fourier truncation interpolant $P_N$ and explicit nonzero CDA solution witnesses.
- `Papers/arxiv-2409.03042/SkewSymmetry.lean` — physical-space Fourier synthesis and $L^2$-orthogonality of $B$ and $\tilde{B}$.
- `Papers/arxiv-2409.03042/SobolevEmbeddings.lean` — 3D periodic $L^6$, $L^4$, $L^3$, and Agmon $L^\infty$ Sobolev embeddings.
- `Papers/arxiv-2409.03042/NonlinearBounds.lean` — Gagliardo–Nirenberg trilinear and Helmholtz-smoothed bounds for $B$ and $\tilde{B}$.
- `Papers/arxiv-2409.03042/ReferenceEstimates.lean` — reference energy decay and time-derivative bounds (`Lemma 2`, `Lemma 3`, `Lemma 4`).
- `Papers/arxiv-2409.03042/BardinaError.lean` — long-time synchronization error bound for the simplified Bardina CDA system (`Theorem 1`).
- `Papers/arxiv-2409.03042/NSAlphaError.lean` — long-time synchronization error bound for the Navier–Stokes-$\alpha$ CDA system (`Theorem 2`) and nonzero joint hypothesis non-vacuity (`joint_hypotheses_inhabited`).
- `Papers/arxiv-2409.03042/Errata.lean` — PDE-trajectory counterexample for equation (6), `VVelField` proof-step counterexample for `09-03.tex:433`, and algebraic upper-bound comparisons for `arXiv:2409.03042v1`.
- `## Formalization Notes` — mathematical and typographical discrepancies identified in `arXiv:2409.03042v1`.
