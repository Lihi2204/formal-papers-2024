# Minimization of Dirichlet Energy of $j$-Degree Mappings Between Annuli

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of David Kalaj, *Minimization of Dirichlet energy of $j$-degree mappings between annuli*, *Nonlinear Analysis* (2025), DOI `10.1016/j.na.2024.113671` (`arXiv:2405.08902v2`, compiled source `DegreeJEnergy.tex`, lines 1–561).

## Scope

- **Scope**:
  - Formalizes all compiled sections and results of `arXiv:2405.08902v2` on concentric planar annuli $\mathbb{A}(1, r)$ and $\mathbb{A}(1, R)$ ($r, R > 1$, $j \in \mathbb{N}$ with $j > 0$): the $W^{1,2}$ degree-$j$ annular mapping class $\mathcal{H}_j(\mathbb{A}(1, r), \mathbb{A}(1, R))$, radial harmonic ODE classification (`\label{firsteq}`–`\label{hcirc}`), Figure 1 $j = 2$ numerical benchmark, stationary energy formulas (`\label{dgs}`–`\label{energyof}`), all four free Lagrangians (`\label{functionx}`–`\label{easi1}`), Dirichlet energy minimization in the conformal ($R = r^j$), elastic ($R > r^j$), non-elastic ($R < r^j$ under the degree-$j$ Nitsche bound), and sub-Nitsche squeezing regimes (`\label{theoj}`, Sections 4.1–4.2), and rotational uniqueness (`\label{theoj}`, Section 4.3).
  - In Theorem 1.1 (`dirichletEnergy_minimization_degreeJ_annuli`, `ae_eq_rotate_stationaryHarmonicMap_of_generalNitscheBound`, and `ae_eq_rotate_unitSqueezingHarmonicMap_of_not_generalNitscheBound`), rotational uniqueness is established unconditionally over the full $W^{1,2}$ class $\mathcal{H}_j(\mathbb{A}(1, r), \mathbb{A}(1, R))$ with no classical continuity or $C^1$ regularity assumptions on the minimizer $h$ (using Weyl's lemma and vertical $L^2$-slice convexity in the conformal case, and interior strip mollification plus 1D weak-ODE regularity bootstrap in the elastic, non-elastic, and sub-Nitsche cases); continuous-extension corollaries (`eqOn_rotate_*`) on $\overline{\mathbb{A}(1, r)}$ assuming only `ContinuousOn` are also provided.
  - Four compiled-source discrepancies in `arXiv:2405.08902v2` (the basis frequency $\cosh(j^2 \log t)$ on line 222; the inverse profile formula `\label{kina}` on line 442; the formula for $\beta$ along $G(t)$ in `\label{beta1}` on line 457; and the missing $\mathrm{Im} \ge 0$ sign condition in `\label{imaine}` and `\label{pavaru}` on lines 400 and 409) are shown not to hold as stated by explicit Lean counterexamples and repaired in full; see `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2405_08902.lean` — Root umbrella importing all formalization modules below.
- `Papers/arxiv_2405_08902/RadialHarmonicODE.lean` — Degree-$j$ Nitsche bound (`generalNitscheBound`), critical Nitsche radius $r_\circ = (R + \sqrt{R^2 - 1})^{1/j}$ (`criticalNitscheRadius`), $j$-degree radial maps (`radialDegreeJMap`), Euler–Cauchy radial Laplace ODE (`\label{firsteq}`–`\label{bulla}`), complete $C^2$ classification via $\cosh(j\log t)$ and $\sinh(j\log t)$, and Note #1 counterexample (`not_isRadialDegreeJODE_cosh_sq_two`).
- `Papers/arxiv_2405_08902/StationaryHarmonicMap.lean` — Stationary radial profile $G$ and $j$-degree harmonic map $g^\circ$, harmonicity on $\mathbb{A}(1, r)$, boundary normalization, conformal and critical specializations, monotonicity and bijectivity on $[1, r]$, and radial harmonic existence equivalence (`exists_radialDegreeJMap_harmonicOnNhd_iff_generalNitscheBound`).
- `Papers/arxiv_2405_08902/RadialHarmonic.lean` — Stationary energy constant $c_1$, first-order radial ODEs, Hilbert–Schmidt norm density of $g^\circ$, inverse profile $F = G^{-1}$, Note #2 counterexample (`stationaryInverseProfile_ne_paper_kina`), squeezing-harmonic map $g^\diamond$, global $C^1$ regularity across $|z| = 1$, and Figure 1 benchmark evaluations.
- `Papers/arxiv_2405_08902/PointwiseBounds.lean` — Squared Hilbert–Schmidt and conformal norms on $\mathbb{C} \to_{\mathbb{R}} \mathbb{C}$, polar orthonormal frame invariance, Wirtinger derivative bridges, sub-gradient inequalities, exact pointwise equality characterizations, and Note #4 counterexample (`exists_re_mul_conj_eq_zero_and_norm_mul_div_im_ne`).
- `Papers/arxiv_2405_08902/SobolevAnnulus.lean` — Planar Sobolev space $W^{1,2}$ (`MemW12Planar`), weak radial/angular derivatives, planar Dirichlet energy (`planarDirichletEnergy`), logarithmic strip transport $z = e^{x + i\tau}$, degree-$j$ annular Sobolev class $\mathcal{H}_j(\mathbb{A}(r_1, r_2), \mathbb{A}(R_1, R_2))$ (`degreeJSobolevAnnulusClass`), scaling invariance, and $j = 2$ non-empty witness.
- `Papers/arxiv_2405_08902/FreeLagrangians.lean` — Membership and exact Dirichlet energies of $g^\circ$ and $g^\diamond$, radial density evaluation, and the radial free Lagrangian identity.
- `Papers/arxiv_2405_08902/AngularAndJacobianLagrangians.lean` — Mollification and Stokes/divergence identities on logarithmic strips establishing the angular free Lagrangian identity and the Jacobian pullback identity on open annuli.
- `Papers/arxiv_2405_08902/RadialPiolaField.lean` — Globally Lipschitz $C^1$ radial Piola vector field $V(w) = P(|w|^2) w$ with $\mathrm{div}\,V(w) = N(|w|)$ and $C^2$ periodic strip Piola divergence identity.
- `Papers/arxiv_2405_08902/StripPiolaIdentity.lean` — Mollification transport establishing the almost-everywhere weak Piola divergence identity on logarithmic strips for $W^{1,2}$ maps.
- `Papers/arxiv_2405_08902/AnnularBoundaryDecay.lean` — $W^{1,2}_0$ radial decay estimates near the inner and outer boundary circles of an annulus.
- `Papers/arxiv_2405_08902/JacobianPullbackLagrangian.lean` — Boundary-layer cutoff proof of the Jacobian pullback free Lagrangian identity for $h \in \mathcal{H}_j(\mathbb{A}(r_1, r_2), \mathbb{A}(R_1, R_2))$.
- `Papers/arxiv_2405_08902/DirichletEnergyMinimization.lean` — Global Dirichlet energy lower bounds in the conformal, elastic, non-elastic, and sub-Nitsche squeezing regimes (`Sections 4.1–4.2`), plus Note #3 counterexample (`not_nonelasticBeta_eq_paper_beta1`).
- `Papers/arxiv_2405_08902/PolarODERigidity.lean` — Boundary sphere modulus recovery from $W^{1,2}_0$ traces, polar first-order ODE reduction $h(z) = c_0 G(|z|) (z / |z|)^j$, and one-dimensional radial profile uniqueness (`Section 4.3`).
- `Papers/arxiv_2405_08902/ConformalSobolevRigidity.lean` — Conformal $W^{1,2}$ rotational uniqueness (`ae_eq_rotate_pow_of_weak_conformal`) via Weyl's lemma (`HasWeakConjWirtingerDerivOn.exists_differentiableOn_ae_eq`) and vertical $L^2$-slice convexity on the logarithmic strip.
- `Papers/arxiv_2405_08902/PolarSobolevRigidity.lean` — Polar-PDE $W^{1,2}$ regularity upgrade (`exists_contDiffOn_rep_of_weak_polar_pde`) via interior strip mollification and 1D weak-ODE bootstrap (`HasWeakLineDerivOn.exists_continuousOn_ae_eq`, `HasWeakFDerivOn.contDiffOn_succ`).
- `Papers/arxiv_2405_08902/EqualityRigidity.lean` — Unconditional $W^{1,2}$ rotational uniqueness (`ae_eq_rotate_*`) and continuous-extension corollaries (`eqOn_rotate_*`) across all regimes (`Section 4.3`).
- `Papers/arxiv_2405_08902/MainTheorem.lean` — Outer-annulus harmonicity and inner-annulus unit-circle squeezing of `unitSqueezingHarmonicMap`, and the unified main theorem (`dirichletEnergy_minimization_degreeJ_annuli`, `Theorem 1.1`).
- `## Formalization Notes` — Detailed mathematical record of the four compiled-source discrepancies in `arXiv:2405.08902v2` and their Lean counterexamples.

## Source Correspondence

| Source Reference (`DegreeJEnergy.tex`) | Primary Lean 4 Declaration(s) |
|:--- |:--- |
| Section 1.1, eq. (1.1), `\mathcal{E}[h]` (lines 134–148) | `planarDirichletEnergy`, `hilbertSchmidtNormSq_fderiv_eq_wirtinger`, `two_mul_det_le_hilbertSchmidtNormSq` |
| Section 1.2, Nitsche bound (lines 155–160) | `nitscheBound`, `nitscheBound_iff`, `not_nitscheBound_iff_ratio_gt` |
| Section 1.4, `\mathcal{H}_j(\mathbb{A}, \mathbb{B})` (lines 186–192) | `degreeJSobolevAnnulusClass`, `mem_degreeJSobolevAnnulusClass_iff` |
| Section 1.4, Theorem 1.1 (`\label{theoj}`, lines 196–202) | `dirichletEnergy_minimization_degreeJ_annuli`, `exists_radialDegreeJMap_harmonicOnNhd_iff_generalNitscheBound` |
| Section 2, `\label{pm}` (lines 214–223) | `radialDegreeJMap`, `isRadialDegreeJODE`, `exists_eq_radialCoshSinhProfile_of_isRadialDegreeJODE`, `not_isRadialDegreeJODE_cosh_sq_two` |
| Section 2, $r_\circ$ (lines 224–229) | `stationaryHarmonicMap`, `stationaryRadialProfile`, `generalNitscheBound`, `criticalNitscheRadius` |
| Section 2, Figure 1 `\label{figa}` (lines 230–243) | `squeezingHarmonicMap`, `unitSqueezingHarmonicMap`, `contDiffOn_squeezingHarmonicMap`, `criticalNitscheRadius_two_seventeen_eighths` |
| Section 2.1, `\label{energyof}` (lines 246–269) | `stationaryConst`, `deriv_stationaryRadialProfile_sq`, `stationaryInverseProfile`, `planarDirichletEnergy_stationaryHarmonicMap`, `planarDirichletEnergy_squeezingHarmonicMap` |
| Section 3, `\label{functionx}`–`\label{easi1}` (lines 275–325) | `integral_radial_density_openAnnulus`, `integral_jacobian_pullback_openAnnulus`, `integral_radial_freeLagrangian_openAnnulus`, `integral_angular_freeLagrangian_openAnnulus` |
| Section 4.1(i)–(iii), `\label{general}`–`\label{kina}` (lines 328–446) | `planarDirichletEnergy_stationaryHarmonicMap_le_conformal`, `planarDirichletEnergy_stationaryHarmonicMap_le_elastic`, `planarDirichletEnergy_stationaryHarmonicMap_le_nonelastic`, `stationaryInverseProfile_ne_paper_kina` |
| Section 4.2, `\label{upsi212}` (lines 447–454) | `planarDirichletEnergy_squeezingHarmonicMap_le`, `planarDirichletEnergy_unitSqueezingHarmonicMap_le_of_not_generalNitscheBound` |
| Section 4.3, `\label{beta1}` & rotational uniqueness (lines 455–460) | `ae_eq_rotate_stationaryHarmonicMap_of_generalNitscheBound`, `ae_eq_rotate_unitSqueezingHarmonicMap_of_not_generalNitscheBound`, `eqOn_rotate_stationaryHarmonicMap_of_generalNitscheBound`, `eqOn_rotate_unitSqueezingHarmonicMap_of_not_generalNitscheBound`, `not_nonelasticBeta_eq_paper_beta1` |

## Formalization Notes

While formalizing David Kalaj, *Minimization of Dirichlet energy of $j$-degree mappings between
annuli* (`arXiv:2405.08902v2`, compiled source `DegreeJEnergy.tex`,
lines 1–561), we noted four statement discrepancies in the compiled text. Each item below cites the
exact location in `arXiv:2405.08902v2`, explains the mathematical discrepancy, and points to the
corresponding Lean 4 disproof and amended statement.

---

### 1. Radial Harmonic ODE Basis Frequency (`DegreeJEnergy.tex`, Section 2, line 222)

1. **Source location and statement (`arXiv:2405.08902v2`, Section 2, line 222)**:
   Following the Euler--Cauchy radial Laplace equation (`\label{firsteq}`, line 214),
   $$-j^2 G(t) + t G'(t) + t^2 G''(t) = 0,$$
   and its exponential reduction $-j^2 H(x) + H''(x) = 0$ under $t = e^x$, $H(x) = G(e^x)$
   (`\label{bulla}`, line 216), the unnumbered display on line 222 states:
   > `Then the general solution of \eqref{firsteq} is given by $$G(t)=a \cosh (j^2 \log(t))+b \sinh (j^2 \log (t)).$$`
2. **Note**:
   The constant-coefficient equation $-j^2 H(x) + H''(x) = 0$ has characteristic roots $\pm j$, not
   $\pm j^2$. Substituting $G(t) = a \cosh(j^2 \log t) + b \sinh(j^2 \log t)$ into
   $-j^2 G(t) + t G'(t) + t^2 G''(t)$ yields $(j^4 - j^2) G(t)$, which vanishes identically only
   when $j \in \{-1, 0, 1\}$.
3. **Counterexample theorem**:
   `Papers.arxiv_2405_08902.not_isRadialDegreeJODE_cosh_sq_two` in
   `Papers/arxiv_2405_08902/RadialHarmonicODE.lean` refutes the squared-frequency formula at
   $j = 2$, $a = 1$, $b = 0$, and $t = 2$.
4. **Amended formalization**:
   `Papers.arxiv_2405_08902.radialCoshSinhProfile` ($G(t) = a \cosh(j \log t) + b \sinh(j \log t)$),
   `Papers.arxiv_2405_08902.isRadialDegreeJODE_radialCoshSinhProfile`, and the complete $C^2$
   classification `Papers.arxiv_2405_08902.exists_eq_radialCoshSinhProfile_of_isRadialDegreeJODE`
   in `Papers/arxiv_2405_08902/RadialHarmonicODE.lean`.

---

### 2. Inverse Radial Profile Formula (`DegreeJEnergy.tex`, Section 4.1(iii), line 442)

1. **Source location and statement (`arXiv:2405.08902v2`, Section 4.1(iii), lines 441–442)**:
   > `By using change of variables $t=F(s)$, in view of`
   > `\begin{equation}\label{kina}F(\tau)=r\exp\left[\int_{1}^{\tau} \frac{1}{\sqrt{s^2+c_1}}ds\right],\end{equation} we get $$I_2=j^2\int_{1}^{R}s^2\frac{F'(s)}{F(s)}ds=j^2\int_1^r\frac{G^2(t)}{t}dt.$$`
2. **Note**:
   For the inverse $F = G^{-1} : [1, R] \to [1, r]$ of the stationary radial profile
   $G : [1, r] \to [1, R]$ satisfying $G(1) = 1$, $G(r) = R$, and
   $F'(s) / F(s) = (j^2 s^2 + c_1)^{-1/2}$ (`\label{fprims}`, line 263), integrating
   $\log F(\tau) - \log F(1) = \int_1^\tau (j^2 s^2 + c_1)^{-1/2}\,ds$ with $F(1) = 1$ gives
   $$F(\tau) = \exp\!\left(\int_1^\tau \frac{1}{\sqrt{j^2 s^2 + c_1}}\,ds\right).$$
   Equation `\label{kina}` omits the factor $j^2$ multiplying $s^2$ inside the square root (which
   is needed for the change-of-variables identity $I_2 = j^2 \int_1^R s^2 \frac{F'(s)}{F(s)}\,ds$)
   and includes an extraneous leading factor $r$, violating $F(1) = 1$ whenever $r \ne 1$.
3. **Counterexample theorem**:
   `Papers.arxiv_2405_08902.stationaryInverseProfile_ne_paper_kina` in
   `Papers/arxiv_2405_08902/RadialHarmonic.lean` shows that at $j = 2$, $r = 2$, $R = 17/8$, and
   $\tau = 1$, `stationaryInverseProfile 2 2 (17 / 8) 1 = 1` whereas the literal `\label{kina}`
   expression evaluates to $2$.
4. **Amended formalization**:
   `Papers.arxiv_2405_08902.stationaryInverseProfile_eq_exp_integral` (alongside
   `Papers.arxiv_2405_08902.deriv_stationaryInverseProfile_div`,
   `Papers.arxiv_2405_08902.integral_inv_sqrt_stationaryConst_eq_log`, and
   `Papers.arxiv_2405_08902.integral_sq_mul_deriv_stationaryInverseProfile_div`) in
   `Papers/arxiv_2405_08902/RadialHarmonic.lean`.

---

### 3. Parameter $\beta$ Along the Radial Profile (`DegreeJEnergy.tex`, Section 4.3, line 457)

1. **Source location and statement (`arXiv:2405.08902v2`, Section 4.3, lines 456–457)**:
   > `Now from \eqref{simpli11eq} we see that`
   > `$$\beta \frac{G(t) \phi'(\tau)}{r}=G'(t),$$ where, as in \eqref{beta}, \begin{equation}\label{beta1}\beta = \frac{\sqrt{j^2s^2+c_1}}{js}=\frac{\sqrt{G(t)^2+c_1}}{j G(t)}.\end{equation}`
2. **Note**:
   In Section 4.1(iii), equation `\label{beta}` (line 420) defines
   $\beta(s) = \sqrt{j^2 s^2 + c_1} / (j s)$. When substituting $s = G(t)$ in `\label{beta1}`, the
   second expression omits the factor $j^2$ multiplying $G(t)^2$ inside the square root, writing
   $\sqrt{G(t)^2 + c_1} / (j G(t))$ instead of $\sqrt{j^2 G(t)^2 + c_1} / (j G(t))$. (For
   $-j^2 \le c_1 < 0$, the quantity $G(t)^2 + c_1$ can even be negative when $1 \le G(t) < \sqrt{-c_1}$,
   whereas $j^2 G(t)^2 + c_1 \ge 0$ holds throughout.) In addition, the preceding equality on line 457
   writes $r$ in the denominator of $\beta G(t) \phi'(\tau) / r = G'(t)$ instead of the radial
   variable $t = |z|$ (matching $|g_T| = |g_\tau| / t = G(t) \phi'(\tau) / t$ from Section 3,
   line 322).
3. **Counterexample theorem**:
   `Papers.arxiv_2405_08902.not_nonelasticBeta_eq_paper_beta1` in
   `Papers/arxiv_2405_08902/DirichletEnergyMinimization.lean`.
4. **Amended formalization**:
   `Papers.arxiv_2405_08902.nonelasticBeta` ($\beta(s) = \sqrt{j^2 s^2 + c_1} / (j s)$) in
   `Papers/arxiv_2405_08902/PointwiseBounds.lean` and its use along the radial profile in
   `Papers/arxiv_2405_08902/DirichletEnergyMinimization.lean`.

---

### 4. Sign Condition in Polar Phase-Alignment Equalities (`DegreeJEnergy.tex`, Section 4.1(iii), `\label{imaine}` and `\label{pavaru}`, lines 400 and 409)

1. **Source location and statement (`arXiv:2405.08902v2`, Section 4.1(iii), `\label{imaine}` at line 400 and `\label{pavaru}` at line 409)**:
   > `\begin{equation*}\label{equat}\det[Dg]=\mbox{Im}(g_T\overline{g_N})=|g_T \overline{g_N}|\end{equation*}`
   > `if and only if`
   > `\begin{equation}\label{imaine}g_T\overline{g_N}\in \imath\mathbb{R}.\end{equation}`
   and
   > `\begin{equation*}\label{imi}|g_T|\ge |g|\mbox{Im}\left[\frac{g_T}{g}\right].\end{equation*}`
   > `The above equality is attained if and only if`
   > `\begin{equation}\label{pavaru} g_T\overline{g}\in \imath\mathbb{R}. \end{equation}`
2. **Note**:
   For a complex number $w \in \mathbb{C}$, membership $w \in i\mathbb{R}$ ($\mathrm{Re}(w) = 0$) is
   necessary for $\mathrm{Im}(w) = |w|$ but not sufficient: when $\mathrm{Re}(w) = 0$ and
   $\mathrm{Im}(w) < 0$, one has $\mathrm{Im}(w) = -|w| \ne |w|$. Exact equality $\mathrm{Im}(w) = |w|$
   holds if and only if $\mathrm{Re}(w) = 0$ and $\mathrm{Im}(w) \ge 0$ (i.e., $w \in i\mathbb{R}_{\ge 0}$).
3. **Counterexample theorem**:
   `Papers.arxiv_2405_08902.exists_re_mul_conj_eq_zero_and_norm_mul_div_im_ne` in
   `Papers/arxiv_2405_08902/PointwiseBounds.lean` witnesses $g = 1 \ne 0$ and $g_T = -i$, where
   $g_T \overline{g} = -i \in i\mathbb{R}$ yet $|g|\,\mathrm{Im}(g_T / g) = -1 \ne 1 = |g_T|$ (and
   likewise for $g_N = 1$, $g_T = -i$, where $\mathrm{Im}(g_T \overline{g_N}) = -1 \ne 1 = |g_T \overline{g_N}|$).
4. **Amended formalization**:
   `Papers.arxiv_2405_08902.det_eq_norm_mul_norm_polar_iff` and
   `Papers.arxiv_2405_08902.norm_mul_div_im_eq_iff` in `Papers/arxiv_2405_08902/PointwiseBounds.lean`,
   requiring both vanishing real part and nonnegative imaginary part.

## Source & Attribution

- **Title**: *Minimization of Dirichlet energy of j−degree mappings between annuli*
- **Author(s)**: David Kalaj
- **Copyright**: Copyright © 2025 David Kalaj (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.08902 (`arXiv:2405.08902v2`); DOI: https://doi.org/10.1016/j.na.2024.113671; *Nonlinear Analysis* (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
