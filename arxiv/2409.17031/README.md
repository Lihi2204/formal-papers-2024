# Formalization of `arXiv:2409.17031v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mohsen Fathi, J. R. Villanueva, Thiago R. P. Caramês, and Alejandro Morales-Díaz, *"Null geodesics around a black hole with weakly coupled global monopole charge"* (`arXiv:2409.17031v2`, Annals of Physics **472** (2025) 169863, DOI: `10.1016/j.aop.2024.169863`).

## Source & Attribution

- **Title**: *Null geodesics around a black hole with weakly coupled global monopole charge*
- **Author(s)**: Mohsen Fathi, J. R. Villanueva, Thiago R. P. Caramês, Alejandro Morales-Díaz
- **Copyright**: Copyright © 2024 Mohsen Fathi, J. R. Villanueva, Thiago R. P. Caramês, Alejandro Morales-Díaz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.17031 (`arXiv:2409.17031v2`); DOI: https://doi.org/10.1016/j.aop.2024.169863; arXiv gr-qc (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

- **Kernel footprint**: Every theorem in `Papers.arxiv_2409_17031` and its supporting `PaperLib` module [`PaperLib.Analysis.SpecialFunctions.Hypergeometric.LauricellaD`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SpecialFunctions/Hypergeometric/LauricellaD.lean) is proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.
- **Analytical Scope**: The formalization covers the metric ansatz of Section 2 (`arXiv:2409.17031v2`, taken from the weak-coupling perturbative field-equation solution cited in the paper), the full horizon and infinite-redshift cubic classification, the `(3, 1)` Lorentzian metric and Lagrangian geodesic formalism of Section 3, radial null geodesics and Lauricella Euler integral formulas of Section 3.1, photon sphere / circular periods / effective potential turning points / OFK & OSK angular trajectories / gravitational light deflection `\hat{υ}` / critical orbit divergence of Section 3.2, and EHT M87* and Sgr A* shadow diameter constraints of Section 4. Numerical curve plotting and numerical root-inversion interpolation for Figures 1–11 are outside theorem scope, while the underlying analytical inequalities, monotonicities, asymptotic comparisons, and parameter exclusions are proved formally.
- **Discrepancies**: Several algebraic misprints, absolute-value/domain assumptions, and normalization discrepancies in `arXiv:2409.17031v2` are repaired cleanly in the main theorems and refuted with compiling counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2409_17031/ErrataCounterexamples.lean); see [Formalization Notes](#formalization-notes).

## Module Map

### Supporting Foundation (`PaperLib`)

| Module | Contents |
| :--- | :--- |
| [`PaperLib/Analysis/SpecialFunctions/Hypergeometric/LauricellaD.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SpecialFunctions/Hypergeometric/LauricellaD.lean) | Analytic multivariate Lauricella series $F_D^{(n)}$, complete Euler integrals `lauricellaDEuler` / `lauricellaDEulerReal`, conjugate-pair identities, and `[0, w]` incomplete Euler reductions |

### Paper Modules (`Papers.arxiv_2409_17031`)

| Module | Contents | Source (`Article_main.tex`) |
| :--- | :--- | :--- |
| [`Papers/arxiv_2409_17031.lean`](Papers/arxiv_2409_17031/) | Public umbrella re-exporting all formalization modules | Entire article |
| [`Defs.lean`](Papers/arxiv_2409_17031/Defs.lean) | `MonopoleBHParams`, metric functions `invMetricA`/`metricA`/`lapseB`, cubic polynomials, potentials, `orbitalPolyFour`, `orbitalPolyEight` | Sec. 2–3.2, Eqs. (260)–(263), (367), (447)–(469) |
| [`Horizons.lean`](Papers/arxiv_2409_17031/Horizons.lean) | Discriminants, Vieta and Cardano root classification, `eventHorizon`, `outerRedshiftRadius`, `α_*` ordering | Sec. 2, Eqs. (265)–(338) |
| [`LagrangianGeodesics.lean`](Papers/arxiv_2409_17031/LagrangianGeodesics.lean) | Smooth `(3, 1)` Lorentzian metric, time orientation, kinetic Lagrangian geodesics, conservation laws, equatorial ODEs | Sec. 2–3, Eqs. (255), (346)–(375), (444) |
| [`PhotonSphereAndOrbits.lean`](Papers/arxiv_2409_17031/PhotonSphereAndOrbits.lean) | Photon sphere `r_p`, `b_p`, periods `T_τ`/`T_t`, unimodal `V_0`, turning-point classification (`b > b_p`, `b = b_p`, `b < b_p`) | Sec. 3.2.1 & 4, Eqs. (470)–(532) |
| [`RadialNullGeodesics.lean`](Papers/arxiv_2409_17031/RadialNullGeodesics.lean) | Radial null `τ(r)` and `t(r)`, repaired `F_D^{(7)}` / `F_D^{(6)}` formulas, horizon divergence dichotomy | Sec. 3.1, Eqs. (385)–(434) |
| [`TurningPointsAndDeflectingOrbits.lean`](Papers/arxiv_2409_17031/TurningPointsAndDeflectingOrbits.lean) | Turning points `r_d`, `r_f`, `P_8` cofactor/cubic factorizations, `ofkDeltaPhi`, `oskDeltaPhi`, FTC verification | Sec. 3.2.2, Eqs. (483)–(585) |
| [`LightDeflectionAndCriticalOrbits.lean`](Papers/arxiv_2409_17031/LightDeflectionAndCriticalOrbits.lean) | Light deflection `\hat{υ}`, improper integrability on `(r_d, ∞)`, Schwarzschild positivity, `b → ∞` limit `π (1/√δ - 1)`, `b = b_p` divergence | Sec. 3.2.3–3.2.4, Eq. (596), Fig. 6, l. 638 |
| [`DeflectionLauricella.lean`](Papers/arxiv_2409_17031/DeflectionLauricella.lean) | Repaired 11-parameter Lauricella `F_D^{(11)}` Euler formulas for OFK, OSK, and `\hat{υ}` (complex and split real-root) | Sec. 3.2.2–3.2.3, Eqs. (544)–(619) |
| [`ObservationalConstraints.lean`](Papers/arxiv_2409_17031/ObservationalConstraints.lean) | EHT M87* and Sgr A* shadow bands, `α = 0` shadow formula, strict `α`-anti-monotonicity of `b_p` and `d_sh^theo / M`, parameter bounds | Sec. 4, Eq. (686), Fig. 11 |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2409_17031/ErrataCounterexamples.lean) | Concrete counterexamples on `MonopoleBHParams` refuting printed misprints and overbroad claims | Sec. 2–3.2 |
| [Formalization Notes](#formalization-notes) | Detailed list of source statement discrepancies, counterexamples, and repaired statements | `Article_main.tex` |

## Formalization Notes

This document records algebraic misprints, sign/normalization slips, and overbroad boundary statements observed during the Lean 4 formalization of Mohsen Fathi, J. R. Villanueva, Thiago R. P. Caramês, and Alejandro Morales-Díaz, *"Null geodesics around a black hole with weakly coupled global monopole charge"* (`arXiv:2409.17031v2`, `Article_main.tex`). Each item below is accompanied by a compiling formal counterexample on `MonopoleBHParams` (verified under standard Lean axioms) and the corresponding repaired statement in `Papers.arxiv_2409_17031`.

---

### 1. Spurious Absolute Value in Horizon and Redshift Vieta Angles (`Article_main.tex`, Sec. 2, Eqs. (282) and (330))

- **Printed claim**: Eqs. (282) and (330) write
  $$\varphi_0 = \frac{1}{3} \arccos\!\left(\left|1 \mp \frac{3 r_c^2}{2 r_s^2}\left[1 - \frac{\delta}{\delta_c}\right]\right| \frac{r_s^3}{(r_s^2 \mp r_c^2)^{3/2}}\right)$$
  and analogously wrap the inner numerator of $\overline{\varphi}_0$ inside $|\cdot|$.
- **Discrepancy**: In the trigonometric three-real-root branch (`discr ≥ 0`), taking $|\cdot|$ flips the sign of the $\arccos$ argument whenever the inner linear-in-$\delta$ factor is strictly negative, shifting $\varphi_0$ away from the true Vieta root angle and yielding a non-root of $g^{rr} = 0$.
- **Counterexample (`erratum_angroot_abs_counterexample` in `ErrataCounterexamples.lean`)**: On `angrootBadParams` ($M = 1$, $\Delta = 3/10$, $\alpha = -3/2$), the inner expression equals $-11783/16000 < 0$, and the $|\cdot|$-clamped `paperHorizonTwoAbs` strictly exceeds `eventHorizon`, giving `horizonCubic.toPoly.eval (paperHorizonTwoAbs p) > 0`.
- **Repaired formulation (`Horizons.lean`)**: `horizonCubic_vietaAngle_eq_angroot` and `redshiftCubic_vietaAngle_eq_angroot2` omit the outer absolute value across the full `α ≤ 0` and three-real-root parameter space, matching the $|\cdot|$ form under explicit nonnegativity of the inner factor.

---

### 2. Zero-Coupling (`α = 0`) Horizon Formula (`Article_main.tex`, Sec. 2, line 299)

- **Printed claim**: Line 299 states that for $\alpha = 0$, the single horizon radius is given by $r_+ = r_s / (1 - \delta)$.
- **Discrepancy**: Substituting $\alpha = 0$ into $A(r)^{-1} = \delta - r_s / r = 0$ yields $r_+ = r_s / \delta$, not $r_s / (1 - \delta) = r_s / \Delta$.
- **Counterexample (`erratum_alpha_zero_horizon_formula` in `ErrataCounterexamples.lean`)**: On `zeroCouplingErrataParams` ($M = 1$, $\Delta = 3/10$, $\delta = 7/10$, $\alpha = 0$), `invMetricA (r_s / (1 - δ)) ≠ 0`, whereas `invMetricA (r_s / δ) = 0`.
- **Repaired formulation (`Horizons.lean`)**: `invMetricA_eq_zero_iff_of_coupling_zero` establishes that $A(r)^{-1} = 0$ for $r > 0$ when $\alpha \Delta = 0$ iff $r = r_s / \delta$.

---

### 3. Single-Real-Horizon Claim for `α ≥ 0` (`Article_main.tex`, Sec. 2, line 299 & Sec. 5, line 705)

- **Printed claim**: Lines 299 and 705 state that whenever $\alpha \ge 0$, the cubic equation $g^{rr} = 0$ possesses only one real root $r_2 = r_+$ alongside a complex conjugate pair $r_1 = r_3^*$.
- **Discrepancy**: While true for $\delta > 14/81$ or sufficiently small $\alpha \ge 0$, the discriminant of `horizonCubic` can become strictly positive for $\alpha > 0$ when $\delta < 14/81$ (and symmetrically for `redshiftCubic` when $\delta < 4/27$), producing three distinct positive real roots.
- **Counterexample (`erratum_pos_coupling_three_positive_horizons` in `ErrataCounterexamples.lean`)**: On `posCouplingThreeRootParams` ($M = 1$, $\Delta = 9/10$, $\delta = 1/10$, $\alpha = 4/5 = \alpha_* > 0$), `0 < horizonCubic.discr` and `0 < realRoot1 < realRoot2 < realRoot3` (with `realRoot1 = 2`).
- **Repaired formulation (`Horizons.lean`)**: `horizonCubic_discr_neg_of_delta_gt` and `horizonCubic_discr_neg_of_small_coupling` record the exact single-real-root threshold regimes, while `eventHorizon` is defined via Cardano's formula across all `α` and `δ`.

---

### 4. Radial Null Geodesic Lauricella Identities and Coordinate Time Divergence (`Article_main.tex`, Sec. 3.1, Eqs. (391)–(423) & line 434)

- **Printed claims**:
  1. Eq. (408) omits the upper integration limit $z$ scaling the parameters $\xi_1, \dots, \xi_n$ in the incomplete Lauricella Euler identity.
  2. Eqs. (391)–(401) drop a comma in $\frac{1}{2}\frac{1}{2}$, use $r_5$-based $\tsup[1]{\ell}_5$ while keeping a general initial radius $r_i$ (forcing $r_i = r_5$ to cancel $(r_i - r_5)$ in $t(u)$, and leaving $c_j$ unscaled by $u$ inside $F_D^{(6)}$).
  3. Eq. (416) prints the sixth $b$-parameter of $F_D^{(6)}$ in $t(u)$ as $+3$ rather than $-3$.
  4. Line 434 states without qualification on $\alpha$ and $\delta$ that coordinate time $t(r)$ diverges to $\infty$ as $r \to r_+$.
- **Discrepancy**: In Eq. (408), substituting $s = z t$ multiplies every linear factor $(1 - \xi_i s)$ into $(1 - (z \xi_i) t)$. In Eq. (416), $B(r)$ enters the denominator of $\mathrm{d}r/\mathrm{d}t = \pm \sqrt{B(r)/A(r)}$, so $(1 - u)^3$ appears in the numerator of the integrand with exponent $3$, requiring $b_6 = -3$ under $(1 - u z)^{-b_6}$. Finally, for $\alpha > 0$ (or small $\alpha < \alpha_*$) where $r_5 < r_+$, the lapse $B(r_+)$ is strictly positive and $A(r) \sim (r - r_+)^{-1}$, so $\sqrt{A(r)/B(r)} \sim (r - r_+)^{-1/2}$ is integrable on $[r_+, r_i]$ and distant observers see finite coordinate infall time to $r_+$ (divergence occurs only when $r_+ = r_5$, as in Schwarzschild or $\alpha = 0$).
- **Counterexamples (`ErrataCounterexamples.lean`)**:
  - `erratum_incomplete_lauricella_missing_z_factor`: proves strict inequality between the $[0, 1/2]$ Euler integral and Eq. (408)'s unscaled `lauricellaDEulerReal` right-hand side.
  - `erratum_coordTime_plus_three_vs_minus_three`: checks $(1 - 1/2)^{-3} \ne (1 - 1/2)^3$.
  - `erratum_finite_coordTime_to_eventHorizon`: proves on `typicalMonopoleParams` ($M = 1$, $\Delta = 3/10$, $\alpha = 1/5$) that $r_5 < r_+ < 10$, $B(r_+) > 0$, and $r \mapsto \sqrt{A(r)/B(r)}$ is interval integrable on $[r_+, 10]$.
- **Repaired formulations (`LauricellaD.lean` & `RadialNullGeodesics.lean`)**: Proves the scaled incomplete Euler identity (`integral_rpow_mul_one_sub_rpow_mul_prod_eq_lauricellaDEulerReal_snoc`), the repaired general-$r_i$ $F_D^{(7)}$ and $r_i = r_5$ $F_D^{(6)}$ radial formulas with $u$-scaled arguments and exponent $-3$ in $t(u)$, and the exact coordinate-time divergence vs. finiteness dichotomy (`radialCoordTime_tendsto_atTop_of_eq`, `intervalIntegrable_radialCoordTime_of_outerRedshift_lt`, `intervalIntegrable_radialCoordTime_of_eventHorizon_lt`).

---

### 5. Coefficient $\bar{a}_3$ in $\mathcal{P}_4(r)$ (`Article_main.tex`, Sec. 3.2, Eq. (466))

- **Printed claim**: Eq. (466) lists $\bar{a}_3 = 15 r_s \alpha b^2 (1 - \delta)$ in $\mathcal{P}_4(r) = \sum_{j=1}^4 \bar{a}_j r^j$.
- **Discrepancy**: Expanding $\mathcal{P}_4(r) = b^2 r^4 B(r) = b^2 r^4 (\delta - r_s/r + 20 \alpha \Delta / r^2 - 30 \alpha \Delta M / r^3)$ yields $\bar{a}_3 = -r_s b^2$ (note $30 \alpha \Delta M = 15 r_s \alpha (1 - \delta)$ is already $\bar{a}_1$ with a minus sign).
- **Counterexample (`erratum_orbitalPolyFour_a3_bar_counterexample` in `ErrataCounterexamples.lean`)**: `paperPolyFourBad` disagrees with $b^2 r^4 B(r)$ both on Schwarzschild ($M = 1, \Delta = 0$, giving $25600 \ne 12800$ at $b = 10, r = 4$) and on `typicalMonopoleParams` ($30640 \ne 6320$).
- **Repaired formulation (`Defs.lean`)**: `orbitalPolyFour` defines $\bar{a}_3 = -r_s b^2$, and `eval_orbitalPolyFour_eq` proves $\mathcal{P}_4(r) = b^2 r^4 B(r)$ identically.

---

### 6. Schwarzschild Photon Sphere Misprint and Real $\arccos$ Breakdown (`Article_main.tex`, Sec. 3.2.1, Eq. (498) & line 513)

- **Printed claims**: Line 513 prints $r_p = 2 M = 3 r_s / 2$ in the Schwarzschild limit $\delta = 1$, and Eq. (498) expresses $r_p$ via a real trigonometric formula $-\frac{2}{\delta}\sqrt{\chi_2/3}\cos(\frac{1}{3}\arccos(\cdots) - 4\pi/3) + r_s/(2\delta)$ across regimes.
- **Discrepancy**: For $r_s = 2 M > 0$, $3 r_s / 2 = 3 M \ne 2 M$. Moreover, when $\alpha > 0$ (for example at $\delta = 0.7, \alpha = 0.2$), `photonCubic` has $\chi_2 > 0$ and negative discriminant, so the $\arccos$ argument in Eq. (498) falls strictly below $-1$ where real $\arccos$ leaves $[-1, 1]$ and fails to yield a root of `photonCubic`.
- **Counterexamples (`ErrataCounterexamples.lean`)**:
  - `erratum_schwarzschild_photonSphere_twoM_ne`: proves $2 M \ne 3 (2 M) / 2$ for every $M > 0$.
  - `erratum_photonSphere_vieta_arccos_breakdown`: on `typicalMonopoleParams`, proves $\chi_2 = 33/25 > 0$, $\chi_3 = -101/80$, $(3 \chi_3 / \chi_2)\sqrt{3/\chi_2} < -1$, and `photonCubic.toPoly.eval (paperPhotonSphereVieta p) ≠ 0`.
- **Repaired formulation (`PhotonSphereAndOrbits.lean`)**: `photonSphereRadius` uses the Vieta branch when `0 ≤ photonCubic.discr` and Cardano's real cubic root when `photonCubic.discr < 0`, with `photonSphereRadius_of_deficit_zero` proving $r_p = 3 M$.

---

### 7. Event Horizon Root of $\mathcal{P}_8(r)$ (`Article_main.tex`, Sec. 3.2.2, line 540 & Sec. 3.2.5, line 659)

- **Printed claims**: Line 540 states that for deflecting orbits ($b > b_p$), $\mathcal{P}_8(r)$ has two positive roots ($r_f, r_d$), and line 659 states that for captured orbits ($b < b_p$), all roots of $\mathcal{P}_8(r) = 0$ are either negative or complex conjugate.
- **Discrepancy**: Because $\mathcal{P}_8(r) = P_A(r) (r^5 - b^2 r^2 P_B(r))$ factors through `horizonCubic.toPoly`, every positive horizon root (and in particular `eventHorizon > 0`) is always a positive root of $\mathcal{P}_8(r)$ for every value of $b$.
- **Counterexample (`erratum_orbitalPolyEight_always_has_eventHorizon_root` in `ErrataCounterexamples.lean`)**: Proves `0 < p.eventHorizon ∧ (p.orbitalPolyEight b).eval p.eventHorizon = 0` unconditionally for all `p : MonopoleBHParams` and `b : ℝ`.
- **Repaired formulation (`PhotonSphereAndOrbits.lean` & `TurningPointsAndDeflectingOrbits.lean`)**: Orbit root classification (`deflecting_turningPoints_and_signs`, `orbitalPolyEight_pos_of_lt_criticalImpactParam`) isolates the exterior region $r > \max(r_+, r_5)$ where $A(r)^{-1} > 0$, on which $1 - b^2 V_0(r) = 0$ has exactly two roots ($r_f < r_p < r_d$) for $b > b_p$, one double root ($r_p$) at $b = b_p$, and zero roots for $b < b_p$.

---

### 8. OFK/OSK and Light-Deflection Lauricella Normalization & Critical Orbit Divergence (`Article_main.tex`, Sec. 3.2.2–3.2.4, Eqs. (544)–(619) & line 638)

- **Printed claims**:
  1. Eqs. (544)–(558) and line 576 print $\phi - \phi_0 = 2 b^2 \sqrt{X \tilde{\ell}_{-4}}\, F_D^{(11)}(\dots; \{\tilde{c}_j\}, X)$ with $X = 1 - r / r_d$ (resp. $r_f$).
  2. Eq. (601) prints $\hat{\upsilon} = \frac{4 b^2}{r_d^2} \tilde{F}_D^{(11)}(1, \{b_{\overline{1,3}}\}, \{b_{\overline{4,10}}\}, \frac{3}{2}; \{c_{\overline{1,3}}\}, \{c_{\overline{4,10}}\}) - \pi$, while Eq. (617) defines $\tilde{F}_D$ with prefactor $\Gamma(a)\Gamma(c - a)/\Gamma(c)$.
  3. Line 638 claims that merging $r_f = r_d = r_p$ at $b = b_p$ turns the finite Lauricella integral of Eq. (544) into a 9-parameter Lauricella representation for critical orbits.
- **Discrepancies**:
  1. Along an OFK trajectory ($r > r_d$), $X = 1 - r / r_d < 0$ while $\tilde{\ell}_{-4} > 0$, so $\sqrt{X \tilde{\ell}_{-4}}$ requires $-X \tilde{\ell}_{-4}$; furthermore, the integration variable substitution $s = r_d (1 - X t)$ yields prefactor $2 b r_d \sqrt{-X \tilde{\ell}_{-4}}$ (with `b r_d`, not `b^2`) and multiplies the root ratios $\tilde{c}_j$ inside $F_D^{(11)}$ by $X$.
  2. In the definite integral $\hat{\upsilon} = 2 \int_{r_d}^\infty \sqrt{P_4/P_8}\,\mathrm{d}r - \pi$, setting $r = r_d / z$ produces factor $(b / r_d) \int_0^1 (1-z)^{-1/2} \cdots\,\mathrm{d}z$. Under the standard Beta-normalized Euler representation `lauricellaDEuler` ($\frac{\Gamma(c)}{\Gamma(a)\Gamma(c-a)} = \frac{1}{2}$ for $a = 1, c = 3/2$), $\hat{\upsilon} = 4 (b / r_d) F_D^{(10)} - \pi$ (here embedded cleanly on the 10 linear/conjugate-pair roots, with prefactor `4 b / r_d` rather than `4 b^2 / r_d^2`); conversely, under Eq. (617)'s reciprocal Gamma factor $\Gamma(1)\Gamma(1/2)/\Gamma(3/2) = 2$, the prefactor becomes `b / r_d`.
  3. At $b = b_p$, $r_p$ has root multiplicity $\ge 2$ in $\mathcal{P}_8(r)$, so $\sqrt{P_4(r)/P_8(r)} \sim c (r - r_p)^{-1}$ near $r_p$, making the critical orbital integral diverge logarithmically near $r_p$ rather than matching a convergent finite Euler integral.
- **Counterexamples (`ErrataCounterexamples.lean` & `LightDeflectionAndCriticalOrbits.lean`)**:
  - `erratum_ofk_and_deflection_schwarzschild_counterexample`: on Schwarzschild ($M = 1, b = 10$), proves $3 < r_d < 10$, hence $1 - r / r_d < 0$ for all $r > r_d$, `Real.sqrt ((1 - r / r_d) * l) = 0` for $l \ge 0$, and $4 b^2 / r_d^2 \ne b / r_d$.
  - `erratum_tFD_gamma_normalization`: proves $\Gamma(1)\Gamma(3/2 - 1)/\Gamma(3/2) = 2$ and $\Gamma(3/2)/(\Gamma(1)\Gamma(3/2 - 1)) = 1/2$.
  - `not_integrableOn_critical_Ioc` (and `typicalMonopoleParams_critical_not_integrable`): proves $\neg\mathrm{IntegrableOn}$ of the critical orbital integrand on $(r_p, r_p + 1]$.
- **Repaired formulations (`DeflectionLauricella.lean` & `LightDeflectionAndCriticalOrbits.lean`)**: `ofkDeltaPhi_eq_lauricellaDEuler{,Real}`, `oskDeltaPhi_eq_lauricellaDEuler{,Real}`, and `lightDeflectionAngle_eq_lauricellaDEuler{,Real}` prove the exact complex-conjugate and split-real-root Euler identities, and `not_integrableOn_critical_Ioc` formalizes the critical logarithmic divergence.
