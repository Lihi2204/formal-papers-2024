# Foliation-Generating Observers Under Lorentz Transformations (`arXiv:2408.16513v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Daniel Blixt, Alejandro Jiménez Cano, and Aneta Wojnar, *"Foliation-generating observers under Lorentz transformations"*, [`arXiv:2408.16513v2`](https://arxiv.org/abs/2408.16513) (*Symmetry* 2024, DOI: [`10.3390/sym16101384`](https://doi.org/10.3390/sym16101384)).

## Formalization Notes

All references below are to the compiled LaTeX source `mainv2.tex` (`arXiv:2408.16513v2`), under the paper's standing `(-, +, ..., +)` Lorentzian signature convention (`g(u, u) = -1` for every normalized observer field `u`). Each discrepancy listed below is backed by a compiling formal counterexample under the paper's standing hypotheses.

1. **Section 2.2.1, Eq. (5) — Rindler observer normalization**
   - *Printed*: `u^\mu = \left(\frac{x}{x^2 - t^2}, \frac{t}{x^2 - t^2}, 0, \dots, 0\right)`.
   - *Discrepancy*: Under the Minkowski metric `η = diag(-1, 1, 1, 1)`, this vector has squared norm `-(x^2 - t^2)^{-1}`, which equals `-1` only on the single hyperbola `x^2 - t^2 = 1` rather than throughout the Rindler wedge `|t| < x`.
   - *Counterexample & formalization*: At `(t, x, y, z) = (0, 2, 0, 0) ∈ rindlerWedge4`, `rindlerUnnormalized_norm_ne_neg_one` (`MinkowskiExamples.lean`) proves `η(v, v) = -1/4 ≠ -1`. The normalized unit timelike Rindler observer `u^\mu = (x / √(x^2 - t^2), t / √(x^2 - t^2), 0, 0)` is formalized as `rindlerObserver4`, which satisfies all stated properties (nonzero acceleration, vanishing vorticity, expansion, and shear, and a totally geodesic spatial foliation).

2. **Section 2.2.3, Eq. (12) — Rotating observer time component**
   - *Printed*: `u^\mu = \left(2, \frac{-y}{\sqrt{x^2 + y^2}}, \frac{x}{\sqrt{x^2 + y^2}}, 0\right)`.
   - *Discrepancy*: For every point `(t, x, y, z)` with `x^2 + y^2 > 0`, the spatial components already have norm `1`, so setting `u^0 = 2` yields `η(u, u) = -4 + 1 = -3 ≠ -1`.
   - *Counterexample & formalization*: `rotatingTypoVec_norm_eq_neg_three` (`MinkowskiBoostRotation.lean`) proves `η(v, v) = -3` everywhere on `cylDomain4`. Replacing `2` by `√2` (which matches Section 4.1.2, Eq. (47), and the Lorentz transformation Eq. (52)) yields the unit observer `minkowskiRotatingObserver` (`minkowskiRotBoostMatrix_mulVec_e0`), matching all kinematic tensors stated in Section 4.1.2.

3. **Section 2.2.4, Eq. (15) — Sign of `\tilde{h}_{\mu\nu}` in the projector relation**
   - *Printed*: `h_{\mu\nu} = (1 - f^2) u_\mu u_\nu - 2 f u_{(\mu} b_{\nu)} - b_\mu b_\nu - \tilde{h}_{\mu\nu}`.
   - *Discrepancy*: Expanding both `h_{\mu\nu} = g_{\mu\nu} + u_\mu u_\nu` and `\tilde{h}_{\mu\nu} = g_{\mu\nu} + \tilde{u}_\mu \tilde{u}_\nu` with `\tilde{u}^\mu = f u^\mu + b^\mu` gives `+\tilde{h}_{\mu\nu}` rather than `-\tilde{h}_{\mu\nu}`.
   - *Counterexample & formalization*: `spatialProj_eq_of_decomp_paperSign_false` (`LorentzTransform.lean`) exhibits two unit observers `u = (1, 0, 0, 0)` and `\tilde{u} = (√2, 1, 0, 0)` (`b ≠ 0`) on 4D Minkowski space evaluated on the transverse spatial vector `∂_y`, where `h(∂_y, ∂_y) = 1` while the printed RHS evaluates to `-1`. The corrected identity with `+\tilde{h}_{\mu\nu}` is proved in full generality in `spatialProj_eq_of_decomp`.

4. **Section 2.2.4, Eq. (16) — Sign of the middle expression for `u^\mu \tilde{h}_{\mu\nu}`**
   - *Printed*: `u^\mu \tilde{h}_{\mu\nu} = (f^2 - 1) u_\nu + f b_\nu = -\frac{1}{f} b^\mu \tilde{h}_{\mu\nu}`.
   - *Discrepancy*: Propagating the sign flip from Eq. (15) inverts the overall sign of the middle expression: `u^\mu (g_{\mu\nu} + (f u_\mu + b_\mu)(f u_\nu + b_\nu)) = (1 - f^2) u_\nu - f b_\nu` (note that `u^\mu \tilde{h}_{\mu\nu} = -(1/f) b^\mu \tilde{h}_{\mu\nu}` holds as printed).
   - *Counterexample & formalization*: `tilde_spatialProj_apply_u_paperSign_false` (`LorentzTransform.lean`) proves for the same observer pair evaluated on `∂_t` that `u^\mu \tilde{h}_{\mu 0} = 1` whereas the printed middle expression evaluates to `-1`. The corrected identity is proved in `tilde_spatialProj_apply_u` and the outer equality in `tilde_spatialProj_apply_u_eq_neg_inv_b`.

5. **Section 4.1.1, Eq. (40) — Sign of `\cosh(\lambda)\sinh(\lambda)\lambda_x` in `\tilde{\dot{u}}^x`**
   - *Printed*: `\tilde{\dot{u}}^1 = -\cosh^2(\lambda) \lambda_t - \cosh(\lambda)\sinh(\lambda) \lambda_x`.
   - *Discrepancy*: Computing `\tilde{u}^\rho \partial_\rho (-\sinh \lambda)` for `\tilde{u}^\mu = (\cosh \lambda, -\sinh \lambda, 0, 0)` gives `(-\cosh \lambda)(\cosh \lambda \lambda_t) + (-\sinh \lambda)(-\cosh \lambda \lambda_x) = -\cosh^2(\lambda) \lambda_t + \cosh(\lambda)\sinh(\lambda) \lambda_x` (needed also for orthogonality `\tilde{u}_\mu \tilde{\dot{u}}^\mu = 0`).
   - *Counterexample & formalization*: `minkowskiBoostedObserver_accel_paperSign_false` (`MinkowskiBoostRotation.lean`) shows inequality for `λ(t, x, y, z) = x` at `(0, 1, 0, 0)`, and `minkowskiBoostedObserver_accel` proves the true Levi-Civita acceleration.

6. **Section 4.3, Eq. (55) — Static Schwarzschild observer normalization**
   - *Printed*: `u^\mu = \left((1 - m/r)^{-1/2}, 0, 0, 0\right)`.
   - *Discrepancy*: Under the Schwarzschild metric `g_{tt} = -(1 - 2m/r)` (used in Eqs. (57) and (64)), `(1 - m/r)^{-1/2}` has norm squared `-(r - 2m)/(r - m) ≠ -1` whenever `m > 0`, rather than the unit normalization `(1 - 2m/r)^{-1/2}` given in Eq. (64).
   - *Counterexample & formalization*: `schwarzschildStaticPrinted_norm_ne_neg_one` and `exists_schwarzschildDomain_staticPrinted_norm_ne_neg_one` (`SchwarzschildExamples.lean`) prove `g(v, v) = -(r - 2m)/(r - m) ≠ -1` for every `m > 0` on `schwarzschildDomain m`. The unit observer `schwarzschildStaticObs` matches Eq. (57) and Eq. (64).

7. **Section 4.3, Eq. (62) — Missing absolute value in the vorticity scalar `\omega`**
   - *Printed*: `\omega := \sqrt{\omega_{\mu\nu} \omega^{\mu\nu}} = \frac{1}{2} \sqrt{\frac{m}{2 r^3}} \left(\frac{r - 6m}{r - 3m}\right)`.
   - *Discrepancy*: For `3m < r < 6m` (`m > 0`), the printed right-hand side is strictly negative, whereas `\sqrt{\omega_{\mu\nu} \omega^{\mu\nu}} \ge 0`; the positive square root requires `|r - 6m|`.
   - *Counterexample & formalization*: `schwarzschildGeodesicObs_vorticityScalar_paperSign_false` and `exists_schwarzschildGeodesicObs_vorticityScalar_paperSign_false` (`SchwarzschildGeodesic.lean`) prove inequality on `3m < r < 6m` (with explicit witness `m = 1, r = 4`), while `schwarzschildGeodesicObs_vorticityScalar` proves the exact identity with `|r - 6m|`.

8. **Section 4.4.3, Eq. (76) — Transposed off-diagonal entries of `\tilde{E}^A{}_\mu`**
   - *Printed*:
     `\tilde{E}^A{}_\mu` has `(0, 1)` entry `-\sqrt{1 - A}` and `(1, 0)` entry `-\sqrt{B/A}\sqrt{1 - A}`.
   - *Discrepancy*: Relative to `ds^2 = -A(r) dt^2 + B(r) dr^2 + r^2 d\Omega^2` (Eq. (74)) and the dual tetrad `\tilde{e}_A{}^\mu` printed in Eq. (77), `\tilde{E}^A{}_\mu \tilde{e}_B{}^\mu = \delta^A_B` and `g_{\mu\nu} = \eta_{AB} \tilde{E}^A{}_\mu \tilde{E}^B{}_\nu` hold when the `(0, 1)` and `(1, 0)` entries are swapped: `\tilde{E}^0{}_1 = -\sqrt{B/A}\sqrt{1 - A}` and `\tilde{E}^1{}_0 = -\sqrt{1 - A}`.
   - *Counterexample & formalization*: On the exterior Schwarzschild profile `A(r) = 1 - 2/r`, `B(r) = (1 - 2/r)^{-1}` at `r = 4, \theta = \pi/2`, `krssakPrintedCotetrad_not_dual` (`KrssakExamples.lean`) proves that Eq. (76) fails both duality with `krssakTetrad` and metric reconstruction of `g_{00}`, while `krssakCotetradMatrix` and `krssakTetrad_cotetrad_basis` establish the exact dual cotetrad.

### Minor Notational Notes

- **Appendix A, Eq. (82)**: The index display `\mathcal{Q}^\rho{}_{\mu\nu} X^\mu Y^\nu := \Pi_\perp^\rho{}_\alpha (\Pi X)^\nu \nabla_\beta (\Pi Y)^\mu` mixes contracted indices relative to the coordinate-free definition Eq. (81) `\mathcal{Q}(X, Y) := \Pi_\perp(\nabla_{\Pi X}(\Pi Y))`. The formalization (`AlmostProduct.lean`) implements Eq. (81) directly.
- **Section 2.2.3, Theorem 2.3**: The statement "is a foliation when `\omega_{\mu\nu} = 0`" is strengthened to its sharp `↔` characterization (`ObserverField.spatialDist_isDistFoliation_iff`).

## Source & Attribution

- **Title**: *Foliation-generating observers under Lorentz transformations*
- **Author(s)**: Daniel Blixt, Alejandro Jiménez Cano, Aneta Wojnar
- **Copyright**: Copyright © 2024 Daniel Blixt, Alejandro Jiménez Cano, Aneta Wojnar
- **Source**: https://arxiv.org/abs/2408.16513 (`arXiv:2408.16513v2`); DOI: https://doi.org/10.3390/sym16101384; Symmetry 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results are verified in Lean 4 (`v4.36.0`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms. Every formalizable mathematical definition, theorem, proposition, physical example, and Appendix A characterization compiled in `mainv2.tex` (`arXiv:2408.16513v2`) is formalized in `namespace Papers.arxiv_2408_16513` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`TauCeti.Manifold.ContMDiffNondegenerateMetric`, `g.leviCivitaConnection`, `TauCeti.Manifold.divVec`, `TauCeti.Manifold.IsLorentzianMetric`, `TauCeti.Manifold.TimeOrientation`, `TauCeti.IsInvolutiveDistribution`, `TauCeti.Foliation`, and `LinearMap.BilinForm.{metricOp, metricTrace, metricContract}`).

A few typographical/sign discrepancies in the source preprint are formalized in corrected form alongside compiling counterexamples to the literal printed expressions (see `## Formalization Notes`). In addition, Section 2.2.3's Theorem 2.3 is proved in sharp `↔` form (`ObserverField.spatialDist_isDistFoliation_iff`), generalizing the source's unidirectional phrasing, and Appendix A's configuration tensor is formalized via its exact coordinate-free definition Eq. (81) rather than the index-reordered Eq. (82).

## Conventions

- **Metric signature**: `(-, +, ..., +)`, so an observer field `u` satisfies `g x (u x) (u x) = -1` and the spatial projector is `h(v, w) = g(v, w) + g(u, v) * g(u, w)`.
- **Symmetrization & antisymmetrization**: `T_{[ab]} = (1/2) (T_{ab} - T_{ba})` and `T_{(ab)} = (1/2) (T_{ab} + T_{ba})`.

## Module Map

| Module | Paper Section(s) | Main Contents |
|:--- |:--- |:--- |
| [`Papers.arxiv_2408_16513`](Papers/arxiv_2408_16513/) | All | Top-level umbrella exporting all 12 submodules |
| [`AlmostProduct`](Papers/arxiv_2408_16513/AlmostProduct.lean) | Appendix A | Pseudo-Riemannian almost-product structures (`P² = id`, `g(PX, PY) = g(X, Y)`), configuration tensor `Q = A + Ŝ + (1/k) h ⊗ T`, `TauCeti.IsInvolutiveDistribution` / `TauCeti.Foliation` bridge, Naveira `D₁`–`D₃`, Gil-Medrano `F`, `F₁`–`F₃` |
| [`Kinematics`](Papers/arxiv_2408_16513/Kinematics.lean) | Sec. 2.2.1–2.2.3 | `ObserverField`, kinematic quantities (`accel`, `expansion`, `vorticity`, `extrinsicCurv`, `shear`, `vorticityScalar`, `shearScalar`), Eq. (17), `timelikeDist_*`, `spatialDist_*` (Theorem 2.3) |
| [`ChartMetrics`](Papers/arxiv_2408_16513/ChartMetrics.lean) | Sec. 2.2.1, 4.1–4.4 | Smooth coordinate-chart metrics `chartMetricOfMatrix` / `chartMetricOfDiag`, Levi-Civita coordinate formulas, `minkowskiMetric4`, Lorentzian signature criteria |
| [`LorentzTransform`](Papers/arxiv_2408_16513/LorentzTransform.lean) | Sec. 2.1, 2.2.4, 3 | `OrthonormalTetrad`, `minkowskiEta`, `sqrt_neg_det_eq_abs_det_cotetrad`, `relFactor`, `relBoost`, inter-observer kinematic transformation laws, pure-rotation invariance (Proposition 3.1), boost foliation PDE (Theorem 3.2), Eq. (15)/(16) formalization notes counterexamples |
| [`MinkowskiExamples`](Papers/arxiv_2408_16513/MinkowskiExamples.lean) | Sec. 2.2.1, 2.2.3, 4.1 | `AlmostProductStructure.nijenhuis` & `N_P = 0 ↔ ω = 0`, constant observer & global splitting, trivial tetrad, normalized Rindler observer on `rindlerWedge4`, Eq. (5) formalization note |
| [`MinkowskiBoostRotation`](Papers/arxiv_2408_16513/MinkowskiBoostRotation.lean) | Sec. 2.2.3, 4.1.1–4.1.2 | `minkowskiBoostedObserver` (Proposition 4.1: foliation iff `∂_y λ = ∂_z λ = 0`, Eq. (40) formalization note, non-minimal/non-umbilical/non-geodesic witness) and rotating observer on `cylDomain4` with Eq. (12) formalization note |
| [`CurvedExamples`](Papers/arxiv_2408_16513/CurvedExamples.lean) | Sec. 4.2 | Gödel spacetime metric, flat cylindrical limit `Ω → 0`, closed timelike `φ`-curves, comoving observer (`accel = 0`, `Θ = 0`, `σ = 0`, `ω_{rφ} ≠ 0`), local non-involutivity |
| [`SchwarzschildExamples`](Papers/arxiv_2408_16513/SchwarzschildExamples.lean) | Sec. 4.3 | Exterior Schwarzschild domains (`r > 2m`, `r > 3m`), static accelerating observer (`\dot{u}^r = m/r²`, totally geodesic foliation), diagonal tetrads, Eq. (55) formalization note |
| [`SchwarzschildGeodesic`](Papers/arxiv_2408_16513/SchwarzschildGeodesic.lean) | Sec. 4.3 | Meridional geodesic observer (`m > 0`, `r > 3m`), polar expansion limits `θ → 0⁺, π⁻`, vorticity (`= 0 ↔ r = 6m`), shear, vorticity/shear scalars, Eq. (62) formalization note, `(0, 2)` Lorentz boost |
| [`FerraroExamples`](Papers/arxiv_2408_16513/FerraroExamples.lean) | Sec. 4.4.1 | Ferraro–Guzmán local boost-rotation matrix `Λ(χ, α) = B(χ) R(α)`, rotation independence, exact foliation criterion `∂_x χ = ∂_y χ = 0` |
| [`ModifiedGravityExamples`](Papers/arxiv_2408_16513/ModifiedGravityExamples.lean) | Sec. 4.4.2 | Nashed spherical cotetrad family, involutory Lorentz transition, vorticity-free observer theorem, special $f(T)$ solution instantiation on `{r > 3M}` |
| [`KrssakExamples`](Papers/arxiv_2408_16513/KrssakExamples.lean) | Sec. 4.4.3 | Krššák–Pereira boosted spherical tetrad on `ds² = -A(r) dt² + B(r) dr² + r² dΩ²`, free-falling foliation, Schwarzschild nonvanishing expansion/shear witness, rotation invariance, Eq. (76) formalization note |

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2408_16513'
lake exe axioms --module 'Papers.arxiv_2408_16513'
```
