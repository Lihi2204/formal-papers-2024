# Spacetime Symmetries and Geometric Diffusion (`arXiv:2403.12270v1`)

Lean 4 formalization of Marc Basquens, Antonio Lasanta, Emanuel Mompó, Valle Varo, and Eduardo J. S. Villaseñor, *"Spacetime symmetries and geometric diffusion"*, `arXiv:2403.12270v1` (*J. Phys. A: Math. Theor.* **57** (2024) 285204).

All definitions, propositions, lemmas, theorems, and corollaries are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` placeholders and zero custom axioms.

## Formalization Notes

The notes below record a mass-scaling statement discrepancy identified during the Lean 4 formalization of Marc Basquens, Antonio Lasanta, Emanuel Mompó, Valle Varo, and Eduardo J. S. Villaseñor, *"Spacetime symmetries and geometric diffusion"*, `arXiv:2403.12270v1` (*J. Phys. A: Math. Theor.* **57** (2024) 285204).

### Section 3.3, Theorem 15 (`main.tex`, lines 837–849): $1/m^2$ Mass Scaling in $\mathrm{div}\,\mathsf{T}$

#### Source Statement
In Section 3.3 (`main.tex`, Theorem 15, line 838), for a solution $f$ of the relativistic Fokker–Planck equation $\bigl(\mathcal{L}_{L_m} - \frac{\sigma^2}{2}\Delta^{\mathrm{ver}}_m\bigr)f = 0$ on the mass-shell bundle $U^m M$ ($m > 0$), the divergence of the energy-momentum tensor
$$\mathsf{T}_x(\alpha, \beta) = \frac{1}{m}\int_{U^m_x M} f(x, v)\,\alpha(v)\,\beta(v)\,\mathrm{d}\sigma^m_x(v)$$
is stated without an explicit $1/m^2$ factor as
$$\mathrm{div}\,\mathsf{T} = \frac{\sigma^2}{2}\,n\,\mathsf{J},$$
using the intermediate identity $\Delta^{\mathbb{H}_x} F^\beta = n\,F^\beta$ on line 848 (where $F^\beta(x, v) = \beta_x(v)$ for a 1-form $\beta$).

#### Mathematical Clarification
For general rest mass $m > 0$, the fiber $U^m_x M = \{v \in T_x M \mid g_x(v, v) = -m^2,\; v \text{ future-directed}\}$ equipped with the induced Riemannian metric $h_m = i_{m,x}^* g_x$ is a $n$-dimensional hyperbolic space of constant sectional curvature $-1/m^2$ (hyperbolic radius $m$), with induced Riemannian volume form $\sigma^m_x$ given in orthochronous spatial coordinates $(w^1, \dots, w^n) \in \mathbb{R}^n$ ($v^0 = \sqrt{m^2 + \sum_{i=1}^n (w^i)^2}$) by Lemma 10 (`main.tex`, line 586):
$$\sigma^m_x = \frac{m}{v^0}\,\mathrm{d}w^1 \wedge \cdots \wedge \mathrm{d}w^n.$$
The mass-shell vertical Laplacian $\Delta^{\mathrm{ver}}_m$ (`main.tex`, lines 682 and 870) is the Laplace–Beltrami operator of $(U^m_x M, h_m)$:
$$(\Delta^{\mathrm{ver}}_m \psi)(w) = \sum_{i,j=1}^n \left(\delta^{ij} + \frac{w^i w^j}{m^2}\right)\frac{\partial^2 \psi}{\partial w^i \partial w^j}(w) + \sum_{i=1}^n \frac{(n + 1) w^i}{m^2}\frac{\partial \psi}{\partial w^i}(w) = \frac{v^0}{m}\sum_{i=1}^n \frac{\partial}{\partial w^i}\!\left(\frac{m}{v^0}\sum_{j=1}^n \left(\delta^{ij} + \frac{w^i w^j}{m^2}\right)\frac{\partial \psi}{\partial w^j}\right).$$
Consequently:
1. **Unweighted self-adjointness on $(U^m_x M, \sigma^m_x)$**: By divergence integration by parts on $\mathbb{R}^n$ against $\mathrm{d}\sigma^m_x = (m / v^0)\,\mathrm{d}^n w$, $\Delta^{\mathrm{ver}}_m$ is symmetric with respect to $\sigma^m_x$ with weight $1$ (no $m^2$ factor):
   $$\int_{U^m_x M} (\Delta^{\mathrm{ver}}_m f)\,\psi\,\mathrm{d}\sigma^m_x = \int_{U^m_x M} f\,(\Delta^{\mathrm{ver}}_m \psi)\,\mathrm{d}\sigma^m_x.$$
2. **Linear-covector eigenvalue on $U^m_x M$**: Applying $\Delta^{\mathrm{ver}}_m$ to a fiberwise linear function $F^\beta(x, v) = \beta_x(v)$ yields
   $$\Delta^{\mathrm{ver}}_m F^\beta = \frac{n}{m^2}\,F^\beta,$$
   which coincides with $n\,F^\beta$ when $m = 1$ (the unit observer bundle $UM = U^1 M$ of Section 2.4).
3. **Sharp mass-$m$ divergence formula**: Combining Ehlers' second-moment divergence identity $(\mathrm{div}_g \mathsf{T})_x(\beta^\sharp) = \frac{1}{m}\int_{U^m_x M} (\mathcal{L}_{L_m} f)\,F^\beta\,\mathrm{d}\sigma^m_x$, the Fokker–Planck equation $\mathcal{L}_{L_m} f = \frac{\sigma^2}{2}\Delta^{\mathrm{ver}}_m f$, unweighted self-adjointness of $\Delta^{\mathrm{ver}}_m$, and $\Delta^{\mathrm{ver}}_m F^\beta = \frac{n}{m^2} F^\beta$ gives
   $$\mathrm{div}_g \mathsf{T} = \frac{\sigma^2 n}{2 m^2}\,\mathsf{J}$$
   for all $m > 0$, agreeing with the displayed formula $\frac{\sigma^2}{2}\,n\,\mathsf{J}$ at $m = 1$ and preserving Corollary 16 ($\mathrm{div}_g(\mathrm{div}_g \mathsf{T}) = 0$) for all $m > 0$.

#### Lean 4 Formalization Summary
- **Unweighted self-adjointness & eigenvalue**: `integral_massShellVerticalLaplacian_selfAdjoint` and `massShellVerticalLaplacian_linearCovector` in `Papers/arxiv-2403.12270/HyperbolicLaplacianIBP.lean`.
- **General-$m$ Theorem 15, $m = 1$ specialization, & Corollary 16**: `div_energyMomentum_eq`, `div_energyMomentum_one_eq`, and `div_div_energyMomentum_eq_zero` in `Papers/arxiv-2403.12270/CurrentsAndConservation.lean`.
- **Formal $m = 2$ counterexamples & end-to-end instantiation**: `not_massShellVerticalLaplacian_weighted_selfAdjoint_at_mass_two`, `not_div_energyMomentum_unscaled_at_mass_two`, and `deSitter_fokkerPlanck_balance_laws` in `Papers/arxiv-2403.12270/DeSitterBalanceLaws.lean` (evaluated on the global smooth solution `deSitterExponentialDistribution` on `DeSitterSpace n` at $n = 1, m = 2, \sigma = 1, \beta = 1, H = 1/8$).

## Source & Attribution

- **Title**: *Spacetime symmetries and geometric diffusion*
- **Authors**: Marc Basquens, Antonio Lasanta, Emanuel Mompó, Valle Varo, Eduardo J. S. Villaseñor
- **Source**: [https://arxiv.org/abs/2403.12270](https://arxiv.org/abs/2403.12270) (`arXiv:2403.12270v1`), published in *J. Phys. A: Math. Theor.* **57** (2024) 285204, DOI: [https://doi.org/10.1088/1751-8121/ad5a57](https://doi.org/10.1088/1751-8121/ad5a57)
- **Copyright**: Copyright © 2024 the author(s), retained under the Creative Commons Attribution 4.0 International License
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind, as set forth in Section 5 of the CC BY 4.0 license ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv-2403.12270.lean`, `Papers/arxiv-2403.12270/**/*.lean`, and `Papers/arxiv-2403.12270/README.md`) is an AI-generated mathematical formalization adapted from `arXiv:2403.12270v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

This formalization covers all sections of `arXiv:2403.12270v1` (Sections 2–4), together with a formalization note in `## Formalization Notes` on the $1/m^2$ mass scaling in the energy-momentum divergence formula:

1. **Restricted Lorentzian Frame Bundle `SO⁺(M)` & Parallelization (Section 2.1)**:
   - Minkowski metric `η_{IJ}`, orthogonal/Lorentz groups `O(1, n)` and `SO⁺(1, n)`, Lie algebra `𝔰𝔬(1, n)`, invariant bilinear trace form `B(X, Y) = -(1/2) tr(XY)`, orthonormal basis generators `X_{IJ}`, and bi-invariant Levi-Civita connection `D_X Y = (1/2)[X, Y]`.
   - Restricted orthonormal frame bundle `SO⁺(M)` over an oriented, time-oriented `(1 + n)`-dimensional Lorentzian manifold `(M, g)`, right `SO⁺(1, n)` action, Levi-Civita tangent splitting `T_u SO⁺(M) ≅ T_{π(u)} M ⊕ 𝔰𝔬(1, n)`, fundamental vertical vector fields `λ(X)`, boost fields `V_i = λ(X_{0i})`, rotation fields `V_{ij} = λ(X_{ij})`, soldering 1-form `θ`, basic horizontal fields `H_v` and `H_I`, geodesic characterization (Theorem 1), and global parallelization (Theorem 2).
2. **Casimir Operator, Franchi–Le Jan Generator & Frame Bundle Symmetries (Sections 2.2–2.3)**:
   - Quadratic Casimir `𝒞 = ∑_{0 ≤ I < J ≤ n} η_{II} η_{JJ} λ(X_{IJ})² = ∑ V_{ij}² - ∑ V_i²`, Franchi–Le Jan generator `ℒ = H_0 + (σ² / 2) ∑ V_i²`, and the frame-bundle Fokker–Planck equation.
   - Killing conserved quantities `C^ξ_I`, complete lift `ξ^c` to `SO⁺(M)`, commutation `[V_i, ξ^c] = [V_{ij}, ξ^c] = [H_I, ξ^c] = 0` (Proposition 3), invariance `[ξ^c, 𝒞] = [ξ^c, ℒ] = 0` (Corollary 4), and symmetry preservation of frame Fokker–Planck solutions (Proposition 5, Remarks 6–7).
3. **Unit Future Observer Bundle `UM` & Projection `π_0 : SO⁺(M) → UM` (Section 2.4)**:
   - Double tangent splitting `TTM = VTM ⊕ HTM`, geodesic spray `L`, Liouville field `A`, Sasaki metric, unit future observer bundle `UM = U^1 M`, spatial orthonormal frame completeness, and vertical Laplacian `Δ^{\mathrm{ver}}`.
   - Projection `π_0(u) = u(e_0)` relating `Tπ_0(V_{ij}) = 0`, `Tπ_0(H_0) = L`, `𝒞(π_0^* f) = -∑ V_i²(π_0^* f) = -π_0^*(Δ^{\mathrm{ver}} f)` (Lemma 8), complete lift `ξ^{\mathrm{ct}}`, equivalence of the observer and frame Fokker–Planck equations (Corollary 9), and Killing conservation `𝓛_L C^ξ = 0` along geodesics.
4. **Mass-Shell Bundles `U^m M`, Symplectic Volume Forms, Ehlers Divergence & Relativistic Balance Laws (Sections 3.1–3.3)**:
   - One-particle phase space `𝒫` foliated into mass-shell bundles `U^m M` (`m > 0`), intrinsic hyperbolic fiber measure `massShellHyperbolicMeasure` pushed forward from `(m / v⁰) d^n w` and its independence of the orthochronous frame, transverse-vector independence of `σ^m_x(v) = -m (w ⌟ vol_{g_x})(v) / g_x(w, v)` (Lemma 10), tautological 1-form `α`, canonical symplectic 2-form `dα`, genuine Riemannian volume determinants `vol_{\mathsf{g}} = c (dα)^{1+n}` and `vol_m = c_m α_m ∧ (dα_m)^n` (Proposition 11), Cartan `2n`-form `ω_m = L_m ⌟ vol_m = -m² c_m (dα_m)^n` (Corollary 12), genuine exterior-derivative closedness `dω_m = 0` via Cartan's magic formula, tube disintegration, and mass-`m` Fokker–Planck trajectory flux conservation.
   - Unweighted hyperbolic integration-by-parts `∫ Δ^{\mathrm{ver}}_m f dσ^m_x = 0` and Green self-adjointness on `(U^m_x M, σ^m_x)`, local synchronous Lorentzian frames, genuine Levi-Civita spacetime vector and `(0, 2)`-tensor Ehlers transport divergence identities, particle current `𝒥` and `div_g 𝒥 = 0` (Theorem 13), Cauchy hypersurface particle-flux conservation, entropy current `𝒮` and H-theorem `div_g 𝒮 ≥ 0` (Theorem 14), energy-momentum tensor `𝒯` with general-`m` divergence `div_g 𝒯 = (σ² n / (2 m²)) 𝒥` (`m = 1` specialization `div_g 𝒯 = (σ² / 2) n 𝒥`, Theorem 15; see `## Formalization Notes`), and `div_g(div_g 𝒯) = 0` (Corollary 16).
   - Explicit global smooth strictly positive Fokker–Planck solutions `deSitterExponentialDistribution n m σ β` on spatially flat de Sitter spacetime `DeSitterSpace n` (`H = σ² β / (2 m²)`), formal `m = 2` counterexamples to `m²`-weighted hyperbolic self-adjointness and to the unscaled Theorem 15 coefficient, and the unconditional end-to-end instantiation `deSitter_fokkerPlanck_balance_laws`.
5. **Symmetry-Reduced Diffusion in Exact Spacetimes (Section 4)**:
   - Flat FLRW cosmologies: `E(3)` symmetry reductions in `(x⁰, v)` and `(x⁰, p)` coordinates (`p = a² v`, `flrw_symmetric_fp_v_reduction`, `flrw_symmetric_fp_p_reduction`), currents `𝒥^0, 𝒥^i, 𝒮^0, 𝒮^i`, vanishing of `𝒥^i` and `𝒮^i` for reflection-invariant distributions, 3D spherical coordinate reduction `flrwCurrentJ0_eq_flrwSymmetricJ0Radial`, radial PDE flux identity `hasDerivAt_flrwRadialMomentumFlux`, and PDE-derived comoving number-density conservation `flrw_conserved_number_density`.
   - Exterior Schwarzschild spacetime: `ℝ ⊕ 𝔰𝔬(3)` symmetry reduction `schwarzschild_symmetric_fp_reduction` via angular momentum `ℓ² = δ_{ij} C^{ξ_i} C^{ξ_j}`.
   - Nariai and Bertotti–Kasner spacetimes: `𝔰𝔩(2, ℝ)` Killing Lie brackets, quadratic conserved identity, and reduced `(t, p, ℓ)` Fokker–Planck PDE derivations (`nariai_symmetric_fp_reduction`, `bertottiKasner_symmetric_fp_reduction`).

## Module Structure

| Source Section | Lean Module | Key Declarations |
|---|---|---|
| §2.1 (`η_{IJ}, SO⁺(1, n), 𝔰𝔬(1, n)`) | `Papers/arxiv-2403.12270/LorentzAlgebra.lean` | `LorentzGroup`, `RestrictedLorentzGroup`, `lorentzLieSubalgebra`, `lorentzTraceForm`, `lorentzGenerator`, `biInvariantConnection` |
| §2.1 (`SO⁺(M)`, Thms 1–2) | `Papers/arxiv-2403.12270/FrameBundle.lean` | `RestrictedFrameBundle`, `frameRightAction`, `frameFundamentalVec`, `frameSolderingForm`, `frameBasicVec`, `isPseudoGeodesicCurveOn_iff_frameBasicVec`, `frameParallelizationBasis` |
| §2.2 (`𝒞, ℒ`, frame FP equation) | `Papers/arxiv-2403.12270/FrameBundleDiffusion.lean` | `frameCasimirOp`, `frameCasimirOp_eq_rotation_sub_boost`, `frameDiffusionGenerator`, `SatisfiesFrameFokkerPlanck` |
| §2.3 (`C^ξ_I`, `ξ^c`) | `Papers/arxiv-2403.12270/FrameBundleSymmetries.lean` | `frameKillingConserved`, `hasDerivWithinAt_frameKillingConserved_zero`, `frameKillingCompleteLift`, `frameKillingCompleteLift_preserves_metricPairing` |
| §2.3 (local frame chart calculus) | `Papers/arxiv-2403.12270/FrameBundleChartCalculus.lean` | `chartFrameDeriv`, `chartFrameBracket`, `chartFrameDeriv_comm_sub`, `chartFrameBracket_fundamental_killingCompleteLift` |
| §2.3 (Props 3 & 5, Cor 4) | `Papers/arxiv-2403.12270/FrameBundleCommutation.lean` | `commutator_boostVec_killingCompleteLift`, `commutator_frameBasicBasisVec_killingCompleteLift`, `commutator_killingCompleteLift_casimir`, `preserves_frameFokkerPlanck_of_symmetric` |
| §2.4 (`UM`, Lemma 8, Cor 9) | `Papers/arxiv-2403.12270/ObserverBundleProjection.lean` | `DoubleTangentVec`, `sasakiMetric`, `UnitObserverBundle`, `frameObserverProj`, `casimir_pullback_eq_neg_verticalLaplacian`, `observerFP_iff_frameFP_pullback`, `hasDerivWithinAt_observerKillingConserved_zero` |
| §3.1 (`𝒫`, `U^m M`, `σ^m_x`) | `Papers/arxiv-2403.12270/MassShellMeasure.lean` | `OneParticlePhaseSpace`, `MassShellBundle`, `MassShellFiber`, `massShellCoordHomeomorph`, `massShellHyperbolicMeasure` |
| §3.3 (local synchronous frames) | `Papers/arxiv-2403.12270/LocalSynchronousFrame.lean` | `exists_local_orthochronousFrameSection`, `exists_synchronous_orthochronousFrameSection` |
| §3.1–3.2 (Cartan calculus on `U^m M`) | `Papers/arxiv-2403.12270/CartanMassShellForms.lean` | `extDeriv`, `extDeriv_extDeriv`, `cartan_magic_formula`, `massShellChartHomeomorph`, `hasFDerivAt_massShellChart_tautological` |
| §3.2–3.3 (`Δ^{\mathrm{ver}}_m` & IBP) | `Papers/arxiv-2403.12270/HyperbolicLaplacianIBP.lean` | `massShellVerticalLaplacian`, `massShellVerticalLaplacian_linearCovector`, `SatisfiesMassShellFokkerPlanck`, `integral_massShellVerticalLaplacian_eq_zero`, `integral_massShellVerticalLaplacian_selfAdjoint` |
| §3.1–3.2 (Lemma 10, Prop 11, Cor 12) | `Papers/arxiv-2403.12270/MassShellAlgebra.lean` | `massShellFiberVolumeForm_indep`, `tautologicalForm`, `canonicalSymplecticForm`, `massShellVolumeConst_eq`, `massShellCartanCoeff_eq` |
| §3.1–3.2 (`vol_{\mathsf{g}}`, `dω_m = 0`, tubes) | `Papers/arxiv-2403.12270/MassShellForms.lean` | `sasakiVolumeForm_eq_riemannianVolume`, `massShellVolumeForm_eq_riemannianVolume`, `cartan_massShellForm_closed`, `massShellBundle_fiberDisintegration`, `massShell_trajectory_conservation_of_fokkerPlanck` |
| §3.2–3.3 (de Sitter FP solutions) | `Papers/arxiv-2403.12270/DeSitterDiffusion.lean` | `DeSitterSpace`, `deSitterMetric`, `deSitterExponentialDistribution`, `satisfiesMassShellFokkerPlanck_deSitterExponential` |
| §3.3 (Levi-Civita & Ehlers divergence) | `Papers/arxiv-2403.12270/EhlersDivergence.lean` | `spacetimeDivergence`, `spacetimeDivergenceBilin`, `ehlers_vectorMoment_divergence_eq_integral_spray`, `ehlers_secondMoment_divergence_eq_integral_spray` |
| §3.3 (Thms 13–15, Cor 16) | `Papers/arxiv-2403.12270/CurrentsAndConservation.lean` | `particleCurrentVec`, `div_particleCurrent_eq_zero`, `entropyCurrentVec`, `div_entropyCurrent_nonneg`, `energyMomentumBilin`, `div_energyMomentum_eq`, `div_energyMomentum_one_eq`, `div_div_energyMomentum_eq_zero` |
| §3.3 (Cauchy flux & `L¹` regularity) | `Papers/arxiv-2403.12270/DeSitterFluxRegularity.lean` | `deSitterCauchyMeasure`, `cauchy_particle_flux_conserved`, `cauchy_particle_flux_conserved_comovingPatch`, `massShellLaplacianFlux_comp_timeCoord`, `integrable_greenFlux_deSitterExponential` |
| §3.3 (counterexamples & balance laws) | `Papers/arxiv-2403.12270/DeSitterBalanceLaws.lean` | `not_massShellVerticalLaplacian_weighted_selfAdjoint_at_mass_two`, `not_div_energyMomentum_unscaled_at_mass_two`, `deSitter_fokkerPlanck_balance_laws` |
| §4.1–4.2 (FLRW & Schwarzschild) | `Papers/arxiv-2403.12270/FLRWAndSchwarzschild.lean` | `flrw_symmetric_fp_p_reduction`, `flrwCurrentJ0_eq_flrwSymmetricJ0Radial`, `hasDerivAt_flrwRadialMomentumFlux`, `flrw_conserved_number_density`, `schwarzschild_symmetric_fp_reduction` |
| §4.3 (Nariai & Bertotti–Kasner) | `Papers/arxiv-2403.12270/NariaiAndBertottiKasner.lean` | `nariai_sl2_lie_brackets`, `nariai_killing_conserved_sq_identity`, `nariai_symmetric_fp_reduction`, `bertottiKasner_sl2_lie_brackets`, `bertottiKasner_symmetric_fp_reduction` |
| Umbrella | `Papers/arxiv-2403.12270.lean` | Re-exports all twenty modules above |
