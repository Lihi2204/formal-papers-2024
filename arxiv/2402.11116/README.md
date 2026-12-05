# Formalization of `arXiv:2402.11116v1`: Thermodynamically Consistent Cahn–Hilliard–Navier–Stokes Equations via Metriplectic Dynamics

## Source & Attribution

- **Title**: *Thermodynamically consistent Cahn-Hilliard-Navier-Stokes equations using the metriplectic dynamics formalism*
- **Author(s)**: Azeddine Zaidni, Philip J Morrison, Saad Benjelloun
- **Copyright**: Copyright © 2024 Azeddine Zaidni, Philip J Morrison, Saad Benjelloun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.11116 (`arXiv:2402.11116v1`); arXiv math-ph / math.MP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This directory formalizes the mathematical content of `arXiv:2402.11116v1` in Lean 4 (`namespace Papers.arxiv_2402_11116`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, no conjecture assumptions, and no external axiomatized pillars:

- **Section 2 & Appendix A (Semidefinite Kulkarni–Nomizu curvature, Lie–Poisson brackets, Gibbs–Euler, Onsager relations, and Gibbs–Navier–Stokes)**: Kulkarni–Nomizu sectional curvature for positive-semidefinite dissipative metrics (including counterexamples and sharp `iff` repairs for Appendix A, Lemma 2), the noncanonical two-phase Lie–Poisson bracket and functional Jacobi identity on smooth test variations and polynomial observables, the Gibbs–Euler ideal PDEs and Casimir invariants, the 6-field fluid Kulkarni–Nomizu 4- and 2-brackets, the `ξ`-variable Onsager matrix block identities, the Gibbs–Navier–Stokes strong PDEs, physical fluxes, entropy–energy inversion, thermodynamic First and Second Laws, and global conservation balances.
- **Section 3 (Diffuse-interface Cahn–Hilliard–Euler and Cahn–Hilliard–Navier–Stokes systems)**: General homogeneous degree-one anisotropic capillary energies `λ ρ^a Γ(∇c)² / 2` (covering Guo–Lin `a = 1`, Anderson–McFadden–Wheeler `a = 0`, and isotropic `Γ = ‖·‖` specializations), the generalized chemical potential `μ^a_Γ` (with counterexamples to the intermediate line-1217 display), the entropy-aligning coordinate equivalence `ψ ↦ ψ̂`, the functional chain rule and variational derivatives, the transformed Lie–Poisson bracket, Casimir invariance, Jacobi identity on pullback observables, ideal Cahn–Hilliard–Euler PDEs for general `a`, `a = 1`, and `a = 0` plus the inverse-coordinate formulation, the CHNS pseudodifferential operator `ℒ^a_{c̃}` and dissipative metric `Σ`, the CHNS 4-bracket and 2-bracket, the total metriplectic CHNS flow and strong `a ∈ {0, 1}` PDE systems, thermodynamic laws, and joint non-vacuity witnesses on `closedBall 0 1 ⊆ ball 0 2`.
- **Section 4 (Conclusion)**: Section 4 in `main.tex` summarizes the results proved in Sections 2–3 and introduces no new mathematical statements; the paper contains no figures, tables, or numerical plots.
- **Source Discrepancies & Repairs**: Three localized mathematical discrepancies identified in `main.tex` have been formalized with machine-checked counterexamples and repaired statements/proofs (detailed in [Formalization Notes](#formalization-notes)).

---

## Module Map

Root entry point: [Papers/arxiv_2402_11116.lean](Papers/arxiv_2402_11116/) (`public import` of all 17 modules below).

1. [`Defs.lean`](Papers/arxiv_2402_11116/Defs.lean): Euclidean 3-space tensor calculus (`Space3`, `outerProd`, `frobeniusInner`, `divTensor`, `viscousStress`), mixture thermodynamics (`tempFromU`, `pressFromU`, `chemPotFromU`, `helmholtzSpecific`, `modifiedGibbs`, `energyDensity`), `PhaseSpace`, `IsTestVariation`, `HasVariationalDerivOn`, fundamental lemma uniqueness, and degree-one surface anisotropy `IsAnisotropyFunction`.
2. [`SemidefiniteCurvature.lean`](Papers/arxiv_2402_11116/SemidefiniteCurvature.lean): Appendix A Lemmas 1–2 (`knSectionalCurvature`, `knSectionalCurvature_nonneg`), counterexamples (`not_forall_knSectionalCurvature_pos_of_posDef_posSemidef`, `exists_phaseSpace_lemma2_counterexample`), sharp positivity repairs (`knSectionalCurvature_pos_iff`, `knSectionalCurvature_pos_iff_add_pos`, `knSectionalCurvature_pos_of_pos_left`), and general infinite-dimensional metriplectic 4- and 2-bracket laws (`Section 2.3.1`, `2.3.2`, `2.4.1`).
3. [`LiePoissonBracket.lean`](Papers/arxiv_2402_11116/LiePoissonBracket.lean): Noncanonical two-phase Lie–Poisson bracket (`geBracketDensity`, `gePoissonBracket`), skew-symmetry, bilinearity, Leibniz rules, `lieTestBracket`, `geHamiltonianField`, weak test-variation integration by parts, and Gauss–Green smooth-boundary integration by parts (`Section 2.2`).
4. [`LiePoissonAlgebra.lean`](Papers/arxiv_2402_11116/LiePoissonAlgebra.lean): Jacobi identity for `lieTestBracket`, `TestLieAlgebra` `LieAlgebra ℝ` instance, `morrison_lie_poisson_jacobi`, and unconditional Lie–Poisson Jacobi identity on polynomial observables (`geObservableEval`).
5. [`GibbsEuler.lean`](Papers/arxiv_2402_11116/GibbsEuler.lean): Gibbs–Euler Hamiltonian `geHamiltonian`, variational derivative `geHamiltonianDeriv`, Gibbs–Duhem identity, ideal Gibbs–Euler PDEs (`geHamiltonianField_momentum_eq`, `ge_velocity_eq`, `geHamiltonianField_density_eq`, `geHamiltonianField_conc_eq`, `geHamiltonianField_entropy_eq`), Casimir equations, Euler-homogeneous Casimir characterization via `Manifold.euler_homogeneous_iff`, and `geEntropy` (`Section 2.2`).
6. [`OnsagerFluxes.lean`](Papers/arxiv_2402_11116/OnsagerFluxes.lean): General 6-field fluid Kulkarni–Nomizu 4- and 2-brackets (`fluidKNFourBracket`, `fluidKNTwoBracket`), GNS 4- and 2-brackets (`gnsFourBracket`, `gnsTwoBracket`), energy-representation `ξ`-coordinates, Onsager tensor blocks (`onsagerLmm`–`onsagerLcc`, `onsagerBilinForm`), flux-affinity identities, `gnsXiTwoBracket`, and chain-rule closure (`Sections 2.3.3`, `2.4.2`).
7. [`GibbsNavierStokes.lean`](Papers/arxiv_2402_11116/GibbsNavierStokes.lean): GNS dissipative vector field `gnsDissipativeField`, weak and Gauss–Green boundary-flux integration by parts, strong GNS PDEs (`gnsTotalField_fst` / `geHamiltonianField_momentum_eq` + `gnsDissipativeField_fst`, `gns_velocity_eq`, `gns_density_eq`, `gns_conc_eq`, `gns_entropy_eq`), dissipative energy identity `gns_dissipative_energy_identity`, and physical energy/entropy fluxes (`Sections 2.1`, `2.3.3`, `2.4.2`).
8. [`GibbsNavierStokesBalance.lean`](Papers/arxiv_2402_11116/GibbsNavierStokesBalance.lean): GNS First and Second Laws (`gns_first_law`, `gns_second_law`), 2-bracket equivalence, Helmholtz free-energy laws, Section 2.4.2 entropy–energy inversion and conservation splitting (`exists_entropyDensity_hasFDerivAt`, `entropyDensity_fderiv_eq`, `entropyDensity_fderiv_eq_of_dρ_zero`, `entropy_conservation_split`, `gnsXiTwoBracket_entropy_dissipative_eq`), energy balance `gnsEnergyTimeDeriv_eq_neg_divVec`, and global conservation balances (`gns_global_mass_balance`, `gns_global_momentum_balance`, `gns_global_energy_balance`, `gns_global_conc_balance`, `gns_global_entropy_balance`) (`Sections 2.1`, `2.3.3`, `2.4.1`, `2.4.2`).
9. [`DiffuseInterface.lean`](Papers/arxiv_2402_11116/DiffuseInterface.lean): Diffuse-interface total energy and total entropy functionals (`chnsHamiltonian`, `chnsEntropy`, `chnsFreeEnergy`), Guo–Lin, Anderson–McFadden–Wheeler, and Taylor–Cahn specializations, generalized chemical potential `chnsChemPot`, bulk chain-rule identity (`mul_deriv_internalEnergy_concTilde`), and divergence-term counterexamples to the intermediate formula on `main.tex:1217` (`not_chnsChemPot_eq_main_1217_div_term`, `not_chnsChemPot_eq_main_1217_anisotropic`) (`Section 3.1`).
10. [`DiffuseInterfaceCoord.lean`](Papers/arxiv_2402_11116/DiffuseInterfaceCoord.lean): Entropy-aligning coordinate equivalence `chnsCoordEquiv`, pushforward and pullback variations (`chnsCoordPushforwardVariation`, `chnsPullbackDeriv`), functional chain-rule operator `chnsChainRuleDeriv`, weak IBP duality, and capillary variational derivatives (`Section 3.2`).
11. [`DiffuseInterfaceVariational.lean`](Papers/arxiv_2402_11116/DiffuseInterfaceVariational.lean): Variational derivatives of `chnsEntropy` (`chnsEntropyDeriv`) and `chnsHamiltonian` (`chnsHamiltonianDeriv`), Fréchet chain rule on `BoundedPhaseSpace` (`hasVariationalDerivOn_comp_chnsCoordEquiv`), and local integral functional chain rules (`Section 3.2`).
12. [`DiffuseInterfaceBracket.lean`](Papers/arxiv_2402_11116/DiffuseInterfaceBracket.lean): Transformed CHNS Lie–Poisson bracket `chnsPoissonBracket`, bilinearity, Leibniz rules, pullback equivalence with `gePoissonBracket`, Casimir invariance `chnsPoissonBracket_chnsEntropy_right`, and functional Jacobi identity on pullback polynomial observables (`Section 3.2`).
13. [`CahnHilliardEuler.lean`](Papers/arxiv_2402_11116/CahnHilliardEuler.lean): Tensor-product divergence and Hessian symmetry lemmas, expanded `a = 1` CHNS Lie–Poisson bracket, Hamiltonian vector field `cheHamiltonianField`, weak and Gauss–Green integration by parts, ideal `a = 1` Cahn–Hilliard–Euler PDEs (`che_momentum_one_eq`, `che_velocity_one_eq`, `che_density_eq`, `che_conc_eq`, `che_totalEntropy_eq`, `che_totalEntropy_one_eq`) (`Section 3.2`).
14. [`CahnHilliardEulerCases.lean`](Papers/arxiv_2402_11116/CahnHilliardEulerCases.lean): Expanded `a = 0` Lie–Poisson bracket, ideal `a = 0` Cahn–Hilliard–Euler PDEs (`che_momentum_zero_eq`, `che_velocity_zero_eq`, `che_totalEntropy_zero_eq`), Guo–Lin and Anderson–McFadden–Wheeler specializations, 1D planar capillary nonvanishing check (`guoLin_oneDim_capillary_nonzero`), and inverse-coordinate Hamiltonian formulation (`chnsTransformedInternalEnergy`, `chnsTransformedHamiltonian`) (`Section 3.2`).
15. [`CahnHilliardNavierStokes.lean`](Papers/arxiv_2402_11116/CahnHilliardNavierStokes.lean): CHNS concentration chemical operator `chnsChemOp`, corrected symmetric bilinear dissipative metric `chnsDissipationSigma` with the `main.tex:1477` bilinearity counterexample (`not_chnsSigma_main_1477_bilinear`), CHNS metriplectic 4-bracket `chnsFourBracket`, symmetries, Kulkarni–Nomizu bridges, and dissipative vector field `chnsDissipativeField` with weak and Gauss–Green integration by parts (`Section 3.3`).
16. [`CahnHilliardNavierStokesLaws.lean`](Papers/arxiv_2402_11116/CahnHilliardNavierStokesLaws.lean): CHNS 2-bracket `chnsTwoBracket`, First and Second Laws (`chns_first_law`, `chns_second_law`), Helmholtz free-energy laws (`chns_helmholtz_first_law`, `chns_helmholtz_second_law`), and joint intended-domain non-vacuity witness (`chnsWitnessDomain`, `chnsWitnessState`, `chnsWitness_regularity`) on `closedBall 0 1 ⊆ ball 0 2` (`Sections 3.3–3.4`).
17. [`CahnHilliardNavierStokesFlow.lean`](Papers/arxiv_2402_11116/CahnHilliardNavierStokesFlow.lean): Total CHNS metriplectic flow `chnsTotalField` and `chnsVelocityField`, `C³` chemical potential regularity (`contDiffOn_chnsChemPot_three`), weak, 2-bracket, and compact smooth-domain CHNS evolution (`chns_evolution_weak_eq`, `chns_twoBracket_evolution_weak_eq`, `chns_evolution_weak_iff`, `chns_evolution_eq_of_isCompactSmoothDomain`), strong `a = 1` and `a = 0` CHNS PDE systems (`chns_momentum_one_eq`, `chns_velocity_one_eq`, `chns_momentum_zero_eq`, `chns_velocity_zero_eq`, `chns_density_eq`, `chns_conc_eq`, `chns_totalEntropy_one_eq`, `chns_totalEntropy_zero_eq`, `chns_totalEntropy_observable_eq`), and joint flow specialization `chnsWitness_totalField_eq` (`Section 3.3`).

---

## Upstream Canonical Dependencies

The formalization builds directly on canonical upstream types and theorems from `Mathlib`, `TauCeti`, and `PaperLib`:

- `PaperLib.Geometry.SmoothBoundary.Basic` (`TauCeti.PDE.divVec`, `TauCeti.PDE.IsCompactSmoothDomain`, `TauCeti.PDE.isCompactSmoothDomain_closedBall`, `TauCeti.PDE.boundaryOutwardUnitNormal`, `TauCeti.PDE.surfaceMeasure`, `TauCeti.PDE.gaussGreen_outward`, `Laplacian.laplacian`, `TauCeti.hasFDerivAt_norm_of_ne`)
- `PaperLib.Algebra.QuantizationMomentumMap.PoissonAlgebra` (`SymmetricAlgebra.liePoissonBracket`, `IsPoissonBracket`)
- `PaperLib.Geometry.Metriplectic.Basic` (`LinearMap.IsSymmBiderivation`, `LinearMap.IsMetriplecticFourBracket`, `LinearMap.kulkarniNomizuBiderivation`, `LinearMap.metriplecticDerivation`)
- `PaperLib.Geometry.GeometricStructures.AffineStructures` (`Manifold.euler_homogeneous_iff`)
- `TauCeti.LinearAlgebra.BilinearForm.KulkarniNomizu` & `TauCeti.LinearAlgebra.BilinearForm.PosSemidef` (`LinearMap.BilinForm.kulkarniNomizu`, `LinearMap.BilinForm.IsPosSemidef`)
- `TauCeti.Analysis.InnerProductSpace.NormPow`

## Formalization Notes

This section documents mathematical discrepancies identified during the formalization of Azeddine Zaidni, Philip J Morrison, and Saad Benjelloun, *Thermodynamically consistent Cahn-Hilliard-Navier-Stokes equations using the metriplectic dynamics formalism* (`arXiv:2402.11116v1`, `main.tex`). Every mathematical discrepancy below is accompanied by a machine-checked counterexample and a repaired formulation proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Summary

- **Repairable mathematical discrepancies**: 3 items (each refuted as printed and sharply repaired, with all downstream theorems proved).
- **Minor typographical / notational notes**: 4 localized TeX typos (documented separately below).

---

### Verified Mathematical Discrepancies

### 1. Appendix A, Lemma 2: Strict Positivity of Kulkarni–Nomizu Sectional Curvature (`main.tex:1690–1715`)

- **Source location**: `main.tex:1690–1715` (Appendix A, Lemma 2).
- **Discrepancy**: The paper claims that if $\Sigma$ is symmetric positive definite, $M$ is symmetric positive semidefinite, and the variations $\delta F/\delta\chi, \delta G/\delta\chi$ are linearly independent, then the Kulkarni–Nomizu sectional curvature $K(F,G) = (F,G;F,G)$ is strictly positive ($K(F,G) > 0$). While nonnegativity $K(F,G) \ge 0$ holds unconditionally (Lemma 1), strict positivity fails whenever both variations lie in the null space $\ker M$ of the degenerate semidefinite form $M$ (e.g., variations supported purely in non-entropic components such as momentum, density, or concentration).
- **Machine-checked counterexamples** ([`SemidefiniteCurvature.lean`](Papers/arxiv_2402_11116/SemidefiniteCurvature.lean)):
  - `Papers.arxiv_2402_11116.not_forall_knSectionalCurvature_pos_of_posDef_posSemidef`: exhibits the positive-definite Euclidean inner product `A = euclid4InnerBilinForm` and rank-one positive-semidefinite entropy form `M = euclid4RankOneEntropyForm` on `EuclideanSpace ℝ (Fin 4)` together with linearly independent `u = e₀, v = e₁`, yielding `knSectionalCurvature A M u v = 0`, and refutes universal strict positivity.
  - `Papers.arxiv_2402_11116.exists_phaseSpace_lemma2_counterexample`: exhibits explicit differentiable observables `F(ψ) = ∫_{B(0,1)} m₀`, `G(ψ) = ∫_{B(0,1)} m₁` and linearly independent bounded variations `δF, δG ∈ PhaseVariationOn (Metric.ball 0 1)` matching their variational derivatives, with positive-definite `l2VariationBilinForm`, positive-semidefinite `entropyRankOneBilinForm`, and `knSectionalCurvature A M δF δG = 0`.
- **Repaired theorems** ([`SemidefiniteCurvature.lean`](Papers/arxiv_2402_11116/SemidefiniteCurvature.lean)):
  - `Papers.arxiv_2402_11116.knSectionalCurvature_pos_iff`: proves the sharp necessary and sufficient condition `0 < knSectionalCurvature A M u v ↔ M u u ≠ 0 ∨ M v v ≠ 0` (and `knSectionalCurvature_pos_iff_add_pos`: `↔ 0 < M u u + M v v`) for symmetric positive-definite `A`, symmetric positive-semidefinite `M`, and linearly independent `u, v`.
  - `Papers.arxiv_2402_11116.knSectionalCurvature_pos_of_pos_left`: recovers strict positivity whenever `0 < M s s` (the intended entropy-generator case $s = \delta S / \delta \chi$ with `M s s > 0`, as in the Second Law).
  - `Papers.arxiv_2402_11116.knSectionalCurvature_pos_iff_linearIndependent_of_posDef`: proves the `↔ LinearIndependent ℝ ![u, v]` equivalence when $M$ is also positive definite.

### 2. Intermediate Generalized Chemical Potential Identity (`main.tex:1217–1219`)

- **Source location**: `main.tex:1217–1219` (Section 3.1, intermediate display for the generalized chemical potential $\mu^a_\Gamma$).
- **Discrepancy**: Line `1217` prints
  $$\mu^a_\Gamma = \rho \frac{\partial u}{\partial \tilde{c}} - \nabla \cdot (\lambda_f \rho^a \Gamma \nabla c).$$
  Holding $\rho, s$ fixed with $c = \tilde{c}/\rho$, the bulk term satisfies $\rho \frac{\partial}{\partial \tilde{c}}[u(\rho, s, \tilde{c}/\rho)] = \frac{\partial u}{\partial c} = \mu$ (verified in `Papers.arxiv_2402_11116.mul_deriv_internalEnergy_concTilde`), so the bulk factor $\rho$ is exact. However, the capillary divergence term omits the $1/\rho$ prefactor and writes $\nabla c$ instead of the anisotropy vector $\boldsymbol{\xi} = \nabla \Gamma(\nabla c)$ (whereas the final expression on `main.tex:1219` prints the true $\mu - \frac{1}{\rho}\nabla \cdot (\lambda_f \rho^a \Gamma \boldsymbol{\xi})$).
- **Machine-checked counterexamples** ([`DiffuseInterface.lean`](Papers/arxiv_2402_11116/DiffuseInterface.lean)):
  - `Papers.arxiv_2402_11116.mul_deriv_internalEnergy_concTilde`: confirms $\rho\,\partial_{\tilde{c}}[u(\rho,s,\tilde{c}/\rho)] = \mu$ (`chemPotFromU u ρ s c`).
  - `Papers.arxiv_2402_11116.not_chnsChemPot_eq_main_1217_div_term`: refutes the capillary divergence term even with the exact bulk term $\mu$ matched, at `ρ = 2`, `c(x) = x₀² / 2`, `a = 0`, `λ_f = 1`, `Γ = ‖·‖` (`-2 ≠ -1/2`).
  - `Papers.arxiv_2402_11116.not_chnsChemPot_eq_main_1217_anisotropic`: proves `Γ p • p ≠ Γ p • ∇ Γ p` for the anisotropic quadratic norm `Γ(p) = √(p₀² + 4 p₁² + p₂²)` at `p = e₀ + e₁`.
- **Repaired formulation** ([`DiffuseInterface.lean`](Papers/arxiv_2402_11116/DiffuseInterface.lean)):
  - `Papers.arxiv_2402_11116.chnsChemPot` implements the corrected line-1219 expression `μ - (1 / ρ) * divVec (λ_f ρ^a Γ ∇Γ(∇c))`, verified by `hasDerivAt_chnsFreeEnergy_conc` and `chnsHamiltonianDeriv_snd_snd_fst_eq_chnsChemPot`.

### 3. CHNS Dissipative Metric Bilinearity & Extraneous Gradient (Section 3.3, `main.tex:1477–1482`)

- **Source location**: `main.tex:1477–1482` (Section 3.3, CHNS dissipative metric $\Sigma$).
- **Discrepancy**: The concentration term of the pointwise dissipative metric $\Sigma(dF, dG)$ in the Section 3.3 display (`main.tex:1477`) prints $+\nabla \mathcal{L}^a_{\tilde{c}}(F) \cdot \Lambda_3 \cdot \mathcal{L}^a_{\tilde{c}}(F)$ (repeated $F$ in the second slot instead of $G$, and an extraneous leading $\nabla$ in the definition of $\Sigma$ relative to the already vector-valued operator $\mathcal{L}^a_{\tilde{c}}$ on `main.tex:1482`, where $\mathcal{L}^a_{\tilde{c}}(F) := \nabla(F_{\tilde{c}} + \dots)$).
- **Machine-checked counterexample** ([`CahnHilliardNavierStokes.lean`](Papers/arxiv_2402_11116/CahnHilliardNavierStokes.lean)):
  - `Papers.arxiv_2402_11116.not_chnsSigma_main_1477_bilinear`: proves that at `ψ̂ = (0, 1, 0, 0)`, `ξF = (0, 0, x₀, 0)`, `ξG = 0`, `Γ = ‖·‖`, and `D = id`, the printed `F`-only pairing evaluates to `1` while the symmetric bilinear pairing `(F, G)` matching the CHNS 4-bracket (`main.tex:1495`) evaluates to `0` (`1 ≠ 0`).
- **Repaired formulation** ([`CahnHilliardNavierStokes.lean`](Papers/arxiv_2402_11116/CahnHilliardNavierStokes.lean)):
  - `Papers.arxiv_2402_11116.chnsDissipationSigma` uses the symmetric bilinear concentration pairing `⟪chnsChemOp a lam_s Γ ψHat ξF x, D x (chnsChemOp a lam_s Γ ψHat ξG x)⟫`, matching `chnsFourBracket` (the CHNS 4-bracket on `main.tex:1495`) and satisfying `chnsDissipationSigma_eq_gnsDissipationMetricForm`, `chnsDissipationSigma_symm`, and `chnsDissipationSigma_self_nonneg`.

---

### Minor Typographical & Notational Notes (`main.tex`)

These localized TeX typographical slips do not alter any mathematical theorem statement as formalized:

1. `main.tex:1086`: Displays $L_{e\tilde{c}} = T \mu \bar{D}'$ while `main.tex:1080` sets $L_{e\tilde{c}} = L_{\tilde{c}e}$ and symmetric diffusivity $\bar{D}$ (formalized as symmetric `onsagerLec = onsagerLce` in [`OnsagerFluxes.lean`](Papers/arxiv_2402_11116/OnsagerFluxes.lean)).
2. `main.tex:1112, 1117`: Omits parentheses around the cross-reference to the $\xi$-variable metriplectic 2-bracket equation in Section 2.4.2 (printing a bare equation number rather than a parenthesized equation reference) and inserts a stray comma in the chain-rule substitution $G_{\mathbf{m}} \to G_{\mathbf{m}} - \mathbf{v}\, G_\sigma / T$.
3. `main.tex:1233`: Prints "For $\alpha = 0$" when referring to the exponent parameter $a = 0$ (the immediately following display on line `1235` writes $\mu^0_\Gamma$).
4. `main.tex:1508`: Prints subscript $a$ in $H^a_{\sigma_a}, S^a_{\sigma_a}$ where Section 3 uses superscript $\sigma^a$.
