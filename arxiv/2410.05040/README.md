# Formalization of `arXiv:2410.05040`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gabriel R. Barrenechea, Tristan Pryer, and Alex Trenam, *"A nodally bound-preserving discontinuous Galerkin method for the drift-diffusion equation"* (`arXiv:2410.05040`, compiled TeX source: `BAIL_proceedings_clean.tex`, `\end{document}` at line 1279).

## Source & Attribution

- **Title**: *A nodally bound-preserving discontinuous Galerkin method for the drift-diffusion equation*
- **Author(s)**: Gabriel R. Barrenechea, Tristan Pryer, Alex Trenam
- **Copyright**: Copyright © 2024 Gabriel R. Barrenechea, Tristan Pryer, Alex Trenam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.05040v2 (`arXiv:2410.05040v2`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All declarations reside strictly inside `namespace Papers.arxiv_2410_05040` and depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatized theorems.
- Every mathematical definition, lemma, proposition, theorem, corollary, discrete scheme, and Figure 1 (`nodal_linear.tex`, `nodal_quadratic.tex`) witness in the compiled manuscript is formalized on canonical Sobolev, polyhedral finite element, and variational inequality carriers from `Mathlib`, `TauCeti`, and `PaperLib`.
- Three minor mathematical slips in the compiled source text are documented under `## Formalization Notes` below, verified with genuine-carrier counterexamples in [`ErrataWitnesses.lean`](Papers/arxiv_2410_05040/ErrataWitnesses.lean), and formalized in sharp repaired form in [`SemiDiscrete.lean`](Papers/arxiv_2410_05040/SemiDiscrete.lean), [`ParabolicMaxPrinciple.lean`](Papers/arxiv_2410_05040/ParabolicMaxPrinciple.lean), [`DGBoundedness.lean`](Papers/arxiv_2410_05040/DGBoundedness.lean), [`DGStrang.lean`](Papers/arxiv_2410_05040/DGStrang.lean), and [`NodalDG.lean`](Papers/arxiv_2410_05040/NodalDG.lean).
- Empirical FEniCS Legacy PDE simulation outputs, mesh-convergence timings, and contour plots in Sections 6.1–6.4 are numerical experiment plots rather than mathematical claims and are outside the theorem scope (while all algebraic iteration, stiffness/load assembly, decoupled Poisson–Nernst–Planck well-posedness, and analytic potential properties in Section 6 are proved).

## Formalization Notes

1. **Lower bound under homogeneous Dirichlet boundary conditions (`BAIL_proceedings_clean.tex:389-400`, `BAIL_proceedings_clean.tex:547-553`, `arXiv:2410.05040`)**: Both `lem:parabolic-maximum-principle` and `lem:semi-discrete-maximum-principle` write `0 ≤ inf_Ω u₀ ≤ inf_Ω u ≤ sup_Ω u ≤ sup_Ω u₀`, whereas functions in `H¹₀(Ω)` vanish on `∂Ω` and hence satisfy `inf_Ω v ≤ 0` on any nonempty bounded open domain `Ω` (the paper's own proof at lines 555–602 establishes `0 ≤ u^n` and `u^n ≤ ‖u₀‖_{L^∞(Ω)}`). Counterexamples on `Ω = (0, 1)` with `ψ = 0` and `u₀ ≡ 1` are formalized in `Papers.arxiv_2410_05040.not_exists_w1p0_ge_one_unitInterval`, `Papers.arxiv_2410_05040.erratum_semiDiscrete_lower_bound_false`, and `Papers.arxiv_2410_05040.erratum_parabolic_lower_bound_false` ([`ErrataWitnesses.lean`](Papers/arxiv_2410_05040/ErrataWitnesses.lean)); sharp repaired bounds `0 ≤ u ≤ M` a.e. are proved in `Papers.arxiv_2410_05040.semiDiscreteSeq_nonneg_le_ae` ([`SemiDiscrete.lean`](Papers/arxiv_2410_05040/SemiDiscrete.lean)), `Papers.arxiv_2410_05040.parabolic_maximum_principle`, and `Papers.arxiv_2410_05040.driftDiffusionSol_maximum_principle` ([`ParabolicMaxPrinciple.lean`](Papers/arxiv_2410_05040/ParabolicMaxPrinciple.lean)).
2. **Augmented norm for `H²(𝒯) × 𝕍_p` boundedness (`BAIL_proceedings_clean.tex:789-795`, `826-836`, `1017-1023`, `arXiv:2410.05040`)**: `lem:discrete-boundedness` (and its invocations in `lem:Strang-type-lemma` and `cor:nodal-Strang-type-lemma`) states `𝒜_h(w_h, v_h) ≤ C_b |||w_h|||_* |||v_h|||` for `w_h, v_h ∈ H²(𝒯)` using the Section 4.1 star norm `|||w_h|||_*` (`BAIL_proceedings_clean.tex:786`), which omits the interior-facet normal-flux term `τ ∑_e h_e ‖{{∇w_h}}‖²_{L²(e)}`. Counterexamples on the 2-cell uniform mesh of `(0, 1)` are formalized in `Papers.arxiv_2410_05040.erratum_discrete_boundedness_unsigned_false` and `Papers.arxiv_2410_05040.erratum_discrete_boundedness_false` ([`ErrataWitnesses.lean`](Papers/arxiv_2410_05040/ErrataWitnesses.lean)). The sharp augmented norm `dgStarAugNorm` ([`DGForms.lean`](Papers/arxiv_2410_05040/DGForms.lean)) yields boundedness on `BrokenH2 × DGSpace` in `Papers.arxiv_2410_05040.cAh_bounded_dgStarAugNorm_dg` ([`DGBoundedness.lean`](Papers/arxiv_2410_05040/DGBoundedness.lean)) and repaired Strang bounds `Papers.arxiv_2410_05040.dg_strang_lemma` ([`DGStrang.lean`](Papers/arxiv_2410_05040/DGStrang.lean)) and `Papers.arxiv_2410_05040.nodal_dg_strang_lemma` ([`NodalDG.lean`](Papers/arxiv_2410_05040/NodalDG.lean)), while the original `dgStarNorm` bound holds on `DGSpace × DGSpace` in `Papers.arxiv_2410_05040.cAh_bounded_dgStarNorm_dg` ([`DGBoundedness.lean`](Papers/arxiv_2410_05040/DGBoundedness.lean)).
3. **Sign of `Δψ₁` in Section 6.3 (`BAIL_proceedings_clean.tex:1115`, `1150`, `arXiv:2410.05040`)**: Section 6.3 (`ex:drift-diffusion-structure-preservation`) defines `ψ₁(x, y) = 100 sin(π(2x - 1/2))` on `(0, 1)² \ B_{0.1}((1/2, 1/2))` and asserts `Δψ₁ ≤ 0`, whereas `Δψ₁(x, y) = -400 π² sin(π(2x - 1/2)) > 0` for `x ∈ (0, 1/4)`. Formalized in `Papers.arxiv_2410_05040.laplacian_trace_psi1Fun_eq` and `Papers.arxiv_2410_05040.erratum_sec63_laplacian_psi1_not_nonpos` ([`ErrataWitnesses.lean`](Papers/arxiv_2410_05040/ErrataWitnesses.lean)).

## Module Map

| Module | Paper Section / Contents |
| :--- | :--- |
| [`Papers/arxiv-2410.05040.lean`](Papers/arxiv_2410_05040/) | Public umbrella exporting all 20 submodules |
| [`Domain.lean`](Papers/arxiv_2410_05040/Domain.lean) | Section 2: `Ω ⊂ ℝ^d` (`1 ≤ d ≤ 3`), `ψ ∈ W^{2,∞}(Ω)`, `formA`, `formB`, `lem:Laplacian-sign` (`laplacian_sign`), Poincaré, `H¹₀(Ω) ↪ L⁶(Ω)` |
| [`SemiDiscrete.lean`](Papers/arxiv_2410_05040/SemiDiscrete.lean) | Section 3: backward Euler semi-discrete scheme, `lem:time-disc-coerc`, `lem:dd-semi-boundedness`, existence/uniqueness, stability, repaired `lem:semi-discrete-maximum-principle` |
| [`ParabolicPDE.lean`](Papers/arxiv_2410_05040/ParabolicPDE.lean) | Section 2: continuous drift-diffusion PDE, `lem:drift-diffusion-well-posedness`, `lem:drift-diffusion-pde-energy` |
| [`ParabolicMaxPrinciple.lean`](Papers/arxiv_2410_05040/ParabolicMaxPrinciple.lean) | Section 2: Rothe weak-limit derivation of repaired `lem:parabolic-maximum-principle` (`0 ≤ u(t) ≤ M` a.e.) |
| [`DGMesh.lean`](Papers/arxiv_2410_05040/DGMesh.lean) | Section 4: conforming `PolyhedralMesh`, `BrokenH1`, `BrokenH2`, `BrokenH10`, trace/jump/average operators |
| [`DGUniformMesh1D.lean`](Papers/arxiv_2410_05040/DGUniformMesh1D.lean) | Concrete 1D uniform polyhedral mesh realization on `(0, 1)` |
| [`DGEmbeddings.lean`](Papers/arxiv_2410_05040/DGEmbeddings.lean) | Conforming restrictions `ofW1p`/`ofW1p0`/`ofWkp`, vanishing jumps, `L^∞` trace of `∇ψ` |
| [`DGBrokenIBP.lean`](Papers/arxiv_2410_05040/DGBrokenIBP.lean) | Broken-Sobolev facet integration by parts and `H²` diffusion consistency |
| [`DGAdvectionIBP.lean`](Papers/arxiv_2410_05040/DGAdvectionIBP.lean) | Broken advection self-IBP and `H²` advection consistency |
| [`DGSpace.lean`](Papers/arxiv_2410_05040/DGSpace.lean) | Section 4: `DGSpace` (`𝕍_p`), `dgL2Proj` (`Π_h`), discrete trace-inverse (`exists_dg_avgGrad_bound`) |
| [`DGForms.lean`](Papers/arxiv_2410_05040/DGForms.lean) | Section 4 & 6.4: `formAh`, `formBh`, `cAh`, `formBetaH`, `formFrakAh`, `sipNorm`, `dgEnergyNorm`, `dgStarNorm`, `dgStarAugNorm` |
| [`DGCoercivity.lean`](Papers/arxiv_2410_05040/DGCoercivity.lean) | Section 4: `lem:sip-coerc`, upwind self-identity, `lem:dg-coerc` |
| [`DGBoundedness.lean`](Papers/arxiv_2410_05040/DGBoundedness.lean) | Section 4.1: repaired `lem:discrete-boundedness` on `H²(𝒯) × 𝕍_p` (`dgStarAugNorm`) and original `dgStarNorm` on `𝕍_p × 𝕍_p` |
| [`DGScheme.lean`](Papers/arxiv_2410_05040/DGScheme.lean) | Section 4: unconstrained backward-Euler DG scheme, well-posedness, `lem:dg-disc-energy` |
| [`DGStrang.lean`](Papers/arxiv_2410_05040/DGStrang.lean) | Section 4.1: `lem:Galerkin-orthog` and repaired `lem:Strang-type-lemma` |
| [`NodalDG.lean`](Papers/arxiv_2410_05040/NodalDG.lean) | Section 5: nodal DG variational inequality, Stampacchia well-posedness, `lem:drift-diffusion-full-disc-energy`, `lem:nodal-Galerkin-orthog`, repaired `cor:nodal-Strang-type-lemma`, `p = 1` bounds, Figure 1 witnesses |
| [`Extragradient.lean`](Papers/arxiv_2410_05040/Extragradient.lean) | Section 6: Korpelevich extragradient iteration and convergence analysis |
| [`CrankNicolson.lean`](Papers/arxiv_2410_05040/CrankNicolson.lean) | Sections 5.1 & 6: Crank–Nicolson scheme, stability, nodal CN VI, and coordinate stiffness/load extragradient convergence |
| [`DecoupledPNP.lean`](Papers/arxiv_2410_05040/DecoupledPNP.lean) | Section 6.4: decoupled Poisson–Nernst–Planck scheme, small-`τ` coercivity, broken Poincaré, and 1D mesh witness |
| [`ErrataWitnesses.lean`](Papers/arxiv_2410_05040/ErrataWitnesses.lean) | Genuine-carrier counterexample witnesses for the three source clarifications in `## Formalization Notes` |
