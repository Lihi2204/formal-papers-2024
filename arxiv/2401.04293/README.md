# How Dark is Dark Energy?

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mauro Carfora and Francesca Familiari, *How Dark is Dark Energy?* (`arXiv:2401.04293v1`).

## Formalization Notes

The notes below record statement discrepancies identified in the compiled LaTeX source (`Carfora_Familiari_Dark.tex`, `arXiv:2401.04293v1`) during formalization, together with their formal resolutions.

### 1. Transposed Redshift Subscripts in `Eq. (1)` (Section 2, line 155)

- **Source location**: `Carfora_Familiari_Dark.tex`, Section 2, `Eq. (1)`, line 155.
- **Note**: `Eq. (1)` writes the Lorentz aberration map as
  $$\zeta_{(\widehat{z})} : \widehat{\mathbb{CS}}_z \longrightarrow \mathbb{CS}_{\widehat{z}},$$
  transposing the redshift subscripts $z$ and $\widehat{z}$ on the domain and codomain. Throughout the surrounding text (lines 153, 157, 175, and 181) and in `Fig. 5`, $\widehat{z}$ denotes the redshift on the reference FLRW observer's celestial sphere $\widehat{\mathbb{CS}}_{\widehat{z}}$ while $z$ denotes the redshift on the physical observer's celestial sphere $\mathbb{CS}_z$, so that the aberration map acts as $\zeta_{(\widehat{z})} : \widehat{\mathbb{CS}}_{\widehat{z}} \to \mathbb{CS}_z$ and pulls back $h_{(z)}$ to $\zeta_{(\widehat{z})}^* h_{(z)} = \Phi^2(\zeta_{(\widehat{z})}) \widehat{h}_{(\widehat{z})}$.
- **Formalization**: In `Papers/arxiv_2401_04293/CelestialFunctional.lean` (`lorentzAberration`, `conformalFactor`, and `comparisonFunctional`), the aberration map is formalized with the intended domain $\widehat{\mathbb{CS}}_{\widehat{z}}$ and codomain $\mathbb{CS}_z$.

### 2. Cauchy–Schwarz Equality Condition in Section 5 (line 258)

- **Source location**: `Carfora_Familiari_Dark.tex`, Section 5, lines 255–260.
- **Note**: Following the Cauchy–Schwarz inequality
  $$\delta^{(2)}_{\widehat{\mathbb{CS}}_{\widehat{z}}, \mathbb{CS}_z} \ge \left(\delta^{(1)}_{\widehat{\mathbb{CS}}_{\widehat{z}}, \mathbb{CS}_z}\right)^2,$$
  the parenthetical remark on line 258 states: *"(where equality holds if and only if $\delta^{(2)}_{\widehat{\mathbb{CS}}_{\widehat{z}}, \mathbb{CS}_z} = 0$)"*. By the angular sample variance identity (`Eq. 5`, line 231),
  $$\delta^{(2)} - (\delta^{(1)})^2 = \frac{1}{4\pi} \int_{\mathbb{S}^2} \left[\frac{D_z(y) - \widehat{D}_{\widehat{z}}}{\widehat{D}_{\widehat{z}}} - \delta^{(1)}\right]^2 d\mu_{\mathbb{S}^2},$$
  so equality $\delta^{(2)} = (\delta^{(1)})^2$ holds if and only if the relative area-distance fluctuation $(D_z(y) - \widehat{D}_{\widehat{z}}) / \widehat{D}_{\widehat{z}}$ is $\mu_{\mathbb{S}^2}$-almost everywhere constant equal to $\delta^{(1)}$ on $\mathbb{S}^2$, rather than requiring $\delta^{(2)} = 0$. For any isotropic perturbation $D_z(y) \equiv c \ne \widehat{D}_{\widehat{z}}$, one has $\delta^{(2)} = (\delta^{(1)})^2 = ((c - \widehat{D}_{\widehat{z}})/\widehat{D}_{\widehat{z}})^2 > 0$.
- **Formalization**: In `Papers/arxiv_2401_04293/SkyFluctuations.lean`, `skyFluctuationMean_sq_eq_meanSq_iff` proves the sharp equivalence $\delta^{(2)} = (\delta^{(1)})^2 \iff \forall^{\mathrm{ae}} y,\, (D(y) - \widehat{D})/\widehat{D} = \delta^{(1)}$, `skyFluctuationMeanSq_eq_zero_iff` characterizes $\delta^{(2)} = 0$ by the joint condition $\delta^{(2)} = (\delta^{(1)})^2 \wedge \delta^{(1)} = 0$, and `counterexample_cauchySchwarz_equality_nonzero_meanSq` provides an explicit counterexample on `EuclideanSpace ℝ (Fin 3)` with $\widehat{D} = 1$ and $D(y) \equiv 2$, where $\delta^{(2)} = (\delta^{(1)})^2 = 1 \ne 0$.

## Source & Attribution

- **Title**: *How Dark is Dark Energy?*
- **Author(s)**: Mauro Carfora, Francesca Familiari
- **Copyright**: Copyright © 2024 Mauro Carfora, Francesca Familiari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.04293 (`arXiv:2401.04293v1`); arXiv astro-ph.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the mathematical definitions, identities, asymptotic limits, trace Einstein decomposition, and pre-homogeneity order-of-magnitude bounds developed in `Carfora_Familiari_Dark.tex` (`arXiv:2401.04293v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Celestial Sphere Geometry & Comparison Functional (Sections 2–3)**: Models the unit celestial sphere `𝕊²` in the observer's three-dimensional local rest space `E`, the canonical solid-angle surface measure `dμ_{𝕊²}` with total solid angle `4π`, the relativistic Lorentz aberration map `ζ_β : ℂ𝕊̂_{ẑ} → ℂ𝕊_z` (`Eq. 1`, Figs. 2 and 5), the FLRW and physical celestial area measures and total surface areas `A(ℂ𝕊̂_{ẑ}) = 4π D̂²` and `A(ℂ𝕊_z) = ∫ D² dμ_{𝕊²}`, the conformal factor `Φ(ζ)(y) = D(ζ(y)) / D̂`, the scale-dependent `L²` comparison functional `E_{ℂ𝕊̂_{ẑ}, ℂ𝕊_z}[ζ]` (`Eq. 2`), its infimum `E_{ℂ𝕊̂_{ẑ}, ℂ𝕊_z}`, and the almost-everywhere isometry characterization `E[ζ] = 0 ↔ D ∘ ζ = D̂` a.e.
2. **Sky-Averaged Area-Distance Fluctuations & Variance Identities (Sections 4–5)**: Formalizes the first and second sky-averaged relative area-distance fluctuations `δ^{(1)}` and `δ^{(2)}`, the adimensional reformulations of `E / (4π D̂²)` in terms of `δ^{(2)}`, `δ^{(1)}`, and the celestial sphere area excess `A(ℂ𝕊_z) - A(ℂ𝕊̂_{ẑ})` (`Eq. 3`), the angular sample variance identity `Var_{𝕊²}(δ) = δ^{(2)} - (δ^{(1)})²` (`Eq. 5`), the Cauchy–Schwarz inequality `δ^{(2)} ≥ (δ^{(1)})²` with its exact almost-everywhere constancy equality criterion, and an explicit counterexample on `EuclideanSpace ℝ (Fin 3)` clarifying the parenthetical equality remark in Section 5.
3. **Small-Redshift Asymptotics & Curvature Memory Limit (Section 4)**: Proves the punctured-neighborhood logarithmic Taylor limits `(1 + ẑ)² ln²(1 + (1 + q₀) ẑ) / ẑ² → (1 + q₀)²` as `ẑ → 0`, the small-redshift behavior `r(ẑ) / ẑ → 1 / H₀` for both the linear and decelerating Hubble distance–redshift relations, and the Lorentzian Bertrand–Puiseux curvature memory limit (`Eq. 4`) converging to `(R̂(p) - R(p)) / (12 H₀²)`.
4. **Trace Einstein Factorization & Pre-Homogeneity Bounds (Sections 4–6)**: Derives the trace Einstein identity `R̂(p) - R(p) = 4 (Λ^{(FLRW)} - Λ^{(phys)}) + 8π (ρ̂(p) - ρ(p))` from the four-dimensional Lorentzian Einstein field equations with pure-matter source, establishes consistency between the curvature memory quotient (`Eq. 4`) and its decomposition into the matter-contrast relation (`Eq. 6`) and dark-energy correction relation (`Eq. 7`), proves strict positivity `Λ^{(corr)} > 0` whenever `D` differs from `D̂` on a set of positive solid angle, and proves the quantitative inner cosmological boundary bounds (`|δ^{(1)}| ≥ 10⁻⁵`, `δ^{(2)} ≥ 10⁻¹⁰`, and `(Ω^{(FLRW)}_Λ - Ω^{(phys)}_Λ) / Ω^{(FLRW)}_Λ ≥ 1/3`, `Eq. 8`) as well as the scale-dependence bounds at supercluster (`ẑ = 10⁻³`) and cosmic homogeneity (`ẑ = 10⁻²`) scales.

Where the preprint invokes external geometric or statistical modeling inputs—such as Poincaré–Koebe uniformization for Lipschitzian celestial spheres, the small-ball Lorentzian Bertrand–Puiseux area expansion, statistical independence of the sky sample mean and sample variance, or neglecting `𝒪(ẑ²)` remainder terms in `Eq. (6)`—those assumptions are stated explicitly as hypotheses of the corresponding theorems.

## Module Map

- `Papers/arxiv_2401_04293.lean`: Root umbrella module re-exporting all formalization modules.
- `Papers/arxiv_2401_04293/CelestialFunctional.lean`: Unit celestial sphere, Lorentz boost aberration map, celestial area measures, conformal factor, and comparison functional (`Sections 2–3`, `Eqs. 1–2`, `Figs. 2, 3, 5`).
- `Papers/arxiv_2401_04293/SkyFluctuations.lean`: Sky-averaged area-distance fluctuations `δ^{(1)}`, `δ^{(2)}`, area-excess identities, angular variance, Cauchy–Schwarz inequality, and equality counterexample (`Sections 4–5`, `Eqs. 3, 5`).
- `Papers/arxiv_2401_04293/RedshiftAsymptotics.lean`: Logarithmic denominator asymptotics, decelerating Hubble distance–redshift relation, and Lorentzian Bertrand–Puiseux curvature memory limit (`Section 4`, `Eq. 4`).
- `Papers/arxiv_2401_04293/CosmologicalConstant.lean`: Four-dimensional Lorentzian trace Einstein decomposition, positivity of `Λ^{(corr)}`, inner cosmological boundary bounds, and scale dependence (`Sections 4–6`, `Eqs. 6–9`).
