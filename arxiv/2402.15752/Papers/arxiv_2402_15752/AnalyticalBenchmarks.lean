module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baihui Chen, Chengjie Zhan, Zhenhua Chai,
   Baochang Shi, "A phase-field-based lattice Boltzmann method for two-phase flows with the
   interfacial mass/heat transfer", arXiv:2402.15752 (v1), https://arxiv.org/abs/2402.15752v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15752.GoverningEquations
public import Papers.arxiv_2402_15752.TransportEquations
import TauCeti.Analysis.Calculus.Gradient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Analytical Steady-State and Limiting Benchmarks

Formalizes the exact analytical properties and limiting cases established in Section 4
(`\label{Numerical}`, lines 399–418 and 635–647) of `arXiv:2402.15752v1`:

1. **Section 4.1.1 (Pseudo-single-phase equivalence, lines 399–410)**: when $D_1 = D_2 = D$
   ($D \neq 0$) and $K_{\mathrm{eq}} = 1$, prove $D_m(\phi) = D$, $D_{\mathrm{eff}}(\phi) = D$,
   $K_{\mathrm{eff}}(\phi) = 1$, and any local-equilibrium solution $(c_1, c_2)$ of the
   two-scalar PDE system (`\ref{1.1}`) has total concentration $c = c_1 + c_2$ solving the
   consistent one-scalar convection-diffusion PDE (`\ref{31}`) with diffusivity $D$.
2. **Section 4.1.2 (Flat equilibrium steady state, lines 412–418)**:
   for any constant $C_0 \in \mathbb{R}$ and hyperbolic tangent interface profile
   $\phi(\mathbf{x}) = \frac{1}{2} + \frac{1}{2}\tanh(2 l(\mathbf{x})/W)$ with $W > 0$ and
   signed-distance gradient $\|\nabla l(\mathbf{x})\| = 1$, the equilibrium profiles
   $c_1^{\mathrm{eq}}(\mathbf{x}) = K_{\mathrm{eq}} C_0 \phi(\mathbf{x})$ and
   $c_2^{\mathrm{eq}}(\mathbf{x}) = C_0 (1 - \phi(\mathbf{x}))$ satisfy
   $c_1^{\mathrm{eq}} + K_{\mathrm{eq}} c_2^{\mathrm{eq}} = K_{\mathrm{eq}} C_0$ identically,
   annihilate the interfacial transfer source, the interface gradient source, and both
   species diffusive fluxes via Euclidean gradient calculus, and solve `IsTwoScalarOn`
   stationarily at $\mathbf{u} = 0$.
3. **Section 4.3 (Exponential equilibrium viscosity at $c_1 = c_2 = 1/2$, Eq. 646)**:
   at the equal-concentration equilibrium $c_1^{\mathrm{eq}}(1, 1, 1/2) = c_2^{\mathrm{eq}}(1, 1/2)
   = 1/2$, the Grunberg–Nissan viscosity (`\ref{4.3}`) evaluates to $\sqrt{\mu_1 \mu_2}$ for
   positive pure-fluid viscosities $\mu_1, \mu_2 > 0$.

## Main declarations

- `Papers.arxiv_2402_15752.pseudo_single_phase_parameters`,
  `pseudo_single_phase_twoScalar_sum_isOneScalarOn`: pseudo-single-phase PDE collapse for
  $D_1 = D_2 = D$, $K_{\mathrm{eq}} = 1$.
- `Papers.arxiv_2402_15752.flatEquilibriumC1`, `flatEquilibriumC2`,
  `flatEquilibrium_combined_const`, `flatEquilibrium_transfer_source_zero`,
  `flatEquilibrium_gradients_and_fluxes_zero`, `flatEquilibrium_isTwoScalarOn_stationary`:
  exact flat equilibrium steady state.
- `Papers.arxiv_2402_15752.flat_exponential_viscosity_eq_half`: geometric-mean equilibrium
  viscosity $\sqrt{\mu_1 \mu_2}$ in Eq. (646).

## Source correspondence

- `document.tex`: Section 4.1.1 (lines 399–410), Section 4.1.2
  (`\label{flat_section}`, lines 412–418), and Section 4.3 (lines 635–647) of
  `arXiv:2402.15752v1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_15752

open scoped InnerProductSpace Gradient Topology
open TauCeti.PDE

private lemma gradient_fun_add {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ∇ (fun y ↦ f y + g y) x = ∇ f x + ∇ g x := by
  have hfn : (fun y ↦ f y + g y) = f + g := rfl
  rw [hfn, gradient, fderiv_add hf hg, map_add, ← gradient, ← gradient]

private lemma gradient_fun_const_mul {d : ℕ} (a : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) :
    ∇ (fun y ↦ a * f y) x = a • ∇ f x := by
  have hfn : (fun y ↦ a * f y) = a • f := rfl
  rw [hfn, gradient, fderiv_const_smul hf a, map_smul, ← gradient]

private lemma gradient_fun_sub {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ∇ (fun y ↦ f y - g y) x = ∇ f x - ∇ g x := by
  have hfn : (fun y ↦ f y - g y) = f - g := rfl
  rw [hfn, gradient, fderiv_sub hf hg, map_sub, ← gradient, ← gradient]

/-! ### Section 4.1.1: Pseudo-single-phase equivalence ($D_1 = D_2 = D$, $K_{\mathrm{eq}} = 1$) -/

/-- Parameter collapse in the pseudo-single-phase regime $D_1 = D_2 = D$ ($D \neq 0$) and
$K_{\mathrm{eq}} = 1$ (Section 4.1.1, lines 399–410):
$D_m(\phi) = D$, $D_{\mathrm{eff}}(\phi) = D$, and $K_{\mathrm{eff}}(\phi) = 1$. -/
theorem pseudo_single_phase_parameters {D : ℝ} (hD : D ≠ 0) (φ : ℝ) :
    mixedDiffusivity D D 1 φ = D ∧
      effectiveDiffusivity D D 1 φ = D ∧
      effectiveEquilibriumRatio 1 φ = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mixedDiffusivity_def]
    have hden : 1 * D * (1 - φ) + D * φ = D := by ring
    rw [hden]
    field_simp
  · rw [effectiveDiffusivity_def]; ring
  · rw [effectiveEquilibriumRatio_def]; ring

/-- In the pseudo-single-phase regime $D_1 = D_2 = D$ ($D \neq 0$) and $K_{\mathrm{eq}} = 1$,
any local-equilibrium solution $(c_1, c_2)$ of the two-scalar PDE system (`IsTwoScalarOn`,
`\ref{1.1}`) on $I \times \Omega$ (open $\Omega$) has total concentration $c = c_1 + c_2$
solving the consistent one-scalar convection-diffusion equation (`IsOneScalarOn`, `\ref{31}`)
with effective diffusivity $D_{\mathrm{eff}} = D$ and jump ratio $K_{\mathrm{eff}} = 1$. -/
theorem pseudo_single_phase_twoScalar_sum_isOneScalarOn {d : ℕ} {A W D : ℝ} (hD : D ≠ 0)
    {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {φ c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hc₁_diff : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (c₁ t) x)
    (hc₂_diff : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (c₂ t) x)
    (heq : ∀ t ∈ I, ∀ x ∈ Ω, c₁ t x * (1 - φ t x) = c₂ t x * φ t x)
    (hsol : IsTwoScalarOn A W D D 1 I Ω φ c₁ c₂ u) :
    IsOneScalarOn D D 1 I Ω φ (fun t x ↦ c₁ t x + c₂ t x) u := by
  intro t ht x hx
  set c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s y ↦ c₁ s y + c₂ s y
  have hcons := twoScalar_sum_conservation_on hsol t ht x hx
  rcases hsol t ht x hx with ⟨hc1t, hc2t, hc1u, hc2u, hj1, hj2, _, _⟩
  have hflux_eq : ∀ y ∈ Ω,
      effectiveDiffusivity D D 1 (φ t y) •
        ∇ (fun z ↦ c t z / effectiveEquilibriumRatio 1 (φ t z)) y =
      twoScalarDiffusiveFlux1 D W (φ t y) (c₁ t y) (∇ (φ t) y) (∇ (c₁ t) y) +
        twoScalarDiffusiveFlux2 D W (φ t y) (c₂ t y) (∇ (φ t) y) (∇ (c₂ t) y) := by
    intro y hy
    have hpar := pseudo_single_phase_parameters hD (φ t y)
    have hq_fn : (fun z ↦ c t z / effectiveEquilibriumRatio 1 (φ t z)) = fun z ↦ c t z := by
      ext z
      rw [(pseudo_single_phase_parameters hD (φ t z)).2.2, div_one]
    rw [hpar.2.1, hq_fn]
    have hgrad_c : ∇ (c t) y = ∇ (c₁ t) y + ∇ (c₂ t) y :=
      gradient_fun_add (hc₁_diff t ht y hy) (hc₂_diff t ht y hy)
    rw [hgrad_c, twoScalarDiffusiveFlux1_def, twoScalarDiffusiveFlux2_def]
    have heq_y := heq t ht y hy
    ext α
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have hcancel : (1 - φ t y) * c₁ t y - φ t y * c₂ t y = 0 := by linarith
    linear_combination (4 * D / W * unitNormal (∇ (φ t) y) α) * hcancel
  have hflux_nhds :
      (fun y ↦ effectiveDiffusivity D D 1 (φ t y) •
        ∇ (fun z ↦ c t z / effectiveEquilibriumRatio 1 (φ t z)) y) =ᶠ[𝓝 x]
      (fun y ↦ twoScalarDiffusiveFlux1 D W (φ t y) (c₁ t y) (∇ (φ t) y) (∇ (c₁ t) y) +
        twoScalarDiffusiveFlux2 D W (φ t y) (c₂ t y) (∇ (φ t) y) (∇ (c₂ t) y)) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact hflux_eq y hy
  have hflux_diff : DifferentiableAt ℝ (fun y ↦ effectiveDiffusivity D D 1 (φ t y) •
      ∇ (fun z ↦ c t z / effectiveEquilibriumRatio 1 (φ t z)) y) x :=
    (hj1.add hj2).congr_of_eventuallyEq hflux_nhds
  have hcu_diff : DifferentiableAt ℝ (fun y ↦ c t y • u t y) x := by
    have hfn : (fun y ↦ c t y • u t y) = fun y ↦ c₁ t y • u t y + c₂ t y • u t y :=
      funext fun y ↦ add_smul _ _ _
    rw [hfn]; exact hc1u.add hc2u
  refine ⟨hc1t.add hc2t, hcu_diff, hflux_diff, ?_⟩
  have hdiv_eq :
      pointwiseDiv (fun y ↦ effectiveDiffusivity D D 1 (φ t y) •
        ∇ (fun z ↦ c t z / effectiveEquilibriumRatio 1 (φ t z)) y) x =
      pointwiseDiv (fun y ↦
        twoScalarDiffusiveFlux1 D W (φ t y) (c₁ t y) (∇ (φ t) y) (∇ (c₁ t) y) +
        twoScalarDiffusiveFlux2 D W (φ t y) (c₂ t y) (∇ (φ t) y) (∇ (c₂ t) y)) x := by
    simp only [pointwiseDiv_apply, hflux_nhds.fderiv_eq]
  rw [hdiv_eq]
  exact hcons

/-! ### Section 4.1.2: Flat equilibrium steady state -/

/-- Equilibrium species-1 concentration $c_1^{\mathrm{eq}}(\phi) = K_{\mathrm{eq}} C_0 \phi$
corresponding to constant intrinsic concentrations
$\overline{\widetilde{c_1}} = K_{\mathrm{eq}} C_0$ and $\overline{\widetilde{c_2}} = C_0$
(Section 4.1.2, lines 412–418). -/
noncomputable def flatEquilibriumC1 (KEq C₀ φ : ℝ) : ℝ :=
  KEq * C₀ * φ

/-- Unfolding lemma for `flatEquilibriumC1`. -/
theorem flatEquilibriumC1_def (KEq C₀ φ : ℝ) :
    flatEquilibriumC1 KEq C₀ φ = KEq * C₀ * φ :=
  rfl

/-- Equilibrium species-2 concentration $c_2^{\mathrm{eq}}(\phi) = C_0 (1 - \phi)$
corresponding to constant intrinsic concentrations
$\overline{\widetilde{c_1}} = K_{\mathrm{eq}} C_0$ and $\overline{\widetilde{c_2}} = C_0$
(Section 4.1.2, lines 412–418). -/
noncomputable def flatEquilibriumC2 (C₀ φ : ℝ) : ℝ :=
  C₀ * (1 - φ)

/-- Unfolding lemma for `flatEquilibriumC2`. -/
theorem flatEquilibriumC2_def (C₀ φ : ℝ) :
    flatEquilibriumC2 C₀ φ = C₀ * (1 - φ) :=
  rfl

/-- Across the entire diffuse interface, the combined equilibrium profile
$c_1^{\mathrm{eq}}(\phi) + K_{\mathrm{eq}} c_2^{\mathrm{eq}}(\phi) = K_{\mathrm{eq}} C_0$ is
spatially constant (lines 413–416). -/
theorem flatEquilibrium_combined_const (KEq C₀ φ : ℝ) :
    flatEquilibriumC1 KEq C₀ φ + KEq * flatEquilibriumC2 C₀ φ = KEq * C₀ := by
  simp only [flatEquilibriumC1_def, flatEquilibriumC2_def]
  ring

/-- The interfacial mass/heat transfer relaxation term vanishes identically at the flat
equilibrium state:
$A D_m [K_{\mathrm{eq}} c_2^{\mathrm{eq}} \phi - c_1^{\mathrm{eq}}(1-\phi)] = 0$. -/
theorem flatEquilibrium_transfer_source_zero (A Dm KEq C₀ φ : ℝ) :
    interfacialTransferSource A Dm KEq φ
      (flatEquilibriumC1 KEq C₀ φ) (flatEquilibriumC2 C₀ φ) = 0 := by
  simp only [interfacialTransferSource_def, flatEquilibriumC1_def, flatEquilibriumC2_def]
  ring

/-- Calculus annihilation of the interface gradient source and both species diffusive fluxes
along a hyperbolic tangent interface profile $\phi(\mathbf{x}) = \mathrm{tanhPhaseProfile}\;W\;
(l(\mathbf{x}))$ with $W > 0$ and signed-distance unit gradient $\|\nabla l(\mathbf{x})\| = 1$
(Section 4.1.2). -/
theorem flatEquilibrium_gradients_and_fluxes_zero {d : ℕ} (D₁ D₂ Dm KEq C₀ : ℝ)
    {W : ℝ} (hW : 0 < W) {l : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hl : DifferentiableAt ℝ l x) (hdist : ‖∇ l x‖ = 1) :
    let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ tanhPhaseProfile W (l y)
    let c₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ flatEquilibriumC1 KEq C₀ (φ y)
    let c₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ flatEquilibriumC2 C₀ (φ y)
    interfaceGradientSource Dm (∇ φ x) (∇ (fun y ↦ c₁ y + KEq * c₂ y) x) = 0 ∧
      twoScalarDiffusiveFlux1 D₁ W (φ x) (c₁ x) (∇ φ x) (∇ c₁ x) = 0 ∧
      twoScalarDiffusiveFlux2 D₂ W (φ x) (c₂ x) (∇ φ x) (∇ c₂ x) = 0 := by
  intro φ c₁ c₂
  have hφ_diff : DifferentiableAt ℝ φ x :=
    (hasGradientAt_tanhPhaseProfile_comp hW.ne' hl.hasGradientAt).differentiableAt
  have hgrad_φ : ∇ φ x = (4 * φ x * (1 - φ x) / W) • ∇ l x :=
    gradient_tanhPhaseProfile_comp hW.ne' hl
  have hmem := tanhPhaseProfile_mem_Ioo W (l x)
  have hα_pos : 0 < 4 * φ x * (1 - φ x) / W :=
    div_pos (mul_pos (mul_pos (by norm_num) hmem.1) (sub_pos.mpr hmem.2)) hW
  have hun : unitNormal (∇ φ x) = ∇ l x := by
    rw [hgrad_φ, unitNormal_def, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos, hdist, mul_one,
      smul_smul, inv_mul_cancel₀ hα_pos.ne', one_smul]
  have hcomb_const : (fun y ↦ c₁ y + KEq * c₂ y) = fun _ ↦ KEq * C₀ :=
    funext fun y ↦ flatEquilibrium_combined_const KEq C₀ (φ y)
  have higrad : interfaceGradientSource Dm (∇ φ x) (∇ (fun y ↦ c₁ y + KEq * c₂ y) x) = 0 := by
    rw [interfaceGradientSource_def, hcomb_const, (hasGradientAt_const x (KEq * C₀)).gradient,
      inner_zero_right, mul_zero]
  have hgrad_c₁ : ∇ c₁ x = (KEq * C₀) • ∇ φ x := by
    have hfn : c₁ = fun y ↦ (KEq * C₀) * φ y := funext fun y ↦ flatEquilibriumC1_def KEq C₀ (φ y)
    rw [hfn]
    exact gradient_fun_const_mul (KEq * C₀) hφ_diff
  have hgrad_c₂ : ∇ c₂ x = (-C₀) • ∇ φ x := by
    have hfn : c₂ = fun y ↦ C₀ - C₀ * φ y := funext fun y ↦ by
      simp only [c₂, flatEquilibriumC2_def]; ring
    rw [hfn, gradient_fun_sub (differentiableAt_const C₀) (hφ_diff.const_mul C₀),
      (hasGradientAt_const x C₀).gradient, gradient_fun_const_mul C₀ hφ_diff]
    simp
  have hJ1 : twoScalarDiffusiveFlux1 D₁ W (φ x) (c₁ x) (∇ φ x) (∇ c₁ x) = 0 := by
    rw [twoScalarDiffusiveFlux1_def, hgrad_c₁, hun, hgrad_φ, smul_smul]
    ext α
    simp only [c₁, flatEquilibriumC1_def, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
      smul_eq_mul]
    ring
  have hJ2 : twoScalarDiffusiveFlux2 D₂ W (φ x) (c₂ x) (∇ φ x) (∇ c₂ x) = 0 := by
    rw [twoScalarDiffusiveFlux2_def, hgrad_c₂, hun, hgrad_φ, smul_smul]
    ext α
    simp only [c₂, flatEquilibriumC2_def, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
      smul_eq_mul]
    ring
  exact ⟨higrad, hJ1, hJ2⟩

/-- Full stationary PDE verification for Section 4.1.2:
on an open set $\Omega$ where $l$ is differentiable with signed-distance unit gradient
$\|\nabla l(\mathbf{x})\| = 1$ and $W > 0$, the stationary fields
$\phi(t, \mathbf{x}) = \mathrm{tanhPhaseProfile}\;W\;(l(\mathbf{x}))$,
$c_1(t, \mathbf{x}) = K_{\mathrm{eq}} C_0 \phi(t, \mathbf{x})$,
$c_2(t, \mathbf{x}) = C_0 (1 - \phi(t, \mathbf{x}))$, and $\mathbf{u}(t, \mathbf{x}) = 0$
solve the coupled two-scalar mass/heat transfer PDE system (`IsTwoScalarOn`, `\ref{1.1}`)
identically on $I \times \Omega$. -/
theorem flatEquilibrium_isTwoScalarOn_stationary {d : ℕ} (A D₁ D₂ KEq C₀ : ℝ)
    {W : ℝ} (hW : 0 < W) (I : Set ℝ) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {l : EuclideanSpace ℝ (Fin d) → ℝ}
    (hl : ∀ x ∈ Ω, DifferentiableAt ℝ l x ∧ ‖∇ l x‖ = 1) :
    let φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun _ x ↦ tanhPhaseProfile W (l x)
    let c₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ flatEquilibriumC1 KEq C₀ (φ t x)
    let c₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ flatEquilibriumC2 C₀ (φ t x)
    let u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ _ ↦ 0
    IsTwoScalarOn A W D₁ D₂ KEq I Ω φ c₁ c₂ u := by
  intro φ c₁ c₂ u t _ x hx
  have hzero_nhds : ∀ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      (∀ y ∈ Ω, f y = 0) → DifferentiableAt ℝ f x ∧ pointwiseDiv f x = 0 := by
    intro f hf
    have hnhds : f =ᶠ[𝓝 x] 0 := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact hf y hy
    refine ⟨(differentiableAt_const (0 : EuclideanSpace ℝ (Fin d))).congr_of_eventuallyEq hnhds, ?_⟩
    simp only [pointwiseDiv_apply, hnhds.fderiv_eq]
    exact pointwiseDiv_zero x
  have hJ1_zero : ∀ y ∈ Ω,
      twoScalarDiffusiveFlux1 D₁ W (φ t y) (c₁ t y) (∇ (φ t) y) (∇ (c₁ t) y) = 0 := by
    intro y hy
    exact (flatEquilibrium_gradients_and_fluxes_zero D₁ D₂
      (mixedDiffusivity D₁ D₂ KEq (φ t y)) KEq C₀ hW (hl y hy).1 (hl y hy).2).2.1
  have hJ2_zero : ∀ y ∈ Ω,
      twoScalarDiffusiveFlux2 D₂ W (φ t y) (c₂ t y) (∇ (φ t) y) (∇ (c₂ t) y) = 0 := by
    intro y hy
    exact (flatEquilibrium_gradients_and_fluxes_zero D₁ D₂
      (mixedDiffusivity D₁ D₂ KEq (φ t y)) KEq C₀ hW (hl y hy).1 (hl y hy).2).2.2
  have hJ1 := hzero_nhds _ hJ1_zero
  have hJ2 := hzero_nhds _ hJ2_zero
  have hcu1 : (fun y ↦ c₁ t y • u t y) = 0 := funext fun y ↦ smul_zero _
  have hcu2 : (fun y ↦ c₂ t y • u t y) = 0 := funext fun y ↦ smul_zero _
  have higrad := (flatEquilibrium_gradients_and_fluxes_zero D₁ D₂
    (mixedDiffusivity D₁ D₂ KEq (φ t x)) KEq C₀ hW (hl x hx).1 (hl x hx).2).1
  have htrans := flatEquilibrium_transfer_source_zero A
    (mixedDiffusivity D₁ D₂ KEq (φ t x)) KEq C₀ (φ t x)
  refine ⟨differentiableAt_const (c₁ t x), differentiableAt_const (c₂ t x),
    ?_, ?_, hJ1.1, hJ2.1, ?_, ?_⟩
  · rw [hcu1]; exact differentiableAt_const _
  · rw [hcu2]; exact differentiableAt_const _
  · dsimp only [c₁, φ]
    rw [deriv_const, hcu1, pointwiseDiv_zero, add_zero, hJ1.2, htrans, higrad]
    ring
  · dsimp only [c₂, φ]
    rw [deriv_const, hcu2, pointwiseDiv_zero, add_zero, hJ2.2, htrans, higrad]
    ring

/-! ### Section 4.3: Equilibrium geometric-mean viscosity at $c_1 = c_2 = 1/2$ (Eq. 646) -/

/-- At the equal-concentration equilibrium ($K_{\mathrm{eq}} = 1$, $C_0 = 1$, $\phi = 1/2$),
$c_1^{\mathrm{eq}} = c_2^{\mathrm{eq}} = 1/2$ and the exponential mixture viscosity (`\ref{4.3}`)
evaluates to the geometric mean $\sqrt{\mu_1 \mu_2}$ (Eq. 646) for positive component viscosities
$\mu_1, \mu_2 > 0$. -/
theorem flat_exponential_viscosity_eq_half {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    flatEquilibriumC1 1 1 (1 / 2) = 1 / 2 ∧
      flatEquilibriumC2 1 (1 / 2) = 1 / 2 ∧
      expMixtureViscosity μ₁ μ₂ (flatEquilibriumC1 1 1 (1 / 2))
        (flatEquilibriumC2 1 (1 / 2)) = Real.sqrt (μ₁ * μ₂) := by
  have hc1 : flatEquilibriumC1 1 1 (1 / 2) = 1 / 2 := by
    rw [flatEquilibriumC1_def]; norm_num
  have hc2 : flatEquilibriumC2 1 (1 / 2) = 1 / 2 := by
    rw [flatEquilibriumC2_def]; norm_num
  refine ⟨hc1, hc2, ?_⟩
  rw [hc1, hc2]
  exact expMixtureViscosity_half hμ₁ hμ₂

end Papers.arxiv_2402_15752
