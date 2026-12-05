module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Chaudhary, Ujjwal Koley, Emil
   Wiedemann, "Dissipative measure-valued solutions and weak-strong uniqueness for the Euler
   alignment system", arXiv:2412.09590 (v1), https://arxiv.org/abs/2412.09590, DOI:
   https://doi.org/10.1007/s00028-025-01150-1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.09590/README.md.
-/

public import PaperLib.Analysis.CalculusOfVariations.TensorYoungMeasure
public import PaperLib.Analysis.CalculusOfVariations.TightYoungMeasure
public import Papers.arxiv_2412_09590.ViscousTimeEqui

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Disintegration.Integral

/-!
# Joint Young-Measure and $C_{\mathrm{weak}}([0, T])$ Subsequence Extraction

This module proves Section 3's joint Young-measure and $C_{\mathrm{weak}}([0, T])$ subsequence
extraction (`exists_subseq_young_cweak_limit`) for tight vanishing-viscosity sequences of viscous
dissipative weak solutions of the Euler alignment system (`arXiv:2412.09590v1`):
- `ViscousYoungCWeakLimit`: bundles Young-measure generation on $(0, T) \times \mathbb{T}^d$,
  uniform $L^\infty_t L^1_x$ energy bound inheritance, weak $L^\gamma$ / $L^r$ limits of density
  and momentum, and a.e.-in-time $C_{\mathrm{weak}}$ convergence of spatial density and momentum
  pairings;
- `young_slice_moments_of_energy`: derives uniform slicewise $L^1 / L^2 / L^\gamma$ density and
  $L^1 / L^r$ momentum bounds on the limit Young measure;
- `exists_subseq_ae_cweak_of_goodSet` and `exists_subseq_young_cweak_limit`: extracts a common
  subsequence via Balder–Prokhorov tightness and piecewise-good-time Arzelà–Ascoli compactness, all
  under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2412.09590».ViscousYoungCWeakLimit`,
  `Papers.«arxiv-2412.09590».ViscousYoungCWeakLimit.subseq`: bundled vanishing-viscosity Young +
  $C_{\mathrm{weak}}$ limit structure and subsequence stability.
- `Papers.«arxiv-2412.09590».young_slice_moments_of_energy`: slicewise moment bounds for $\nu$.
- `Papers.«arxiv-2412.09590».exists_subseq_young_cweak_limit`: joint Young-measure and
  $C_{\mathrm{weak}}$ subsequence extraction under tightness.

## Source correspondence

- `arXiv:2412.09590` (`main.tex`), Section 3
  (`\eqref{energy bounds}`–`\eqref{weak-convergence}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2412_09590

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace ZeroAtInfty

/-! ### 1. Bundled Young + $C_{\mathrm{weak}}$ limit structure and moment inheritance -/

lemma integrable_of_integrable_norm_rpow {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → E} (hf : AEStronglyMeasurable f μ) {r : ℝ}
    (hr : 1 ≤ r) (hint : Integrable (fun x ↦ ‖f x‖ ^ r) μ) : Integrable f μ :=
  (int_add_fn (integrable_const (1 : ℝ)) hint).mono' hf <| Eventually.of_forall fun x ↦ by
    rcases le_total ‖f x‖ 1 with h1 | h1
    · linarith [Real.rpow_nonneg (norm_nonneg (f x)) r]
    · have := Real.rpow_le_rpow_of_exponent_le h1 hr
      rw [Real.rpow_one] at this; linarith

/-- Bundled convergence properties along an extracted vanishing-viscosity subsequence
$(\varrho_k, \mathbf{u}_k)$ with good-time sets $G_k \subseteq (0, T)$ generating the space-time
Young measure $\nu$ with energy bound $E_0$. -/
structure ViscousYoungCWeakLimit {d : ℕ} (T γ E₀ : ℝ)
    (ρ : ℕ → ℝ → PeriodicTorus d → ℝ)
    (u : ℕ → ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d))
    (G : ℕ → Set ℝ)
    (ν : ℝ × PeriodicTorus d → Measure (StateSpace d)) : Prop where
  /-- Space-time Young measure property of $\nu$. -/
  young_ν : IsYoungMeasure ν
  /-- Inclusion $G_k \subseteq (0, T)$ of each good-time set. -/
  G_sub : ∀ k, G k ⊆ Ioo 0 T
  /-- Measurability of each good-time set $G_k$. -/
  G_meas : ∀ k, MeasurableSet (G k)
  /-- Full measure of $G_k$ in $(0, T)$. -/
  G_null : ∀ k, volume (Ioo 0 T \ G k) = 0
  /-- Space-time measurability of $\varrho_k$. -/
  ρ_meas : ∀ k, AEStronglyMeasurable (uncurry (ρ k))
    ((volume.restrict (Ioo 0 T)).prod volume)
  /-- Space-time measurability of $\mathbf{u}_k$. -/
  u_meas : ∀ k, AEStronglyMeasurable (uncurry (u k))
    ((volume.restrict (Ioo 0 T)).prod volume)
  /-- Nonnegativity of $\varrho_k$ on $[0, T] \times \mathbb{T}^d$. -/
  ρ_nonneg : ∀ k, ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ ρ k t x
  /-- Uniform slicewise estimates on $t \in G_k$. -/
  slice_bounds : ∀ k, ∀ t ∈ G k,
    AEStronglyMeasurable (ρ k t) volume ∧
    AEStronglyMeasurable (u k t) volume ∧
    Integrable (fun x ↦ ρ k t x ^ γ) volume ∧
    (∫ x, ρ k t x ^ γ) ≤ (γ - 1) * E₀ ∧
    Integrable (ρ k t) volume ∧
    (∫ x, ρ k t x) ≤ (2 * Real.pi) ^ d + (γ - 1) * E₀ ∧
    Integrable (fun x ↦ ρ k t x ^ 2) volume ∧
    (∫ x, ρ k t x ^ 2) ≤ (2 * Real.pi) ^ d + (γ - 1) * E₀ ∧
    Integrable (fun x ↦ ρ k t x * ‖u k t x‖ ^ 2) volume ∧
    (∫ x, ρ k t x * ‖u k t x‖ ^ 2) ≤ 2 * E₀ ∧
    Integrable (fun x ↦ (ρ k t x * ‖u k t x‖) ^ momentumExp γ) volume ∧
    (∫ x, (ρ k t x * ‖u k t x‖) ^ momentumExp γ) ≤ max (γ - 1) 2 * E₀ ∧
    Integrable (fun x ↦ ρ k t x • u k t x) volume ∧
    (∫ x, ‖ρ k t x • u k t x‖) ≤ (2 * Real.pi) ^ d + max (γ - 1) 2 * E₀
  /-- Young-measure generation against $C_0(U)$ and $L^1((0, T) \times \mathbb{T}^d)$ weights. -/
  young_gen : ∀ (f : C₀(StateSpace d, ℝ)) (h : ℝ × PeriodicTorus d → ℝ),
    Integrable h ((volume.restrict (Ioo 0 T)).prod volume) →
    Tendsto (fun k ↦ ∫ p, h p * f (mkState (ρ k p.1 p.2) (u k p.1 p.2))
      ∂((volume.restrict (Ioo 0 T)).prod volume))
      atTop (𝓝 (∫ p, h p * youngPairing (ν p) f
        ∂((volume.restrict (Ioo 0 T)).prod volume)))
  /-- Measurable representative generation for Young-measure LSC theorems. -/
  young_gen_measurable : ∃ z_mk : ℕ → ℝ × PeriodicTorus d → StateSpace d,
    (∀ k, Measurable (z_mk k)) ∧
    (∀ k, (fun p ↦ mkState (ρ k p.1 p.2) (u k p.1 p.2)) =ᵐ[
      (volume.restrict (Ioo 0 T)).prod volume] z_mk k) ∧
    ∀ (f : C₀(StateSpace d, ℝ)) (h : ℝ × PeriodicTorus d → ℝ),
      Integrable h ((volume.restrict (Ioo 0 T)).prod volume) →
      Tendsto (fun k ↦ ∫ p, h p * f (z_mk k p) ∂((volume.restrict (Ioo 0 T)).prod volume))
        atTop (𝓝 (∫ p, h p * youngPairing (ν p) f
          ∂((volume.restrict (Ioo 0 T)).prod volume)))
  /-- Uniform $L^\infty_t L^1_x$ energy bound inherited by $\nu$. -/
  energy_bdd_slice : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
    (∀ᵐ x ∂volume, Integrable (energyIntegrand γ) (ν (t, x))) ∧
    Integrable (fun x ↦ youngPairing (ν (t, x)) (energyIntegrand γ)) volume ∧
    (∫ x, youngPairing (ν (t, x)) (energyIntegrand γ)) ≤ E₀
  /-- Space-time integrability of $\langle \nu_{t, x}; e_\gamma\rangle$. -/
  energy_integrable_prod : Integrable
    (fun p : ℝ × PeriodicTorus d ↦ youngPairing (ν p) (energyIntegrand γ))
    ((volume.restrict (Ioo 0 T)).prod volume)
  /-- Weak $L^\gamma$ limit of $\varrho_k$ against bounded measurable space-time weights. -/
  density_weak : ∀ (ψ : ℝ × PeriodicTorus d → ℝ),
    AEStronglyMeasurable ψ ((volume.restrict (Ioo 0 T)).prod volume) →
    (∃ B : ℝ, ∀ᵐ p ∂((volume.restrict (Ioo 0 T)).prod volume), |ψ p| ≤ B) →
    Tendsto (fun k ↦ ∫ p, ψ p * ρ k p.1 p.2 ∂((volume.restrict (Ioo 0 T)).prod volume))
      atTop (𝓝 (∫ p, ψ p * youngDensity (ν p) ∂((volume.restrict (Ioo 0 T)).prod volume)))
  /-- Weak $L^r$ limit of $\varrho_k \mathbf{u}_k$ against bounded measurable vector fields. -/
  momentum_weak : ∀ (Ψ : ℝ × PeriodicTorus d → EuclideanSpace ℝ (Fin d)),
    AEStronglyMeasurable Ψ ((volume.restrict (Ioo 0 T)).prod volume) →
    (∃ B : ℝ, ∀ᵐ p ∂((volume.restrict (Ioo 0 T)).prod volume), ‖Ψ p‖ ≤ B) →
    Tendsto (fun k ↦ ∫ p, ⟪Ψ p, ρ k p.1 p.2 • u k p.1 p.2⟫
      ∂((volume.restrict (Ioo 0 T)).prod volume))
      atTop (𝓝 (∫ p, ⟪Ψ p, youngMomentum (ν p)⟫
        ∂((volume.restrict (Ioo 0 T)).prod volume)))
  /-- Pointwise-a.e.-in-time $C_{\mathrm{weak}}$ convergence of spatial density pairings. -/
  cweak_density : ∀ ψ : C(PeriodicTorus d, ℝ),
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Tendsto (fun k ↦ ∫ x, ρ k t x * ψ x) atTop
        (𝓝 (∫ x, youngDensity (ν (t, x)) * ψ x))
  /-- Pointwise-a.e.-in-time $C_{\mathrm{weak}}$ convergence of spatial momentum pairings. -/
  cweak_momentum : ∀ ψ : C(PeriodicTorus d, EuclideanSpace ℝ (Fin d)),
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Tendsto (fun k ↦ ∫ x, ⟪ρ k t x • u k t x, ψ x⟫) atTop
        (𝓝 (∫ x, ⟪youngMomentum (ν (t, x)), ψ x⟫))

/-- Subsequence stability of `ViscousYoungCWeakLimit`. -/
theorem ViscousYoungCWeakLimit.subseq {d : ℕ} {T γ E₀ : ℝ}
    {ρ : ℕ → ℝ → PeriodicTorus d → ℝ}
    {u : ℕ → ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    {G : ℕ → Set ℝ} {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)}
    (h : ViscousYoungCWeakLimit T γ E₀ ρ u G ν) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    ViscousYoungCWeakLimit T γ E₀ (fun k ↦ ρ (ψ k)) (fun k ↦ u (ψ k)) (fun k ↦ G (ψ k)) ν where
  young_ν := h.young_ν
  G_sub k := h.G_sub (ψ k)
  G_meas k := h.G_meas (ψ k)
  G_null k := h.G_null (ψ k)
  ρ_meas k := h.ρ_meas (ψ k)
  u_meas k := h.u_meas (ψ k)
  ρ_nonneg k := h.ρ_nonneg (ψ k)
  slice_bounds k := h.slice_bounds (ψ k)
  young_gen f w hw := (h.young_gen f w hw).comp hψ.tendsto_atTop
  young_gen_measurable := by
    obtain ⟨z_mk, hzm, hzae, hzgen⟩ := h.young_gen_measurable
    exact ⟨fun k ↦ z_mk (ψ k), fun k ↦ hzm (ψ k), fun k ↦ hzae (ψ k),
      fun f w hw ↦ (hzgen f w hw).comp hψ.tendsto_atTop⟩
  energy_bdd_slice := h.energy_bdd_slice
  energy_integrable_prod := h.energy_integrable_prod
  density_weak w hw hB := (h.density_weak w hw hB).comp hψ.tendsto_atTop
  momentum_weak W hW hB := (h.momentum_weak W hW hB).comp hψ.tendsto_atTop
  cweak_density φ := (h.cweak_density φ).mono fun _ ht ↦ ht.comp hψ.tendsto_atTop
  cweak_momentum φ := (h.cweak_momentum φ).mono fun _ ht ↦ ht.comp hψ.tendsto_atTop

/-- Slicewise $L^1 / L^2 / L^\gamma$ density and $L^1 / L^r$ momentum bounds on the limit Young
measure $\nu$ inherited from `energy_bdd_slice`. -/
theorem young_slice_moments_of_energy {d : ℕ} {T γ E₀ : ℝ} (hγ : 2 ≤ γ) (_hE₀ : 0 ≤ E₀)
    {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)} (hν : IsYoungMeasure ν)
    (he_slice : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (∀ᵐ x ∂volume, Integrable (energyIntegrand γ) (ν (t, x))) ∧
      Integrable (fun x ↦ youngPairing (ν (t, x)) (energyIntegrand γ)) volume ∧
      (∫ x, youngPairing (ν (t, x)) (energyIntegrand γ)) ≤ E₀) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Integrable (fun x ↦ youngDensity (ν (t, x))) volume ∧
      (∫ x, youngDensity (ν (t, x))) ≤ (2 * Real.pi) ^ d + (γ - 1) * E₀ ∧
      Integrable (fun x ↦ youngDensity (ν (t, x)) ^ 2) volume ∧
      (∫ x, youngDensity (ν (t, x)) ^ 2) ≤ (2 * Real.pi) ^ d + (γ - 1) * E₀ ∧
      Integrable (fun x ↦ youngDensity (ν (t, x)) ^ γ) volume ∧
      (∫ x, youngDensity (ν (t, x)) ^ γ) ≤ (γ - 1) * E₀ ∧
      Integrable (fun x ↦ ‖youngMomentum (ν (t, x))‖ ^ momentumExp γ) volume ∧
      (∫ x, ‖youngMomentum (ν (t, x))‖ ^ momentumExp γ) ≤ max (γ - 1) 2 * E₀ ∧
      Integrable (fun x ↦ youngMomentum (ν (t, x))) volume ∧
      (∫ x, ‖youngMomentum (ν (t, x))‖) ≤ (2 * Real.pi) ^ d + max (γ - 1) 2 * E₀ := by
  have hr_gt1 : 1 < momentumExp γ := one_lt_momentumExp hγ
  have hγ1 : 0 < γ - 1 := by linarith
  filter_upwards [he_slice] with t ⟨ht_z, ht_x, ht_le⟩
  have hνt : IsYoungMeasure (fun x : PeriodicTorus d ↦ ν (t, x)) :=
    hν.comp_measurable (measurable_const.prodMk measurable_id)
  have hsm_ρ : StronglyMeasurable (fun x : PeriodicTorus d ↦ youngDensity (ν (t, x))) := by
    rw [funext fun x ↦ youngDensity_def (ν (t, x))]
    exact hνt.stronglyMeasurable_youngPairing (continuous_stateDensity d).stronglyMeasurable
  have hsm_m : StronglyMeasurable (fun x : PeriodicTorus d ↦ youngMomentum (ν (t, x))) := by
    have hm : StronglyMeasurable (fun p : PeriodicTorus d × StateSpace d ↦
        stateDensity p.2 • stateVel p.2) :=
      ((continuous_stateDensity d).smul (continuous_stateVel d)).stronglyMeasurable.comp_measurable
        measurable_snd
    simpa only [youngMomentum_def, youngVecPairing_def, IsYoungMeasure.toKernel_apply] using
      hm.integral_kernel_prod_right' (κ := hνt.toKernel)
  have hρ_nn : ∀ x, 0 ≤ youngDensity (ν (t, x)) := fun x ↦ by
    rw [youngDensity_def, youngPairing_apply]; exact integral_nonneg stateDensity_nonneg
  have hργ_le : ∀ᵐ x ∂volume, youngDensity (ν (t, x)) ^ γ ≤
      (γ - 1) * youngPairing (ν (t, x)) (energyIntegrand γ) := by
    filter_upwards [ht_z] with x hxE
    have := hν.isProbabilityMeasure (t, x)
    have hsγ_int : Integrable (fun z : StateSpace d ↦ stateDensity z ^ γ) (ν (t, x)) :=
      (hxE.const_mul (γ - 1)).mono'
        (((continuous_stateDensity d).rpow_const fun _ ↦ Or.inr (by linarith)).aestronglyMeasurable)
        (Eventually.of_forall fun z ↦ by
          have hs := stateDensity_nonneg z
          rw [Real.norm_of_nonneg (Real.rpow_nonneg hs γ), energyIntegrand_def,
            pressurePotential_of_nonneg hs, mul_add]
          have hdiv : (γ - 1) * (stateDensity z ^ γ / (γ - 1)) = stateDensity z ^ γ :=
            mul_div_cancel₀ _ hγ1.ne'
          have hkin : 0 ≤ (γ - 1) * ((1 / 2 : ℝ) * stateDensity z * ‖stateVel z‖ ^ 2) :=
            mul_nonneg hγ1.le (mul_nonneg (mul_nonneg (by positivity) hs) (sq_nonneg _))
          linarith)
    have hs_int : Integrable (@stateDensity d) (ν (t, x)) :=
      integrable_of_integrable_norm_rpow (continuous_stateDensity d).aestronglyMeasurable
        (by linarith : 1 ≤ γ)
        (by simpa [Real.norm_of_nonneg (stateDensity_nonneg _)] using hsγ_int)
    have hjensen : youngDensity (ν (t, x)) ^ γ ≤
        youngPairing (ν (t, x)) (fun z ↦ stateDensity z ^ γ) := by
      have hc := (convexOn_rpow (by linarith : 1 ≤ γ)).map_integral_le
        (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).continuousOn
        isClosed_Ici (Eventually.of_forall stateDensity_nonneg) hs_int hsγ_int
      simpa only [youngDensity_def, youngPairing_apply, Function.comp_def] using hc
    have hpe : youngPairing (ν (t, x)) (fun z ↦ stateDensity z ^ γ) ≤
        (γ - 1) * youngPairing (ν (t, x)) (energyIntegrand γ) := by
      rw [← youngPairing_const_mul]
      exact youngPairing_mono_ae hsγ_int (hxE.const_mul _) (Eventually.of_forall fun z ↦ by
        have hs := stateDensity_nonneg z
        dsimp only
        rw [energyIntegrand_def, pressurePotential_of_nonneg hs, mul_add]
        have hdiv : (γ - 1) * (stateDensity z ^ γ / (γ - 1)) = stateDensity z ^ γ :=
          mul_div_cancel₀ _ hγ1.ne'
        have hkin : 0 ≤ (γ - 1) * ((1 / 2 : ℝ) * stateDensity z * ‖stateVel z‖ ^ 2) :=
          mul_nonneg hγ1.le (mul_nonneg (mul_nonneg (by positivity) hs) (sq_nonneg _))
        linarith)
    exact hjensen.trans hpe
  have hργ_int : Integrable (fun x ↦ youngDensity (ν (t, x)) ^ γ) volume :=
    (ht_x.const_mul (γ - 1)).mono'
      ((hsm_ρ.measurable.pow_const γ).aestronglyMeasurable)
      (hργ_le.mono fun x hx ↦ by rw [Real.norm_of_nonneg (Real.rpow_nonneg (hρ_nn x) γ)]; exact hx)
  have hργ_bd : (∫ x, youngDensity (ν (t, x)) ^ γ) ≤ (γ - 1) * E₀ :=
    (integral_mono_ae hργ_int (ht_x.const_mul _) hργ_le).trans
      ((integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left ht_le hγ1.le))
  have h1_γ_int := int_add_fn (integrable_const (1 : ℝ)) hργ_int
  have hρ1_pt : ∀ x, youngDensity (ν (t, x)) ≤ 1 + youngDensity (ν (t, x)) ^ γ := fun x ↦ by
    rcases le_total (youngDensity (ν (t, x))) 1 with h1 | h1
    · linarith [Real.rpow_nonneg (hρ_nn x) γ]
    · have := Real.rpow_le_rpow_of_exponent_le h1 (by linarith : (1 : ℝ) ≤ γ)
      rw [Real.rpow_one] at this; linarith
  have hρ2_pt : ∀ x, youngDensity (ν (t, x)) ^ 2 ≤ 1 + youngDensity (ν (t, x)) ^ γ := fun x ↦ by
    rcases le_total (youngDensity (ν (t, x))) 1 with h1 | h1
    · have : youngDensity (ν (t, x)) ^ 2 ≤ 1 := by nlinarith [hρ_nn x]
      linarith [Real.rpow_nonneg (hρ_nn x) γ]
    · have := Real.rpow_le_rpow_of_exponent_le h1 hγ
      rw [Real.rpow_two] at this; linarith
  have hρ_int : Integrable (fun x ↦ youngDensity (ν (t, x))) volume :=
    h1_γ_int.mono' hsm_ρ.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (hρ_nn x)]; exact hρ1_pt x)
  have hρ2_int : Integrable (fun x ↦ youngDensity (ν (t, x)) ^ 2) volume :=
    h1_γ_int.mono' ((continuous_pow 2).comp_aestronglyMeasurable hsm_ρ.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hρ2_pt x)
  have h1_γ_bd : ∫ x : PeriodicTorus d, (1 + youngDensity (ν (t, x)) ^ γ) ≤
      (2 * Real.pi) ^ d + (γ - 1) * E₀ := by
    rw [integral_add_fn' (integrable_const 1) hργ_int, integral_const,
      volume_real_periodicTorus_univ, smul_eq_mul, mul_one]
    exact add_le_add le_rfl hργ_bd
  have hmr_le : ∀ᵐ x ∂volume, ‖youngMomentum (ν (t, x))‖ ^ momentumExp γ ≤
      max (γ - 1) 2 * youngPairing (ν (t, x)) (energyIntegrand γ) := by
    filter_upwards [ht_z] with x hxE
    have := hν.isProbabilityMeasure (t, x)
    have hmr_z : Integrable (fun z : StateSpace d ↦
        (stateDensity z * ‖stateVel z‖) ^ momentumExp γ) (ν (t, x)) :=
      (hxE.const_mul (max (γ - 1) 2)).mono'
        ((((continuous_stateDensity d).mul (continuous_stateVel d).norm).rpow_const
          fun _ ↦ Or.inr (zero_lt_one.trans hr_gt1).le).aestronglyMeasurable)
        (Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg
            (mul_nonneg (stateDensity_nonneg z) (norm_nonneg _)) _)]
          exact rpow_momentum_le_energyIntegrand hγ z)
    have hm_z : Integrable (fun z : StateSpace d ↦ stateDensity z • stateVel z) (ν (t, x)) :=
      integrable_of_integrable_norm_rpow
        ((continuous_stateDensity d).smul (continuous_stateVel d)).aestronglyMeasurable hr_gt1.le
        (hmr_z.congr (Eventually.of_forall fun z ↦ by
          dsimp only; rw [norm_smul, Real.norm_of_nonneg (stateDensity_nonneg z)]))
    have h1 : ‖youngMomentum (ν (t, x))‖ ≤ ∫ z, ‖stateDensity z • stateVel z‖ ∂(ν (t, x)) := by
      rw [youngMomentum_def, youngVecPairing_def]; exact norm_integral_le_integral_norm _
    have h2 : (∫ z, ‖stateDensity z • stateVel z‖ ∂(ν (t, x))) ^ momentumExp γ ≤
        youngPairing (ν (t, x)) (fun z ↦ (stateDensity z * ‖stateVel z‖) ^ momentumExp γ) := by
      have hc := (convexOn_rpow hr_gt1.le).map_integral_le
        (continuous_id.rpow_const fun _ ↦ Or.inr (zero_lt_one.trans hr_gt1).le).continuousOn
        isClosed_Ici (Eventually.of_forall fun z ↦ norm_nonneg (stateDensity z • stateVel z))
        hm_z.norm (hmr_z.congr (Eventually.of_forall fun z ↦ by
          dsimp only [Function.comp_apply]
          rw [norm_smul, Real.norm_of_nonneg (stateDensity_nonneg z)]))
      simpa only [youngPairing_apply, Function.comp_def, norm_smul,
        Real.norm_of_nonneg (stateDensity_nonneg _)] using hc
    have h3 : youngPairing (ν (t, x))
        (fun z ↦ (stateDensity z * ‖stateVel z‖) ^ momentumExp γ) ≤
        max (γ - 1) 2 * youngPairing (ν (t, x)) (energyIntegrand γ) := by
      rw [← youngPairing_const_mul]
      exact youngPairing_mono_ae hmr_z (hxE.const_mul _)
        (Eventually.of_forall (rpow_momentum_le_energyIntegrand hγ))
    exact (Real.rpow_le_rpow (norm_nonneg _) h1 (zero_lt_one.trans hr_gt1).le).trans (h2.trans h3)
  have hmr_int : Integrable (fun x ↦ ‖youngMomentum (ν (t, x))‖ ^ momentumExp γ) volume :=
    (ht_x.const_mul (max (γ - 1) 2)).mono'
      ((hsm_m.norm.measurable.pow_const (momentumExp γ)).aestronglyMeasurable)
      (hmr_le.mono fun x hx ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; exact hx)
  have hmr_bd : (∫ x, ‖youngMomentum (ν (t, x))‖ ^ momentumExp γ) ≤ max (γ - 1) 2 * E₀ :=
    (integral_mono_ae hmr_int (ht_x.const_mul _) hmr_le).trans
      ((integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left ht_le (by positivity)))
  have hm_pt : ∀ x, ‖youngMomentum (ν (t, x))‖ ≤
      1 + ‖youngMomentum (ν (t, x))‖ ^ momentumExp γ := fun x ↦ by
    rcases le_total ‖youngMomentum (ν (t, x))‖ 1 with h1 | h1
    · linarith [Real.rpow_nonneg (norm_nonneg (youngMomentum (ν (t, x)))) (momentumExp γ)]
    · have := Real.rpow_le_rpow_of_exponent_le h1 hr_gt1.le
      rw [Real.rpow_one] at this; linarith
  have hm_int : Integrable (fun x ↦ youngMomentum (ν (t, x))) volume :=
    (int_add_fn (integrable_const 1) hmr_int).mono' hsm_m.aestronglyMeasurable
      (Eventually.of_forall hm_pt)
  have hm_bd : (∫ x, ‖youngMomentum (ν (t, x))‖) ≤ (2 * Real.pi) ^ d + max (γ - 1) 2 * E₀ :=
    (integral_mono hm_int.norm (int_add_fn (integrable_const 1) hmr_int) hm_pt).trans <| by
      rw [integral_add_fn' (integrable_const 1) hmr_int, integral_const,
        volume_real_periodicTorus_univ, smul_eq_mul, mul_one]
      exact add_le_add le_rfl hmr_bd
  exact ⟨hρ_int, (integral_mono hρ_int h1_γ_int hρ1_pt).trans h1_γ_bd,
    hρ2_int, (integral_mono hρ2_int h1_γ_int hρ2_pt).trans h1_γ_bd,
    hργ_int, hργ_bd, hmr_int, hmr_bd, hm_int, hm_bd⟩

/-! ### 2. Generic $C_{\mathrm{weak}}$ extraction on full-measure good-time sets -/

private lemma sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
  exact Real.sqrt_le_sqrt
    (by nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb,
      mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)])

private lemma abs_inner_integral_sub_le {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {u : PeriodicTorus d → H} {M : ℝ} (hu : Integrable u volume)
    (huM : ∫ x, ‖u x‖ ≤ M) (ψ₁ ψ₂ : C(PeriodicTorus d, H)) :
    |(∫ x, ⟪u x, ψ₁ x⟫) - (∫ x, ⟪u x, ψ₂ x⟫)| ≤ M * ‖ψ₁ - ψ₂‖ := by
  have hint : ∀ ψ : C(PeriodicTorus d, H), Integrable (fun x ↦ ⟪u x, ψ x⟫) volume := fun ψ ↦
    (hu.norm.mul_const ‖ψ‖).mono'
      ((continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable
        (hu.aestronglyMeasurable.prodMk ψ.continuous.aestronglyMeasurable))
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm ψ x) (norm_nonneg _)))
  rw [← integral_sub (hint ψ₁) (hint ψ₂)]
  have hsub : (fun x ↦ ⟪u x, ψ₁ x⟫ - ⟪u x, ψ₂ x⟫) = fun x ↦ ⟪u x, (ψ₁ - ψ₂) x⟫ := by
    ext x; rw [ContinuousMap.sub_apply, inner_sub_right]
  rw [hsub]
  calc |∫ x, ⟪u x, (ψ₁ - ψ₂) x⟫|
      ≤ ∫ x, ‖⟪u x, (ψ₁ - ψ₂) x⟫‖ := Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖u x‖ * ‖ψ₁ - ψ₂‖ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hu.norm.mul_const _) (Eventually.of_forall fun x ↦ ?_)
        dsimp only; rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm _ x) (norm_nonneg _))
    _ = (∫ x, ‖u x‖) * ‖ψ₁ - ψ₂‖ := integral_mul_const _ _
    _ ≤ M * ‖ψ₁ - ψ₂‖ := mul_le_mul_of_nonneg_right huM (norm_nonneg _)

/-- Generic good-set $C_{\mathrm{weak}}$ Arzelà–Ascoli subsequence extraction via piecewise-good
time sampling: from slice bounds on $G_n \subseteq (0, T)$, smooth time-equicontinuity on
$[0, T]$, and space-time weak convergence on $(0, T) \times \mathbb{T}^d$, extracts a strictly
increasing subsequence along which $t \mapsto \int_{\mathbb{T}^d} \langle f_{\varphi(k)}(t, x),
\psi(x)\rangle\,dx$ converges for a.e. $t \in (0, T)$ to $\int_{\mathbb{T}^d}
\langle f_{\mathrm{lim}}(t, x), \psi(x)\rangle\,dx$. -/
private theorem exists_subseq_ae_cweak_of_goodSet {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {T M : ℝ} (hT : 0 < T) (hM0 : 0 ≤ M)
    {f : ℕ → ℝ → PeriodicTorus d → H} {f_lim : ℝ → PeriodicTorus d → H}
    {G : ℕ → Set ℝ} (hGsub : ∀ n, G n ⊆ Ioo 0 T) (hGnull : ∀ n, volume (Ioo 0 T \ G n) = 0)
    (hf_meas : ∀ n, AEStronglyMeasurable (uncurry (f n))
      ((volume.restrict (Ioo 0 T)).prod volume))
    (hbdd_G : ∀ n, ∀ t ∈ G n, Integrable (f n t) volume ∧ ∫ x, ‖f n t x‖ ≤ M)
    (hlim_int : IntegrableOn (uncurry f_lim) (Ioo 0 T ×ˢ univ) volume)
    (hequi : ∀ ψ : PeriodicTorus d → H, IsSmoothTorus ψ →
      ∃ L ≥ 0, ∀ n, ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
        |(∫ x, ⟪f n t₁ x, ψ x⟫) - (∫ x, ⟪f n t₂ x, ψ x⟫)| ≤
          L * (|t₁ - t₂| + Real.sqrt |t₁ - t₂|))
    (hweak : ∀ η : ℝ → ℝ, Continuous η → HasCompactSupport η → ∀ ψ : C(PeriodicTorus d, H),
      Tendsto (fun n ↦ ∫ t in Ioo 0 T, η t * ∫ x, ⟪f n t x, ψ x⟫) atTop
        (𝓝 (∫ t in Ioo 0 T, η t * ∫ x, ⟪f_lim t x, ψ x⟫))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ψ : C(PeriodicTorus d, H),
      ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        Tendsto (fun k ↦ ∫ x, ⟪f (φ k) t x, ψ x⟫) atTop
          (𝓝 (∫ x, ⟪f_lim t x, ψ x⟫)) := by
  have hsample := fun n ↦ exists_goodTimeSample_fin hT (hGnull n) n
  choose idx τ hidx_m hτ_G hτ_dist using hsample
  let g : ℕ → ℝ → PeriodicTorus d → H := fun n t x ↦ f n (τ n (idx n t)) x
  have hg_meas : ∀ n, AEStronglyMeasurable (uncurry (g n))
      (volume.restrict (Ioo 0 T ×ˢ univ)) := fun n ↦
    aestronglyMeasurable_piecewise_fin (hidx_m n) fun j ↦
      (hbdd_G n (τ n j) (hτ_G n j)).1.aestronglyMeasurable
  have hg_bdd : ∃ M' ≥ 0, ∀ n, ∀ t ∈ Icc 0 T, Integrable (g n t) volume ∧
      ∫ x, ‖g n t x‖ ≤ M' :=
    ⟨M, hM0, fun n t _ ↦ hbdd_G n (τ n (idx n t)) (hτ_G n (idx n t))⟩
  have h_err_tend : Tendsto (fun n : ℕ ↦ 2 * T / ((n : ℝ) + 1) +
      Real.sqrt (2 * T / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (2 * T) * (1 / ((n : ℝ) + 1))) atTop (𝓝 ((2 * T) * 0)) :=
      tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
    simp only [mul_zero] at h1
    have h1' : Tendsto (fun n : ℕ ↦ 2 * T / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      h1.congr fun n ↦ by ring
    simpa using h1'.add ((Real.continuous_sqrt.tendsto 0).comp h1')
  have hg_equi : ∀ ψ : PeriodicTorus d → H, IsSmoothTorus ψ →
      ∃ L ≥ 0, ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
        ∀ n, ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
          |(∫ x, ⟪g n t₁ x, ψ x⟫) - (∫ x, ⟪g n t₂ x, ψ x⟫)| ≤
            L * (|t₁ - t₂| + Real.sqrt |t₁ - t₂|) + e n := by
    intro ψ hψ
    obtain ⟨L, hL0, hL⟩ := hequi ψ hψ
    refine ⟨L, hL0, fun n ↦ L * (2 * T / ((n : ℝ) + 1) + Real.sqrt (2 * T / ((n : ℝ) + 1))),
      by simpa only [mul_zero] using tendsto_const_nhds.mul h_err_tend,
      fun n t₁ ht₁ t₂ ht₂ ↦ ?_⟩
    have hs1 : τ n (idx n t₁) ∈ Icc 0 T := Ioo_subset_Icc_self (hGsub n (hτ_G n _))
    have hs2 : τ n (idx n t₂) ∈ Icc 0 T := Ioo_subset_Icc_self (hGsub n (hτ_G n _))
    have hd1 := hτ_dist n t₁ ht₁
    have hd2 := hτ_dist n t₂ ht₂
    have htri : |τ n (idx n t₁) - τ n (idx n t₂)| ≤ |t₁ - t₂| + 2 * T / ((n : ℝ) + 1) := by
      have h1 := abs_sub_le (τ n (idx n t₁)) t₁ (τ n (idx n t₂))
      have h2 := abs_sub_le t₁ t₂ (τ n (idx n t₂))
      rw [abs_sub_comm t₂ (τ n (idx n t₂))] at h2
      have hadd : T / ((n : ℝ) + 1) + T / ((n : ℝ) + 1) = 2 * T / ((n : ℝ) + 1) := by ring
      linarith
    have hsq_le : Real.sqrt |τ n (idx n t₁) - τ n (idx n t₂)| ≤
        Real.sqrt |t₁ - t₂| + Real.sqrt (2 * T / ((n : ℝ) + 1)) :=
      (Real.sqrt_le_sqrt htri).trans (sqrt_add_le (abs_nonneg _) (by positivity))
    exact (hL n _ hs1 _ hs2).trans (by
      have hm := mul_le_mul_of_nonneg_left (add_le_add htri hsq_le) hL0
      linarith)
  -- Uniform-on-G_n difference between `g n t` and `f n t` for continuous `ψ`
  have hgf_diff_zero : ∀ ψ : C(PeriodicTorus d, H), ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ G n,
      |(∫ x, ⟪g n t x, ψ x⟫) - (∫ x, ⟪f n t x, ψ x⟫)| < ε := by
    intro ψ ε hε
    have hη : 0 < (ε / 3) / (M + 1) := div_pos (by positivity) (by positivity)
    obtain ⟨m, hm⟩ := (Metric.tendstoUniformly_iff.mp (tendstoUniformly_torusMollify ψ.continuous)
      ((ε / 3) / (M + 1)) hη).exists
    let ψs : C(PeriodicTorus d, H) :=
      ⟨torusMollify m ψ, (isSmoothTorus_torusMollify m ψ.continuous).isC2Torus.isC1Torus.continuous⟩
    have hnorm_diff : ‖ψ - ψs‖ ≤ (ε / 3) / (M + 1) := by
      rw [ContinuousMap.norm_le _ hη.le]
      intro x; rw [ContinuousMap.sub_apply, ← dist_eq_norm]; exact (hm x).le
    have hM_lt : M * ‖ψ - ψs‖ < ε / 3 := by
      have h1 := mul_le_mul_of_nonneg_left hnorm_diff hM0
      have h2 : M * ((ε / 3) / (M + 1)) < (M + 1) * ((ε / 3) / (M + 1)) :=
        mul_lt_mul_of_pos_right (lt_add_one M) hη
      linarith [mul_div_cancel₀ (ε / 3) (by positivity : M + 1 ≠ 0)]
    obtain ⟨L, hL0, hL⟩ := hequi ψs (isSmoothTorus_torusMollify m ψ.continuous)
    have h_tend_n : Tendsto (fun n : ℕ ↦ L * (T / ((n : ℝ) + 1) +
        Real.sqrt (T / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ T * (1 / ((n : ℝ) + 1))) atTop (𝓝 (T * 0)) :=
        tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
      simp only [mul_zero] at h1
      have h1' : Tendsto (fun n : ℕ ↦ T / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        h1.congr fun n ↦ by ring
      have h2' : Tendsto (fun n : ℕ ↦ T / ((n : ℝ) + 1) +
          Real.sqrt (T / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using h1'.add ((Real.continuous_sqrt.tendsto 0).comp h1')
      simpa only [mul_zero] using (tendsto_const_nhds (x := L)).mul h2'
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h_tend_n (ε / 3) (by positivity)
    refine ⟨N, fun n hn t htG ↦ ?_⟩
    have ht_cc : t ∈ Icc 0 T := Ioo_subset_Icc_self (hGsub n htG)
    have hs_cc : τ n (idx n t) ∈ Icc 0 T := Ioo_subset_Icc_self (hGsub n (hτ_G n _))
    have hb1 := (abs_inner_integral_sub_le (hbdd_G n (τ n (idx n t)) (hτ_G n (idx n t))).1
      (hbdd_G n (τ n (idx n t)) (hτ_G n (idx n t))).2 ψ ψs).trans_lt hM_lt
    have hb2 := (abs_inner_integral_sub_le (hbdd_G n t htG).1
      (hbdd_G n t htG).2 ψ ψs).trans_lt hM_lt
    have hd := hτ_dist n t ht_cc
    have hb3 : |(∫ x, ⟪g n t x, ψs x⟫) - (∫ x, ⟪f n t x, ψs x⟫)| < ε / 3 := by
      have hle1 := hL n _ hs_cc t ht_cc
      have hle2 : L * (|τ n (idx n t) - t| + Real.sqrt |τ n (idx n t) - t|) ≤
          L * (T / ((n : ℝ) + 1) + Real.sqrt (T / ((n : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left (add_le_add hd (Real.sqrt_le_sqrt hd)) hL0
      have hlt_N := hN n hn; rw [Real.dist_eq, sub_zero] at hlt_N
      exact (hle1.trans hle2).trans_lt ((le_abs_self _).trans_lt hlt_N)
    have ht1 := abs_sub_le (∫ x, ⟪g n t x, ψ x⟫) (∫ x, ⟪g n t x, ψs x⟫) (∫ x, ⟪f n t x, ψ x⟫)
    have ht2 := abs_sub_le (∫ x, ⟪g n t x, ψs x⟫) (∫ x, ⟪f n t x, ψs x⟫) (∫ x, ⟪f n t x, ψ x⟫)
    rw [abs_sub_comm (∫ x, ⟪f n t x, ψs x⟫) (∫ x, ⟪f n t x, ψ x⟫)] at ht2
    linarith
  have hg_weak : ∀ η : ℝ → ℝ, Continuous η → HasCompactSupport η → ∀ ψ : C(PeriodicTorus d, H),
      Tendsto (fun n ↦ ∫ t in Ioo 0 T, η t * ∫ x, ⟪g n t x, ψ x⟫) atTop
        (𝓝 (∫ t in Ioo 0 T, η t * ∫ x, ⟪f_lim t x, ψ x⟫)) := by
    intro η hη_c hη_s ψ
    obtain ⟨Cη, hCη⟩ := hη_s.exists_bound_of_continuous hη_c
    have hCη_pos : 0 < max Cη 0 + 1 := by positivity
    have hdiff0 : Tendsto (fun n ↦ (∫ t in Ioo 0 T, η t * ∫ x, ⟪g n t x, ψ x⟫) -
        (∫ t in Ioo 0 T, η t * ∫ x, ⟪f n t x, ψ x⟫)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := hgf_diff_zero ψ ((ε / 2) / ((max Cη 0 + 1) * T))
        (div_pos (half_pos hε) (mul_pos hCη_pos hT))
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, sub_zero]
      have hg_m : AEStronglyMeasurable (uncurry (g n))
          ((volume.restrict (Ioo 0 T)).prod volume) := by
        rw [← volume_restrict_Ioo_prod_univ]; exact hg_meas n
      have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
      have h_int_g : Integrable (fun t ↦ η t * ∫ x, ⟪g n t x, ψ x⟫)
          (volume.restrict (Ioo 0 T)) := by
        have hm_in := (continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable
          (hg_m.prodMk (ψ.continuous.comp continuous_snd).aestronglyMeasurable)
        refine Integrable.of_bound
          (continuous_mul.comp_aestronglyMeasurable
            (hη_c.aestronglyMeasurable.prodMk hm_in.integral_prod_right'))
          ((max Cη 0 + 1) * (M * ‖ψ‖)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |∫ x, ⟪g n t x, ψ x⟫| ≤ M * ‖ψ‖ := by
          simpa using abs_inner_integral_sub_le (hbdd_G n _ (hτ_G n _)).1
            (hbdd_G n _ (hτ_G n _)).2 ψ 0
        exact mul_le_mul
          ((Real.norm_eq_abs _ ▸ hCη t).trans ((le_max_left _ _).trans (by linarith)))
          h1 (abs_nonneg _) hCη_pos.le
      have h_int_f : Integrable (fun t ↦ η t * ∫ x, ⟪f n t x, ψ x⟫)
          (volume.restrict (Ioo 0 T)) := by
        have hm_in := (continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable
          ((hf_meas n).prodMk (ψ.continuous.comp continuous_snd).aestronglyMeasurable)
        refine Integrable.of_bound
          (continuous_mul.comp_aestronglyMeasurable
            (hη_c.aestronglyMeasurable.prodMk hm_in.integral_prod_right'))
          ((max Cη 0 + 1) * (M * ‖ψ‖)) ?_
        filter_upwards [ae_mem_of_diff_null (hGnull n)] with t htG
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |∫ x, ⟪f n t x, ψ x⟫| ≤ M * ‖ψ‖ := by
          simpa using abs_inner_integral_sub_le (hbdd_G n t htG).1 (hbdd_G n t htG).2 ψ 0
        exact mul_le_mul
          ((Real.norm_eq_abs _ ▸ hCη t).trans ((le_max_left _ _).trans (by linarith)))
          h1 (abs_nonneg _) hCη_pos.le
      rw [← integral_sub h_int_g h_int_f]
      set δ_e : ℝ := (ε / 2) / ((max Cη 0 + 1) * T)
      have hle_int : |(∫ t in Ioo 0 T,
          (η t * (∫ x, ⟪g n t x, ψ x⟫) - η t * (∫ x, ⟪f n t x, ψ x⟫)))| ≤
          ∫ _t in Ioo 0 T, (max Cη 0 + 1) * δ_e := by
        refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans <|
          integral_mono_ae (int_sub_fn h_int_g h_int_f).norm (integrable_const _) ?_
        filter_upwards [ae_mem_of_diff_null (hGnull n)] with t htG
        rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
        exact mul_le_mul
          ((Real.norm_eq_abs _ ▸ hCη t).trans ((le_max_left _ _).trans (by linarith)))
          (hN n hn t htG).le (abs_nonneg _) hCη_pos.le
      have hconst_eq : (∫ _t in Ioo 0 T, (max Cη 0 + 1) * δ_e) = ε / 2 := by
        rw [setIntegral_const, Real.volume_real_Ioo_of_le hT.le, sub_zero, smul_eq_mul]
        dsimp only [δ_e]; field_simp [hCη_pos.ne', hT.ne']
      linarith
    simpa only [zero_add] using (hdiff0.add (hweak η hη_c hη_s ψ)).congr fun n ↦ by ring
  obtain ⟨φ, hφ_mono, hφ_unif⟩ :=
    exists_subseq_tendsto_uniformOn_torus_inner hT.le hg_meas hg_bdd hlim_int hg_equi hg_weak
  refine ⟨φ, hφ_mono, fun ψ ↦ ?_⟩
  obtain ⟨G_ψ, _, hunif, hae_eq⟩ := hφ_unif ψ
  have hall_G : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ k, t ∈ G (φ k) :=
    ae_all_iff.mpr fun k ↦ ae_mem_of_diff_null (hGnull (φ k))
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hall_G, hae_eq] with t ht hall ht_eq
  rw [← ht_eq, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hgf_diff_zero ψ (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    ((Metric.tendstoUniformlyOn_iff.mp hunif) (ε / 2) (half_pos hε))
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  have h1 := hN₁ (φ k) ((le_max_left _ _).trans (hk.trans (hφ_mono.id_le k))) t (hall k)
  have h2 := hN₂ k ((le_max_right _ _).trans hk) t (Ioo_subset_Icc_self ht)
  rw [Real.dist_eq] at h2 ⊢
  have htri := abs_sub_le (∫ x, ⟪f (φ k) t x, ψ x⟫) (∫ x, ⟪g (φ k) t x, ψ x⟫) (G_ψ t)
  rw [abs_sub_comm (∫ x, ⟪f (φ k) t x, ψ x⟫) (∫ x, ⟪g (φ k) t x, ψ x⟫)] at htri
  rw [abs_sub_comm (G_ψ t) (∫ x, ⟪g (φ k) t x, ψ x⟫)] at h2
  linarith

/-! ### 3. Main Young-measure and $C_{\mathrm{weak}}$ extraction theorem -/

private lemma ae_le_of_forall_indicator_le {T E₀ : ℝ} (_hE₀ : 0 ≤ E₀) {f : ℝ → ℝ}
    (hf_int : Integrable f (volume.restrict (Ioo 0 T)))
    (hle : ∀ A : Set ℝ, MeasurableSet A →
      ∫ t, A.indicator (1 : ℝ → ℝ) t * f t ∂volume.restrict (Ioo 0 T) ≤
        E₀ * (volume.restrict (Ioo 0 T)).real A) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), f t ≤ E₀ := by
  let μ_T : Measure ℝ := volume.restrict (Ioo 0 T)
  have : IsFiniteMeasure μ_T :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  let g : ℝ → ℝ := hf_int.aestronglyMeasurable.mk f
  have hg_meas : Measurable g := hf_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have h_ae_mk : f =ᵐ[μ_T] g := hf_int.aestronglyMeasurable.ae_eq_mk
  have hg_int : Integrable g μ_T := hf_int.congr h_ae_mk
  let S : ℕ → Set ℝ := fun m ↦ {t | E₀ + 1 / ((m : ℝ) + 1) ≤ g t}
  have hS_null : ∀ m : ℕ, μ_T (S m) = 0 := fun m ↦ by
    have hSm : MeasurableSet (S m) := measurableSet_le measurable_const hg_meas
    have hlo : (E₀ + 1 / ((m : ℝ) + 1)) * μ_T.real (S m) ≤ ∫ t in S m, g t ∂μ_T := by
      have h1 : ∫ _t in S m, (E₀ + 1 / ((m : ℝ) + 1)) ∂μ_T ≤ ∫ t in S m, g t ∂μ_T :=
        setIntegral_mono_on (integrable_const _).integrableOn hg_int.integrableOn hSm
          fun _ ht ↦ ht
      rwa [setIntegral_const, smul_eq_mul, mul_comm] at h1
    have hhi : ∫ t in S m, g t ∂μ_T ≤ E₀ * μ_T.real (S m) := by
      have hcongr : ∫ t in S m, g t ∂μ_T = ∫ t in S m, f t ∂μ_T :=
        setIntegral_congr_ae hSm (h_ae_mk.symm.mono fun _ h _ ↦ h)
      have hind : ∫ t in S m, f t ∂μ_T = ∫ t, (S m).indicator (1 : ℝ → ℝ) t * f t ∂μ_T := by
        rw [← integral_indicator hSm]
        exact integral_congr_ae (Eventually.of_forall fun t ↦ by
          by_cases ht : t ∈ S m <;> simp [ht])
      rw [hcongr, hind]
      exact hle (S m) hSm
    have hδ : 0 < 1 / ((m : ℝ) + 1) := by positivity
    have hprod : (1 / ((m : ℝ) + 1)) * μ_T.real (S m) ≤ 0 := by linarith
    have hle0 : μ_T.real (S m) ≤ 0 := nonpos_of_mul_nonpos_right hprod hδ
    have hreal0 : μ_T.real (S m) = 0 := le_antisymm hle0 ENNReal.toReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff (μ_T (S m))).mp hreal0 |>.resolve_right
      (measure_ne_top μ_T (S m))
  have hunion_null : μ_T (⋃ m, S m) = 0 := measure_iUnion_null hS_null
  have hnot_union : ∀ᵐ t ∂μ_T, t ∉ ⋃ m, S m := compl_mem_ae_iff.mpr hunion_null
  filter_upwards [h_ae_mk, hnot_union] with t hteq htnot
  rw [hteq]
  by_contra hlt
  push Not at hlt
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
  have hmem : t ∈ S m := by
    change E₀ + 1 / ((m : ℝ) + 1) ≤ g t
    linarith
  exact htnot (mem_iUnion.mpr ⟨m, hmem⟩)

/-- Joint subsequence extraction for tight vanishing-viscosity sequences: extracts a strictly
increasing subsequence $\varphi$ and a Young measure $\nu$ satisfying `ViscousYoungCWeakLimit`. -/
theorem exists_subseq_young_cweak_limit {d : ℕ} [NeZero d] {T lam γ E₀ : ℝ} {m : ℕ}
    {ε : ℕ → ℝ} {ρ₀ : ℕ → PeriodicTorus d → ℝ}
    {u₀ : ℕ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    {ρ : ℕ → ℝ → PeriodicTorus d → ℝ}
    {u : ℕ → ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hT : 0 < T) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hγ : 2 ≤ γ) (hE₀ : 0 ≤ E₀)
    (hε_pos : ∀ k, 0 < ε k) (hε_le : ∀ k, ε k ≤ 1)
    (hinit : ∀ k, ∫ x : PeriodicTorus d,
      ((1 / 2 : ℝ) * ρ₀ k x * ‖u₀ k x‖ ^ 2 + pressurePotential γ (ρ₀ k x)) ≤ E₀)
    (hsol : ∀ k, IsViscousDissipativeWeakSol T lam γ (ε k) m (ρ₀ k) (u₀ k) (ρ k) (u k))
    (htight : IsTightMapSeq ((volume.restrict (Ioo 0 T)).prod volume)
      (fun k p ↦ mkState (ρ k p.1 p.2) (u k p.1 p.2))) :
    ∃ (φ : ℕ → ℕ) (G : ℕ → Set ℝ) (ν : ℝ × PeriodicTorus d → Measure (StateSpace d)),
      StrictMono φ ∧
      ViscousYoungCWeakLimit T γ E₀ (fun k ↦ ρ (φ k)) (fun k ↦ u (φ k)) G ν := by
  have hγ1 : 0 ≤ γ - 1 := by linarith
  let μ_Q : Measure (ℝ × PeriodicTorus d) := (volume.restrict (Ioo 0 T)).prod volume
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure μ_Q := inferInstance
  have hap := fun k ↦ viscous_apriori_bounds hT hγ (hε_pos k) hE₀ (hinit k) (hsol k)
  choose G₀ hG₀_sub hG₀_meas hG₀_null hG₀_slice _ _ _ _ using hap
  have hρ_m : ∀ k, AEStronglyMeasurable (uncurry (ρ k)) μ_Q := fun k ↦ by
    dsimp only [μ_Q]; rw [← volume_restrict_Ioo_prod_univ]; exact (hsol k).ρ_meas
  have hu_m : ∀ k, AEStronglyMeasurable (uncurry (u k)) μ_Q := fun k ↦ by
    dsimp only [μ_Q]; rw [← volume_restrict_Ioo_prod_univ]; exact (hsol k).u_meas
  let z_mk : ℕ → ℝ × PeriodicTorus d → StateSpace d := fun k p ↦
    mkState ((hρ_m k).mk (uncurry (ρ k)) p) ((hu_m k).mk (uncurry (u k)) p)
  have hz_meas : ∀ k, Measurable (z_mk k) := fun k ↦
    (continuous_mkState d).measurable.comp
      (((hρ_m k).stronglyMeasurable_mk.measurable).prodMk
        ((hu_m k).stronglyMeasurable_mk.measurable))
  have hz_ae : ∀ k, (fun p ↦ mkState (ρ k p.1 p.2) (u k p.1 p.2)) =ᵐ[μ_Q] z_mk k := fun k ↦ by
    filter_upwards [(hρ_m k).ae_eq_mk, (hu_m k).ae_eq_mk] with p hp1 hp2
    dsimp only [z_mk, uncurry] at hp1 hp2 ⊢; rw [hp1, hp2]
  have htight_mk : IsTightMapSeq μ_Q z_mk := isTightMapSeq_congr_ae hz_ae htight
  obtain ⟨φ₁, ν, hφ₁, hν, hgen_mk⟩ := exists_subseq_tight_youngMeasure hz_meas htight_mk
  have hz1_meas : ∀ k, Measurable (z_mk (φ₁ k)) := fun k ↦ hz_meas (φ₁ k)
  have htight₁ : IsTightMapSeq μ_Q (fun k ↦ z_mk (φ₁ k)) := htight_mk.subseq φ₁
  have hγ_gt1 : 1 < γ := by linarith
  have hγ_nn : 0 ≤ γ := by linarith
  have he_k_int : ∀ n, Integrable (fun p ↦ energyIntegrand γ (z_mk n p)) μ_Q ∧
      ∫ p, energyIntegrand γ (z_mk n p) ∂μ_Q ≤ T * E₀ := fun n ↦ by
    have hmem : ∀ᵐ p ∂μ_Q, p.1 ∈ G₀ n :=
      Measure.quasiMeasurePreserving_fst.ae (ae_mem_of_diff_null (hG₀_null n))
    have heq : (fun p : ℝ × PeriodicTorus d ↦ energyIntegrand γ (z_mk n p)) =ᵐ[μ_Q]
        fun p ↦ (1 / 2 : ℝ) * ρ n p.1 p.2 * ‖u n p.1 p.2‖ ^ 2 +
          pressurePotential γ (ρ n p.1 p.2) := by
      filter_upwards [(hz_ae n).symm, hmem] with p hp hpG
      have hnn := (hsol n).ρ_nonneg p.1 (Ioo_subset_Icc_self (hG₀_sub n hpG)) p.2
      rw [hp, energyIntegrand_def, stateDensity_mkState_of_nonneg hnn, stateVel_mkState]
    have hm_e : AEStronglyMeasurable (fun p : ℝ × PeriodicTorus d ↦
        energyIntegrand γ (z_mk n p)) μ_Q :=
      ((continuous_energyIntegrand hγ_nn).measurable.comp (hz_meas n)).aestronglyMeasurable
    have hlint : ∫⁻ p, ‖energyIntegrand γ (z_mk n p)‖ₑ ∂μ_Q ≤ ENNReal.ofReal (T * E₀) := by
      rw [lintegral_congr_ae (heq.mono fun _ h ↦ by dsimp only at h; rw [h]),
        lintegral_prod _ (hm_e.congr heq).eNorm]
      calc ∫⁻ t, (∫⁻ x, ‖(1 / 2 : ℝ) * ρ n t x * ‖u n t x‖ ^ 2 +
              pressurePotential γ (ρ n t x)‖ₑ) ∂volume.restrict (Ioo 0 T)
          ≤ ∫⁻ _t, ENNReal.ofReal E₀ ∂volume.restrict (Ioo 0 T) := by
            refine lintegral_mono_ae ((ae_mem_of_diff_null (hG₀_null n)).mono fun t htG ↦ ?_)
            have he_int := (hG₀_slice n t htG).2.2.1
            have he_le := (hG₀_slice n t htG).2.2.2.1
            have hnn_x : ∀ x, 0 ≤ (1 / 2 : ℝ) * ρ n t x * ‖u n t x‖ ^ 2 +
                pressurePotential γ (ρ n t x) := fun x ↦
              add_nonneg (mul_nonneg (mul_nonneg (by positivity)
                ((hsol n).ρ_nonneg t (Ioo_subset_Icc_self (hG₀_sub n htG)) x)) (sq_nonneg _))
                (pressurePotential_nonneg hγ_gt1 _)
            have h1 : ∫⁻ x, ‖(1 / 2 : ℝ) * ρ n t x * ‖u n t x‖ ^ 2 +
                pressurePotential γ (ρ n t x)‖ₑ =
                ENNReal.ofReal (∫ x, ((1 / 2 : ℝ) * ρ n t x * ‖u n t x‖ ^ 2 +
                  pressurePotential γ (ρ n t x))) := by
              simpa only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn_x _)] using
                (ofReal_integral_eq_lintegral_ofReal he_int (Eventually.of_forall hnn_x)).symm
            rw [h1]; exact ENNReal.ofReal_le_ofReal he_le
        _ = ENNReal.ofReal (T * E₀) := by
            rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
              ← ENNReal.ofReal_mul hE₀, mul_comm]
    have hint_n : Integrable (fun p ↦ energyIntegrand γ (z_mk n p)) μ_Q :=
      ⟨hm_e, hlint.trans_lt ENNReal.ofReal_lt_top⟩
    refine ⟨hint_n, ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hT.le hE₀),
      ofReal_integral_eq_lintegral_ofReal hint_n
        (Eventually.of_forall fun _ ↦ energyIntegrand_nonneg hγ_gt1 _)]
    simpa only [Real.eNorm_eq_ofReal (energyIntegrand_nonneg hγ_gt1 _)] using hlint
  obtain ⟨hae_e_q, he_prod_int, _⟩ :=
    youngMeasure_integral_le_of_le_of_continuous_nonneg hz1_meas hν hgen_mk
      (continuous_energyIntegrand hγ_nn) (energyIntegrand_nonneg hγ_gt1)
      (η := fun _ ↦ (1 : ℝ)) measurable_const (fun _ ↦ zero_le_one) (B := 1) (fun _ ↦ le_rfl)
      (fun k ↦ by simpa only [one_mul] using (he_k_int (φ₁ k)).1)
      (fun k ↦ by simpa only [one_mul] using (he_k_int (φ₁ k)).2)
  simp only [one_mul] at he_prod_int
  have he_bdd_slice : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (∀ᵐ x ∂volume, Integrable (energyIntegrand γ) (ν (t, x))) ∧
      Integrable (fun x ↦ youngPairing (ν (t, x)) (energyIntegrand γ)) volume ∧
      (∫ x, youngPairing (ν (t, x)) (energyIntegrand γ)) ≤ E₀ := by
    have hae_z := Measure.ae_ae_of_ae_prod (hae_e_q.mono fun _ h ↦ h.resolve_left one_ne_zero)
    have hae_x := (integrable_prod_iff he_prod_int.aestronglyMeasurable).mp he_prod_int |>.1
    have hae_bd : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        (∫ x, youngPairing (ν (t, x)) (energyIntegrand γ)) ≤ E₀ := by
      refine ae_le_of_forall_indicator_le hE₀ he_prod_int.integral_prod_left fun A hA ↦ ?_
      let η : ℝ × PeriodicTorus d → ℝ := fun p ↦ A.indicator (1 : ℝ → ℝ) p.1
      have hη_meas : Measurable η := (measurable_const.indicator hA).comp measurable_fst
      have hη_nn : ∀ p, 0 ≤ η p := fun p ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) p.1
      have hη_le : ∀ p, η p ≤ 1 := fun p ↦ by dsimp only [η]; by_cases hp : p.1 ∈ A <;> simp [hp]
      have hη_k_int : ∀ k, Integrable (fun p ↦ η p * energyIntegrand γ (z_mk (φ₁ k) p)) μ_Q :=
        fun k ↦ (he_k_int (φ₁ k)).1.bdd_mul hη_meas.aestronglyMeasurable
          (Eventually.of_forall fun p ↦ by rw [Real.norm_of_nonneg (hη_nn p)]; exact hη_le p)
      have hη_k_bd : ∀ k, ∫ p, η p * energyIntegrand γ (z_mk (φ₁ k) p) ∂μ_Q ≤
          E₀ * (volume.restrict (Ioo 0 T)).real A := fun k ↦ by
        let n := φ₁ k
        have hmem : ∀ᵐ p ∂μ_Q, p.1 ∈ G₀ n :=
          Measure.quasiMeasurePreserving_fst.ae (ae_mem_of_diff_null (hG₀_null n))
        have heq_k : (fun p : ℝ × PeriodicTorus d ↦ η p * energyIntegrand γ (z_mk n p)) =ᵐ[μ_Q]
            fun p ↦ η p * ((1 / 2 : ℝ) * ρ n p.1 p.2 * ‖u n p.1 p.2‖ ^ 2 +
              pressurePotential γ (ρ n p.1 p.2)) := by
          filter_upwards [(hz_ae n).symm, hmem] with p hp hpG
          have hnn := (hsol n).ρ_nonneg p.1 (Ioo_subset_Icc_self (hG₀_sub n hpG)) p.2
          rw [hp, energyIntegrand_def, stateDensity_mkState_of_nonneg hnn, stateVel_mkState]
        rw [integral_prod _ (hη_k_int k)]
        calc ∫ t, (∫ x, η (t, x) * energyIntegrand γ (z_mk n (t, x))) ∂volume.restrict (Ioo 0 T)
            = ∫ t, A.indicator (1 : ℝ → ℝ) t *
                (∫ x, energyIntegrand γ (z_mk n (t, x))) ∂volume.restrict (Ioo 0 T) :=
              integral_congr_ae (Eventually.of_forall fun t ↦ by
                dsimp only [η]; exact integral_const_mul _ _)
          _ ≤ ∫ t, A.indicator (fun _ ↦ E₀) t ∂volume.restrict (Ioo 0 T) := by
              refine integral_mono_ae ((hη_k_int k).integral_prod_left.congr
                (Eventually.of_forall fun t ↦ by dsimp only [η]; exact integral_const_mul _ _))
                ((integrable_const E₀).indicator hA) ?_
              filter_upwards [ae_mem_of_diff_null (hG₀_null n),
                Measure.ae_ae_of_ae_prod heq_k] with t htG ht_eq
              by_cases htA : t ∈ A
              · simp only [htA, indicator_of_mem, Pi.one_apply, one_mul]
                have ht_eq' : (fun x ↦ energyIntegrand γ (z_mk n (t, x))) =ᵐ[volume]
                    fun x ↦ (1 / 2 : ℝ) * ρ n t x * ‖u n t x‖ ^ 2 +
                      pressurePotential γ (ρ n t x) :=
                  ht_eq.mono fun x hx ↦ by
                    dsimp only [η] at hx
                    simpa only [htA, indicator_of_mem, Pi.one_apply, one_mul] using hx
                rw [integral_congr_ae ht_eq']
                exact (hG₀_slice n t htG).2.2.2.1
              · simp [htA]
          _ = E₀ * (volume.restrict (Ioo 0 T)).real A := by
              rw [integral_indicator_const _ hA, smul_eq_mul, mul_comm]
      obtain ⟨_, hpair_η_int, hpair_η_le⟩ :=
        youngMeasure_integral_le_of_le_of_continuous_nonneg hz1_meas hν hgen_mk
          (continuous_energyIntegrand hγ_nn) (energyIntegrand_nonneg hγ_gt1)
          hη_meas hη_nn hη_le hη_k_int hη_k_bd
      have hprod_eq : ∫ p, η p * youngPairing (ν p) (energyIntegrand γ) ∂μ_Q =
          ∫ t, A.indicator (1 : ℝ → ℝ) t *
            (∫ x, youngPairing (ν (t, x)) (energyIntegrand γ)) ∂volume.restrict (Ioo 0 T) := by
        rw [integral_prod _ hpair_η_int]
        exact integral_congr_ae (Eventually.of_forall fun t ↦ by
          dsimp only [η]; exact integral_const_mul _ _)
      rwa [← hprod_eq]
    filter_upwards [hae_z, hae_x, hae_bd] with t h1 h2 h3; exact ⟨h1, h2, h3⟩
  -- Weak L^γ density and weak L^r momentum limits along `φ₁`
  have hρ_rpow_k : ∀ k, Integrable (fun p ↦ |stateDensity (z_mk (φ₁ k) p)| ^ γ) μ_Q ∧
      ∫ p, |stateDensity (z_mk (φ₁ k) p)| ^ γ ∂μ_Q ≤ T * (max (γ - 1) 2 * E₀) := fun k ↦ by
    have hdom := (he_k_int (φ₁ k)).1.const_mul (max (γ - 1) 2)
    have hpt : ∀ p, |stateDensity (z_mk (φ₁ k) p)| ^ γ ≤
        max (γ - 1) 2 * energyIntegrand γ (z_mk (φ₁ k) p) := fun p ↦ by
      rw [abs_of_nonneg (stateDensity_nonneg _)]
      exact (le_add_of_nonneg_right
        (mul_nonneg (stateDensity_nonneg _) (sq_nonneg _))).trans
        (stateDensity_rpow_add_vel_sq_le_energyIntegrand hγ _)
    have hint_k : Integrable (fun p ↦ |stateDensity (z_mk (φ₁ k) p)| ^ γ) μ_Q :=
      hdom.mono' ((((continuous_stateDensity d).abs.rpow_const
        fun _ ↦ Or.inr hγ_nn).measurable.comp (hz1_meas k)).aestronglyMeasurable)
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; exact hpt p)
    exact ⟨hint_k, (integral_mono hint_k hdom hpt).trans
      ((integral_const_mul _ _).trans_le
        ((mul_le_mul_of_nonneg_left (he_k_int (φ₁ k)).2 (by positivity)).trans_eq (by ring)))⟩
  obtain ⟨_, hργ_lim_int, _, hρ_weak_mk⟩ :=
    tendsto_integral_youngPairing_of_rpow_bound hz1_meas htight₁ hν hgen_mk
      (continuous_stateDensity d) hγ_gt1
      (fun k ↦ (hρ_rpow_k k).1) (fun k ↦ (hρ_rpow_k k).2)
  have hρ_weak₁ : ∀ (ψ : ℝ × PeriodicTorus d → ℝ), AEStronglyMeasurable ψ μ_Q →
      (∃ B : ℝ, ∀ᵐ p ∂μ_Q, |ψ p| ≤ B) →
      Tendsto (fun k ↦ ∫ p, ψ p * ρ (φ₁ k) p.1 p.2 ∂μ_Q)
        atTop (𝓝 (∫ p, ψ p * youngDensity (ν p) ∂μ_Q)) := fun ψ hψm hB ↦ by
    simpa only [youngDensity_def] using (hρ_weak_mk ψ hψm hB).congr fun k ↦ by
      refine integral_congr_ae ?_
      filter_upwards [(hz_ae (φ₁ k)).symm, Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem measurableSet_Ioo)] with p hp hpIoo
      rw [hp, stateDensity_mkState_of_nonneg ((hsol (φ₁ k)).ρ_nonneg p.1
        (Ioo_subset_Icc_self hpIoo) p.2)]
  have hm_rpow_k : ∀ k,
      Integrable (fun p ↦ ‖stateDensity (z_mk (φ₁ k) p) • stateVel (z_mk (φ₁ k) p)‖ ^
        momentumExp γ) μ_Q ∧
      ∫ p, ‖stateDensity (z_mk (φ₁ k) p) • stateVel (z_mk (φ₁ k) p)‖ ^ momentumExp γ ∂μ_Q ≤
        T * (max (γ - 1) 2 * E₀) := fun k ↦ by
    have hdom := (he_k_int (φ₁ k)).1.const_mul (max (γ - 1) 2)
    have hpt : ∀ p, ‖stateDensity (z_mk (φ₁ k) p) • stateVel (z_mk (φ₁ k) p)‖ ^ momentumExp γ ≤
        max (γ - 1) 2 * energyIntegrand γ (z_mk (φ₁ k) p) := fun p ↦ by
      rw [norm_smul, Real.norm_of_nonneg (stateDensity_nonneg _)]
      exact rpow_momentum_le_energyIntegrand hγ _
    have hint_k : Integrable
        (fun p ↦ ‖stateDensity (z_mk (φ₁ k) p) • stateVel (z_mk (φ₁ k) p)‖ ^ momentumExp γ)
        μ_Q :=
      hdom.mono' (((((continuous_stateDensity d).smul
        (continuous_stateVel d)).norm.rpow_const
        fun _ ↦ Or.inr (zero_lt_one.trans (one_lt_momentumExp hγ)).le).measurable.comp
        (hz1_meas k)).aestronglyMeasurable) (Eventually.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; exact hpt p)
    exact ⟨hint_k, (integral_mono hint_k hdom hpt).trans
      ((integral_const_mul _ _).trans_le
        ((mul_le_mul_of_nonneg_left (he_k_int (φ₁ k)).2 (by positivity)).trans_eq (by ring)))⟩
  obtain ⟨_, hmr_lim_int, _, hm_weak_mk⟩ :=
    tendsto_integral_youngPairing_euclidean_of_rpow_bound hz1_meas htight₁ hν hgen_mk
      ((continuous_stateDensity d).smul (continuous_stateVel d)) (one_lt_momentumExp hγ)
      (fun k ↦ (hm_rpow_k k).1) (fun k ↦ (hm_rpow_k k).2)
  have hm_weak₁ : ∀ (Ψ : ℝ × PeriodicTorus d → EuclideanSpace ℝ (Fin d)),
      AEStronglyMeasurable Ψ μ_Q → (∃ B : ℝ, ∀ᵐ p ∂μ_Q, ‖Ψ p‖ ≤ B) →
      Tendsto (fun k ↦ ∫ p, ⟪Ψ p, ρ (φ₁ k) p.1 p.2 • u (φ₁ k) p.1 p.2⟫ ∂μ_Q)
        atTop (𝓝 (∫ p, ⟪Ψ p, youngMomentum (ν p)⟫ ∂μ_Q)) := fun Ψ hΨm hB ↦ by
    have hrhs : (∫ p, ⟪Ψ p, youngMomentum (ν p)⟫ ∂μ_Q) =
        ∫ p, ⟪Ψ p, ∫ z, (@stateDensity d • @stateVel d) z ∂ν p⟫ ∂μ_Q := by
      refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      change ⟪Ψ p, youngMomentum (ν p)⟫ = ⟪Ψ p, ∫ z, (@stateDensity d • @stateVel d) z ∂ν p⟫
      rw [youngMomentum_def, youngVecPairing_def]
      exact congrArg (⟪Ψ p, ·⟫) (integral_congr_ae (Eventually.of_forall fun _ ↦ rfl))
    rw [hrhs]
    exact (hm_weak_mk Ψ hΨm hB).congr fun k ↦ by
      refine integral_congr_ae ?_
      filter_upwards [(hz_ae (φ₁ k)).symm, Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem measurableSet_Ioo)] with p hp hpIoo
      change ⟪Ψ p, stateDensity (z_mk (φ₁ k) p) • stateVel (z_mk (φ₁ k) p)⟫ = _
      rw [hp, stateDensity_mkState_of_nonneg ((hsol (φ₁ k)).ρ_nonneg p.1
        (Ioo_subset_Icc_self hpIoo) p.2), stateVel_mkState]
  -- Step 2: Apply `exists_subseq_ae_cweak_of_goodSet` for density and momentum
  have hρ_lim_int : IntegrableOn (uncurry fun t x ↦ youngDensity (ν (t, x)))
      (Ioo 0 T ×ˢ univ) volume := by
    rw [IntegrableOn, volume_restrict_Ioo_prod_univ]
    exact integrable_of_integrable_norm_rpow
      (by
        have hsm :=
          hν.stronglyMeasurable_youngPairing (continuous_stateDensity d).stronglyMeasurable
        exact hsm.aestronglyMeasurable.congr
          (Eventually.of_forall fun p ↦ (youngDensity_def _).symm))
      (by linarith : 1 ≤ γ)
      (hργ_lim_int.congr (Eventually.of_forall fun p ↦ by
        dsimp only [uncurry]; rw [Real.norm_eq_abs, youngDensity_def]))
  have hm_lim_int : IntegrableOn (uncurry fun t x ↦ youngMomentum (ν (t, x)))
      (Ioo 0 T ×ˢ univ) volume := by
    rw [IntegrableOn, volume_restrict_Ioo_prod_univ]
    have hsm : StronglyMeasurable (fun p : ℝ × PeriodicTorus d ↦ youngMomentum (ν p)) := by
      have hm : StronglyMeasurable (fun q : (ℝ × PeriodicTorus d) × StateSpace d ↦
          stateDensity q.2 • stateVel q.2) :=
        ((continuous_stateDensity d).smul
          (continuous_stateVel d)).stronglyMeasurable.comp_measurable measurable_snd
      simpa only [youngMomentum_def, youngVecPairing_def, IsYoungMeasure.toKernel_apply] using
        hm.integral_kernel_prod_right' (κ := hν.toKernel)
    exact integrable_of_integrable_norm_rpow hsm.aestronglyMeasurable
      (one_lt_momentumExp hγ).le
      (hmr_lim_int.congr (Eventually.of_forall fun p ↦ by
        dsimp only [uncurry]; rw [youngMomentum_def, youngVecPairing_def]; rfl))
  have hmul_inner : ∀ a b : ℝ, (⟪a, b⟫ : ℝ) = a * b := fun a b ↦ by simp [mul_comm]
  obtain ⟨φ₂, hφ₂, hcweak_ρ⟩ := exists_subseq_ae_cweak_of_goodSet (H := ℝ)
    (M := (2 * Real.pi) ^ d + (γ - 1) * E₀) hT (by positivity)
    (f := fun k ↦ ρ (φ₁ k)) (f_lim := fun t x ↦ youngDensity (ν (t, x)))
    (G := fun k ↦ G₀ (φ₁ k)) (fun k ↦ hG₀_sub (φ₁ k)) (fun k ↦ hG₀_null (φ₁ k))
    (fun k ↦ hρ_m (φ₁ k))
    (fun k t htG ↦ by
      obtain ⟨_, _, _, _, _, _, h1, h2, _, _, _, _, _, _, _, _⟩ := hG₀_slice (φ₁ k) t htG
      refine ⟨h1, ?_⟩
      simpa only [Real.norm_of_nonneg
        ((hsol (φ₁ k)).ρ_nonneg t (Ioo_subset_Icc_self (hG₀_sub (φ₁ k) htG)) _)] using h2)
    hρ_lim_int
    (fun ψ hψ ↦ ⟨torusC1Norm ψ * ((2 * Real.pi) ^ d + max (γ - 1) 2 * E₀),
      mul_nonneg (torusC1Norm_nonneg hψ.isC2Torus.isC1Torus) (by positivity),
      fun k t₁ ht₁ t₂ ht₂ ↦ by
        have hd := viscous_density_time_diff_le hT hγ (hε_pos (φ₁ k)) hE₀ (hinit (φ₁ k))
          (hsol (φ₁ k)) hψ ht₁ ht₂
        simpa only [hmul_inner] using hd.trans (by
          have : 0 ≤ (torusC1Norm ψ * ((2 * Real.pi) ^ d + max (γ - 1) 2 * E₀)) *
              Real.sqrt |t₁ - t₂| :=
            mul_nonneg (mul_nonneg (torusC1Norm_nonneg hψ.isC2Torus.isC1Torus) (by positivity))
              (Real.sqrt_nonneg _)
          linarith)⟩)
    (fun η hηc hηs ψ ↦ by
      obtain ⟨Cη, hCη⟩ := hηs.exists_bound_of_continuous hηc
      let w : ℝ × PeriodicTorus d → ℝ := fun p ↦ η p.1 * ψ p.2
      have hw_m : AEStronglyMeasurable w μ_Q :=
        ((hηc.comp continuous_fst).mul (ψ.continuous.comp continuous_snd)).aestronglyMeasurable
      have hw_bd : ∃ B : ℝ, ∀ᵐ p ∂μ_Q, |w p| ≤ B :=
        ⟨(max Cη 0 + 1) * ‖ψ‖, Eventually.of_forall fun p ↦ by
          dsimp only [w]; rw [abs_mul]
          exact mul_le_mul ((Real.norm_eq_abs _ ▸ hCη p.1).trans
            ((le_max_left _ _).trans (by linarith)))
            (Real.norm_eq_abs _ ▸ ContinuousMap.norm_coe_le_norm ψ p.2)
            (abs_nonneg _) (by positivity)⟩
      have hlim := hρ_weak₁ w hw_m hw_bd
      have hlim' : Tendsto (fun k ↦ ∫ t in Ioo 0 T, η t * ∫ x, ⟪ρ (φ₁ k) t x, ψ x⟫) atTop
          (𝓝 (∫ p, w p * youngDensity (ν p) ∂μ_Q)) := hlim.congr fun k ↦ by
        have hint_p : Integrable (fun p ↦ w p * ρ (φ₁ k) p.1 p.2) μ_Q :=
          (integrable_of_integrable_norm_rpow (hρ_m (φ₁ k)) (by linarith : 1 ≤ γ)
            ((hρ_rpow_k k).1.congr (by
              filter_upwards [(hz_ae (φ₁ k)).symm, Measure.quasiMeasurePreserving_fst.ae
                (ae_restrict_mem measurableSet_Ioo)] with p hp hpIoo
              dsimp only [uncurry]
              rw [hp, stateDensity_mkState_of_nonneg
                ((hsol (φ₁ k)).ρ_nonneg p.1 (Ioo_subset_Icc_self hpIoo) p.2),
                Real.norm_eq_abs]))).bdd_mul hw_m
            (hw_bd.choose_spec.mono fun _ h ↦ by rwa [Real.norm_eq_abs])
        rw [integral_prod _ hint_p]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        dsimp only [w]
        have heq_x : (fun x ↦ η t * ψ x * ρ (φ₁ k) t x) =
            fun x ↦ η t * ⟪ρ (φ₁ k) t x, ψ x⟫ := funext fun x ↦ by
          rw [hmul_inner]; ring
        rw [integral_congr_ae (Eventually.of_forall (congrFun heq_x)), integral_const_mul]
      have hlim_p : Integrable (fun p ↦ w p * youngDensity (ν p)) μ_Q := by
        have h1 : Integrable (uncurry fun t x ↦ youngDensity (ν (t, x))) μ_Q := by
          rwa [IntegrableOn, volume_restrict_Ioo_prod_univ] at hρ_lim_int
        exact h1.bdd_mul hw_m (hw_bd.choose_spec.mono fun _ h ↦ by rwa [Real.norm_eq_abs])
      have hrhs_eq : ∫ p, w p * youngDensity (ν p) ∂μ_Q =
          ∫ t in Ioo 0 T, η t * ∫ x, ⟪youngDensity (ν (t, x)), ψ x⟫ := by
        rw [integral_prod _ hlim_p]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        dsimp only [w]
        have heq_x : (fun x ↦ η t * ψ x * youngDensity (ν (t, x))) =
            fun x ↦ η t * ⟪youngDensity (ν (t, x)), ψ x⟫ := funext fun x ↦ by
          rw [hmul_inner]; ring
        rw [integral_congr_ae (Eventually.of_forall (congrFun heq_x)), integral_const_mul]
      rwa [hrhs_eq] at hlim')
  let φ₁₂ : ℕ → ℕ := fun k ↦ φ₁ (φ₂ k)
  have hφ₁₂ : StrictMono φ₁₂ := hφ₁.comp hφ₂
  obtain ⟨φ₃, hφ₃, hcweak_m⟩ := exists_subseq_ae_cweak_of_goodSet (H := EuclideanSpace ℝ (Fin d))
    (M := (2 * Real.pi) ^ d + max (γ - 1) 2 * E₀) hT (by positivity)
    (f := fun k t x ↦ ρ (φ₁₂ k) t x • u (φ₁₂ k) t x)
    (f_lim := fun t x ↦ youngMomentum (ν (t, x)))
    (G := fun k ↦ G₀ (φ₁₂ k)) (fun k ↦ hG₀_sub (φ₁₂ k)) (fun k ↦ hG₀_null (φ₁₂ k))
    (fun k ↦ continuous_smul.comp_aestronglyMeasurable ((hρ_m (φ₁₂ k)).prodMk (hu_m (φ₁₂ k))))
    (fun k t htG ↦ by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, h2⟩ := hG₀_slice (φ₁₂ k) t htG
      exact ⟨h1, h2⟩)
    hm_lim_int
    (fun ψ hψ ↦ by
      obtain ⟨L, hL0, hL⟩ := viscous_momentum_time_diff_le hT hlam0 hlam1 hγ hE₀ hψ
      exact ⟨L, hL0, fun k t₁ ht₁ t₂ ht₂ ↦
        hL (hε_pos (φ₁₂ k)) (hε_le (φ₁₂ k)) (hinit (φ₁₂ k)) (hsol (φ₁₂ k)) t₁ ht₁ t₂ ht₂⟩)
    (fun η hηc hηs ψ ↦ by
      obtain ⟨Cη, hCη⟩ := hηs.exists_bound_of_continuous hηc
      let W : ℝ × PeriodicTorus d → EuclideanSpace ℝ (Fin d) := fun p ↦ η p.1 • ψ p.2
      have hW_m : AEStronglyMeasurable W μ_Q :=
        ((hηc.comp continuous_fst).smul (ψ.continuous.comp continuous_snd)).aestronglyMeasurable
      have hW_bd : ∃ B : ℝ, ∀ᵐ p ∂μ_Q, ‖W p‖ ≤ B :=
        ⟨(max Cη 0 + 1) * ‖ψ‖, Eventually.of_forall fun p ↦ by
          dsimp only [W]; rw [norm_smul]
          exact mul_le_mul
            ((Real.norm_eq_abs _ ▸ hCη p.1).trans ((le_max_left _ _).trans (by linarith)))
            (ContinuousMap.norm_coe_le_norm ψ p.2) (norm_nonneg _) (by positivity)⟩
      have hlim := (hm_weak₁ W hW_m hW_bd).comp hφ₂.tendsto_atTop
      have hlim' : Tendsto
          (fun k ↦ ∫ t in Ioo 0 T, η t * ∫ x, ⟪ρ (φ₁₂ k) t x • u (φ₁₂ k) t x, ψ x⟫)
          atTop (𝓝 (∫ p, ⟪W p, youngMomentum (ν p)⟫ ∂μ_Q)) := hlim.congr fun k ↦ by
        dsimp only [Function.comp_apply]
        have hm_int_k : Integrable (fun p : ℝ × PeriodicTorus d ↦
            ρ (φ₁₂ k) p.1 p.2 • u (φ₁₂ k) p.1 p.2) μ_Q :=
          integrable_of_integrable_norm_rpow
            (continuous_smul.comp_aestronglyMeasurable ((hρ_m (φ₁₂ k)).prodMk (hu_m (φ₁₂ k))))
            (one_lt_momentumExp hγ).le
            ((hm_rpow_k (φ₂ k)).1.congr (by
              filter_upwards [(hz_ae (φ₁₂ k)).symm, Measure.quasiMeasurePreserving_fst.ae
                (ae_restrict_mem measurableSet_Ioo)] with p hp hpIoo
              dsimp only [uncurry, φ₁₂] at hp ⊢
              rw [hp, stateDensity_mkState_of_nonneg
                ((hsol (φ₁₂ k)).ρ_nonneg p.1 (Ioo_subset_Icc_self hpIoo) p.2), stateVel_mkState]))
        have hint_p : Integrable (fun p ↦ ⟪W p, ρ (φ₁₂ k) p.1 p.2 • u (φ₁₂ k) p.1 p.2⟫) μ_Q := by
          obtain ⟨BW, hBW⟩ := hW_bd
          refine (hm_int_k.norm.const_mul (max BW 0)).mono'
            ((continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable (hW_m.prodMk
              hm_int_k.aestronglyMeasurable))
            (hBW.mono fun p hp ↦ by
              rw [Real.norm_eq_abs]
              exact (abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_right (hp.trans (le_max_left _ _)) (norm_nonneg _)))
        rw [integral_prod _ hint_p]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        dsimp only [W]
        have heq_x : (fun x ↦ ⟪η t • ψ x, ρ (φ₁₂ k) t x • u (φ₁₂ k) t x⟫) =
            fun x ↦ η t * ⟪ρ (φ₁₂ k) t x • u (φ₁₂ k) t x, ψ x⟫ := funext fun x ↦ by
          rw [real_inner_smul_left, real_inner_comm]
        rw [integral_congr_ae (Eventually.of_forall (congrFun heq_x)), integral_const_mul]
      have hm_lim_Q : Integrable (fun p : ℝ × PeriodicTorus d ↦ youngMomentum (ν p)) μ_Q := by
        rwa [IntegrableOn, volume_restrict_Ioo_prod_univ] at hm_lim_int
      have hlim_p : Integrable (fun p ↦ ⟪W p, youngMomentum (ν p)⟫) μ_Q := by
        obtain ⟨BW, hBW⟩ := hW_bd
        refine (hm_lim_Q.norm.const_mul (max BW 0)).mono'
          ((continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable (hW_m.prodMk
            hm_lim_Q.aestronglyMeasurable))
          (hBW.mono fun p hp ↦ by
            rw [Real.norm_eq_abs]
            exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_right (hp.trans (le_max_left _ _)) (norm_nonneg _)))
      have hrhs_eq : ∫ p, ⟪W p, youngMomentum (ν p)⟫ ∂μ_Q =
          ∫ t in Ioo 0 T, η t * ∫ x, ⟪youngMomentum (ν (t, x)), ψ x⟫ := by
        rw [integral_prod _ hlim_p]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        dsimp only [W]
        have heq_x : (fun x ↦ ⟪η t • ψ x, youngMomentum (ν (t, x))⟫) =
            fun x ↦ η t * ⟪youngMomentum (ν (t, x)), ψ x⟫ := funext fun x ↦ by
          rw [real_inner_smul_left, real_inner_comm]
        rw [integral_congr_ae (Eventually.of_forall (congrFun heq_x)), integral_const_mul]
      rwa [hrhs_eq] at hlim')
  let φ : ℕ → ℕ := fun k ↦ φ₁₂ (φ₃ k)
  have hφ : StrictMono φ := hφ₁₂.comp hφ₃
  have hφ₂₃ : StrictMono (fun k ↦ φ₂ (φ₃ k)) := hφ₂.comp hφ₃
  refine ⟨φ, fun k ↦ G₀ (φ k), ν, hφ, ?_⟩
  refine
    { young_ν := hν
      G_sub := fun k ↦ hG₀_sub (φ k)
      G_meas := fun k ↦ hG₀_meas (φ k)
      G_null := fun k ↦ hG₀_null (φ k)
      ρ_meas := fun k ↦ hρ_m (φ k)
      u_meas := fun k ↦ hu_m (φ k)
      ρ_nonneg := fun k ↦ (hsol (φ k)).ρ_nonneg
      slice_bounds := fun k t htG ↦ by
        obtain ⟨h1, h2, _, _, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ :=
          hG₀_slice (φ k) t htG
        exact ⟨h1, h2, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
      young_gen := fun f w hw ↦ by
        have hlim := (hgen_mk f w hw).comp hφ₂₃.tendsto_atTop
        refine hlim.congr fun k ↦ integral_congr_ae ?_
        filter_upwards [(hz_ae (φ k)).symm] with p hp
        dsimp only [Function.comp_apply, φ, φ₁₂] at hp ⊢
        rw [hp]
      young_gen_measurable := ⟨fun k ↦ z_mk (φ k), fun k ↦ hz_meas (φ k), fun k ↦ hz_ae (φ k),
        fun f w hw ↦ (hgen_mk f w hw).comp hφ₂₃.tendsto_atTop⟩
      energy_bdd_slice := he_bdd_slice
      energy_integrable_prod := he_prod_int
      density_weak := fun w hw hB ↦ (hρ_weak₁ w hw hB).comp hφ₂₃.tendsto_atTop
      momentum_weak := fun W hW hB ↦ (hm_weak₁ W hW hB).comp hφ₂₃.tendsto_atTop
      cweak_density := fun ψ ↦ by
        refine (hcweak_ρ ψ).mono fun t ht ↦ ?_
        have hcomp : Tendsto (fun k ↦ ∫ x, ⟪ρ (φ k) t x, ψ x⟫) atTop
            (𝓝 (∫ x, ⟪youngDensity (ν (t, x)), ψ x⟫)) := ht.comp hφ₃.tendsto_atTop
        simpa only [hmul_inner] using hcomp
      cweak_momentum := hcweak_m }

end Papers.arxiv_2412_09590

