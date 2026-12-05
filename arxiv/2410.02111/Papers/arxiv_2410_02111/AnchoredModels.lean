module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin McInroe, Robert J. Full, Daniel E.
   Koditschek, Yuliy Baryshnikov, "Global dynamical structure from infinitesimal data",
   arXiv:2410.02111 (v2), https://arxiv.org/abs/2410.02111. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_02111.DistanceEstimator
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Parallel and Sequential Attractor Models (`arXiv:2410.02111v2`)

This module formalizes the two analytical dynamical system testbeds introduced in McInroe,
Full, Koditschek, and Baryshnikov (`arXiv:2410.02111v2`) to test the Vielbein Recovery of
Templates (VERT) distance estimator on parallel and sequential attractor compositions:

1. **Anchored Hopf Model (A-HM)** (Eqs. (1)–(2), Table 1): coupled amplitude-phase Hopf
   oscillators anchored in a higher-dimensional state space by a linear Hurwitz subsystem
   $\dot{y} = A y$, together with the four-level hierarchy of invariant manifolds
   $\mathcal{S} \subseteq \mathcal{T} \subseteq \mathcal{C} \cap \mathcal{P}$.
2. **Anchored van der Pol System (A-vdP)** (Eq. (4)): a nonlinear van der Pol relaxation
   oscillator coupled with a linearly damped harmonic oscillator anchoring subsystem,
   including Hamiltonian energy conservation at $\mu = 0$, dissipation/pumping regimes for
   $\mu > 0$, quadratic Lyapunov stability of the anchoring subsystem for $b > 0$, and
   concrete instantiation of Theorem 1 (`fiberwiseDistanceEstimator_bounds`).

## Main declarations

* `polarHopfField` and `polarAnchoredHopfField`: polar A-HM vector field (Eqs. (1)–(2)).
* `hopfPlaneSet`, `hopfCylinderSet`, `hopfTorusSet`, `hopfLimitCycleSet`: the four nested
  invariant submanifolds $\mathcal{P}, \mathcal{C}, \mathcal{T}, \mathcal{S}$ of Table 1.
* `cartesianHopfField` and `anchoredHopfField`: Cartesian A-HM vector field and its local
  decomposition on fibers over $\mathcal{P}$.
* `vdpPlaneField`, `dampedOscillatorField`, and `anchoredVdpField`: the A-vdP vector field
  (Eq. (4)).
* `vdpHamiltonianEnergy` and `vdpHamiltonianEnergy_lieDeriv`: exact energy balance along
  the van der Pol plane and conservation in the Hamiltonian regime $\mu = 0$.
* `dampedOscillatorEquiv` and `oscillatorLyapunov`: invertibility and strict quadratic
  Lyapunov decay of the linear anchoring oscillator for $b > 0$.
* `anchoredVdpField_distanceEstimator_bounds`: specialization of Theorem 1 to the A-vdP
  system, establishing intended-domain non-vacuity on a genuine nonlinear system.

## Source correspondence

* `polarHopfField` and `polarAnchoredHopfField` correspond to Eqs. (1)–(2).
* `hopfPlaneSet`, `hopfCylinderSet`, `hopfTorusSet`, `hopfLimitCycleSet` correspond to
  Table 1 and Fig. 2.
* `anchoredVdpField` corresponds to Eq. (4).
* `vdpHamiltonianEnergy_lieDeriv` corresponds to the Hamiltonian and relaxation-oscillation
  analysis in Section "VERT Finds Continuous Attractors in Subdomains of Hybrid Systems".
-/

@[expose] public section

namespace Papers.arxiv_2410_02111

section AnchoredHopfModel

/-- Polar vector field of the two coupled Hopf oscillators on $(\rho_1, \rho_2, \theta_1, \theta_2)$
with amplitude gain $\gamma_\rho$, phase coupling $\gamma_\theta$, and natural frequency $\omega$
(Eq. (1)). -/
noncomputable def polarHopfField (γ_ρ γ_θ ω : ℝ) (p : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (γ_ρ * (1 - p.1) * p.1,
   γ_ρ * (1 - p.2.1) * p.2.1,
   ω + γ_θ * Real.sin (p.2.2.1 - p.2.2.2),
   ω + γ_θ * Real.sin (p.2.2.2 - p.2.2.1))

/-- Phase decoupling and Kuramoto phase-difference evolution for `polarHopfField`:
$\dot{\theta}_1 - \dot{\theta}_2 = 2 \gamma_\theta \sin(\theta_1 - \theta_2)$, independent
of the amplitudes $(\rho_1, \rho_2)$. -/
theorem polarHopfField_phase_diff (γ_ρ γ_θ ω : ℝ) (p : ℝ × ℝ × ℝ × ℝ) :
    (polarHopfField γ_ρ γ_θ ω p).2.2.1 - (polarHopfField γ_ρ γ_θ ω p).2.2.2 =
      2 * γ_θ * Real.sin (p.2.2.1 - p.2.2.2) := by
  simp only [polarHopfField]
  have hsin : Real.sin (p.2.2.2 - p.2.2.1) = -Real.sin (p.2.2.1 - p.2.2.2) := by
    rw [← Real.sin_neg]
    ring_nf
  rw [hsin]
  ring

/-- When $\gamma_\theta = 0$ (decoupled limit torus regime), both oscillators evolve at the
constant angular frequency $\omega$. -/
theorem polarHopfField_decoupled_phase (γ_ρ ω : ℝ) (p : ℝ × ℝ × ℝ × ℝ) :
    (polarHopfField γ_ρ 0 ω p).2.2.1 = ω ∧ (polarHopfField γ_ρ 0 ω p).2.2.2 = ω := by
  simp [polarHopfField]

/-- Polar Anchored Hopf Model (A-HM) on $(\rho_1, \rho_2, \theta_1, \theta_2, y)$ coupled with
the linear anchoring subsystem $\dot{y} = A y$ (Eqs. (1)–(2)). -/
noncomputable def polarAnchoredHopfField {Y : Type*} (γ_ρ γ_θ ω : ℝ) (A : Y → Y)
    (z : (ℝ × ℝ × ℝ × ℝ) × Y) : (ℝ × ℝ × ℝ × ℝ) × Y :=
  (polarHopfField γ_ρ γ_θ ω z.1, A z.2)

/-- The 4D Hopf subspace $\mathcal{P} = \{z : y = 0\}$ in the A-HM hierarchy (Table 1). -/
def hopfPlaneSet (Y : Type*) [Zero Y] : Set ((ℝ × ℝ × ℝ × ℝ) × Y) :=
  {z | z.2 = 0}

/-- The cylindrical unit-amplitude manifold $\mathcal{C} = \{z : \rho_1 = 1 \land \rho_2 = 1\}$
in the A-HM hierarchy (Table 1). -/
def hopfCylinderSet (Y : Type*) : Set ((ℝ × ℝ × ℝ × ℝ) × Y) :=
  {z | z.1.1 = 1 ∧ z.1.2.1 = 1}

/-- The invariant 2-torus $\mathcal{T} = \mathcal{P} \cap \mathcal{C} =
\{z : \rho_1 = 1 \land \rho_2 = 1 \land y = 0\}$ in the A-HM hierarchy (Table 1). -/
def hopfTorusSet (Y : Type*) [Zero Y] : Set ((ℝ × ℝ × ℝ × ℝ) × Y) :=
  hopfPlaneSet Y ∩ hopfCylinderSet Y

/-- The phase-entrained Hopf limit cycle $\mathcal{S} =
\{z \in \mathcal{T} : \theta_1 = \theta_2\}$ at the bottom of the A-HM hierarchy (Table 1). -/
def hopfLimitCycleSet (Y : Type*) [Zero Y] : Set ((ℝ × ℝ × ℝ × ℝ) × Y) :=
  {z ∈ hopfTorusSet Y | z.1.2.2.1 = z.1.2.2.2}

/-- Inclusion $\mathcal{S} \subseteq \mathcal{T}$ in the A-HM attractor hierarchy (Table 1). -/
theorem hopfLimitCycleSet_subset_hopfTorusSet (Y : Type*) [Zero Y] :
    hopfLimitCycleSet Y ⊆ hopfTorusSet Y :=
  fun _ hz ↦ hz.1

/-- Inclusion $\mathcal{T} \subseteq \mathcal{P}$ in the A-HM attractor hierarchy (Table 1). -/
theorem hopfTorusSet_subset_hopfPlaneSet (Y : Type*) [Zero Y] :
    hopfTorusSet Y ⊆ hopfPlaneSet Y :=
  Set.inter_subset_left

/-- Inclusion $\mathcal{T} \subseteq \mathcal{C}$ in the A-HM attractor hierarchy (Table 1). -/
theorem hopfTorusSet_subset_hopfCylinderSet (Y : Type*) [Zero Y] :
    hopfTorusSet Y ⊆ hopfCylinderSet Y :=
  Set.inter_subset_right

/-- Tangency / invariance of the 4D Hopf subspace $\mathcal{P}$ under `polarAnchoredHopfField`
for any linear anchoring map $A : Y \toL[\mathbb{R}] Y$. -/
theorem polarAnchoredHopfField_tangent_plane {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (γ_ρ γ_θ ω : ℝ) (A : Y →L[ℝ] Y) {z : (ℝ × ℝ × ℝ × ℝ) × Y} (hz : z ∈ hopfPlaneSet Y) :
    (polarAnchoredHopfField γ_ρ γ_θ ω A z).2 = 0 := by
  change z.2 = 0 at hz
  simp [polarAnchoredHopfField, hz]

/-- Tangency / invariance of the cylinder $\mathcal{C}$ under `polarAnchoredHopfField`:
radial velocities $\dot{\rho}_1, \dot{\rho}_2$ vanish identically on $\mathcal{C}$. -/
theorem polarAnchoredHopfField_tangent_cylinder {Y : Type*}
    (γ_ρ γ_θ ω : ℝ) (A : Y → Y) {z : (ℝ × ℝ × ℝ × ℝ) × Y} (hz : z ∈ hopfCylinderSet Y) :
    (polarAnchoredHopfField γ_ρ γ_θ ω A z).1.1 = 0 ∧
      (polarAnchoredHopfField γ_ρ γ_θ ω A z).1.2.1 = 0 := by
  rcases hz with ⟨h1, h2⟩
  simp [polarAnchoredHopfField, polarHopfField, h1, h2]

/-- Tangency / invariance of the 2-torus $\mathcal{T}$ under `polarAnchoredHopfField`. -/
theorem polarAnchoredHopfField_tangent_torus {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (γ_ρ γ_θ ω : ℝ) (A : Y →L[ℝ] Y) {z : (ℝ × ℝ × ℝ × ℝ) × Y} (hz : z ∈ hopfTorusSet Y) :
    (polarAnchoredHopfField γ_ρ γ_θ ω A z).1.1 = 0 ∧
      (polarAnchoredHopfField γ_ρ γ_θ ω A z).1.2.1 = 0 ∧
      (polarAnchoredHopfField γ_ρ γ_θ ω A z).2 = 0 := by
  obtain ⟨h1, h2⟩ := polarAnchoredHopfField_tangent_cylinder γ_ρ γ_θ ω A hz.2
  exact ⟨h1, h2, polarAnchoredHopfField_tangent_plane γ_ρ γ_θ ω A hz.1⟩

/-- Tangency / invariance and uniform rotation $\dot{\theta}_1 = \dot{\theta}_2 = \omega$
on the entrained limit cycle $\mathcal{S}$. -/
theorem polarAnchoredHopfField_tangent_limitCycle {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (γ_ρ γ_θ ω : ℝ) (A : Y →L[ℝ] Y)
    {z : (ℝ × ℝ × ℝ × ℝ) × Y} (hz : z ∈ hopfLimitCycleSet Y) :
    (polarAnchoredHopfField γ_ρ γ_θ ω A z).1.1 = 0 ∧
      (polarAnchoredHopfField γ_ρ γ_θ ω A z).1.2.1 = 0 ∧
      (polarAnchoredHopfField γ_ρ γ_θ ω A z).1.2.2.1 = ω ∧
      (polarAnchoredHopfField γ_ρ γ_θ ω A z).1.2.2.2 = ω ∧
      (polarAnchoredHopfField γ_ρ γ_θ ω A z).2 = 0 := by
  obtain ⟨h1, h2, hy⟩ := polarAnchoredHopfField_tangent_torus γ_ρ γ_θ ω A hz.1
  have hθ : z.1.2.2.1 = z.1.2.2.2 := hz.2
  refine ⟨h1, h2, ?_, ?_, hy⟩ <;> simp [polarAnchoredHopfField, polarHopfField, hθ]

/-- The anti-phase synchronized Hopf limit cycle
$\mathcal{S}_{\pi} = \{z \in \mathcal{T} : \theta_1 - \theta_2 = \pi\}$ on the 2-torus
$\mathcal{T}$ (the attracting synchronized limit cycle for $\gamma_\theta > 0$ in Eq. (1)). -/
def hopfAntiPhaseLimitCycleSet (Y : Type*) [Zero Y] : Set ((ℝ × ℝ × ℝ × ℝ) × Y) :=
  {z ∈ hopfTorusSet Y | z.1.2.2.1 - z.1.2.2.2 = Real.pi}

/-- Inclusion $\mathcal{S}_{\pi} \subseteq \mathcal{T}$ in the A-HM attractor hierarchy. -/
theorem hopfAntiPhaseLimitCycleSet_subset_hopfTorusSet (Y : Type*) [Zero Y] :
    hopfAntiPhaseLimitCycleSet Y ⊆ hopfTorusSet Y :=
  fun _ hz ↦ hz.1

/-- Tangency / invariance and uniform rotation $\dot{\theta}_1 = \dot{\theta}_2 = \omega$
on the anti-phase limit cycle $\mathcal{S}_\pi$. -/
theorem polarAnchoredHopfField_tangent_antiPhaseLimitCycle {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (γ_ρ γ_θ ω : ℝ) (A : Y →L[ℝ] Y)
    {z : (ℝ × ℝ × ℝ × ℝ) × Y} (hz : z ∈ hopfAntiPhaseLimitCycleSet Y) :
    (polarAnchoredHopfField γ_ρ γ_θ ω A z).1.1 = 0 ∧
      (polarAnchoredHopfField γ_ρ γ_θ ω A z).1.2.1 = 0 ∧
      (polarAnchoredHopfField γ_ρ γ_θ ω A z).1.2.2.1 = ω ∧
      (polarAnchoredHopfField γ_ρ γ_θ ω A z).1.2.2.2 = ω ∧
      (polarAnchoredHopfField γ_ρ γ_θ ω A z).2 = 0 := by
  obtain ⟨h1, h2, hy⟩ := polarAnchoredHopfField_tangent_torus γ_ρ γ_θ ω A hz.1
  have hθ : z.1.2.2.1 - z.1.2.2.2 = Real.pi := hz.2
  have hθ' : z.1.2.2.2 - z.1.2.2.1 = -Real.pi := by linarith
  refine ⟨h1, h2, ?_, ?_, hy⟩
  · simp [polarAnchoredHopfField, polarHopfField, hθ]
  · simp [polarAnchoredHopfField, polarHopfField, hθ']

/-- Polar-to-Cartesian coordinate map
$(\rho_1, \rho_2, \theta_1, \theta_2) \mapsto ((\rho_1 \cos\theta_1, \rho_1 \sin\theta_1),
(\rho_2 \cos\theta_2, \rho_2 \sin\theta_2))$ transforming Eq. (1) to Cartesian state space
$\mathbb{R}^2 \times \mathbb{R}^2$ (Section "Hopf Dataset"). -/
noncomputable def polarToCartesianHopf (p : ℝ × ℝ × ℝ × ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  ((p.1 * Real.cos p.2.2.1, p.1 * Real.sin p.2.2.1),
   (p.2.1 * Real.cos p.2.2.2, p.2.1 * Real.sin p.2.2.2))

/-- Cartesian vector field of the two coupled Hopf oscillators on
$\mathbb{R}^2 \times \mathbb{R}^2$ (Section "Hopf Dataset"). -/
noncomputable def cartesianHopfField (γ_ρ γ_θ ω : ℝ) (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    (ℝ × ℝ) × (ℝ × ℝ) :=
  let r₁ := Real.sqrt (x.1.1 ^ 2 + x.1.2 ^ 2)
  let r₂ := Real.sqrt (x.2.1 ^ 2 + x.2.2 ^ 2)
  let phaseCoupling :=
    if r₁ * r₂ = 0 then 0 else (x.1.2 * x.2.1 - x.1.1 * x.2.2) / (r₁ * r₂)
  let ω₁ := ω + γ_θ * phaseCoupling
  let ω₂ := ω - γ_θ * phaseCoupling
  ((γ_ρ * (1 - r₁) * x.1.1 - ω₁ * x.1.2, γ_ρ * (1 - r₁) * x.1.2 + ω₁ * x.1.1),
   (γ_ρ * (1 - r₂) * x.2.1 - ω₂ * x.2.2, γ_ρ * (1 - r₂) * x.2.2 + ω₂ * x.2.1))

/-- Pushforward compatibility of `polarHopfField` and `cartesianHopfField` under
`polarToCartesianHopf` on the positive-radius locus $\rho_1 > 0, \rho_2 > 0$. -/
theorem fderiv_polarToCartesianHopf_polarHopfField (γ_ρ γ_θ ω : ℝ)
    {p : ℝ × ℝ × ℝ × ℝ} (hp₁ : 0 < p.1) (hp₂ : 0 < p.2.1) :
    fderiv ℝ polarToCartesianHopf p (polarHopfField γ_ρ γ_θ ω p) =
      cartesianHopfField γ_ρ γ_θ ω (polarToCartesianHopf p) := by
  have hr1_diff : HasFDerivAt (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.1)
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)) p := hasFDerivAt_fst
  have hrest : HasFDerivAt (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2)
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)) p := hasFDerivAt_snd
  have hr2_diff : HasFDerivAt (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))) p :=
    hasFDerivAt_fst.comp p hrest
  have hang_rest : HasFDerivAt (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))) p :=
    hasFDerivAt_snd.comp p hrest
  have hth1_diff : HasFDerivAt (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))) p :=
    hasFDerivAt_fst.comp p hang_rest
  have hth2_diff : HasFDerivAt (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))) p :=
    hasFDerivAt_snd.comp p hang_rest
  have hcos1 := (Real.hasDerivAt_cos p.2.2.1).comp_hasFDerivAt p hth1_diff
  have hsin1 := (Real.hasDerivAt_sin p.2.2.1).comp_hasFDerivAt p hth1_diff
  have hcos2 := (Real.hasDerivAt_cos p.2.2.2).comp_hasFDerivAt p hth2_diff
  have hsin2 := (Real.hasDerivAt_sin p.2.2.2).comp_hasFDerivAt p hth2_diff
  have hfderiv : HasFDerivAt polarToCartesianHopf
      ((((p.1 • ((-Real.sin p.2.2.1) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))))) +
        (Real.cos p.2.2.1) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).prod
        ((p.1 • ((Real.cos p.2.2.1) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))))) +
        (Real.sin p.2.2.1) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ))).prod
      (((p.2.1 • ((-Real.sin p.2.2.2) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))))) +
        (Real.cos p.2.2.2) • ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))).prod
        ((p.2.1 • ((Real.cos p.2.2.2) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))))) +
        (Real.sin p.2.2.2) • ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))))) p :=
    ((hr1_diff.mul hcos1).prodMk (hr1_diff.mul hsin1)).prodMk
      ((hr2_diff.mul hcos2).prodMk (hr2_diff.mul hsin2))
  rw [hfderiv.fderiv]
  have hnorm1 : Real.sqrt ((p.1 * Real.cos p.2.2.1) ^ 2 + (p.1 * Real.sin p.2.2.1) ^ 2) = p.1 := by
    have htrig : (p.1 * Real.cos p.2.2.1) ^ 2 + (p.1 * Real.sin p.2.2.1) ^ 2 = p.1 ^ 2 := by
      calc
        (p.1 * Real.cos p.2.2.1) ^ 2 + (p.1 * Real.sin p.2.2.1) ^ 2 =
            p.1 ^ 2 * (Real.cos p.2.2.1 ^ 2 + Real.sin p.2.2.1 ^ 2) := by ring
        _ = p.1 ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
        _ = p.1 ^ 2 := by ring
    rw [htrig, Real.sqrt_sq hp₁.le]
  have hnorm2 : Real.sqrt ((p.2.1 * Real.cos p.2.2.2) ^ 2 +
      (p.2.1 * Real.sin p.2.2.2) ^ 2) = p.2.1 := by
    have htrig : (p.2.1 * Real.cos p.2.2.2) ^ 2 + (p.2.1 * Real.sin p.2.2.2) ^ 2 = p.2.1 ^ 2 := by
      calc
        (p.2.1 * Real.cos p.2.2.2) ^ 2 + (p.2.1 * Real.sin p.2.2.2) ^ 2 =
            p.2.1 ^ 2 * (Real.cos p.2.2.2 ^ 2 + Real.sin p.2.2.2 ^ 2) := by ring
        _ = p.2.1 ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
        _ = p.2.1 ^ 2 := by ring
    rw [htrig, Real.sqrt_sq hp₂.le]
  have hprod_ne : p.1 * p.2.1 ≠ 0 := mul_ne_zero hp₁.ne' hp₂.ne'
  have hsin_diff : Real.sin (p.2.2.2 - p.2.2.1) = -Real.sin (p.2.2.1 - p.2.2.2) := by
    rw [← Real.sin_neg]
    ring_nf
  have hcross :
      ((p.1 * Real.sin p.2.2.1) * (p.2.1 * Real.cos p.2.2.2) -
        (p.1 * Real.cos p.2.2.1) * (p.2.1 * Real.sin p.2.2.2)) / (p.1 * p.2.1) =
        Real.sin (p.2.2.1 - p.2.2.2) := by
    have hnum :
        (p.1 * Real.sin p.2.2.1) * (p.2.1 * Real.cos p.2.2.2) -
          (p.1 * Real.cos p.2.2.1) * (p.2.1 * Real.sin p.2.2.2) =
          (p.1 * p.2.1) * Real.sin (p.2.2.1 - p.2.2.2) := by
      rw [Real.sin_sub]
      ring
    rw [hnum, mul_div_cancel_left₀ _ hprod_ne]
  dsimp only [polarToCartesianHopf, cartesianHopfField]
  rw [hnorm1, hnorm2]
  simp only [hprod_ne, ↓reduceIte, hcross]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
    simp only [polarHopfField, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, hsin_diff] <;>
    ring

/-- Full Cartesian Anchored Hopf Model (A-HM) on $(\mathbb{R}^2 \times \mathbb{R}^2) \times Y$
combining `cartesianHopfField` with the linear anchoring subsystem $\dot{y} = A y$. -/
noncomputable def anchoredHopfField {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (γ_ρ γ_θ ω : ℝ) (A : Y →L[ℝ] Y)
    (z : ((ℝ × ℝ) × (ℝ × ℝ)) × Y) : ((ℝ × ℝ) × (ℝ × ℝ)) × Y :=
  (cartesianHopfField γ_ρ γ_θ ω z.1, A z.2)

/-- Exact splitting of `anchoredHopfField` into `localDecomposedField` around any base point
$x_* \in \mathbb{R}^2 \times \mathbb{R}^2$ on the Hopf plane $\{y = 0\}$, with pure horizontal
residual $B(x, y) = (v_{\mathrm{Hopf}}(x) - v_{\mathrm{Hopf}}(x_*), 0)$. -/
theorem anchoredHopfField_eq_localDecomposedField {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (γ_ρ γ_θ ω : ℝ) (A : Y →L[ℝ] Y) (x_star : (ℝ × ℝ) × (ℝ × ℝ)) :
    anchoredHopfField γ_ρ γ_θ ω A =
      localDecomposedField (cartesianHopfField γ_ρ γ_θ ω x_star) A
        (fun p ↦ (cartesianHopfField γ_ρ γ_θ ω p.1 - cartesianHopfField γ_ρ γ_θ ω x_star, 0)) := by
  funext p
  exact Prod.ext (by simp [anchoredHopfField]) (by simp [anchoredHopfField])

/-- Specialization of Theorem 1 (`fiberwiseDistanceEstimator_bounds_of_equiv`) to the
Cartesian Anchored Hopf Model `anchoredHopfField` around any point $(x_*, 0)$ on the
4D Hopf plane $\mathcal{P}$. -/
theorem anchoredHopfField_distanceEstimator_bounds {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {γ_ρ γ_θ ω : ℝ} {A : Y ≃L[ℝ] Y}
    {U : Set (((ℝ × ℝ) × (ℝ × ℝ)) × Y)} (hU : Convex ℝ U)
    {x_star : (ℝ × ℝ) × (ℝ × ℝ)} {y_star : Y}
    (hx_star : (x_star, (0 : Y)) ∈ U) (hz_star : (x_star, y_star) ∈ U)
    (hHopf_diff : ∀ q ∈ U, DifferentiableAt ℝ (cartesianHopfField γ_ρ γ_θ ω) q.1)
    {C_G C_plus v₀ : ℝ}
    (hu₀ : ‖cartesianHopfField γ_ρ γ_θ ω x_star‖ ≤ v₀)
    (hA_op : ‖(A : Y →L[ℝ] Y)‖ ≤ C_plus)
    (hG_bound : ∀ q ∈ U,
      ‖fderiv ℝ (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × Y ↦
        (cartesianHopfField γ_ρ γ_θ ω p.1 - cartesianHopfField γ_ρ γ_θ ω x_star, (0 : Y))) q‖ ≤
        C_G) :
    (verticalLowerBoundOfEquiv A) ^ 2 * ‖y_star‖ - errorBound C_G C_plus v₀ ‖y_star‖ ≤
        fiberwiseDistanceEstimator (anchoredHopfField γ_ρ γ_θ ω (A : Y →L[ℝ] Y))
          (x_star, y_star) ∧
      fiberwiseDistanceEstimator (anchoredHopfField γ_ρ γ_θ ω (A : Y →L[ℝ] Y))
          (x_star, y_star) ≤
        C_plus ^ 2 * ‖y_star‖ + errorBound C_G C_plus v₀ ‖y_star‖ := by
  let B : ((ℝ × ℝ) × (ℝ × ℝ)) × Y → ((ℝ × ℝ) × (ℝ × ℝ)) × Y :=
    fun p ↦ (cartesianHopfField γ_ρ γ_θ ω p.1 - cartesianHopfField γ_ρ γ_θ ω x_star, 0)
  have hB_zero : B (x_star, 0) = 0 := by simp [B]
  have hB_diff : ∀ q ∈ U, DifferentiableAt ℝ B q := by
    intro q hq
    exact (((hHopf_diff q hq).comp q differentiableAt_fst).sub
      (differentiableAt_const _)).prodMk (differentiableAt_const _)
  rw [anchoredHopfField_eq_localDecomposedField γ_ρ γ_θ ω (A : Y →L[ℝ] Y) x_star]
  exact fiberwiseDistanceEstimator_bounds_of_equiv hU A hx_star hz_star hB_zero hB_diff
    hu₀ hA_op hG_bound

end AnchoredHopfModel

section AnchoredVanDerPol

/-- Planar van der Pol oscillator vector field on $(x_1, x_2) \in \mathbb{R} \times \mathbb{R}$
with nonlinear damping parameter $\mu$ (first two components of Eq. (4)). -/
noncomputable def vdpPlaneField (μ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.2, -Real.sin x.1 + μ * (Real.cos x.1 ^ 2 - 1 / 2) * x.2)

/-- Linearly damped harmonic oscillator vector field on $(x_3, x_4) \in \mathbb{R} \times
\mathbb{R}$ with damping parameter $b$ (last two components of Eq. (4)). -/
def dampedOscillatorField (b : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (y.2, -y.1 - b * y.2)

/-- The Anchored van der Pol (A-vdP) vector field on $(\mathbb{R} \times \mathbb{R}) \times
(\mathbb{R} \times \mathbb{R})$ (Eq. (4)). -/
noncomputable def anchoredVdpField (μ b : ℝ) (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    (ℝ × ℝ) × (ℝ × ℝ) :=
  (vdpPlaneField μ z.1, dampedOscillatorField b z.2)

/-- Tangency / invariance of the van der Pol plane $\{z : z_2 = 0\}$ under
`anchoredVdpField`. -/
theorem anchoredVdpField_plane_invariant (μ b : ℝ) {z : (ℝ × ℝ) × (ℝ × ℝ)} (hz : z.2 = 0) :
    (anchoredVdpField μ b z).2 = 0 := by
  simp [anchoredVdpField, dampedOscillatorField, hz]

/-- Equilibrium points $(k\pi, 0, 0, 0)$ ($k \in \mathbb{Z}$) of the A-vdP system. -/
theorem anchoredVdpField_equilibrium_int_pi (μ b : ℝ) (k : ℤ) :
    anchoredVdpField μ b ((k * Real.pi, 0), (0, 0)) = 0 := by
  simp [anchoredVdpField, vdpPlaneField, dampedOscillatorField, Real.sin_int_mul_pi]

/-- The origin $(0, 0, 0, 0)$ is an equilibrium of the A-vdP system for all
$\mu, b \in \mathbb{R}$. -/
@[simp]
theorem anchoredVdpField_zero (μ b : ℝ) :
    anchoredVdpField μ b ((0, 0), (0, 0)) = 0 := by
  simpa using anchoredVdpField_equilibrium_int_pi μ b 0

/-- Hamiltonian mechanical energy $E_{\mathrm{Ham}}(x_1, x_2) = \frac{1}{2} x_2^2 + (1 - \cos x_1)$
of the undamped pendulum / van der Pol oscillator at $\mu = 0$ (Section "VERT Finds Continuous
Attractors in Subdomains of Hybrid Systems"). -/
noncomputable def vdpHamiltonianEnergy (x : ℝ × ℝ) : ℝ :=
  x.2 ^ 2 / 2 + (1 - Real.cos x.1)

/-- The Hamiltonian energy $E_{\mathrm{Ham}}(x_1, x_2)$ is everywhere nonnegative. -/
theorem vdpHamiltonianEnergy_nonneg (x : ℝ × ℝ) :
    0 ≤ vdpHamiltonianEnergy x := by
  have h1 : 0 ≤ x.2 ^ 2 / 2 := by positivity
  have h2 : 0 ≤ 1 - Real.cos x.1 := sub_nonneg.mpr (Real.cos_le_one x.1)
  exact add_nonneg h1 h2

/-- Fréchet differentiability of `vdpHamiltonianEnergy` with explicit directional derivative
$\sin(x_1) \delta x_1 + x_2 \delta x_2$. -/
theorem hasFDerivAt_vdpHamiltonianEnergy (x : ℝ × ℝ) :
    HasFDerivAt vdpHamiltonianEnergy
      ((Real.sin x.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        x.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
  have hx1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
    hasFDerivAt_fst
  have hx2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
    hasFDerivAt_snd
  have h_kin : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 ^ 2 / 2)
      (x.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
    have hsq : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 * p.2)
        (x.2 • ContinuousLinearMap.snd ℝ ℝ ℝ + x.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
      hx2.mul hx2
    convert hsq.mul_const ((2 : ℝ)⁻¹) using 1
    · ext p
      ring
    · refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul]
      ring
  have h_pot : HasFDerivAt (fun p : ℝ × ℝ ↦ 1 - Real.cos p.1)
      ((Real.sin x.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) x := by
    have hcos : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.cos p.1)
        ((-Real.sin x.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
      (Real.hasDerivAt_cos x.1).comp_hasFDerivAt x hx1
    convert (hasFDerivAt_const (1 : ℝ) x).sub hcos using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [smul_eq_mul]
  refine (h_kin.add h_pot).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  ring

/-- Exact Lie derivative of `vdpHamiltonianEnergy` along the van der Pol vector field:
$\dot{E}_{\mathrm{Ham}}(x_1, x_2) = \mu (\cos^2(x_1) - \frac{1}{2}) x_2^2$. -/
theorem vdpHamiltonianEnergy_lieDeriv (μ : ℝ) (x : ℝ × ℝ) :
    fderiv ℝ vdpHamiltonianEnergy x (vdpPlaneField μ x) =
      μ * (Real.cos x.1 ^ 2 - 1 / 2) * x.2 ^ 2 := by
  rw [(hasFDerivAt_vdpHamiltonianEnergy x).fderiv]
  simp only [vdpPlaneField, add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

/-- When $\mu = 0$, the van der Pol vector field is Hamiltonian and preserves
$E_{\mathrm{Ham}}(x_1, x_2)$ along all trajectories (Section "VERT Finds Continuous Attractors
in Subdomains of Hybrid Systems"). -/
theorem vdpHamiltonianEnergy_lieDeriv_zero (x : ℝ × ℝ) :
    fderiv ℝ vdpHamiltonianEnergy x (vdpPlaneField 0 x) = 0 := by
  rw [vdpHamiltonianEnergy_lieDeriv]
  ring

/-- For $\mu > 0$, energy is dissipated ($\dot{E}_{\mathrm{Ham}} \le 0$) in the contracting
band $\cos^2(x_1) \le 1/2$ and injected ($\dot{E}_{\mathrm{Ham}} \ge 0$) where
$\cos^2(x_1) \ge 1/2$ (Footnote 2 and Section "VERT Finds Continuous Attractors"). -/
theorem vdpHamiltonianEnergy_dissipation_and_pumping {μ : ℝ} (hμ : 0 < μ) (x : ℝ × ℝ) :
    (Real.cos x.1 ^ 2 ≤ 1 / 2 → fderiv ℝ vdpHamiltonianEnergy x (vdpPlaneField μ x) ≤ 0) ∧
      (1 / 2 ≤ Real.cos x.1 ^ 2 → 0 ≤ fderiv ℝ vdpHamiltonianEnergy x (vdpPlaneField μ x)) := by
  rw [vdpHamiltonianEnergy_lieDeriv]
  have hx2 : 0 ≤ x.2 ^ 2 := sq_nonneg x.2
  constructor
  · intro hle
    have hdiff : Real.cos x.1 ^ 2 - 1 / 2 ≤ 0 := sub_nonpos.mpr hle
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hμ.le hdiff]
  · intro hge
    have hdiff : 0 ≤ Real.cos x.1 ^ 2 - 1 / 2 := sub_nonneg.mpr hge
    positivity

/-- The linear anchoring operator $A_{\mathrm{osc}}(b)(y_1, y_2) = (y_2, -y_1 - b y_2)$
of the damped harmonic oscillator subsystem in Eq. (4). -/
def dampedOscillatorCLM (b : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearMap.prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ)
    (-ContinuousLinearMap.fst ℝ ℝ ℝ - b • ContinuousLinearMap.snd ℝ ℝ ℝ)

@[simp]
theorem dampedOscillatorCLM_apply (b : ℝ) (y : ℝ × ℝ) :
    dampedOscillatorCLM b y = dampedOscillatorField b y := by
  ext <;> simp [dampedOscillatorCLM, dampedOscillatorField, sub_eq_add_neg]

/-- Explicit continuous linear equivalence $A_{\mathrm{osc}}(b) : (\mathbb{R} \times \mathbb{R})
\simeqL[\mathbb{R}] (\mathbb{R} \times \mathbb{R})$ with inverse
$(z_1, z_2) \mapsto (-b z_1 - z_2, z_1)$ ($\det A_{\mathrm{osc}}(b) = 1 \ne 0$). -/
def dampedOscillatorEquiv (b : ℝ) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toLinearEquiv :=
    { toFun := fun y ↦ (y.2, -y.1 - b * y.2)
      invFun := fun z ↦ (-b * z.1 - z.2, z.1)
      map_add' := fun y₁ y₂ ↦
        Prod.ext rfl (by simp only [Prod.snd_add, Prod.fst_add]; ring)
      map_smul' := fun c y ↦ Prod.ext rfl (by dsimp; ring)
      left_inv := fun y ↦ Prod.ext (by ring) (by ring)
      right_inv := fun z ↦ Prod.ext (by ring) (by ring) }
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp]
theorem dampedOscillatorEquiv_apply (b : ℝ) (y : ℝ × ℝ) :
    dampedOscillatorEquiv b y = (y.2, -y.1 - b * y.2) := rfl

@[simp]
theorem dampedOscillatorEquiv_symm_apply (b : ℝ) (z : ℝ × ℝ) :
    (dampedOscillatorEquiv b).symm z = (-b * z.1 - z.2, z.1) := rfl

@[simp]
theorem dampedOscillatorEquiv_coe_clm (b : ℝ) :
    (dampedOscillatorEquiv b : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = dampedOscillatorCLM b := by
  refine ContinuousLinearMap.ext fun y ↦ ?_
  rw [dampedOscillatorCLM_apply]
  rfl

/-- Explicit operator-norm upper bound $\Vert A_{\mathrm{osc}}(1) \Vert \le 2$ for unit damping
$b = 1$. -/
theorem norm_dampedOscillatorCLM_one_le :
    ‖dampedOscillatorCLM 1‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y ↦ ?_
  rw [dampedOscillatorCLM_apply, dampedOscillatorField, Prod.norm_def]
  have hy1 : |y.1| ≤ ‖y‖ := norm_fst_le y
  have hy2 : |y.2| ≤ ‖y‖ := norm_snd_le y
  have h2 : |-y.1 - 1 * y.2| ≤ 2 * ‖y‖ := by
    calc
      |-y.1 - 1 * y.2| = |-(y.1 + y.2)| := by ring_nf
      _ = |y.1 + y.2| := abs_neg _
      _ ≤ |y.1| + |y.2| := abs_add_le _ _
      _ ≤ ‖y‖ + ‖y‖ := add_le_add hy1 hy2
      _ = 2 * ‖y‖ := by ring
  exact max_le (hy2.trans (by linarith [norm_nonneg y])) h2

/-- Explicit lower contraction modulus bound $1/2 \le C_-(A_{\mathrm{osc}}(1))$ for unit
damping $b = 1$. -/
theorem half_le_verticalLowerBoundOfEquiv_dampedOscillatorEquiv_one :
    (1 / 2 : ℝ) ≤ verticalLowerBoundOfEquiv (dampedOscillatorEquiv 1) := by
  rw [verticalLowerBoundOfEquiv_def]
  have hinv_norm : ‖((dampedOscillatorEquiv 1).symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun z ↦ ?_
    rw [ContinuousLinearEquiv.coe_coe, dampedOscillatorEquiv_symm_apply, Prod.norm_def]
    have hz1 : |z.1| ≤ ‖z‖ := norm_fst_le z
    have hz2 : |z.2| ≤ ‖z‖ := norm_snd_le z
    have h1 : |-1 * z.1 - z.2| ≤ 2 * ‖z‖ := by
      calc
        |-1 * z.1 - z.2| = |-(z.1 + z.2)| := by ring_nf
        _ = |z.1 + z.2| := abs_neg _
        _ ≤ |z.1| + |z.2| := abs_add_le _ _
        _ ≤ ‖z‖ + ‖z‖ := add_le_add hz1 hz2
        _ = 2 * ‖z‖ := by ring
    exact max_le h1 (hz1.trans (by linarith [norm_nonneg z]))
  have hne : ((dampedOscillatorEquiv 1).symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) ≠ 0 := by
    intro h
    have h1 := DFunLike.congr_fun h (1, 0)
    rw [ContinuousLinearEquiv.coe_coe, dampedOscillatorEquiv_symm_apply] at h1
    norm_num at h1
  have hpos : 0 < ‖((dampedOscillatorEquiv 1).symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ :=
    norm_pos_iff.mpr hne
  rw [one_div]
  exact inv_anti₀ hpos hinv_norm

/-- Strict quadratic Lyapunov function $V_b(y_1, y_2) = \frac{1}{2}(y_1^2 + y_2^2) +
\frac{b}{2 + b^2} y_1 y_2$ certifying asymptotic stability of the anchoring harmonic oscillator
for every positive damping $b > 0$ (Eq. (4)). -/
noncomputable def oscillatorLyapunov (b : ℝ) (y : ℝ × ℝ) : ℝ :=
  (y.1 ^ 2 + y.2 ^ 2) / 2 + (b / (2 + b ^ 2)) * (y.1 * y.2)

/-- Positive definiteness of `oscillatorLyapunov b` for all $b \in \mathbb{R}$:
$V_b(y) > 0$ for all $y \ne 0$. -/
theorem oscillatorLyapunov_pos (b : ℝ) {y : ℝ × ℝ} (hy : y ≠ 0) :
    0 < oscillatorLyapunov b y := by
  have hb_denom : 0 < 2 + b ^ 2 := by positivity
  have h1 : |b| ≤ 1 + b ^ 2 / 2 := by
    nlinarith [sq_nonneg (|b| - 1), sq_abs b]
  have hcoeff : |b / (2 + b ^ 2)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hb_denom, div_le_div_iff₀ hb_denom (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hcross : -(y.1 ^ 2 + y.2 ^ 2) / 4 ≤ (b / (2 + b ^ 2)) * (y.1 * y.2) := by
    have habs : |(b / (2 + b ^ 2)) * (y.1 * y.2)| ≤ (y.1 ^ 2 + y.2 ^ 2) / 4 := by
      rw [abs_mul]
      have hy_prod : |y.1 * y.2| ≤ (y.1 ^ 2 + y.2 ^ 2) / 2 := by
        rw [abs_mul]
        nlinarith [sq_nonneg (|y.1| - |y.2|), sq_abs y.1, sq_abs y.2]
      calc
        |b / (2 + b ^ 2)| * |y.1 * y.2| ≤ (1 / 2) * ((y.1 ^ 2 + y.2 ^ 2) / 2) :=
          mul_le_mul hcoeff hy_prod (abs_nonneg _) (by norm_num)
        _ = (y.1 ^ 2 + y.2 ^ 2) / 4 := by ring
    linarith [neg_abs_le ((b / (2 + b ^ 2)) * (y.1 * y.2))]
  have hsq_pos : 0 < y.1 ^ 2 + y.2 ^ 2 := by
    by_contra hle
    push Not at hle
    have hy1 : y.1 = 0 := by nlinarith [sq_nonneg y.1, sq_nonneg y.2]
    have hy2 : y.2 = 0 := by nlinarith [sq_nonneg y.1, sq_nonneg y.2]
    exact hy (Prod.ext hy1 hy2)
  rw [oscillatorLyapunov]
  linarith

/-- Fréchet derivative of `oscillatorLyapunov b`. -/
theorem hasFDerivAt_oscillatorLyapunov (b : ℝ) (y : ℝ × ℝ) :
    HasFDerivAt (oscillatorLyapunov b)
      ((y.1 + (b / (2 + b ^ 2)) * y.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (y.2 + (b / (2 + b ^ 2)) * y.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) y := by
  have hy1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) y :=
    hasFDerivAt_fst
  have hy2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) y :=
    hasFDerivAt_snd
  have hsq1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 * p.1)
      (y.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + y.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) y :=
    hy1.mul hy1
  have hsq2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 * p.2)
      (y.2 • ContinuousLinearMap.snd ℝ ℝ ℝ + y.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) y :=
    hy2.mul hy2
  have h_quad : HasFDerivAt (fun p : ℝ × ℝ ↦ (p.1 ^ 2 + p.2 ^ 2) / 2)
      (y.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + y.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) y := by
    convert (hsq1.add hsq2).mul_const ((2 : ℝ)⁻¹) using 1
    · ext p
      dsimp
      ring
    · refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul]
      ring
  have h_bilin : HasFDerivAt (fun p : ℝ × ℝ ↦ (b / (2 + b ^ 2)) * (p.1 * p.2))
      ((b / (2 + b ^ 2)) •
        (y.1 • ContinuousLinearMap.snd ℝ ℝ ℝ + y.2 • ContinuousLinearMap.fst ℝ ℝ ℝ)) y :=
    (hy1.mul hy2).const_mul (b / (2 + b ^ 2))
  refine (h_quad.add h_bilin).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  ring

/-- Strict Lyapunov dissipation along `dampedOscillatorField b` for every $b > 0$ and $y \ne 0$:
$\dot{V}_b(y) < 0$. -/
theorem oscillatorLyapunov_lieDeriv_neg {b : ℝ} (hb : 0 < b) {y : ℝ × ℝ} (hy : y ≠ 0) :
    fderiv ℝ (oscillatorLyapunov b) y (dampedOscillatorField b y) < 0 := by
  rw [(hasFDerivAt_oscillatorLyapunov b y).fderiv]
  simp only [dampedOscillatorField, add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  set ε : ℝ := b / (2 + b ^ 2)
  have h_expand :
      (y.1 + ε * y.2) * y.2 + (y.2 + ε * y.1) * (-y.1 - b * y.2) =
        -(ε * y.1 ^ 2 + ε * b * (y.1 * y.2) + (b - ε) * y.2 ^ 2) := by
    ring
  rw [h_expand, neg_lt_zero]
  have hb_denom : 0 < 2 + b ^ 2 := by positivity
  have hε_pos : 0 < ε := div_pos hb hb_denom
  have h_disc : 4 * ε * (b - ε) - (ε * b) ^ 2 = b ^ 2 * (4 + 3 * b ^ 2) / (2 + b ^ 2) ^ 2 := by
    simp only [ε]
    field_simp
    ring
  have h_disc_pos : 0 < 4 * ε * (b - ε) - (ε * b) ^ 2 := by
    rw [h_disc]
    positivity
  have h_sos :
      4 * ε * (ε * y.1 ^ 2 + ε * b * (y.1 * y.2) + (b - ε) * y.2 ^ 2) =
        (2 * ε * y.1 + ε * b * y.2) ^ 2 + (4 * ε * (b - ε) - (ε * b) ^ 2) * y.2 ^ 2 := by
    ring
  have h_pos_4ε :
      0 < 4 * ε * (ε * y.1 ^ 2 + ε * b * (y.1 * y.2) + (b - ε) * y.2 ^ 2) := by
    rw [h_sos]
    by_cases hy2 : y.2 = 0
    · have hy1 : y.1 ≠ 0 := fun h0 ↦ hy (Prod.ext h0 hy2)
      simp only [hy2, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      have hne : 2 * ε * y.1 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hε_pos.ne') hy1
      exact sq_pos_of_ne_zero hne
    · have hy2_pos : 0 < y.2 ^ 2 := sq_pos_of_ne_zero hy2
      have hterm2 : 0 < (4 * ε * (b - ε) - (ε * b) ^ 2) * y.2 ^ 2 :=
        mul_pos h_disc_pos hy2_pos
      nlinarith [sq_nonneg (2 * ε * y.1 + ε * b * y.2)]
  exact pos_of_mul_pos_right h_pos_4ε (by positivity)

/-- Global Fréchet differentiability of the planar van der Pol vector field `vdpPlaneField μ`. -/
theorem differentiable_vdpPlaneField (μ : ℝ) :
    Differentiable ℝ (vdpPlaneField μ) := by
  intro x
  have hx1 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.1) x := differentiableAt_fst
  have hx2 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.2) x := differentiableAt_snd
  have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ -Real.sin p.1) x :=
    (Real.differentiable_sin.differentiableAt.comp x hx1).neg
  have hcos : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ Real.cos p.1) x :=
    Real.differentiable_cos.differentiableAt.comp x hx1
  have h2 : DifferentiableAt ℝ
      (fun p : ℝ × ℝ ↦ μ * (Real.cos p.1 ^ 2 - 1 / 2) * p.2) x := by
    have hcos2 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ Real.cos p.1 * Real.cos p.1 - 1 / 2) x :=
      (hcos.mul hcos).sub (differentiableAt_const _)
    exact (((differentiableAt_const μ).mul hcos2).mul hx2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p ↦ by dsimp; ring)
  exact hx2.prodMk (h1.add h2)

/-- Specialization of Theorem 1 (`fiberwiseDistanceEstimator_bounds_of_equiv`) to the Anchored
van der Pol system `anchoredVdpField μ b` on any convex neighborhood $U$ of $(x_*, 0)$ and
$z_* = (x_*, y_*)$, with invertible anchoring operator `dampedOscillatorEquiv b`. -/
theorem anchoredVdpField_distanceEstimator_bounds
    {μ b : ℝ} {U : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hU : Convex ℝ U)
    {x_star y_star : ℝ × ℝ}
    (hx_star : (x_star, (0 : ℝ × ℝ)) ∈ U) (hz_star : (x_star, y_star) ∈ U)
    {C_G C_plus v₀ : ℝ}
    (hu₀ : ‖vdpPlaneField μ x_star‖ ≤ v₀)
    (hA_op : ‖dampedOscillatorCLM b‖ ≤ C_plus)
    (hG_bound : ∀ q ∈ U,
      ‖fderiv ℝ (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
        (vdpPlaneField μ p.1 - vdpPlaneField μ x_star, (0 : ℝ × ℝ))) q‖ ≤ C_G) :
    (verticalLowerBoundOfEquiv (dampedOscillatorEquiv b)) ^ 2 * ‖y_star‖ -
        errorBound C_G C_plus v₀ ‖y_star‖ ≤
      fiberwiseDistanceEstimator (anchoredVdpField μ b) (x_star, y_star) ∧
    fiberwiseDistanceEstimator (anchoredVdpField μ b) (x_star, y_star) ≤
      C_plus ^ 2 * ‖y_star‖ + errorBound C_G C_plus v₀ ‖y_star‖ := by
  let B : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) :=
    fun p ↦ (vdpPlaneField μ p.1 - vdpPlaneField μ x_star, 0)
  have heq : anchoredVdpField μ b =
      localDecomposedField (vdpPlaneField μ x_star) (dampedOscillatorCLM b) B := by
    funext z
    exact Prod.ext (by simp [anchoredVdpField, B]) (by simp [anchoredVdpField, B])
  have hB_zero : B (x_star, 0) = 0 := by simp [B]
  have hB_diff : ∀ q ∈ U, DifferentiableAt ℝ B q := by
    intro q _
    exact (((differentiable_vdpPlaneField μ q.1).comp q differentiableAt_fst).sub
      (differentiableAt_const _)).prodMk (differentiableAt_const _)
  have hA_op' : ‖(dampedOscillatorEquiv b : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ ≤ C_plus := by
    simpa [dampedOscillatorEquiv_coe_clm] using hA_op
  rw [heq, ← dampedOscillatorEquiv_coe_clm]
  exact fiberwiseDistanceEstimator_bounds_of_equiv hU (dampedOscillatorEquiv b)
    hx_star hz_star hB_zero hB_diff hu₀ hA_op' hG_bound

/-- Explicit numerical specialization of Theorem 1 to the unit-damping ($b = 1$) Anchored van
der Pol system around the origin equilibrium $x_* = (0, 0)$ (where $v_0 = 0$, $C_+ = 2$, and
$C_- \ge 1/2$), yielding $(1/4) \Vert y_* \Vert - C_G(4 + C_G) \Vert y_* \Vert \le
f((0,0), y_*) \le 4 \Vert y_* \Vert + C_G(4 + C_G) \Vert y_* \Vert$. -/
theorem anchoredVdpField_distanceEstimator_bounds_unitDamping
    {μ : ℝ} {U : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hU : Convex ℝ U)
    {y_star : ℝ × ℝ}
    (hx_star : (((0 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ))) ∈ U)
    (hz_star : (((0 : ℝ), (0 : ℝ)), y_star) ∈ U)
    {C_G : ℝ}
    (hG_bound : ∀ q ∈ U,
      ‖fderiv ℝ (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
        (vdpPlaneField μ p.1 - vdpPlaneField μ (0, 0), (0 : ℝ × ℝ))) q‖ ≤ C_G) :
    (1 / 4 : ℝ) * ‖y_star‖ - C_G * (4 + C_G) * ‖y_star‖ ≤
      fiberwiseDistanceEstimator (anchoredVdpField μ 1) (((0 : ℝ), (0 : ℝ)), y_star) ∧
    fiberwiseDistanceEstimator (anchoredVdpField μ 1) (((0 : ℝ), (0 : ℝ)), y_star) ≤
      4 * ‖y_star‖ + C_G * (4 + C_G) * ‖y_star‖ := by
  have hu₀ : ‖vdpPlaneField μ (0, 0)‖ ≤ 0 := by
    simp [vdpPlaneField]
  have h := anchoredVdpField_distanceEstimator_bounds hU hx_star hz_star hu₀
    norm_dampedOscillatorCLM_one_le hG_bound
  have hC_minus : (1 / 4 : ℝ) ≤ (verticalLowerBoundOfEquiv (dampedOscillatorEquiv 1)) ^ 2 := by
    have h1 := half_le_verticalLowerBoundOfEquiv_dampedOscillatorEquiv_one
    nlinarith [verticalLowerBoundOfEquiv_nonneg (dampedOscillatorEquiv 1)]
  have hE : errorBound C_G 2 0 ‖y_star‖ = C_G * (4 + C_G) * ‖y_star‖ := by
    rw [errorBound_def]
    ring
  rw [hE] at h
  have hy_nonneg : 0 ≤ ‖y_star‖ := norm_nonneg _
  constructor
  · nlinarith [h.1]
  · nlinarith [h.2]

end AnchoredVanDerPol

end Papers.arxiv_2410_02111
