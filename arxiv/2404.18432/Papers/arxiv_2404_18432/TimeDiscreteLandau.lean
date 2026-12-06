module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Jeyakumar, Michael Kraus, Matthew J.
   Hole, David Pfefferlé, "Structure-preserving particle methods for the Landau collision
   operator using the metriplectic framework", arXiv:2404.18432 (v1),
   https://arxiv.org/abs/2404.18432. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.DiscreteGradient
public import Papers.arxiv_2404_18432.SemiDiscreteLandau

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.Prod

/-!
# Discrete-Gradient Time Discretisation for the Particle Landau System

Formalization of Section 4 of S. Jeyakumar, M. Kraus,
M. J. Hole, and D. Pfefferlé, *Structure-preserving particle methods for the Landau collision
operator using the metriplectic framework*, `arXiv:2404.18432v1`.

## Main declarations

- **Particle discrete gradients & Gonzalez midpoint specialization (Eq. 58)**:
  `particleVelFlatEquiv`, `IsParticleDiscreteGradient`, `IsParticleDiscreteGradientOn`,
  `isParticleDiscreteGradient_iff_flat`, `gonzalezParticleDiscreteGradient`,
  `isParticleDiscreteGradient_gonzalez`, `projectedPositivityDomain`,
  `isOpen_projectedPositivityDomain`, `differentiableOn_discreteEntropy_positivityDomain`.
- **Midpoint operator & discrete-gradient update rule (Eqs. 61–62)**:
  `midpointBlockG`, `midpointBlockG_diag`, `continuousAt_semiDiscreteBlockG`,
  `midpointBlockG_tendsto`, `midpointBlockG_transpose`,
  `midpointBlockG_quadForm_nonpos`, `IsDiscreteLandauStep`, `isDiscreteLandauStep_iff_div`.
- **Exact conservation laws (Subsection 4.1)**:
  `discreteStateMass`, `timeDiscrete_mass_eq`, `timeDiscrete_momentum_eq`,
  `timeDiscrete_energy_splitting`, `timeDiscrete_energy_eq`.
- **Discrete H-theorem & non-degenerate witness (Subsection 4.2)**:
  `timeDiscrete_entropy_sub_eq`, `timeDiscrete_entropy_sub_eq_on`, `timeDiscrete_entropy_mono`,
  `timeDiscrete_entropy_mono_on`, `timeDiscrete_entropy_mono_on_positivity`,
  `timeDiscrete_gonzalez_entropy_mono`, `exists_timeDiscrete_witness`.

## Source correspondence

- `body.tex`:
  - Section 4 intro (Eqs. 57–62, lines 368–401):
    `IsParticleDiscreteGradient`, `IsParticleDiscreteGradientOn`,
    `gonzalezParticleDiscreteGradient`, `isParticleDiscreteGradient_gonzalez`,
    `midpointBlockG`, `midpointBlockG_diag`, `midpointBlockG_tendsto`, `IsDiscreteLandauStep`.
  - Subsection 4.1 (Eqs. 65–67, lines 402–464): `timeDiscrete_mass_eq`, `timeDiscrete_momentum_eq`,
    `timeDiscrete_energy_splitting`, `timeDiscrete_energy_eq`.
  - Subsection 4.2 (lines 465–479): `timeDiscrete_entropy_sub_eq`, `timeDiscrete_entropy_mono`,
    `timeDiscrete_entropy_mono_on_positivity`, `timeDiscrete_gonzalez_entropy_mono`.
-/

public section

namespace Papers.arxiv_2404_18432

open scoped Matrix Topology

/-! ### Flattened Velocity Coordinates and Particle Discrete Gradients -/

section ParticleDiscreteGradient

/-- Canonical linear equivalence flattening particle velocity arrays `Fin N → Fin d → ℝ`
into vectors `Fin (N * d) → ℝ` via `finProdFinEquiv`. -/
@[expose] def particleVelFlatEquiv (d N : ℕ) :
    (Fin N → Fin d → ℝ) ≃ₗ[ℝ] (Fin (N * d) → ℝ) where
  toFun V idx := V (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  invFun z γ m := z (finProdFinEquiv (γ, m))
  left_inv V := by
    ext γ m
    simp only [Equiv.symm_apply_apply]
  right_inv z := by
    ext idx
    simp only [Prod.mk.eta, Equiv.apply_symm_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem particleVelFlatEquiv_apply (d N : ℕ) (V : Fin N → Fin d → ℝ) (idx : Fin (N * d)) :
    particleVelFlatEquiv d N V idx =
      V (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := rfl

@[simp]
theorem particleVelFlatEquiv_symm_apply (d N : ℕ) (z : Fin (N * d) → ℝ) (γ : Fin N) (m : Fin d) :
    (particleVelFlatEquiv d N).symm z γ m = z (finProdFinEquiv (γ, m)) := rfl

/-- Continuity of `particleVelFlatEquiv d N`. -/
theorem continuous_particleVelFlatEquiv (d N : ℕ) :
    Continuous (particleVelFlatEquiv d N) := by
  rw [continuous_pi_iff]
  intro idx
  exact (continuous_apply (finProdFinEquiv.symm idx).2).comp
    (continuous_apply (finProdFinEquiv.symm idx).1)

/-- Continuity of `(particleVelFlatEquiv d N).symm`. -/
theorem continuous_particleVelFlatEquiv_symm (d N : ℕ) :
    Continuous (particleVelFlatEquiv d N).symm := by
  rw [continuous_pi_iff]
  intro γ
  rw [continuous_pi_iff]
  intro m
  exact continuous_apply (finProdFinEquiv (γ, m))

/-- Euclidean inner product invariance under `particleVelFlatEquiv d N`. -/
theorem dotProduct_particleVelFlatEquiv (d N : ℕ) (U V : Fin N → Fin d → ℝ) :
    dotProduct (particleVelFlatEquiv d N U) (particleVelFlatEquiv d N V) =
      ∑ γ : Fin N, dotProduct (U γ) (V γ) := by
  simp only [dotProduct, particleVelFlatEquiv_apply]
  rw [← Equiv.sum_comp finProdFinEquiv
    (fun idx : Fin (N * d) ↦ U (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 *
      V (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2),
    Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]

/-- A continuous map `\bar{\nabla} S : (Fin N → Fin d → ℝ) → (Fin N → Fin d → ℝ) →
Fin N → Fin d → ℝ` is a particle discrete gradient of `S` if it satisfies the direction-exactness
identity `\sum_\gamma (v'_\gamma - v_\gamma) \cdot \bar{\nabla}_\gamma S(v, v') = S(v') - S(v)`
and diagonal consistency `\bar{\nabla}_\gamma S(v, v) = \nabla_{v_\gamma} S(v)` (Eq. 58). -/
@[expose] def IsParticleDiscreteGradient {d N : ℕ} (S : (Fin N → Fin d → ℝ) → ℝ)
    (dgS : (Fin N → Fin d → ℝ) → (Fin N → Fin d → ℝ) → Fin N → Fin d → ℝ) : Prop :=
  Continuous (Function.uncurry dgS) ∧
    (∀ V V' : Fin N → Fin d → ℝ,
      ∑ γ : Fin N, dotProduct (V' γ - V γ) (dgS V V' γ) = S V' - S V) ∧
    (∀ (V : Fin N → Fin d → ℝ) (γ : Fin N),
      dgS V V γ = grad (fun u : Fin d → ℝ ↦ S (Function.update V γ u)) (V γ))

theorem isParticleDiscreteGradient_def {d N : ℕ} (S : (Fin N → Fin d → ℝ) → ℝ)
    (dgS : (Fin N → Fin d → ℝ) → (Fin N → Fin d → ℝ) → Fin N → Fin d → ℝ) :
    IsParticleDiscreteGradient S dgS =
      (Continuous (Function.uncurry dgS) ∧
        (∀ V V' : Fin N → Fin d → ℝ,
          ∑ γ : Fin N, dotProduct (V' γ - V γ) (dgS V V' γ) = S V' - S V) ∧
        (∀ (V : Fin N → Fin d → ℝ) (γ : Fin N),
          dgS V V γ = grad (fun u : Fin d → ℝ ↦ S (Function.update V γ u)) (V γ))) := rfl

@[simp, grind =]
theorem isParticleDiscreteGradient_iff {d N : ℕ} {S : (Fin N → Fin d → ℝ) → ℝ}
    {dgS : (Fin N → Fin d → ℝ) → (Fin N → Fin d → ℝ) → Fin N → Fin d → ℝ} :
    IsParticleDiscreteGradient S dgS ↔
      Continuous (Function.uncurry dgS) ∧
        (∀ V V' : Fin N → Fin d → ℝ,
          ∑ γ : Fin N, dotProduct (V' γ - V γ) (dgS V V' γ) = S V' - S V) ∧
        (∀ (V : Fin N → Fin d → ℝ) (γ : Fin N),
          dgS V V γ = grad (fun u : Fin d → ℝ ↦ S (Function.update V γ u)) (V γ)) :=
  Iff.rfl

/-- Local-domain particle discrete gradient on a velocity domain `U ⊆ (Fin N → Fin d → ℝ)`:
`dgS` is continuous on `U ×ˢ U`, satisfies direction-exactness on `U ×ˢ U`, and satisfies
diagonal consistency on `U` (Eq. 58). -/
@[expose] def IsParticleDiscreteGradientOn {d N : ℕ} (S : (Fin N → Fin d → ℝ) → ℝ)
    (dgS : (Fin N → Fin d → ℝ) → (Fin N → Fin d → ℝ) → Fin N → Fin d → ℝ)
    (U : Set (Fin N → Fin d → ℝ)) : Prop :=
  ContinuousOn (Function.uncurry dgS) (U ×ˢ U) ∧
    (∀ V ∈ U, ∀ V' ∈ U,
      ∑ γ : Fin N, dotProduct (V' γ - V γ) (dgS V V' γ) = S V' - S V) ∧
    (∀ V ∈ U, ∀ γ : Fin N,
      dgS V V γ = grad (fun u : Fin d → ℝ ↦ S (Function.update V γ u)) (V γ))

theorem isParticleDiscreteGradientOn_def {d N : ℕ} (S : (Fin N → Fin d → ℝ) → ℝ)
    (dgS : (Fin N → Fin d → ℝ) → (Fin N → Fin d → ℝ) → Fin N → Fin d → ℝ)
    (U : Set (Fin N → Fin d → ℝ)) :
    IsParticleDiscreteGradientOn S dgS U =
      (ContinuousOn (Function.uncurry dgS) (U ×ˢ U) ∧
        (∀ V ∈ U, ∀ V' ∈ U,
          ∑ γ : Fin N, dotProduct (V' γ - V γ) (dgS V V' γ) = S V' - S V) ∧
        (∀ V ∈ U, ∀ γ : Fin N,
          dgS V V γ = grad (fun u : Fin d → ℝ ↦ S (Function.update V γ u)) (V γ))) := rfl

/-- Any global particle discrete gradient restricts to a local-domain particle discrete gradient
on every velocity domain `U`. -/
theorem IsParticleDiscreteGradient.on {d N : ℕ} {S : (Fin N → Fin d → ℝ) → ℝ}
    {dgS : (Fin N → Fin d → ℝ) → (Fin N → Fin d → ℝ) → Fin N → Fin d → ℝ}
    (hdg : IsParticleDiscreteGradient S dgS) (U : Set (Fin N → Fin d → ℝ)) :
    IsParticleDiscreteGradientOn S dgS U :=
  ⟨hdg.1.continuousOn, fun V _ V' _ ↦ hdg.2.1 V V', fun V _ γ ↦ hdg.2.2 V γ⟩

/-- Open positivity domain `{V | ∀ i, 0 < projectedBasisCoeff φ w V i}` on which all projected
basis coefficients are strictly positive and `discreteEntropy φ w` is differentiable. -/
@[expose] def projectedPositivityDomain {d M N : ℕ} (φ : Fin M → (Fin d → ℝ) → ℝ)
    (w : Fin N → ℝ) : Set (Fin N → Fin d → ℝ) :=
  {V | ∀ i : Fin M, 0 < projectedBasisCoeff φ w V i}

theorem mem_projectedPositivityDomain {d M N : ℕ} {φ : Fin M → (Fin d → ℝ) → ℝ}
    {w : Fin N → ℝ} {V : Fin N → Fin d → ℝ} :
    V ∈ projectedPositivityDomain φ w ↔ ∀ i : Fin M, 0 < projectedBasisCoeff φ w V i := Iff.rfl

/-- When the basis functions `φ` are continuous, `projectedPositivityDomain φ w` is an open subset
of particle velocity space. -/
theorem isOpen_projectedPositivityDomain {d M N : ℕ} {φ : Fin M → (Fin d → ℝ) → ℝ}
    (w : Fin N → ℝ) (hφ : ∀ k, Continuous (φ k)) :
    IsOpen (projectedPositivityDomain φ w) := by
  have heq : projectedPositivityDomain φ w =
      ⋂ i : Fin M, {V : Fin N → Fin d → ℝ | 0 < projectedBasisCoeff φ w V i} := by
    ext V
    simp [mem_projectedPositivityDomain]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_lt continuous_const (continuous_projectedBasisCoeff w hφ i)

/-- On `projectedPositivityDomain φ w`, `discreteEntropy φ w` is differentiable at every point
when the basis functions are `C^1`, compactly supported, and nonnegative. -/
theorem differentiableAt_discreteEntropy_of_mem_positivityDomain {d M N : ℕ}
    {φ : Fin M → (Fin d → ℝ) → ℝ} (w : Fin N → ℝ) {V : Fin N → Fin d → ℝ}
    (hφ_c1 : ∀ i, ContDiff ℝ 1 (φ i))
    (hφ_supp : ∀ i, HasCompactSupport (φ i))
    (hφ_nonneg : ∀ i v, 0 ≤ φ i v)
    (hV : V ∈ projectedPositivityDomain φ w) :
    DifferentiableAt ℝ (discreteEntropy φ w) V :=
  (hasFDerivAt_discreteEntropy w V hφ_c1 hφ_supp hφ_nonneg hV).differentiableAt

/-- On `projectedPositivityDomain φ w`, `discreteEntropy φ w` is differentiable everywhere on the
domain. -/
theorem differentiableOn_discreteEntropy_positivityDomain {d M N : ℕ}
    {φ : Fin M → (Fin d → ℝ) → ℝ} (w : Fin N → ℝ)
    (hφ_c1 : ∀ i, ContDiff ℝ 1 (φ i))
    (hφ_supp : ∀ i, HasCompactSupport (φ i))
    (hφ_nonneg : ∀ i v, 0 ≤ φ i v) :
    DifferentiableOn ℝ (discreteEntropy φ w) (projectedPositivityDomain φ w) :=
  fun _ hV ↦
    (differentiableAt_discreteEntropy_of_mem_positivityDomain w hφ_c1 hφ_supp hφ_nonneg
      hV).differentiableWithinAt

private lemma partialDeriv_flat_eq_update {d N : ℕ} {S : (Fin N → Fin d → ℝ) → ℝ}
    (hS : Differentiable ℝ S) (V : Fin N → Fin d → ℝ) (γ : Fin N) (m : Fin d) :
    partialDeriv (finProdFinEquiv (γ, m)) (S ∘ (particleVelFlatEquiv d N).symm)
        (particleVelFlatEquiv d N V) =
      partialDeriv m (fun u : Fin d → ℝ ↦ S (Function.update V γ u)) (V γ) := by
  let eFlat : (Fin N → Fin d → ℝ) →L[ℝ] (Fin (N * d) → ℝ) :=
    (particleVelFlatEquiv d N).toContinuousLinearEquiv.toContinuousLinearMap
  let eFlatSymm : (Fin (N * d) → ℝ) →L[ℝ] (Fin N → Fin d → ℝ) :=
    (particleVelFlatEquiv d N).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let ins : (Fin d → ℝ) →L[ℝ] (Fin N → Fin d → ℝ) :=
    ContinuousLinearMap.pi
      (Pi.single (M := fun _ : Fin N ↦ (Fin d → ℝ) →L[ℝ] Fin d → ℝ) γ
        (ContinuousLinearMap.id ℝ (Fin d → ℝ)))
  have hphi : HasFDerivAt (fun u : Fin d → ℝ ↦ particleVelFlatEquiv d N (Function.update V γ u))
      (eFlat.comp ins) (V γ) := by
    have heF : HasFDerivAt eFlat eFlat (Function.update V γ (V γ)) := eFlat.hasFDerivAt
    have h1 := heF.comp (V γ) (hasFDerivAt_update (𝕜 := ℝ) V (V γ))
    exact h1
  have hS_flat : HasFDerivAt (S ∘ (particleVelFlatEquiv d N).symm)
      ((fderiv ℝ S (eFlatSymm (particleVelFlatEquiv d N V))).comp eFlatSymm)
      (particleVelFlatEquiv d N V) :=
    (hS _).hasFDerivAt.comp (particleVelFlatEquiv d N V) eFlatSymm.hasFDerivAt
  have hcomp : HasFDerivAt (fun u : Fin d → ℝ ↦ S (Function.update V γ u))
      (((fderiv ℝ S (eFlatSymm (particleVelFlatEquiv d N V))).comp eFlatSymm).comp (eFlat.comp ins))
      (V γ) := by
    have hS_flat' : HasFDerivAt (S ∘ (particleVelFlatEquiv d N).symm)
        ((fderiv ℝ S (eFlatSymm (particleVelFlatEquiv d N V))).comp eFlatSymm)
        (particleVelFlatEquiv d N (Function.update V γ (V γ))) := by
      rwa [Function.update_eq_self]
    simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using hS_flat'.comp (V γ) hphi
  rw [partialDeriv_apply, partialDeriv_apply, hS_flat.fderiv, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  congr 1
  ext η k
  simp only [eFlatSymm, eFlat, ins, ContinuousLinearMap.coe_pi', Pi.single_apply]
  by_cases hη : η = γ
  · subst hη
    by_cases hkm : k = m <;> simp [hkm, Prod.mk.injEq]
  · simp [hη]

/-- Equivalence between `IsParticleDiscreteGradient` on `Fin N → Fin d → ℝ` and
`NumericalAnalysis.IsDiscreteGradient` on the flattened Euclidean space `Fin (N * d) → ℝ`
for a differentiable function `S`. -/
theorem isParticleDiscreteGradient_iff_flat {d N : ℕ} {S : (Fin N → Fin d → ℝ) → ℝ}
    (hS : Differentiable ℝ S)
    (dgS : (Fin N → Fin d → ℝ) → (Fin N → Fin d → ℝ) → Fin N → Fin d → ℝ) :
    IsParticleDiscreteGradient S dgS ↔
      NumericalAnalysis.IsDiscreteGradient (S ∘ (particleVelFlatEquiv d N).symm)
        (fun x x' ↦ particleVelFlatEquiv d N
          (dgS ((particleVelFlatEquiv d N).symm x) ((particleVelFlatEquiv d N).symm x'))) := by
  rw [isParticleDiscreteGradient_iff, NumericalAnalysis.isDiscreteGradient_iff]
  refine and_congr ?_ (and_congr ?_ ?_)
  · constructor
    · intro hcont
      have hpair : Continuous (fun p : (Fin (N * d) → ℝ) × (Fin (N * d) → ℝ) ↦
          ((particleVelFlatEquiv d N).symm p.1, (particleVelFlatEquiv d N).symm p.2)) :=
        ((continuous_particleVelFlatEquiv_symm d N).comp continuous_fst).prodMk
          ((continuous_particleVelFlatEquiv_symm d N).comp continuous_snd)
      exact (continuous_particleVelFlatEquiv d N).comp (hcont.comp hpair)
    · intro hcont
      have hpair : Continuous (fun p : (Fin N → Fin d → ℝ) × (Fin N → Fin d → ℝ) ↦
          (particleVelFlatEquiv d N p.1, particleVelFlatEquiv d N p.2)) :=
        ((continuous_particleVelFlatEquiv d N).comp continuous_fst).prodMk
          ((continuous_particleVelFlatEquiv d N).comp continuous_snd)
      have heq : Function.uncurry dgS =
          (particleVelFlatEquiv d N).symm ∘ (Function.uncurry fun x x' ↦
            particleVelFlatEquiv d N
              (dgS ((particleVelFlatEquiv d N).symm x) ((particleVelFlatEquiv d N).symm x'))) ∘
            fun p : (Fin N → Fin d → ℝ) × (Fin N → Fin d → ℝ) ↦
              (particleVelFlatEquiv d N p.1, particleVelFlatEquiv d N p.2) := by
        ext ⟨V, V'⟩ γ m
        simp only [Function.comp_apply, Function.uncurry_apply_pair,
          LinearEquiv.symm_apply_apply]
      rw [heq]
      exact (continuous_particleVelFlatEquiv_symm d N).comp (hcont.comp hpair)
  · constructor
    · intro hmv x x'
      have hsub : x' - x =
          particleVelFlatEquiv d N
            ((particleVelFlatEquiv d N).symm x' - (particleVelFlatEquiv d N).symm x) := by
        rw [map_sub, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      rw [hsub, dotProduct_particleVelFlatEquiv]
      have hsum : (∑ γ : Fin N, dotProduct
          (((particleVelFlatEquiv d N).symm x' - (particleVelFlatEquiv d N).symm x) γ)
          (dgS ((particleVelFlatEquiv d N).symm x) ((particleVelFlatEquiv d N).symm x') γ)) =
          ∑ γ : Fin N, dotProduct
            (dgS ((particleVelFlatEquiv d N).symm x) ((particleVelFlatEquiv d N).symm x') γ)
            (((particleVelFlatEquiv d N).symm x' - (particleVelFlatEquiv d N).symm x) γ) :=
        Finset.sum_congr rfl fun γ _ ↦ dotProduct_comm _ _
      rw [← hsum]
      exact hmv ((particleVelFlatEquiv d N).symm x) ((particleVelFlatEquiv d N).symm x')
    · intro hmv V V'
      have h := hmv (particleVelFlatEquiv d N V) (particleVelFlatEquiv d N V')
      simp only [LinearEquiv.symm_apply_apply, Function.comp_apply] at h
      have hsub : particleVelFlatEquiv d N V' - particleVelFlatEquiv d N V =
          particleVelFlatEquiv d N (V' - V) := (map_sub _ V' V).symm
      rw [hsub, dotProduct_particleVelFlatEquiv] at h
      calc ∑ γ : Fin N, dotProduct (V' γ - V γ) (dgS V V' γ)
          = ∑ γ : Fin N, dotProduct (dgS V V' γ) (V' γ - V γ) :=
            Finset.sum_congr rfl fun γ _ ↦ dotProduct_comm _ _
        _ = S V' - S V := h
  · constructor
    · intro hdiag x
      ext idx
      obtain ⟨⟨γ, m⟩, rfl⟩ := finProdFinEquiv.surjective idx
      simp only [particleVelFlatEquiv_apply, Equiv.symm_apply_apply]
      rw [hdiag ((particleVelFlatEquiv d N).symm x) γ, grad_apply,
        ← partialDeriv_flat_eq_update hS]
      simp only [LinearEquiv.apply_symm_apply]
      rfl
    · intro hdiag V γ
      ext m
      have h := congrFun (hdiag (particleVelFlatEquiv d N V)) (finProdFinEquiv (γ, m))
      simp only [particleVelFlatEquiv_apply, Equiv.symm_apply_apply,
        LinearEquiv.symm_apply_apply] at h
      rw [grad_apply, ← partialDeriv_flat_eq_update hS]
      exact h

/-- Gonzalez midpoint discrete gradient on particle velocity space `Fin N → Fin d → ℝ`
(`NumericalAnalysis.midpointDiscreteGradient` transported via `particleVelFlatEquiv d N`). -/
@[expose] noncomputable def gonzalezParticleDiscreteGradient {d N : ℕ}
    (S : (Fin N → Fin d → ℝ) → ℝ) (V V' : Fin N → Fin d → ℝ) : Fin N → Fin d → ℝ :=
  (particleVelFlatEquiv d N).symm
    (NumericalAnalysis.midpointDiscreteGradient (S ∘ (particleVelFlatEquiv d N).symm)
      (particleVelFlatEquiv d N V) (particleVelFlatEquiv d N V'))

theorem gonzalezParticleDiscreteGradient_def {d N : ℕ} (S : (Fin N → Fin d → ℝ) → ℝ)
    (V V' : Fin N → Fin d → ℝ) :
    gonzalezParticleDiscreteGradient S V V' =
      (particleVelFlatEquiv d N).symm
        (NumericalAnalysis.midpointDiscreteGradient (S ∘ (particleVelFlatEquiv d N).symm)
          (particleVelFlatEquiv d N V) (particleVelFlatEquiv d N V')) := rfl

/-- Exact discrete mean-value identity for `gonzalezParticleDiscreteGradient`. -/
theorem dotProduct_gonzalezParticleDiscreteGradient_sub {d N : ℕ}
    (S : (Fin N → Fin d → ℝ) → ℝ) (V V' : Fin N → Fin d → ℝ) :
    ∑ γ : Fin N, dotProduct (V' γ - V γ) (gonzalezParticleDiscreteGradient S V V' γ) =
      S V' - S V := by
  have h := NumericalAnalysis.dotProduct_midpointDiscreteGradient_sub
    (S ∘ (particleVelFlatEquiv d N).symm)
    (particleVelFlatEquiv d N V) (particleVelFlatEquiv d N V')
  have hsub : particleVelFlatEquiv d N V' - particleVelFlatEquiv d N V =
      particleVelFlatEquiv d N (V' - V) := (map_sub _ V' V).symm
  rw [hsub] at h
  have hflat : NumericalAnalysis.midpointDiscreteGradient
      (S ∘ (particleVelFlatEquiv d N).symm)
      (particleVelFlatEquiv d N V) (particleVelFlatEquiv d N V') =
      particleVelFlatEquiv d N (gonzalezParticleDiscreteGradient S V V') := by
    rw [gonzalezParticleDiscreteGradient_def, LinearEquiv.apply_symm_apply]
  rw [hflat, dotProduct_particleVelFlatEquiv] at h
  simp only [Function.comp_apply, LinearEquiv.symm_apply_apply, Pi.sub_apply] at h
  calc ∑ γ : Fin N, dotProduct (V' γ - V γ) (gonzalezParticleDiscreteGradient S V V' γ)
      = ∑ γ : Fin N, dotProduct (gonzalezParticleDiscreteGradient S V V' γ) (V' γ - V γ) :=
        Finset.sum_congr rfl fun γ _ ↦ dotProduct_comm _ _
    _ = S V' - S V := h

/-- Gonzalez's midpoint construction `gonzalezParticleDiscreteGradient S` is a particle discrete
gradient for every `C^1` function `S : (Fin N → Fin d → ℝ) → ℝ`. -/
theorem isParticleDiscreteGradient_gonzalez {d N : ℕ} {S : (Fin N → Fin d → ℝ) → ℝ}
    (hS : ContDiff ℝ 1 S) :
    IsParticleDiscreteGradient S (gonzalezParticleDiscreteGradient S) := by
  rw [isParticleDiscreteGradient_iff_flat (hS.differentiable one_ne_zero)]
  have hS_flat : ContDiff ℝ 1 (S ∘ (particleVelFlatEquiv d N).symm) :=
    hS.comp (particleVelFlatEquiv d N).symm.toContinuousLinearEquiv.contDiff
  have hdg := NumericalAnalysis.isDiscreteGradient_midpointDiscreteGradient hS_flat
  have heq : (fun x x' : Fin (N * d) → ℝ ↦
      particleVelFlatEquiv d N
        (gonzalezParticleDiscreteGradient S
          ((particleVelFlatEquiv d N).symm x) ((particleVelFlatEquiv d N).symm x'))) =
      NumericalAnalysis.midpointDiscreteGradient (S ∘ (particleVelFlatEquiv d N).symm) := by
    ext x x' idx
    simp only [gonzalezParticleDiscreteGradient_def, LinearEquiv.apply_symm_apply]
  rwa [heq]

end ParticleDiscreteGradient

/-! ### Midpoint Collision Operator and Discrete-Gradient Time-Stepping Scheme -/

section TimeDiscreteLandau

/-- Midpoint collision operator block
`\tilde{\mathbb{G}}_{\gamma\sigma}(v_n, v_{n+1}) = \mathbb{G}_{\gamma\sigma}((v_n + v_{n+1})/2)`
(Eq. 62). -/
@[expose] noncomputable def midpointBlockG {d N : ℕ} (w : Fin N → ℝ) (V V' : Fin N → Fin d → ℝ)
    (γ σ : Fin N) : Matrix (Fin d) (Fin d) ℝ :=
  semiDiscreteBlockG w ((2⁻¹ : ℝ) • (V + V')) γ σ

theorem midpointBlockG_def {d N : ℕ} (w : Fin N → ℝ) (V V' : Fin N → Fin d → ℝ)
    (γ σ : Fin N) :
    midpointBlockG w V V' γ σ = semiDiscreteBlockG w ((2⁻¹ : ℝ) • (V + V')) γ σ := rfl

theorem midpointBlockG_apply {d N : ℕ} (w : Fin N → ℝ) (V V' : Fin N → Fin d → ℝ)
    (γ σ : Fin N) (i j : Fin d) :
    midpointBlockG w V V' γ σ i j = semiDiscreteBlockG w ((2⁻¹ : ℝ) • (V + V')) γ σ i j := rfl

/-- Diagonal consistency `\tilde{\mathbb{G}}(v, v) = \mathbb{G}(v)` (line 377). -/
@[simp]
theorem midpointBlockG_diag {d N : ℕ} (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ) (γ σ : Fin N) :
    midpointBlockG w V V γ σ = semiDiscreteBlockG w V γ σ := by
  have hmid : (2⁻¹ : ℝ) • (V + V) = V := by
    rw [← two_smul ℝ V, smul_smul]; norm_num
  rw [midpointBlockG_def, hmid]

private lemma continuousAt_landauTensor_apply {d : ℕ} {w₀ : Fin d → ℝ} (hw₀ : w₀ ≠ 0)
    (i j : Fin d) :
    ContinuousAt (fun w : Fin d → ℝ ↦ landauTensor w i j) w₀ := by
  let n2 : (Fin d → ℝ) → ℝ := fun w ↦ ∑ k : Fin d, w k * w k
  have hn2_cont : Continuous n2 := by fun_prop
  have hn2_ne : n2 w₀ ≠ 0 := fun h0 ↦ by
    have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin d)), 0 ≤ w₀ k ^ 2 := fun k _ ↦ sq_nonneg _
    have hsum0 : (∑ k : Fin d, w₀ k ^ 2) = 0 := by simpa [n2, sq] using h0
    exact hw₀ (funext fun k ↦ sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 k (Finset.mem_univ k)))
  have hsqrt_ne : Real.sqrt (n2 w₀) ^ 3 ≠ 0 :=
    pow_ne_zero 3 (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne
      (Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _) (Ne.symm hn2_ne)))
  have hpref : ContinuousAt (fun w ↦ 1 / Real.sqrt (n2 w) ^ 3) w₀ :=
    continuousAt_const.div (hn2_cont.continuousAt.sqrt.pow 3) hsqrt_ne
  have hratio : ContinuousAt (fun w ↦ w i * w j / n2 w) w₀ :=
    ((continuous_apply i).continuousAt.mul (continuous_apply j).continuousAt).div
      hn2_cont.continuousAt hn2_ne
  have heq : (fun w : Fin d → ℝ ↦ landauTensor w i j) =
      fun w ↦ (1 / Real.sqrt (n2 w) ^ 3) *
        ((if i = j then (1 : ℝ) else 0) - w i * w j / n2 w) := by
    ext w
    simp [landauTensor_apply, n2, dotProduct]
  rw [heq]
  exact hpref.mul (continuousAt_const.sub hratio)

/-- Continuity of `U ↦ semiDiscreteBlockG w U γ σ` at every collisionless velocity
configuration `V ∈ collisionlessVelDomain d N`. -/
theorem continuousAt_semiDiscreteBlockG {d N : ℕ} (w : Fin N → ℝ)
    {V : Fin N → Fin d → ℝ} (hV : V ∈ collisionlessVelDomain d N) (γ σ : Fin N) :
    ContinuousAt (fun U ↦ semiDiscreteBlockG w U γ σ) V := by
  change ContinuousAt (fun (U : Fin N → Fin d → ℝ) (i : Fin d) ↦ semiDiscreteBlockG w U γ σ i) V
  rw [continuousAt_pi]
  intro i
  change ContinuousAt
    (fun (U : Fin N → Fin d → ℝ) (j : Fin d) ↦ semiDiscreteBlockG w U γ σ i j) V
  rw [continuousAt_pi]
  intro j
  by_cases hγσ : γ = σ
  · subst hγσ
    have heq : (fun U : Fin N → Fin d → ℝ ↦ semiDiscreteBlockG w U γ γ i j) =
        fun U ↦ -(∑ β ∈ Finset.univ.erase γ, (w β / w γ) * landauTensor (U γ - U β) i j) := by
      ext U
      simp [semiDiscreteBlockG_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [heq]
    have hsum : ∀ s : Finset (Fin N),
        (∀ β ∈ s, ContinuousAt (fun U : Fin N → Fin d → ℝ ↦
          (w β / w γ) * landauTensor (U γ - U β) i j) V) →
        ContinuousAt (fun U ↦ ∑ β ∈ s, (w β / w γ) * landauTensor (U γ - U β) i j) V := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp [continuousAt_const]
      | insert a s ha ih =>
        have heq_s : (fun U : Fin N → Fin d → ℝ ↦
            ∑ β ∈ insert a s, (w β / w γ) * landauTensor (U γ - U β) i j) =
            fun U ↦ (w a / w γ) * landauTensor (U γ - U a) i j +
              ∑ β ∈ s, (w β / w γ) * landauTensor (U γ - U β) i j := by
          ext U
          exact Finset.sum_insert ha
        rw [heq_s]
        exact (hs a (Finset.mem_insert_self a s)).add
          (ih fun b hb ↦ hs b (Finset.mem_insert_of_mem hb))
    refine ContinuousAt.neg (hsum _ fun β hβ ↦ ?_)
    have hne : V γ - V β ≠ 0 := sub_ne_zero.mpr (hV γ β (Finset.ne_of_mem_erase hβ).symm)
    have hdiff : Continuous (fun U : Fin N → Fin d → ℝ ↦ U γ - U β) :=
      (continuous_apply γ).sub (continuous_apply β)
    exact continuousAt_const.mul
      ((continuousAt_landauTensor_apply hne i j).comp_of_eq hdiff.continuousAt rfl)
  · have heq : (fun U : Fin N → Fin d → ℝ ↦ semiDiscreteBlockG w U γ σ i j) =
        fun U ↦ landauTensor (U γ - U σ) i j := by
      ext U
      simp [semiDiscreteBlockG_apply, hγσ]
    rw [heq]
    have hne : V γ - V σ ≠ 0 := sub_ne_zero.mpr (hV γ σ hγσ)
    have hdiff : Continuous (fun U : Fin N → Fin d → ℝ ↦ U γ - U σ) :=
      (continuous_apply γ).sub (continuous_apply σ)
    exact (continuousAt_landauTensor_apply hne i j).comp_of_eq hdiff.continuousAt rfl

/-- Continuity limit `\tilde{\mathbb{G}}_{\gamma\sigma}(v_n, v_{n+1}) \to
\mathbb{G}_{\gamma\sigma}(v_n)` as `v_{n+1} \to v_n` on `collisionlessVelDomain d N`
(`body.tex:377`). -/
theorem midpointBlockG_tendsto {d N : ℕ} (w : Fin N → ℝ)
    {V : Fin N → Fin d → ℝ} (hV : V ∈ collisionlessVelDomain d N) (γ σ : Fin N) :
    Filter.Tendsto (fun V' ↦ midpointBlockG w V V' γ σ) (𝓝 V)
      (𝓝 (semiDiscreteBlockG w V γ σ)) := by
  have hmid_cont : Continuous (fun V' : Fin N → Fin d → ℝ ↦ (2⁻¹ : ℝ) • (V + V')) := by
    fun_prop
  have hmid_val : (2⁻¹ : ℝ) • (V + V) = V := by
    ext α m
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  have hcomp : ContinuousAt (fun V' ↦ midpointBlockG w V V' γ σ) V :=
    (continuousAt_semiDiscreteBlockG w hV γ σ).comp_of_eq hmid_cont.continuousAt hmid_val
  simpa [midpointBlockG_diag] using hcomp.tendsto

/-- Block symmetry `\tilde{\mathbb{G}}_{\gamma\sigma}^T = \tilde{\mathbb{G}}_{\sigma\gamma}`. -/
theorem midpointBlockG_transpose {d N : ℕ} (w : Fin N → ℝ) (V V' : Fin N → Fin d → ℝ)
    (γ σ : Fin N) :
    (midpointBlockG w V V' γ σ).transpose = midpointBlockG w V V' σ γ :=
  semiDiscreteBlockG_transpose w ((2⁻¹ : ℝ) • (V + V')) γ σ

/-- Negative semi-definiteness of `\tilde{\mathbb{G}}(v_n, v_{n+1})` for positive weights
`w > 0`. -/
theorem midpointBlockG_quadForm_nonpos {d N : ℕ} {w : Fin N → ℝ} (hw : ∀ γ, 0 < w γ)
    (V V' p : Fin N → Fin d → ℝ) :
    (∑ γ : Fin N, ∑ σ : Fin N,
      dotProduct (p γ) ((midpointBlockG w V V' γ σ).mulVec (p σ))) ≤ 0 :=
  semiDiscreteG_quadForm_nonpos hw ((2⁻¹ : ℝ) • (V + V')) p

/-- Discrete-gradient time-stepping update rule (Eq. 61):
`v_\gamma^{n+1} - v_\gamma^n = \Delta t \sum_\sigma \tilde{\mathbb{G}}_{\gamma\sigma}(v_n, v_{n+1})
\bar{\nabla}_\sigma S_h(v_n, v_{n+1})`. -/
@[expose] def IsDiscreteLandauStep {d N : ℕ} (w : Fin N → ℝ) (dt : ℝ)
    (dgS : (Fin N → Fin d → ℝ) → (Fin N → Fin d → ℝ) → Fin N → Fin d → ℝ)
    (V V' : Fin N → Fin d → ℝ) : Prop :=
  ∀ γ : Fin N,
    V' γ - V γ = dt • ∑ σ : Fin N, (midpointBlockG w V V' γ σ).mulVec (dgS V V' σ)

theorem isDiscreteLandauStep_def {d N : ℕ} (w : Fin N → ℝ) (dt : ℝ)
    (dgS : (Fin N → Fin d → ℝ) → (Fin N → Fin d → ℝ) → Fin N → Fin d → ℝ)
    (V V' : Fin N → Fin d → ℝ) :
    IsDiscreteLandauStep w dt dgS V V' =
      (∀ γ : Fin N,
        V' γ - V γ = dt • ∑ σ : Fin N, (midpointBlockG w V V' γ σ).mulVec (dgS V V' σ)) := rfl

/-- Divided-difference form `(v_\gamma^{n+1} - v_\gamma^n)/\Delta t = \sum_\sigma
\tilde{\mathbb{G}}_{\gamma\sigma}(v_n, v_{n+1}) \bar{\nabla}_\sigma S_h(v_n, v_{n+1})`
for `dt ≠ 0` (Eq. 61). -/
theorem isDiscreteLandauStep_iff_div {d N : ℕ} (w : Fin N → ℝ) {dt : ℝ} (hdt : dt ≠ 0)
    (dgS : (Fin N → Fin d → ℝ) → (Fin N → Fin d → ℝ) → Fin N → Fin d → ℝ)
    (V V' : Fin N → Fin d → ℝ) :
    IsDiscreteLandauStep w dt dgS V V' ↔
      ∀ γ : Fin N,
        dt⁻¹ • (V' γ - V γ) = ∑ σ : Fin N, (midpointBlockG w V V' γ σ).mulVec (dgS V V' σ) := by
  rw [isDiscreteLandauStep_def]
  refine forall_congr' fun γ ↦ ?_
  constructor
  · intro h; rw [h, smul_smul, inv_mul_cancel₀ hdt, one_smul]
  · intro h; rw [← h, smul_smul, mul_inv_cancel₀ hdt, one_smul]

/-- Total particle mass `M_h(V) = \sum_\alpha w_\alpha` viewed as a state observable on particle
velocities `V`. -/
@[expose] def discreteStateMass {d N : ℕ} (w : Fin N → ℝ) (_V : Fin N → Fin d → ℝ) : ℝ :=
  discreteMass w

@[simp]
theorem discreteStateMass_def {d N : ℕ} (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ) :
    discreteStateMass w V = discreteMass w := rfl

/-- Exact conservation of total particle mass (`\Delta M = 0`) across a discrete velocity step
`(V, V')`. -/
theorem timeDiscrete_mass_eq {d N : ℕ} (w : Fin N → ℝ) {dt : ℝ}
    {dgS : (Fin N → Fin d → ℝ) → (Fin N → Fin d → ℝ) → Fin N → Fin d → ℝ}
    {V V' : Fin N → Fin d → ℝ} (_hstep : IsDiscreteLandauStep w dt dgS V V') :
    discreteStateMass w V' = discreteStateMass w V := rfl

/-- Exact conservation of total particle momentum (`\Delta P = 0`, Subsection 4.1) across any
discrete-gradient step when `w_\gamma ≠ 0`. -/
theorem timeDiscrete_momentum_eq {d N : ℕ} {w : Fin N → ℝ} (hw : ∀ γ, w γ ≠ 0)
    {dt : ℝ} {dgS : (Fin N → Fin d → ℝ) → (Fin N → Fin d → ℝ) → Fin N → Fin d → ℝ}
    {V V' : Fin N → Fin d → ℝ}
    (hstep : IsDiscreteLandauStep w dt dgS V V') :
    discreteMomentum w V' = discreteMomentum w V := by
  apply sub_eq_zero.mp
  calc discreteMomentum w V' - discreteMomentum w V
      = ∑ γ : Fin N, w γ • (V' γ - V γ) := by
        simp only [discreteMomentum_def, ← Finset.sum_sub_distrib, smul_sub]
    _ = ∑ γ : Fin N, w γ • (dt • ∑ σ : Fin N, (midpointBlockG w V V' γ σ).mulVec (dgS V V' σ)) :=
        Finset.sum_congr rfl fun γ _ ↦ by rw [hstep γ]
    _ = dt • ∑ γ : Fin N, w γ • ∑ σ : Fin N,
          (semiDiscreteBlockG w ((2⁻¹ : ℝ) • (V + V')) γ σ).mulVec (dgS V V' σ) := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun γ _ ↦ smul_comm (w γ) dt _
    _ = 0 := by
        rw [semiDiscrete_blockG_momentum_rate_eq_zero hw ((2⁻¹ : ℝ) • (V + V')) (dgS V V'),
          smul_zero]

/-- Exact quadratic energy splitting identity (Eqs. 65–67):
`\Delta E = \Delta t \sum_\gamma w_\gamma \frac{v_\gamma^n + v_\gamma^{n+1}}{2} \cdot
\sum_\sigma \tilde{\mathbb{G}}_{\gamma\sigma}(v_n, v_{n+1})
\bar{\nabla}_\sigma S_h(v_n, v_{n+1})`. -/
theorem timeDiscrete_energy_splitting {d N : ℕ} (w : Fin N → ℝ) (dt : ℝ)
    (dgS : (Fin N → Fin d → ℝ) → (Fin N → Fin d → ℝ) → Fin N → Fin d → ℝ)
    {V V' : Fin N → Fin d → ℝ}
    (hstep : IsDiscreteLandauStep w dt dgS V V') :
    discreteKineticEnergy w V' - discreteKineticEnergy w V =
      dt * ∑ γ : Fin N, w γ *
        dotProduct ((2⁻¹ : ℝ) • (V γ + V' γ))
          (∑ σ : Fin N, (midpointBlockG w V V' γ σ).mulVec (dgS V V' σ)) := by
  have hterm : ∀ γ : Fin N,
      (2⁻¹ : ℝ) * (w γ * dotProduct (V' γ) (V' γ) - w γ * dotProduct (V γ) (V γ)) =
        dt * (w γ * dotProduct ((2⁻¹ : ℝ) • (V γ + V' γ))
          (∑ σ : Fin N, (midpointBlockG w V V' γ σ).mulVec (dgS V V' σ))) := by
    intro γ
    have hdiff : dotProduct (V' γ) (V' γ) - dotProduct (V γ) (V γ) =
        dotProduct (V γ + V' γ) (V' γ - V γ) := by
      rw [add_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (V' γ) (V γ)]
      ring
    rw [← mul_sub, hdiff, hstep γ, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  calc discreteKineticEnergy w V' - discreteKineticEnergy w V
      = (2⁻¹ : ℝ) * ∑ γ : Fin N,
          (w γ * dotProduct (V' γ) (V' γ) - w γ * dotProduct (V γ) (V γ)) := by
        simp only [discreteKineticEnergy_apply, ← mul_sub, ← Finset.sum_sub_distrib]
    _ = ∑ γ : Fin N,
          (2⁻¹ : ℝ) * (w γ * dotProduct (V' γ) (V' γ) - w γ * dotProduct (V γ) (V γ)) := by
        rw [Finset.mul_sum]
    _ = ∑ γ : Fin N, dt * (w γ * dotProduct ((2⁻¹ : ℝ) • (V γ + V' γ))
          (∑ σ : Fin N, (midpointBlockG w V V' γ σ).mulVec (dgS V V' σ))) :=
        Finset.sum_congr rfl fun γ _ ↦ hterm γ
    _ = dt * ∑ γ : Fin N, w γ *
          dotProduct ((2⁻¹ : ℝ) • (V γ + V' γ))
            (∑ σ : Fin N, (midpointBlockG w V V' γ σ).mulVec (dgS V V' σ)) := by
        rw [Finset.mul_sum]

/-- Exact conservation of total particle kinetic energy (`\Delta E = 0`, Subsection 4.1) across
any discrete-gradient step when `w_\gamma ≠ 0`. -/
theorem timeDiscrete_energy_eq {d N : ℕ} {w : Fin N → ℝ} (hw : ∀ γ, w γ ≠ 0)
    {dt : ℝ} {dgS : (Fin N → Fin d → ℝ) → (Fin N → Fin d → ℝ) → Fin N → Fin d → ℝ}
    {V V' : Fin N → Fin d → ℝ}
    (hstep : IsDiscreteLandauStep w dt dgS V V') :
    discreteKineticEnergy w V' = discreteKineticEnergy w V := by
  apply sub_eq_zero.mp
  rw [timeDiscrete_energy_splitting w dt dgS hstep]
  have hmid : ∀ γ : Fin N, (2⁻¹ : ℝ) • (V γ + V' γ) = ((2⁻¹ : ℝ) • (V + V')) γ := fun _ ↦ rfl
  simp_rw [hmid, midpointBlockG_def]
  rw [semiDiscrete_blockG_energy_rate_eq_zero hw ((2⁻¹ : ℝ) • (V + V')) (dgS V V'), mul_zero]

/-- Discrete entropy increment identity from direction-exactness at a single step `(V, V')`. -/
theorem timeDiscrete_entropy_sub_eq_of_meanValue {d N : ℕ} {S : (Fin N → Fin d → ℝ) → ℝ}
    {dgS : (Fin N → Fin d → ℝ) → (Fin N → Fin d → ℝ) → Fin N → Fin d → ℝ}
    {w : Fin N → ℝ} {dt : ℝ} {V V' : Fin N → Fin d → ℝ}
    (hmv : ∑ γ : Fin N, dotProduct (V' γ - V γ) (dgS V V' γ) = S V' - S V)
    (hstep : IsDiscreteLandauStep w dt dgS V V') :
    S V' - S V =
      dt * ∑ σ : Fin N, ∑ γ : Fin N,
        dotProduct (dgS V V' σ) ((midpointBlockG w V V' σ γ).mulVec (dgS V V' γ)) := by
  rw [← hmv]
  have hterm : ∀ γ : Fin N,
      dotProduct (V' γ - V γ) (dgS V V' γ) =
        dt * ∑ σ : Fin N,
          dotProduct (dgS V V' σ) ((midpointBlockG w V V' σ γ).mulVec (dgS V V' γ)) := by
    intro γ
    rw [hstep γ, smul_dotProduct, smul_eq_mul, sum_dotProduct]
    congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      midpointBlockG_transpose, dotProduct_comm]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Discrete entropy increment identity (Subsection 4.2):
`S_h(v_{n+1}) - S_h(v_n) = \Delta t \sum_{\sigma,\gamma}
\bar{\nabla}_\sigma S_h(v_n, v_{n+1}) \cdot \tilde{\mathbb{G}}_{\sigma\gamma}(v_n, v_{n+1})
\bar{\nabla}_\gamma S_h(v_n, v_{n+1})`. -/
theorem timeDiscrete_entropy_sub_eq {d N : ℕ} {S : (Fin N → Fin d → ℝ) → ℝ}
    {dgS : (Fin N → Fin d → ℝ) → (Fin N → Fin d → ℝ) → Fin N → Fin d → ℝ}
    (hdg : IsParticleDiscreteGradient S dgS)
    {w : Fin N → ℝ} {dt : ℝ} {V V' : Fin N → Fin d → ℝ}
    (hstep : IsDiscreteLandauStep w dt dgS V V') :
    S V' - S V =
      dt * ∑ σ : Fin N, ∑ γ : Fin N,
        dotProduct (dgS V V' σ) ((midpointBlockG w V V' σ γ).mulVec (dgS V V' γ)) :=
  timeDiscrete_entropy_sub_eq_of_meanValue (hdg.2.1 V V') hstep

/-- Local-domain discrete entropy increment identity on a velocity domain `U`. -/
theorem timeDiscrete_entropy_sub_eq_on {d N : ℕ} {S : (Fin N → Fin d → ℝ) → ℝ}
    {dgS : (Fin N → Fin d → ℝ) → (Fin N → Fin d → ℝ) → Fin N → Fin d → ℝ}
    {U : Set (Fin N → Fin d → ℝ)} (hdg : IsParticleDiscreteGradientOn S dgS U)
    {w : Fin N → ℝ} {dt : ℝ} {V V' : Fin N → Fin d → ℝ}
    (hV : V ∈ U) (hV' : V' ∈ U)
    (hstep : IsDiscreteLandauStep w dt dgS V V') :
    S V' - S V =
      dt * ∑ σ : Fin N, ∑ γ : Fin N,
        dotProduct (dgS V V' σ) ((midpointBlockG w V V' σ γ).mulVec (dgS V V' γ)) :=
  timeDiscrete_entropy_sub_eq_of_meanValue (hdg.2.1 V hV V' hV') hstep

/-- Discrete H-theorem (Subsection 4.2): for `dt ≥ 0` and positive particle weights `w_\gamma > 0`,
any discrete-gradient step satisfies monotonic entropy dissipation `S_h(v_{n+1}) ≤ S_h(v_n)`. -/
theorem timeDiscrete_entropy_mono {d N : ℕ} {S : (Fin N → Fin d → ℝ) → ℝ}
    {dgS : (Fin N → Fin d → ℝ) → (Fin N → Fin d → ℝ) → Fin N → Fin d → ℝ}
    (hdg : IsParticleDiscreteGradient S dgS)
    {w : Fin N → ℝ} (hw : ∀ γ, 0 < w γ) {dt : ℝ} (hdt : 0 ≤ dt)
    {V V' : Fin N → Fin d → ℝ}
    (hstep : IsDiscreteLandauStep w dt dgS V V') :
    S V' ≤ S V := by
  apply sub_nonpos.mp
  rw [timeDiscrete_entropy_sub_eq hdg hstep]
  exact mul_nonpos_of_nonneg_of_nonpos hdt (midpointBlockG_quadForm_nonpos hw V V' (dgS V V'))

/-- Local-domain discrete H-theorem on a velocity domain `U`: for `dt ≥ 0`, `w > 0`, and
`V, V' ∈ U`, any local-domain discrete-gradient step satisfies `S V' ≤ S V`. -/
theorem timeDiscrete_entropy_mono_on {d N : ℕ} {S : (Fin N → Fin d → ℝ) → ℝ}
    {dgS : (Fin N → Fin d → ℝ) → (Fin N → Fin d → ℝ) → Fin N → Fin d → ℝ}
    {U : Set (Fin N → Fin d → ℝ)} (hdg : IsParticleDiscreteGradientOn S dgS U)
    {w : Fin N → ℝ} (hw : ∀ γ, 0 < w γ) {dt : ℝ} (hdt : 0 ≤ dt)
    {V V' : Fin N → Fin d → ℝ} (hV : V ∈ U) (hV' : V' ∈ U)
    (hstep : IsDiscreteLandauStep w dt dgS V V') :
    S V' ≤ S V := by
  apply sub_nonpos.mp
  rw [timeDiscrete_entropy_sub_eq_on hdg hV hV' hstep]
  exact mul_nonpos_of_nonneg_of_nonpos hdt (midpointBlockG_quadForm_nonpos hw V V' (dgS V V'))

/-- Local-domain discrete H-theorem for `discreteEntropy φ w` on the positivity domain
`projectedPositivityDomain φ w = {V | ∀ i, 0 < projectedBasisCoeff φ w V i}`. -/
theorem timeDiscrete_entropy_mono_on_positivity {d M N : ℕ}
    (φ : Fin M → (Fin d → ℝ) → ℝ) {w : Fin N → ℝ} (hw : ∀ γ, 0 < w γ)
    {dgS : (Fin N → Fin d → ℝ) → (Fin N → Fin d → ℝ) → Fin N → Fin d → ℝ}
    (hdg : IsParticleDiscreteGradientOn (discreteEntropy φ w) dgS (projectedPositivityDomain φ w))
    {dt : ℝ} (hdt : 0 ≤ dt) {V V' : Fin N → Fin d → ℝ}
    (hV : V ∈ projectedPositivityDomain φ w) (hV' : V' ∈ projectedPositivityDomain φ w)
    (hstep : IsDiscreteLandauStep w dt dgS V V') :
    discreteEntropy φ w V' ≤ discreteEntropy φ w V :=
  timeDiscrete_entropy_mono_on hdg hw hdt hV hV' hstep

/-- Discrete H-theorem specialized to Gonzalez's midpoint discrete gradient
`gonzalezParticleDiscreteGradient (discreteEntropy φ w)` on the projected entropy functional
`discreteEntropy φ w`. Because Gonzalez's midpoint discrete gradient satisfies exact
direction-exactness pointwise without requiring global `C^1` regularity of
`discreteEntropy φ w`, monotonic entropy dissipation holds unconditionally for any step
satisfying `IsDiscreteLandauStep`. -/
theorem timeDiscrete_gonzalez_entropy_mono {d M N : ℕ}
    (φ : Fin M → (Fin d → ℝ) → ℝ) {w : Fin N → ℝ} (hw : ∀ γ, 0 < w γ)
    {dt : ℝ} (hdt : 0 ≤ dt) {V V' : Fin N → Fin d → ℝ}
    (hstep : IsDiscreteLandauStep w dt
      (gonzalezParticleDiscreteGradient (discreteEntropy φ w)) V V') :
    discreteEntropy φ w V' ≤ discreteEntropy φ w V := by
  apply sub_nonpos.mp
  rw [timeDiscrete_entropy_sub_eq_of_meanValue
    (dotProduct_gonzalezParticleDiscreteGradient_sub (discreteEntropy φ w) V V') hstep]
  exact mul_nonpos_of_nonneg_of_nonpos hdt
    (midpointBlockG_quadForm_nonpos hw V V'
      (gonzalezParticleDiscreteGradient (discreteEntropy φ w) V V'))

end TimeDiscreteLandau

/-! ### Non-Degenerate Two-Particle Time-Discrete Witness -/

section Witness

/-- Concrete non-degenerate 2-particle discrete-gradient step in `d = 2` with `w = ![1, 1]`,
`dt = 1`, `V = ![![1, 0], ![-1, 0]]`, and `V' = ![![0, 1], ![0, -1]]`:
witnesses `V' ≠ V`, nonzero midpoint Landau operator `midpointBlockG w V V' 0 1 ≠ 0`,
exact conservation of momentum (`ΔP = 0`) and kinetic energy (`ΔE = 0`), and strict entropy
dissipation (`S V' < S V`) under Gonzalez's midpoint discrete gradient. -/
theorem exists_timeDiscrete_witness :
    ∃ (S : (Fin 2 → Fin 2 → ℝ) → ℝ)
      (w : Fin 2 → ℝ) (V V' : Fin 2 → Fin 2 → ℝ),
      V' ≠ V ∧
      (∀ γ, 0 < w γ) ∧
      midpointBlockG w V V' 0 1 ≠ 0 ∧
      IsParticleDiscreteGradient S (gonzalezParticleDiscreteGradient S) ∧
      IsDiscreteLandauStep w 1 (gonzalezParticleDiscreteGradient S) V V' ∧
      discreteMomentum w V' = discreteMomentum w V ∧
      discreteKineticEnergy w V' = discreteKineticEnergy w V ∧
      S V' < S V := by
  let c : ℝ := 2 * Real.sqrt 2
  let S : (Fin 2 → Fin 2 → ℝ) → ℝ := fun U ↦ c * (U 0 0 - U 0 1)
  let w : Fin 2 → ℝ := ![1, 1]
  let V : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![-1, 0]]
  let V' : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![0, -1]]
  have hne : V' ≠ V := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [V, V'] at h00
  have hw_pos : ∀ γ : Fin 2, 0 < w γ := fun γ ↦ by fin_cases γ <;> simp [w]
  have hmid01 : ((2⁻¹ : ℝ) • (V + V')) 0 - ((2⁻¹ : ℝ) • (V + V')) 1 = (![1, 1] : Fin 2 → ℝ) := by
    ext i; fin_cases i <;> simp [V, V'] <;> norm_num
  have hdot2 : dotProduct (![1, 1] : Fin 2 → ℝ) ![1, 1] = 2 := by
    simp [dotProduct, Fin.sum_univ_two]; norm_num
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_cube : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
      _ = 2 * Real.sqrt 2 := by rw [hsq2_sq]
  have hU_00 : landauTensor (![1, 1] : Fin 2 → ℝ) 0 0 = (4 * Real.sqrt 2)⁻¹ := by
    rw [landauTensor_apply, hdot2, hsq2_cube]
    simp only [↓reduceIte, Matrix.cons_val_zero]
    have hne2 : Real.sqrt 2 ≠ 0 := hsq2_pos.ne'
    field_simp
    norm_num
  have hU_01 : landauTensor (![1, 1] : Fin 2 → ℝ) 0 1 = -(4 * Real.sqrt 2)⁻¹ := by
    rw [landauTensor_apply, hdot2, hsq2_cube]
    simp only [Fin.isValue, zero_ne_one, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hne2 : Real.sqrt 2 ≠ 0 := hsq2_pos.ne'
    field_simp
    norm_num
  have hU_10 : landauTensor (![1, 1] : Fin 2 → ℝ) 1 0 = -(4 * Real.sqrt 2)⁻¹ := by
    rw [landauTensor_apply, hdot2, hsq2_cube]
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hne2 : Real.sqrt 2 ≠ 0 := hsq2_pos.ne'
    field_simp
    norm_num
  have hU_11 : landauTensor (![1, 1] : Fin 2 → ℝ) 1 1 = (4 * Real.sqrt 2)⁻¹ := by
    rw [landauTensor_apply, hdot2, hsq2_cube]
    simp only [↓reduceIte, Matrix.cons_val_one]
    have hne2 : Real.sqrt 2 ≠ 0 := hsq2_pos.ne'
    field_simp
    norm_num
  have hG01_ne : midpointBlockG w V V' 0 1 ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 0) 0
    simp only [midpointBlockG_apply, semiDiscreteBlockG_apply, Fin.isValue, zero_ne_one,
      ↓reduceIte, hmid01, Matrix.zero_apply, hU_00] at h00
    exact inv_ne_zero (mul_ne_zero (by norm_num) hsq2_pos.ne') h00
  let L : (Fin 2 → Fin 2 → ℝ) →L[ℝ] ℝ :=
    c • ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0).comp
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ Fin 2 → ℝ) 0) -
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1).comp
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ Fin 2 → ℝ) 0))
  have hSL : S = L := by
    ext U
    simp [S, L, mul_sub]
  have hS_c1 : ContDiff ℝ 1 S := by
    rw [hSL]; exact L.contDiff
  have hdg : IsParticleDiscreteGradient S (gonzalezParticleDiscreteGradient S) :=
    isParticleDiscreteGradient_gonzalez hS_c1
  let dVec : Fin (2 * 2) → ℝ :=
    particleVelFlatEquiv 2 2 (![ ![c, -c], ![0, 0] ])
  have hS_flat_affine : (S ∘ (particleVelFlatEquiv 2 2).symm) =
      fun y : Fin (2 * 2) → ℝ ↦ dotProduct dVec y + 0 := by
    ext y
    simp only [Function.comp_apply, S, dVec, dotProduct, particleVelFlatEquiv_apply,
      particleVelFlatEquiv_symm_apply]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  have hgonz_eq : gonzalezParticleDiscreteGradient S V V' = ![ ![c, -c], ![0, 0] ] := by
    rw [gonzalezParticleDiscreteGradient_def, hS_flat_affine,
      NumericalAnalysis.isLinearGradientPreserving_midpointDiscreteGradient]
    exact (particleVelFlatEquiv 2 2).symm_apply_apply _
  have hmid10 : ((2⁻¹ : ℝ) • (V + V')) 1 - ((2⁻¹ : ℝ) • (V + V')) 0 = -(![1, 1] : Fin 2 → ℝ) := by
    rw [← neg_sub, hmid01]
  have herase0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have hstep : IsDiscreteLandauStep w 1 (gonzalezParticleDiscreteGradient S) V V' := by
    intro γ
    rw [one_smul, hgonz_eq]
    fin_cases γ <;> ext i <;> fin_cases i
    · simp only [Fin.isValue, Fin.zero_eta, Fin.sum_univ_two, Pi.sub_apply,
        Finset.sum_apply, Matrix.mulVec, dotProduct, midpointBlockG_apply, semiDiscreteBlockG_apply,
        ↓reduceIte, zero_ne_one, herase0, Finset.sum_singleton, hmid01, Matrix.neg_apply,
        Matrix.smul_apply, smul_eq_mul]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, V, V', w, c]
      rw [hU_00, hU_01]
      have hne2 : Real.sqrt 2 ≠ 0 := hsq2_pos.ne'
      field_simp; nlinarith [hsq2_sq]
    · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.sum_univ_two, Pi.sub_apply,
        Finset.sum_apply, Matrix.mulVec, dotProduct, midpointBlockG_apply, semiDiscreteBlockG_apply,
        ↓reduceIte, zero_ne_one, herase0, Finset.sum_singleton, hmid01, Matrix.neg_apply,
        Matrix.smul_apply, smul_eq_mul]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, V, V', w, c]
      rw [hU_10, hU_11]
      have hne2 : Real.sqrt 2 ≠ 0 := hsq2_pos.ne'
      field_simp; nlinarith [hsq2_sq]
    · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.sum_univ_two, Pi.sub_apply,
        Finset.sum_apply, Matrix.mulVec, dotProduct, midpointBlockG_apply, semiDiscreteBlockG_apply,
        ↓reduceIte, one_ne_zero, hmid10, landauTensor_neg, Matrix.neg_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, V, V', w, c]
      rw [hU_00, hU_01]
      have hne2 : Real.sqrt 2 ≠ 0 := hsq2_pos.ne'
      field_simp; nlinarith [hsq2_sq]
    · simp only [Fin.isValue, Fin.mk_one, Fin.sum_univ_two, Pi.sub_apply,
        Finset.sum_apply, Matrix.mulVec, dotProduct, midpointBlockG_apply, semiDiscreteBlockG_apply,
        ↓reduceIte, one_ne_zero, hmid10, landauTensor_neg, Matrix.neg_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, V, V', w, c]
      rw [hU_10, hU_11]
      have hne2 : Real.sqrt 2 ≠ 0 := hsq2_pos.ne'
      field_simp; nlinarith [hsq2_sq]
  have hP := timeDiscrete_momentum_eq (fun γ ↦ (hw_pos γ).ne') hstep
  have hE := timeDiscrete_energy_eq (fun γ ↦ (hw_pos γ).ne') hstep
  have hS_lt : S V' < S V := by
    have hSV : S V = c := by simp [S, V]
    have hSV' : S V' = -c := by simp [S, V']
    rw [hSV, hSV']
    have hc_pos : 0 < c := by positivity
    linarith
  exact ⟨S, w, V, V', hne, hw_pos, hG01_ne, hdg, hstep, hP, hE, hS_lt⟩

end Witness

attribute [nolint defsWithUnderscore]
  particleVelFlatEquiv
  IsParticleDiscreteGradient
  IsParticleDiscreteGradientOn
  projectedPositivityDomain
  gonzalezParticleDiscreteGradient
  midpointBlockG
  IsDiscreteLandauStep
  discreteStateMass

end Papers.arxiv_2404_18432
