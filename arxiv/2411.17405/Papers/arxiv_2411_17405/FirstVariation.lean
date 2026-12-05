/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Hieu Giang, "Existence and uniqueness
   results for a nonlinear Budiansky-Sanders shell model", arXiv:2411.17405,
   https://arxiv.org/abs/2411.17405. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17405.EnergyProperties

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# First Variation and Finite-Increment Taylor Expansion of `J_{BS}`

Formalizes the strain increment decompositions, Gâteaux first variation
$dJ_{BS}(\boldsymbol{\eta})[\boldsymbol{\zeta}]$, Euler--Lagrange criticality at global minimizers,
and exact quartic/quadratic finite-increment expansion of
$J_{BS}(\boldsymbol{\eta}_0 + \boldsymbol{\zeta})$ from Section 4 (Proof of Theorem `\ref{s4-t2}`,
Step 2, `\eqref{s4-t2-e6}`--`\eqref{s4-t2-e7}`) of Trung Hieu Giang, *Existence and uniqueness
results for a nonlinear Budiansky-Sanders shell model* (`arXiv:2411.17405v1`):

## Main declarations

* `Papers.arxiv_2411_17405.linearMembraneVariation`,
  `Papers.arxiv_2411_17405.linearMembraneVariation_def`: linearized directional variation
  $DG^{BS}_{\alpha\beta}(\boldsymbol{\eta})[\boldsymbol{\zeta}]$.
* `Papers.arxiv_2411_17405.incrementMembraneStrain`,
  `Papers.arxiv_2411_17405.incrementMembraneStrain_def`,
  `Papers.arxiv_2411_17405.modifiedMembraneStrain_add`,
  `Papers.arxiv_2411_17405.modifiedBendingStrain_add`: exact finite-increment identities
  $G^{BS}_{\alpha\beta}(\boldsymbol{\eta} + \boldsymbol{\zeta}) =
  G^{BS}_{\alpha\beta}(\boldsymbol{\eta}) + A_{\alpha\beta}(\boldsymbol{\eta}, \boldsymbol{\zeta})$
  and $\rho^{BS}_{\alpha\beta}(\boldsymbol{\eta} + \boldsymbol{\zeta}) =
  \rho^{BS}_{\alpha\beta}(\boldsymbol{\eta}) + \rho^{BS}_{\alpha\beta}(\boldsymbol{\zeta})$.
* `Papers.arxiv_2411_17405.firstVariation` and
  `Papers.arxiv_2411_17405.firstVariation_eq_zero_of_isMinOn`: Gâteaux first variation
  $dJ_{BS}(\boldsymbol{\eta})[\boldsymbol{\zeta}]$ and Euler--Lagrange optimality condition.
* `Papers.arxiv_2411_17405.totalEnergy_add_eq` and
  `Papers.arxiv_2411_17405.totalEnergy_taylor_at_critical`: exact finite-increment expansion
  (`\eqref{s4-t2-e6}` and `\eqref{s4-t2-e7}`).

## Source correspondence

* Section 4, Proof of Theorem 4.2, Step 2
  (`\eqref{s4-t2-e6}`--`\eqref{s4-t2-e7}`):
  `Papers.arxiv_2411_17405.linearMembraneVariation`,
  `Papers.arxiv_2411_17405.incrementMembraneStrain`,
  `Papers.arxiv_2411_17405.modifiedMembraneStrain_add`,
  `Papers.arxiv_2411_17405.modifiedBendingStrain_add`,
  `Papers.arxiv_2411_17405.firstVariation`,
  `Papers.arxiv_2411_17405.firstVariation_eq_zero_of_isMinOn`,
  `Papers.arxiv_2411_17405.totalEnergy_add_eq`,
  `Papers.arxiv_2411_17405.totalEnergy_taylor_at_critical`.

## Formalization Notes

* In `arXiv:2411.17405v1`, Section 4, Proof of Theorem 4.2, Step 2 (`\eqref{s4-t2-e6}` and
  `\eqref{s4-t2-e7}`, lines 474--476 and 490--492 of `main.tex`), the quadratic coupling terms
  between $G^{BS}_{\alpha\beta}(\boldsymbol{\eta}_{\boldsymbol{f}})$ and
  $\varphi_\sigma(\boldsymbol{\zeta})\varphi_\tau(\boldsymbol{\zeta})$ carry prefactors
  $\varepsilon \frac{4\lambda\mu}{\lambda+2\mu}$ and $4\varepsilon\mu$; expanding
  $\frac{\varepsilon}{2}a^{\alpha\beta\sigma\tau}G^{BS}_{\alpha\beta}(\boldsymbol{\eta}_0 +
  \boldsymbol{\zeta})G^{BS}_{\sigma\tau}(\boldsymbol{\eta}_0 + \boldsymbol{\zeta})$ with
  $G^{BS}_{\alpha\beta}(\boldsymbol{\eta}_0 + \boldsymbol{\zeta}) =
  G^{BS}_{\alpha\beta}(\boldsymbol{\eta}_0) + A_{\alpha\beta}(\boldsymbol{\eta}_0,
  \boldsymbol{\zeta})$ and $A_{\sigma\tau}(\boldsymbol{\eta}_0, \boldsymbol{\zeta}) =
  DG^{BS}_{\sigma\tau}(\boldsymbol{\eta}_0)[\boldsymbol{\zeta}] +
  \frac{1}{2}\varphi_\sigma(\boldsymbol{\zeta})\varphi_\tau(\boldsymbol{\zeta})$ yields exact
  prefactors $\frac{\varepsilon}{2}\frac{4\lambda\mu}{\lambda+2\mu}$ and $2\varepsilon\mu$ (a
  factor of $1/2$, absorbed into the unspecified constant $C_1$ in `\eqref{s4-t2-e9}`).
-/

public section

noncomputable section

open Filter MeasureTheory ParametricSurface Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2411_17405

open TauCeti.PDE

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

section FirstVariationAndTaylor

private lemma normalRot_add (G : ShellGeometry) (η ζ : AdmissibleSpace G) (α : Fin 2) :
    normalRot G (η + ζ) α = normalRot G η α + normalRot G ζ α := by
  have h : normalRot G (η + ζ) = normalRot G η + normalRot G ζ :=
    (normalRotL_apply G (η + ζ)).symm.trans
      (((normalRotL G).map_add η ζ).trans
        (congrArg₂ (· + ·) (normalRotL_apply G η) (normalRotL_apply G ζ)))
  exact congrFun (congrArg WithLp.ofLp h) α

private lemma normalRot_smul (G : ShellGeometry) (c : ℝ) (η : AdmissibleSpace G) (α : Fin 2) :
    normalRot G (c • η) α = c • normalRot G η α := by
  have h : normalRot G (c • η) = c • normalRot G η :=
    (normalRotL_apply G (c • η)).symm.trans
      (((normalRotL G).map_smul c η).trans
        (congrArg (c • ·) (normalRotL_apply G η)))
  exact congrFun (congrArg WithLp.ofLp h) α

private lemma linearMembraneStrain_add (G : ShellGeometry) (η ζ : AdmissibleSpace G)
    (α β : Fin 2) :
    linearMembraneStrain G (η + ζ) α β =
      linearMembraneStrain G η α β + linearMembraneStrain G ζ α β :=
  (linearMembraneStrainL_apply G α β (η + ζ)).symm.trans
    (((linearMembraneStrainL G α β).map_add η ζ).trans
      (congrArg₂ (· + ·) (linearMembraneStrainL_apply G α β η)
        (linearMembraneStrainL_apply G α β ζ)))

private lemma linearMembraneStrain_smul (G : ShellGeometry) (c : ℝ) (η : AdmissibleSpace G)
    (α β : Fin 2) :
    linearMembraneStrain G (c • η) α β = c • linearMembraneStrain G η α β :=
  (linearMembraneStrainL_apply G α β (c • η)).symm.trans
    (((linearMembraneStrainL G α β).map_smul c η).trans
      (congrArg (c • ·) (linearMembraneStrainL_apply G α β η)))

/-- Linearized directional variation
`DG^{BS}_{αβ}(η)[ζ] = γ_{αβ}(ζ) + (1/2)(φ_α(η)φ_β(ζ) + φ_α(ζ)φ_β(η))` of the modified
membrane strain tensor at `η` in direction `ζ`. -/
def linearMembraneVariation (G : ShellGeometry) (η ζ : AdmissibleSpace G) (α β : Fin 2) :
    Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)) :=
  linearMembraneStrain G ζ α β +
    (1 / 2 : ℝ) •
      (w1p0MulL2 G (normalRot G η α) (normalRot G ζ β) +
        w1p0MulL2 G (normalRot G ζ α) (normalRot G η β))

lemma linearMembraneVariation_def (G : ShellGeometry) (η ζ : AdmissibleSpace G) (α β : Fin 2) :
    linearMembraneVariation G η ζ α β =
      linearMembraneStrain G ζ α β +
        (1 / 2 : ℝ) •
          (w1p0MulL2 G (normalRot G η α) (normalRot G ζ β) +
            w1p0MulL2 G (normalRot G ζ α) (normalRot G η β)) := by
  unfold linearMembraneVariation; rfl

/-- Nonlinear membrane strain increment
`A_{αβ}(η, ζ) = γ_{αβ}(ζ) + (1/2)(φ_α(η)φ_β(ζ) + φ_α(ζ)φ_β(η)) + (1/2)φ_α(ζ)φ_β(ζ)`
(Section 4, Proof of Theorem 4.2, Step 2, `main.tex`). -/
def incrementMembraneStrain (G : ShellGeometry) (η ζ : AdmissibleSpace G) (α β : Fin 2) :
    Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)) :=
  linearMembraneVariation G η ζ α β +
    (1 / 2 : ℝ) • w1p0MulL2 G (normalRot G ζ α) (normalRot G ζ β)

lemma incrementMembraneStrain_def (G : ShellGeometry) (η ζ : AdmissibleSpace G) (α β : Fin 2) :
    incrementMembraneStrain G η ζ α β =
      linearMembraneVariation G η ζ α β +
        (1 / 2 : ℝ) • w1p0MulL2 G (normalRot G ζ α) (normalRot G ζ β) := by
  unfold incrementMembraneStrain; rfl

/-- Exact finite-increment decomposition `G^{BS}_{αβ}(η + ζ) = G^{BS}_{αβ}(η) + A_{αβ}(η, ζ)`. -/
theorem modifiedMembraneStrain_add (G : ShellGeometry) (η ζ : AdmissibleSpace G) (α β : Fin 2) :
    modifiedMembraneStrain G (η + ζ) α β =
      modifiedMembraneStrain G η α β + incrementMembraneStrain G η ζ α β := by
  let gη := linearMembraneStrain G η α β
  let gζ := linearMembraneStrain G ζ α β
  let pηα := normalRot G η α
  let pηβ := normalRot G η β
  let pζα := normalRot G ζ α
  let pζβ := normalRot G ζ β
  have h1 : modifiedMembraneStrain G (η + ζ) α β =
      (gη + gζ) + (1 / 2 : ℝ) • w1p0MulL2 G (pηα + pζα) (pηβ + pζβ) :=
    (modifiedMembraneStrain_def G (η + ζ) α β).trans
      (congrArg₂ (· + ·) (linearMembraneStrain_add G η ζ α β)
        (congrArg ((1 / 2 : ℝ) • ·)
          (congrArg₂ (w1p0MulL2 G) (normalRot_add G η ζ α) (normalRot_add G η ζ β))))
  have h2 : modifiedMembraneStrain G η α β + incrementMembraneStrain G η ζ α β =
      (gη + (1 / 2 : ℝ) • w1p0MulL2 G pηα pηβ) +
        ((gζ + (1 / 2 : ℝ) • (w1p0MulL2 G pηα pζβ + w1p0MulL2 G pζα pηβ)) +
          (1 / 2 : ℝ) • w1p0MulL2 G pζα pζβ) :=
    congrArg₂ (· + ·) (modifiedMembraneStrain_def G η α β)
      ((incrementMembraneStrain_def G η ζ α β).trans
        (congrArg (· + _) (linearMembraneVariation_def G η ζ α β)))
  refine h1.trans (Eq.trans ?_ h2.symm)
  rw [w1p0MulL2_add_left, w1p0MulL2_add_right, w1p0MulL2_add_right, smul_add, smul_add, smul_add,
    smul_add]
  abel

private lemma modifiedMembraneStrain_add_smul (G : ShellGeometry) (η ζ : AdmissibleSpace G)
    (t : ℝ) (α β : Fin 2) :
    modifiedMembraneStrain G (η + t • ζ) α β =
      modifiedMembraneStrain G η α β +
        t • linearMembraneVariation G η ζ α β +
        (t ^ 2 / 2 : ℝ) • w1p0MulL2 G (normalRot G ζ α) (normalRot G ζ β) := by
  let gζ := linearMembraneStrain G ζ α β
  let pηα := normalRot G η α
  let pηβ := normalRot G η β
  let pζα := normalRot G ζ α
  let pζβ := normalRot G ζ β
  have h1 : linearMembraneVariation G η (t • ζ) α β =
      t • linearMembraneVariation G η ζ α β := by
    have h1a : linearMembraneVariation G η (t • ζ) α β =
        t • gζ + (1 / 2 : ℝ) •
          (w1p0MulL2 G pηα (t • pζβ) + w1p0MulL2 G (t • pζα) pηβ) :=
      (linearMembraneVariation_def G η (t • ζ) α β).trans
        (congrArg₂ (· + ·) (linearMembraneStrain_smul G t ζ α β)
          (congrArg ((1 / 2 : ℝ) • ·)
            (congrArg₂ (· + ·)
              (congrArg (w1p0MulL2 G pηα) (normalRot_smul G t ζ β))
              (congrArg (w1p0MulL2 G · pηβ) (normalRot_smul G t ζ α)))))
    exact h1a.trans (by
      rw [linearMembraneVariation_def, w1p0MulL2_smul_right, w1p0MulL2_smul_left]
      dsimp only [gζ, pηα, pηβ, pζα, pζβ]
      module)
  have h2 : (1 / 2 : ℝ) • w1p0MulL2 G (normalRot G (t • ζ) α) (normalRot G (t • ζ) β) =
      (t ^ 2 / 2 : ℝ) • w1p0MulL2 G pζα pζβ := by
    have h2a : (1 / 2 : ℝ) • w1p0MulL2 G (normalRot G (t • ζ) α) (normalRot G (t • ζ) β) =
        (1 / 2 : ℝ) • w1p0MulL2 G (t • pζα) (t • pζβ) :=
      congrArg ((1 / 2 : ℝ) • ·)
        (congrArg₂ (w1p0MulL2 G) (normalRot_smul G t ζ α) (normalRot_smul G t ζ β))
    refine h2a.trans ?_
    rw [w1p0MulL2_smul_left, w1p0MulL2_smul_right, smul_smul, smul_smul]
    congr 1; ring
  exact (modifiedMembraneStrain_add G η (t • ζ) α β).trans
    ((congrArg (modifiedMembraneStrain G η α β + ·)
      ((incrementMembraneStrain_def G η (t • ζ) α β).trans (congrArg₂ (· + ·) h1 h2))).trans
      (add_assoc _ _ _).symm)

/-- Additivity `ρ^{BS}_{αβ}(η + ζ) = ρ^{BS}_{αβ}(η) + ρ^{BS}_{αβ}(ζ)` of the modified linearized
bending strain tensor. -/
theorem modifiedBendingStrain_add (G : ShellGeometry) (η ζ : AdmissibleSpace G) (α β : Fin 2) :
    modifiedBendingStrain G (η + ζ) α β =
      modifiedBendingStrain G η α β + modifiedBendingStrain G ζ α β :=
  (modifiedBendingStrainL_apply G α β (η + ζ)).symm.trans
    (((modifiedBendingStrainL G α β).map_add η ζ).trans
      (congrArg₂ (· + ·) (modifiedBendingStrainL_apply G α β η)
        (modifiedBendingStrainL_apply G α β ζ)))

private lemma modifiedBendingStrain_smul (G : ShellGeometry) (c : ℝ) (η : AdmissibleSpace G)
    (α β : Fin 2) :
    modifiedBendingStrain G (c • η) α β = c • modifiedBendingStrain G η α β :=
  (modifiedBendingStrainL_apply G α β (c • η)).symm.trans
    (((modifiedBendingStrainL G α β).map_smul c η).trans
      (congrArg (c • ·) (modifiedBendingStrainL_apply G α β η)))

/-- Gâteaux first variation `dJ_{BS}(η)[ζ]` of the Budiansky--Sanders shell energy functional at
`η ∈ 𝕏₀` in direction `ζ ∈ 𝕏₀`. -/
def firstVariation (G : ShellGeometry) (ε lam mu : ℝ) (f : ForceField G)
    (η ζ : AdmissibleSpace G) : ℝ :=
  (∫ y in (G.Ω : Set ℝ²),
    (ε * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
      elasticityTensor G lam mu y α β σ τ *
        modifiedMembraneStrain G η α β y * linearMembraneVariation G η ζ σ τ y) *
    areaElement G.θ y) +
  (∫ y in (G.Ω : Set ℝ²),
    ((ε ^ 3 / 3) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
      elasticityTensor G lam mu y α β σ τ *
        modifiedBendingStrain G η α β y * modifiedBendingStrain G ζ σ τ y) *
    areaElement G.θ y) -
  (∫ y in (G.Ω : Set ℝ²), (∑ i : Fin 3, f i y * dispComp G ζ i y) * areaElement G.θ y)

private lemma elasticityQuadIntegral_poly_expand (G : ShellGeometry) (lam mu t : ℝ)
    (G0 L1 Q1 : Fin 2 × Fin 2 → Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²))) :
    elasticityQuadIntegral G lam mu (G0 + t • L1 + (t ^ 2 / 2) • Q1)
        (G0 + t • L1 + (t ^ 2 / 2) • Q1) =
      elasticityQuadIntegral G lam mu G0 G0 +
        2 * t * elasticityQuadIntegral G lam mu G0 L1 +
        t ^ 2 * (elasticityQuadIntegral G lam mu L1 L1 + elasticityQuadIntegral G lam mu G0 Q1) +
        t ^ 3 * elasticityQuadIntegral G lam mu L1 Q1 +
        (t ^ 4 / 4) * elasticityQuadIntegral G lam mu Q1 Q1 := by
  have hL : elasticityQuadIntegral G lam mu (G0 + t • L1 + (t ^ 2 / 2) • Q1)
      (G0 + t • L1 + (t ^ 2 / 2) • Q1) =
      elasticityQuadIntegral G lam mu G0 (G0 + t • L1 + (t ^ 2 / 2) • Q1) +
        t * elasticityQuadIntegral G lam mu L1 (G0 + t • L1 + (t ^ 2 / 2) • Q1) +
        (t ^ 2 / 2) * elasticityQuadIntegral G lam mu Q1 (G0 + t • L1 + (t ^ 2 / 2) • Q1) := by
    rw [elasticityQuadIntegral_add_left, elasticityQuadIntegral_add_left,
      elasticityQuadIntegral_smul_left, elasticityQuadIntegral_smul_left]
  have hR (X : Fin 2 × Fin 2 → Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²))) :
      elasticityQuadIntegral G lam mu X (G0 + t • L1 + (t ^ 2 / 2) • Q1) =
      elasticityQuadIntegral G lam mu X G0 +
        t * elasticityQuadIntegral G lam mu X L1 +
        (t ^ 2 / 2) * elasticityQuadIntegral G lam mu X Q1 := by
    rw [elasticityQuadIntegral_add_right, elasticityQuadIntegral_add_right,
      elasticityQuadIntegral_smul_right, elasticityQuadIntegral_smul_right]
  rw [hL, hR G0, hR L1, hR Q1,
    elasticityQuadIntegral_symm G lam mu L1 G0,
    elasticityQuadIntegral_symm G lam mu Q1 G0,
    elasticityQuadIntegral_symm G lam mu Q1 L1]
  ring

private lemma sum4_quad_congr_pt (G : ShellGeometry) (lam mu c : ℝ) (y : ℝ²)
    (U V : Fin 2 × Fin 2 → Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)))
    (h : ∀ α β : Fin 2, U (α, β) y = V (α, β) y) :
    (c * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
      elasticityTensor G lam mu y α β σ τ * U (α, β) y * U (σ, τ) y) * areaElement G.θ y =
    (c * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
      elasticityTensor G lam mu y α β σ τ * V (α, β) y * V (σ, τ) y) * areaElement G.θ y := by
  refine congrArg (fun s ↦ (c * s) * areaElement G.θ y) ?_
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
    Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
  exact congrArg₂ (· * ·) (congrArg _ (h α β)) (h σ τ)

private lemma integral_storedEnergy_eq (G : ShellGeometry) (ε lam mu : ℝ) (η : AdmissibleSpace G) :
    (∫ y in (G.Ω : Set ℝ²), storedEnergy G ε lam mu η y * areaElement G.θ y) =
      (∫ y in (G.Ω : Set ℝ²),
        ((ε / 2) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
          elasticityTensor G lam mu y α β σ τ *
            modifiedMembraneStrain G η α β y * modifiedMembraneStrain G η σ τ y) *
          areaElement G.θ y) +
      (∫ y in (G.Ω : Set ℝ²),
        ((ε ^ 3 / 6) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
          elasticityTensor G lam mu y α β σ τ *
            modifiedBendingStrain G η α β y * modifiedBendingStrain G η σ τ y) *
          areaElement G.θ y) := by
  let f_mem : ℝ² → ℝ := fun y ↦
    ((ε / 2) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
      elasticityTensor G lam mu y α β σ τ *
        modifiedMembraneStrain G η α β y * modifiedMembraneStrain G η σ τ y) *
      areaElement G.θ y
  let f_bend : ℝ² → ℝ := fun y ↦
    ((ε ^ 3 / 6) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
      elasticityTensor G lam mu y α β σ τ *
        modifiedBendingStrain G η α β y * modifiedBendingStrain G η σ τ y) *
      areaElement G.θ y
  have hsum2 : ∀ {g : Fin 2 → ℝ² → ℝ},
      (∀ i, Integrable (g i) (volume.restrict (G.Ω : Set ℝ²))) →
      Integrable (fun y ↦ ∑ i : Fin 2, g i y) (volume.restrict (G.Ω : Set ℝ²)) := by
    intro g hg
    have heq2 : (fun y ↦ ∑ i : Fin 2, g i y) = g 0 + g 1 := by
      ext y; exact Fin.sum_univ_two _
    rw [heq2]; exact (hg 0).add (hg 1)
  have ha_cont (α β σ τ : Fin 2) :
      ContinuousOn (fun y ↦ elasticityTensor G lam mu y α β σ τ) (closure (G.Ω : Set ℝ²)) := by
    have hI (i j : Fin 2) :
        ContinuousOn (fun p ↦ invFirstFundForm G.θ p i j) (closure (G.Ω : Set ℝ²)) := by
      have hθ2 : ContDiffOn ℝ 2 G.θ G.V := G.hθ.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)
      have hI0 (a b : Fin 2) : ContinuousOn (fun p ↦ firstFundForm G.θ p a b) G.V := by
        have ha := (hθ2.fderiv_of_isOpen G.hV (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn
        exact ((ContinuousLinearMap.apply ℝ ℝ³
          (EuclideanSpace.single (𝕜 := ℝ) a 1)).continuous.comp_continuousOn ha).inner
          ((ContinuousLinearMap.apply ℝ ℝ³
            (EuclideanSpace.single (𝕜 := ℝ) b 1)).continuous.comp_continuousOn ha)
      have hdet : ContinuousOn (fun p ↦ (firstFundForm G.θ p).det) G.V := by
        simp_rw [Matrix.det_fin_two]
        exact ((hI0 0 0).mul (hI0 1 1)).sub ((hI0 0 1).mul (hI0 1 0))
      have hadj : ContinuousOn (fun p ↦ (firstFundForm G.θ p).adjugate i j) G.V := by
        fin_cases i <;> fin_cases j <;> simp only [Matrix.adjugate_fin_two, Matrix.of_apply]
        · exact hI0 1 1
        · exact (hI0 0 1).neg
        · exact (hI0 1 0).neg
        · exact hI0 0 0
      refine ContinuousOn.mono ?_ G.hclV
      refine ((hdet.inv₀ fun p hp ↦ ((firstFundForm_det_pos_iff G.θ p).mpr (G.hnc p hp)).ne').mul
        hadj).congr fun p _ ↦ ?_
      change invFirstFundForm G.θ p i j =
        (firstFundForm G.θ p).det⁻¹ * (firstFundForm G.θ p).adjugate i j
      rw [invFirstFundForm_def, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
    refine (((((hI α β).mul (hI σ τ)).const_mul (4 * lam * mu / (lam + 2 * mu))).add
      ((((hI α σ).mul (hI β τ)).add ((hI α τ).mul (hI β σ))).const_mul (2 * mu)))).congr
      fun y _ ↦ ?_
    simp only [Pi.add_apply, Pi.mul_apply]
    exact ((elasticityTensor_def G lam mu y α β σ τ).trans
      (shellElasticTensor_def G.θ lam mu y α β σ τ)).trans (by ring)
  have hint_mem : Integrable f_mem (volume.restrict (G.Ω : Set ℝ²)) := by
    have hrew : f_mem =
        fun y ↦ (ε / 2) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
          (elasticityTensor G lam mu y α β σ τ * areaElement G.θ y) *
            (modifiedMembraneStrain G η α β y * modifiedMembraneStrain G η σ τ y) := by
      ext y; dsimp only [f_mem]; simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
        Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ by ring
    rw [hrew]
    exact (hsum2 fun α ↦ hsum2 fun β ↦ hsum2 fun σ ↦
      hsum2 fun τ ↦ integrable_continuousOn_mul_area_mul_lp2 G (ha_cont α β σ τ)
        (modifiedMembraneStrain G η α β) (modifiedMembraneStrain G η σ τ)).const_mul _
  have hint_bend : Integrable f_bend (volume.restrict (G.Ω : Set ℝ²)) := by
    have hrew : f_bend =
        fun y ↦ (ε ^ 3 / 6) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
          (elasticityTensor G lam mu y α β σ τ * areaElement G.θ y) *
            (modifiedBendingStrain G η α β y * modifiedBendingStrain G η σ τ y) := by
      ext y; dsimp only [f_bend]; simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
        Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ by ring
    rw [hrew]
    exact (hsum2 fun α ↦ hsum2 fun β ↦ hsum2 fun σ ↦
      hsum2 fun τ ↦ integrable_continuousOn_mul_area_mul_lp2 G (ha_cont α β σ τ)
        (modifiedBendingStrain G η α β) (modifiedBendingStrain G η σ τ)).const_mul _
  have heq : (fun y ↦ storedEnergy G ε lam mu η y * areaElement G.θ y) = f_mem + f_bend := by
    ext y; dsimp only [f_mem, f_bend, Pi.add_apply]; rw [storedEnergy_def, add_mul]
  exact (congrArg (fun g : ℝ² → ℝ ↦ ∫ y in (G.Ω : Set ℝ²), g y) heq).trans
    (integral_add hint_mem hint_bend)

private lemma totalEnergy_add_smul_poly (G : ShellGeometry) (ε lam mu : ℝ) (f : ForceField G)
    (η ζ : AdmissibleSpace G) (t : ℝ) :
    let G0 : Fin 2 × Fin 2 → Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)) :=
      fun p ↦ modifiedMembraneStrain G η p.1 p.2
    let L1 : Fin 2 × Fin 2 → Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)) :=
      fun p ↦ linearMembraneVariation G η ζ p.1 p.2
    let Q1 : Fin 2 × Fin 2 → Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)) :=
      fun p ↦ w1p0MulL2 G (normalRot G ζ p.1) (normalRot G ζ p.2)
    let R1 : Fin 2 × Fin 2 → Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)) :=
      fun p ↦ modifiedBendingStrain G ζ p.1 p.2
    let I_a := elasticityQuadIntegral G lam mu
    totalEnergy G ε lam mu f (η + t • ζ) - totalEnergy G ε lam mu f η =
      t * firstVariation G ε lam mu f η ζ +
        t ^ 2 * ((ε / 2) * (I_a L1 L1 + I_a G0 Q1) + (ε ^ 3 / 6) * I_a R1 R1) +
        t ^ 3 * ((ε / 2) * I_a L1 Q1) +
        t ^ 4 * ((ε / 8) * I_a Q1 Q1) := by
  intro G0 L1 Q1 R1 I_a
  let R0 : Fin 2 × Fin 2 → Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)) :=
    fun p ↦ modifiedBendingStrain G η p.1 p.2
  have hG0 (α β : Fin 2) : G0 (α, β) = modifiedMembraneStrain G η α β := rfl
  have hL1 (α β : Fin 2) : L1 (α, β) = linearMembraneVariation G η ζ α β := rfl
  have hQ1 (α β : Fin 2) : Q1 (α, β) = w1p0MulL2 G (normalRot G ζ α) (normalRot G ζ β) := rfl
  have hR0 (α β : Fin 2) : R0 (α, β) = modifiedBendingStrain G η α β := rfl
  have hR1 (α β : Fin 2) : R1 (α, β) = modifiedBendingStrain G ζ α β := rfl
  clear_value G0 L1 Q1 R0 R1
  have hmem_t :
      (∫ y in (G.Ω : Set ℝ²),
        ((ε / 2) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
          elasticityTensor G lam mu y α β σ τ *
            modifiedMembraneStrain G (η + t • ζ) α β y *
            modifiedMembraneStrain G (η + t • ζ) σ τ y) * areaElement G.θ y) =
      (ε / 2) * (I_a G0 G0 + 2 * t * I_a G0 L1 + t ^ 2 * (I_a L1 L1 + I_a G0 Q1) +
        t ^ 3 * I_a L1 Q1 + (t ^ 4 / 4) * I_a Q1 Q1) := by
    have hcomp (α β : Fin 2) :
        modifiedMembraneStrain G (η + t • ζ) α β =
          (G0 + t • L1 + (t ^ 2 / 2) • Q1) (α, β) :=
      (modifiedMembraneStrain_add_smul G η ζ t α β).trans
        (congrArg₂ (· + ·) (congrArg₂ (· + ·) (hG0 α β).symm
          (congrArg (t • ·) (hL1 α β).symm))
          (congrArg ((t ^ 2 / 2 : ℝ) • ·) (hQ1 α β).symm))
    have heq1 :
        (∫ y in (G.Ω : Set ℝ²),
          ((ε / 2) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
            elasticityTensor G lam mu y α β σ τ *
              modifiedMembraneStrain G (η + t • ζ) α β y *
              modifiedMembraneStrain G (η + t • ζ) σ τ y) * areaElement G.θ y) =
        (ε / 2) * elasticityQuadIntegral G lam mu (G0 + t • L1 + (t ^ 2 / 2) • Q1)
          (G0 + t • L1 + (t ^ 2 / 2) • Q1) := by
      refine (integral_congr_ae (Eventually.of_forall fun y ↦
        sum4_quad_congr_pt G lam mu (ε / 2) y
          (fun p ↦ modifiedMembraneStrain G (η + t • ζ) p.1 p.2)
          (G0 + t • L1 + (t ^ 2 / 2) • Q1) fun α β ↦
            congrFun (congrArg (fun u : Lp ℝ 2 _ ↦ (u : ℝ² → ℝ)) (hcomp α β)) y)).trans ?_
      exact integral_elasticity_sum_eq G lam mu (ε / 2) _ _
    exact heq1.trans
      (congrArg ((ε / 2) * ·) (elasticityQuadIntegral_poly_expand G lam mu t G0 L1 Q1))
  have hbend_t :
      (∫ y in (G.Ω : Set ℝ²),
        ((ε ^ 3 / 6) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
          elasticityTensor G lam mu y α β σ τ *
            modifiedBendingStrain G (η + t • ζ) α β y *
            modifiedBendingStrain G (η + t • ζ) σ τ y) * areaElement G.θ y) =
      (ε ^ 3 / 6) * (I_a R0 R0 + 2 * t * I_a R0 R1 + t ^ 2 * I_a R1 R1) := by
    have hcomp (α β : Fin 2) :
        modifiedBendingStrain G (η + t • ζ) α β = (R0 + t • R1) (α, β) :=
      (modifiedBendingStrain_add G η (t • ζ) α β).trans
        (congrArg₂ (· + ·) (hR0 α β).symm
          ((modifiedBendingStrain_smul G t ζ α β).trans (congrArg (t • ·) (hR1 α β).symm)))
    have heq1 :
        (∫ y in (G.Ω : Set ℝ²),
          ((ε ^ 3 / 6) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
            elasticityTensor G lam mu y α β σ τ *
              modifiedBendingStrain G (η + t • ζ) α β y *
              modifiedBendingStrain G (η + t • ζ) σ τ y) * areaElement G.θ y) =
        (ε ^ 3 / 6) * elasticityQuadIntegral G lam mu (R0 + t • R1) (R0 + t • R1) := by
      refine (integral_congr_ae (Eventually.of_forall fun y ↦
        sum4_quad_congr_pt G lam mu (ε ^ 3 / 6) y
          (fun p ↦ modifiedBendingStrain G (η + t • ζ) p.1 p.2)
          (R0 + t • R1) fun α β ↦
            congrFun (congrArg (fun u : Lp ℝ 2 _ ↦ (u : ℝ² → ℝ)) (hcomp α β)) y)).trans ?_
      exact integral_elasticity_sum_eq G lam mu (ε ^ 3 / 6) _ _
    rw [heq1, elasticityQuadIntegral_add_left, elasticityQuadIntegral_add_right,
      elasticityQuadIntegral_add_right, elasticityQuadIntegral_smul_left,
      elasticityQuadIntegral_smul_left, elasticityQuadIntegral_smul_right,
      elasticityQuadIntegral_smul_right, elasticityQuadIntegral_symm G lam mu R1 R0]
    dsimp only [I_a]; ring
  have hforce_t :
      (∫ y in (G.Ω : Set ℝ²),
        (∑ i : Fin 3, f i y * dispComp G (η + t • ζ) i y) * areaElement G.θ y) =
      (∫ y in (G.Ω : Set ℝ²), (∑ i : Fin 3, f i y * dispComp G η i y) * areaElement G.θ y) +
      t * (∫ y in (G.Ω : Set ℝ²), (∑ i : Fin 3, f i y * dispComp G ζ i y) * areaElement G.θ y) := by
    have hmap : forceFunctional G f (η + t • ζ) =
        forceFunctional G f η + t * forceFunctional G f ζ :=
      ((forceFunctional G f).map_add η (t • ζ)).trans
        (congrArg (forceFunctional G f η + ·)
          (((forceFunctional G f).map_smul t ζ).trans (smul_eq_mul t _)))
    have hmap2 := (forceFunctional_apply G f (η + t • ζ)).symm.trans
      (hmap.trans (congrArg₂ (· + t * ·) (forceFunctional_apply G f η)
        (forceFunctional_apply G f ζ)))
    linarith
  have hvar : firstVariation G ε lam mu f η ζ =
      ε * I_a G0 L1 + (ε ^ 3 / 3) * I_a R0 R1 -
        (∫ y in (G.Ω : Set ℝ²), (∑ i : Fin 3, f i y * dispComp G ζ i y) * areaElement G.θ y) := by
    have hfn1 : (fun y ↦ (ε * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
          elasticityTensor G lam mu y α β σ τ *
            modifiedMembraneStrain G η α β y * linearMembraneVariation G η ζ σ τ y) *
          areaElement G.θ y) =
        fun y ↦ (ε * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
          elasticityTensor G lam mu y α β σ τ * G0 (α, β) y * L1 (σ, τ) y) *
          areaElement G.θ y := by
      simp only [hG0, hL1]
    have hfn2 : (fun y ↦ ((ε ^ 3 / 3) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
          elasticityTensor G lam mu y α β σ τ *
            modifiedBendingStrain G η α β y * modifiedBendingStrain G ζ σ τ y) *
          areaElement G.θ y) =
        fun y ↦ ((ε ^ 3 / 3) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
          elasticityTensor G lam mu y α β σ τ * R0 (α, β) y * R1 (σ, τ) y) *
          areaElement G.θ y := by
      simp only [hR0, hR1]
    dsimp only [firstVariation, I_a]
    rw [hfn1, hfn2, integral_elasticity_sum_eq, integral_elasticity_sum_eq]
  have hmem0_fn :
      (fun y ↦ ((ε / 2) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
        elasticityTensor G lam mu y α β σ τ *
          modifiedMembraneStrain G η α β y * modifiedMembraneStrain G η σ τ y) *
        areaElement G.θ y) =
      fun y ↦ ((ε / 2) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
        elasticityTensor G lam mu y α β σ τ * G0 (α, β) y * G0 (σ, τ) y) *
        areaElement G.θ y := by
    simp only [hG0]
  have hbend0_fn :
      (fun y ↦ ((ε ^ 3 / 6) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
        elasticityTensor G lam mu y α β σ τ *
          modifiedBendingStrain G η α β y * modifiedBendingStrain G η σ τ y) *
        areaElement G.θ y) =
      fun y ↦ ((ε ^ 3 / 6) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
        elasticityTensor G lam mu y α β σ τ * R0 (α, β) y * R0 (σ, τ) y) *
        areaElement G.θ y := by
    simp only [hR0]
  have htot_step :
      totalEnergy G ε lam mu f (η + t • ζ) =
        ((ε / 2) * (I_a G0 G0 + 2 * t * I_a G0 L1 + t ^ 2 * (I_a L1 L1 + I_a G0 Q1) +
            t ^ 3 * I_a L1 Q1 + (t ^ 4 / 4) * I_a Q1 Q1) +
          (ε ^ 3 / 6) * (I_a R0 R0 + 2 * t * I_a R0 R1 + t ^ 2 * I_a R1 R1)) -
        ((∫ y in (G.Ω : Set ℝ²), (∑ i : Fin 3, f i y * dispComp G η i y) * areaElement G.θ y) +
          t * (∫ y in (G.Ω : Set ℝ²),
            (∑ i : Fin 3, f i y * dispComp G ζ i y) * areaElement G.θ y)) :=
    (totalEnergy_def G ε lam mu f (η + t • ζ)).trans
      (congrArg₂ (· - ·)
        ((integral_storedEnergy_eq G ε lam mu (η + t • ζ)).trans
          (congrArg₂ (· + ·) hmem_t hbend_t))
        hforce_t)
  have htot_η :
      totalEnergy G ε lam mu f η =
        ((ε / 2) * I_a G0 G0 + (ε ^ 3 / 6) * I_a R0 R0) -
          (∫ y in (G.Ω : Set ℝ²), (∑ i : Fin 3, f i y * dispComp G η i y) * areaElement G.θ y) :=
    (totalEnergy_def G ε lam mu f η).trans
      (congrArg₂ (· - ·)
        ((integral_storedEnergy_eq G ε lam mu η).trans
          (congrArg₂ (· + ·)
            ((congrArg (fun g : ℝ² → ℝ ↦ ∫ y in (G.Ω : Set ℝ²), g y) hmem0_fn).trans
              (integral_elasticity_sum_eq G lam mu (ε / 2) G0 G0))
            ((congrArg (fun g : ℝ² → ℝ ↦ ∫ y in (G.Ω : Set ℝ²), g y) hbend0_fn).trans
              (integral_elasticity_sum_eq G lam mu (ε ^ 3 / 6) R0 R0))))
        rfl)
  rw [htot_step, htot_η, hvar]
  ring

private lemma hasDerivAt_quartic_zero (L₁ Q₂ Q₃ Q₄ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * L₁ + t ^ 2 * Q₂ + t ^ 3 * Q₃ + t ^ 4 * Q₄) L₁ 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t * L₁) L₁ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const L₁
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * Q₂) 0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const Q₂
  have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 3 * Q₃) 0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).pow 3).mul_const Q₃
  have h4 : HasDerivAt (fun t : ℝ ↦ t ^ 4 * Q₄) 0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).pow 4).mul_const Q₄
  convert ((h1.add h2).add h3).add h4 using 1
  ring

/-- Every global minimizer `η ∈ 𝕏₀` of `J_{BS}` satisfies the Euler--Lagrange equation
`dJ_{BS}(η)[ζ] = 0` for all `ζ ∈ 𝕏₀`. -/
theorem firstVariation_eq_zero_of_isMinOn (G : ShellGeometry) (ε lam mu : ℝ) (f : ForceField G)
    {η : AdmissibleSpace G} (hmin : IsMinOn (totalEnergy G ε lam mu f) Set.univ η)
    (ζ : AdmissibleSpace G) :
    firstVariation G ε lam mu f η ζ = 0 := by
  have hpoly := totalEnergy_add_smul_poly G ε lam mu f η ζ
  let L₁ := firstVariation G ε lam mu f η ζ
  let p : ℝ → ℝ := fun t ↦
    t * L₁ +
      t ^ 2 * ((ε / 2) * (elasticityQuadIntegral G lam mu
        (fun p ↦ linearMembraneVariation G η ζ p.1 p.2)
        (fun p ↦ linearMembraneVariation G η ζ p.1 p.2) +
        elasticityQuadIntegral G lam mu
          (fun p ↦ modifiedMembraneStrain G η p.1 p.2)
          (fun p ↦ w1p0MulL2 G (normalRot G ζ p.1) (normalRot G ζ p.2))) +
        (ε ^ 3 / 6) * elasticityQuadIntegral G lam mu
          (fun p ↦ modifiedBendingStrain G ζ p.1 p.2)
          (fun p ↦ modifiedBendingStrain G ζ p.1 p.2)) +
      t ^ 3 * ((ε / 2) * elasticityQuadIntegral G lam mu
        (fun p ↦ linearMembraneVariation G η ζ p.1 p.2)
        (fun p ↦ w1p0MulL2 G (normalRot G ζ p.1) (normalRot G ζ p.2))) +
      t ^ 4 * ((ε / 8) * elasticityQuadIntegral G lam mu
        (fun p ↦ w1p0MulL2 G (normalRot G ζ p.1) (normalRot G ζ p.2))
        (fun p ↦ w1p0MulL2 G (normalRot G ζ p.1) (normalRot G ζ p.2)))
  have hp_min : IsLocalMin p 0 := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    have h0 : p 0 = 0 := by simp [p]
    rw [h0]
    dsimp only [p]
    rw [← hpoly t]
    exact sub_nonneg.mpr (hmin (mem_univ _))
  exact hp_min.hasDerivAt_eq_zero (hasDerivAt_quartic_zero L₁ _ _ _)

/-- Exact finite-increment expansion of `J_{BS}(η₀ + ζ)` around any displacement `η₀ ∈ 𝕏₀`
(Section 4, Proof of Theorem 4.2, Step 2, `\eqref{s4-t2-e6}` of `main.tex`). -/
theorem totalEnergy_add_eq (G : ShellGeometry) (ε lam mu : ℝ) (f : ForceField G)
    (η₀ ζ : AdmissibleSpace G) :
    totalEnergy G ε lam mu f (η₀ + ζ) =
      totalEnergy G ε lam mu f η₀ + firstVariation G ε lam mu f η₀ ζ +
        (∫ y in (G.Ω : Set ℝ²),
          ((ε / 2) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
            elasticityTensor G lam mu y α β σ τ *
              incrementMembraneStrain G η₀ ζ α β y *
              incrementMembraneStrain G η₀ ζ σ τ y) * areaElement G.θ y) +
        (ε / 2) * (4 * lam * mu / (lam + 2 * mu)) *
          (∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
            ∫ y in (G.Ω : Set ℝ²),
              invFirstFundForm G.θ y α β * invFirstFundForm G.θ y σ τ *
                modifiedMembraneStrain G η₀ α β y *
                W1p.value (normalRot G ζ σ).1 y *
                W1p.value (normalRot G ζ τ).1 y * areaElement G.θ y) +
        2 * ε * mu *
          (∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
            ∫ y in (G.Ω : Set ℝ²),
              invFirstFundForm G.θ y α σ * invFirstFundForm G.θ y β τ *
                modifiedMembraneStrain G η₀ α β y *
                W1p.value (normalRot G ζ σ).1 y *
                W1p.value (normalRot G ζ τ).1 y * areaElement G.θ y) +
        (∫ y in (G.Ω : Set ℝ²),
          ((ε ^ 3 / 6) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
            elasticityTensor G lam mu y α β σ τ *
              modifiedBendingStrain G ζ α β y *
              modifiedBendingStrain G ζ σ τ y) * areaElement G.θ y) := by
  let G0 : Fin 2 × Fin 2 → Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)) :=
    fun p ↦ modifiedMembraneStrain G η₀ p.1 p.2
  let L1 : Fin 2 × Fin 2 → Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)) :=
    fun p ↦ linearMembraneVariation G η₀ ζ p.1 p.2
  let Q1 : Fin 2 × Fin 2 → Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)) :=
    fun p ↦ w1p0MulL2 G (normalRot G ζ p.1) (normalRot G ζ p.2)
  let A1 : Fin 2 × Fin 2 → Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)) :=
    fun p ↦ incrementMembraneStrain G η₀ ζ p.1 p.2
  let R1 : Fin 2 × Fin 2 → Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)) :=
    fun p ↦ modifiedBendingStrain G ζ p.1 p.2
  have h1 :
      totalEnergy G ε lam mu f (η₀ + ζ) - totalEnergy G ε lam mu f η₀ =
        firstVariation G ε lam mu f η₀ ζ +
          ((ε / 2) * (elasticityQuadIntegral G lam mu L1 L1 +
            elasticityQuadIntegral G lam mu G0 Q1) +
            (ε ^ 3 / 6) * elasticityQuadIntegral G lam mu R1 R1) +
          ((ε / 2) * elasticityQuadIntegral G lam mu L1 Q1) +
          ((ε / 8) * elasticityQuadIntegral G lam mu Q1 Q1) := by
    have hpoly1 := totalEnergy_add_smul_poly G ε lam mu f η₀ ζ 1
    dsimp only at hpoly1
    rw [one_smul] at hpoly1
    linarith [hpoly1]
  have hG0 (α β : Fin 2) : G0 (α, β) = modifiedMembraneStrain G η₀ α β := rfl
  have hQ1 (α β : Fin 2) : Q1 (α, β) = w1p0MulL2 G (normalRot G ζ α) (normalRot G ζ β) := rfl
  have hA1 (α β : Fin 2) : A1 (α, β) = incrementMembraneStrain G η₀ ζ α β := rfl
  have hR1 (α β : Fin 2) : R1 (α, β) = modifiedBendingStrain G ζ α β := rfl
  have hA1_eq : A1 = L1 + (1 / 2 : ℝ) • Q1 := rfl
  clear_value G0 L1 Q1 A1 R1
  let I_a := elasticityQuadIntegral G lam mu
  have hA1_quad : I_a A1 A1 = I_a L1 L1 + I_a L1 Q1 + (1 / 4 : ℝ) * I_a Q1 Q1 := by
    rw [hA1_eq]
    dsimp only [I_a]
    rw [elasticityQuadIntegral_add_left, elasticityQuadIntegral_add_right,
      elasticityQuadIntegral_add_right, elasticityQuadIntegral_smul_left,
      elasticityQuadIntegral_smul_left, elasticityQuadIntegral_smul_right,
      elasticityQuadIntegral_smul_right, elasticityQuadIntegral_symm G lam mu Q1 L1]
    ring
  have hQ1_decomp :
      (ε / 2) * I_a G0 Q1 =
        (ε / 2) * (4 * lam * mu / (lam + 2 * mu)) *
          (∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
            ∫ y in (G.Ω : Set ℝ²),
              invFirstFundForm G.θ y α β * invFirstFundForm G.θ y σ τ *
                modifiedMembraneStrain G η₀ α β y *
                W1p.value (normalRot G ζ σ).1 y *
                W1p.value (normalRot G ζ τ).1 y * areaElement G.θ y) +
        2 * ε * mu *
          (∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
            ∫ y in (G.Ω : Set ℝ²),
              invFirstFundForm G.θ y α σ * invFirstFundForm G.θ y β τ *
                modifiedMembraneStrain G η₀ α β y *
                W1p.value (normalRot G ζ σ).1 y *
                W1p.value (normalRot G ζ τ).1 y * areaElement G.θ y) := by
    let T1 (α β σ τ : Fin 2) : ℝ :=
      ∫ y in (G.Ω : Set ℝ²),
        invFirstFundForm G.θ y α β * invFirstFundForm G.θ y σ τ *
          modifiedMembraneStrain G η₀ α β y *
          W1p.value (normalRot G ζ σ).1 y *
          W1p.value (normalRot G ζ τ).1 y * areaElement G.θ y
    let T2 (α β σ τ : Fin 2) : ℝ :=
      ∫ y in (G.Ω : Set ℝ²),
        invFirstFundForm G.θ y α σ * invFirstFundForm G.θ y β τ *
          modifiedMembraneStrain G η₀ α β y *
          W1p.value (normalRot G ζ σ).1 y *
          W1p.value (normalRot G ζ τ).1 y * areaElement G.θ y
    let T3 (α β σ τ : Fin 2) : ℝ :=
      ∫ y in (G.Ω : Set ℝ²),
        invFirstFundForm G.θ y α τ * invFirstFundForm G.θ y β σ *
          modifiedMembraneStrain G η₀ α β y *
          W1p.value (normalRot G ζ σ).1 y *
          W1p.value (normalRot G ζ τ).1 y * areaElement G.θ y
    have hI_cont (i j : Fin 2) : ContinuousOn (fun p ↦ invFirstFundForm G.θ p i j)
        (closure (G.Ω : Set ℝ²)) := by
      have hθ2 : ContDiffOn ℝ 2 G.θ G.V := G.hθ.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)
      have hI0 (a b : Fin 2) : ContinuousOn (fun p ↦ firstFundForm G.θ p a b) G.V := by
        have ha := (hθ2.fderiv_of_isOpen G.hV (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn
        exact ((ContinuousLinearMap.apply ℝ ℝ³
          (EuclideanSpace.single (𝕜 := ℝ) a 1)).continuous.comp_continuousOn ha).inner
          ((ContinuousLinearMap.apply ℝ ℝ³
            (EuclideanSpace.single (𝕜 := ℝ) b 1)).continuous.comp_continuousOn ha)
      have hdet : ContinuousOn (fun p ↦ (firstFundForm G.θ p).det) G.V := by
        simp_rw [Matrix.det_fin_two]
        exact ((hI0 0 0).mul (hI0 1 1)).sub ((hI0 0 1).mul (hI0 1 0))
      have hadj : ContinuousOn (fun p ↦ (firstFundForm G.θ p).adjugate i j) G.V := by
        fin_cases i <;> fin_cases j <;> simp only [Matrix.adjugate_fin_two, Matrix.of_apply]
        · exact hI0 1 1
        · exact (hI0 0 1).neg
        · exact (hI0 1 0).neg
        · exact hI0 0 0
      refine ContinuousOn.mono ?_ G.hclV
      refine ((hdet.inv₀ fun p hp ↦ ((firstFundForm_det_pos_iff G.θ p).mpr (G.hnc p hp)).ne').mul
        hadj).congr fun p _ ↦ ?_
      change invFirstFundForm G.θ p i j =
        (firstFundForm G.θ p).det⁻¹ * (firstFundForm G.θ p).adjugate i j
      rw [invFirstFundForm_def, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
    have hint_inv (i j k l α β σ τ : Fin 2) :
        Integrable (fun y ↦
          invFirstFundForm G.θ y i j * invFirstFundForm G.θ y k l *
            modifiedMembraneStrain G η₀ α β y *
            W1p.value (normalRot G ζ σ).1 y *
            W1p.value (normalRot G ζ τ).1 y * areaElement G.θ y)
          (volume.restrict (G.Ω : Set ℝ²)) := by
      refine (integrable_continuousOn_mul_area_mul_lp2 G ((hI_cont i j).mul (hI_cont k l))
        (G0 (α, β)) (Q1 (σ, τ))).congr ?_
      filter_upwards [w1p0MulL2_apply_ae G (normalRot G ζ σ) (normalRot G ζ τ)] with y hy
      simp only [Pi.mul_apply, hG0, hQ1, hy]; ring
    have hterm_eq (α β σ τ : Fin 2) :
        (∫ y in (G.Ω : Set ℝ²),
          (elasticityTensor G lam mu y α β σ τ * areaElement G.θ y) *
            (G0 (α, β) y * Q1 (σ, τ) y)) =
          (4 * lam * mu / (lam + 2 * mu)) * T1 α β σ τ +
            (2 * mu) * T2 α β σ τ + (2 * mu) * T3 α β σ τ := by
      have hae : (fun y ↦
          (elasticityTensor G lam mu y α β σ τ * areaElement G.θ y) *
            (G0 (α, β) y * Q1 (σ, τ) y)) =ᵐ[volume.restrict (G.Ω : Set ℝ²)]
          fun y ↦
            (4 * lam * mu / (lam + 2 * mu)) *
              (invFirstFundForm G.θ y α β * invFirstFundForm G.θ y σ τ *
                modifiedMembraneStrain G η₀ α β y *
                W1p.value (normalRot G ζ σ).1 y *
                W1p.value (normalRot G ζ τ).1 y * areaElement G.θ y) +
            (2 * mu) *
              (invFirstFundForm G.θ y α σ * invFirstFundForm G.θ y β τ *
                modifiedMembraneStrain G η₀ α β y *
                W1p.value (normalRot G ζ σ).1 y *
                W1p.value (normalRot G ζ τ).1 y * areaElement G.θ y) +
            (2 * mu) *
              (invFirstFundForm G.θ y α τ * invFirstFundForm G.θ y β σ *
                modifiedMembraneStrain G η₀ α β y *
                W1p.value (normalRot G ζ σ).1 y *
                W1p.value (normalRot G ζ τ).1 y * areaElement G.θ y) := by
        filter_upwards [w1p0MulL2_apply_ae G (normalRot G ζ σ) (normalRot G ζ τ)] with y hy
        exact (congrArg₂ (· * ·)
            (congrArg (· * areaElement G.θ y)
              ((elasticityTensor_def G lam mu y α β σ τ).trans
                (shellElasticTensor_def G.θ lam mu y α β σ τ)))
            (congrArg₂ (· * ·) (congrFun (congrArg (fun u : Lp ℝ 2 _ ↦ (u : ℝ² → ℝ)) (hG0 α β)) y)
              ((congrFun (congrArg (fun u : Lp ℝ 2 _ ↦ (u : ℝ² → ℝ)) (hQ1 σ τ)) y).trans hy))).trans
          (by ring)
      let f₁ : ℝ² → ℝ := fun y ↦
        (4 * lam * mu / (lam + 2 * mu)) *
          (invFirstFundForm G.θ y α β * invFirstFundForm G.θ y σ τ *
            modifiedMembraneStrain G η₀ α β y *
            W1p.value (normalRot G ζ σ).1 y *
            W1p.value (normalRot G ζ τ).1 y * areaElement G.θ y)
      let f₂ : ℝ² → ℝ := fun y ↦
        (2 * mu) *
          (invFirstFundForm G.θ y α σ * invFirstFundForm G.θ y β τ *
            modifiedMembraneStrain G η₀ α β y *
            W1p.value (normalRot G ζ σ).1 y *
            W1p.value (normalRot G ζ τ).1 y * areaElement G.θ y)
      let f₃ : ℝ² → ℝ := fun y ↦
        (2 * mu) *
          (invFirstFundForm G.θ y α τ * invFirstFundForm G.θ y β σ *
            modifiedMembraneStrain G η₀ α β y *
            W1p.value (normalRot G ζ σ).1 y *
            W1p.value (normalRot G ζ τ).1 y * areaElement G.θ y)
      have hint1 : Integrable f₁ (volume.restrict (G.Ω : Set ℝ²)) :=
        (hint_inv α β σ τ α β σ τ).const_mul _
      have hint2 : Integrable f₂ (volume.restrict (G.Ω : Set ℝ²)) :=
        (hint_inv α σ β τ α β σ τ).const_mul _
      have hint3 : Integrable f₃ (volume.restrict (G.Ω : Set ℝ²)) :=
        (hint_inv α τ β σ α β σ τ).const_mul _
      exact (integral_congr_ae hae).trans
        ((integral_add (hint1.add hint2) hint3).trans
          ((congrArg (· + ∫ y in (G.Ω : Set ℝ²), f₃ y) (integral_add hint1 hint2)).trans (by
            dsimp only [f₁, f₂, f₃]
            exact congrArg₂ (· + ·)
              (congrArg₂ (· + ·)
                (integral_const_mul (4 * lam * mu / (lam + 2 * mu)) _)
                (integral_const_mul (2 * mu) _))
              (integral_const_mul (2 * mu) _))))
    have hT3_eq : (∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2, T3 α β σ τ) =
        ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2, T2 α β σ τ := by
      have hswap (α β σ τ : Fin 2) : T3 α β σ τ = T2 β α σ τ := by
        dsimp only [T3, T2]
        refine integral_congr_ae ?_
        filter_upwards [modifiedMembraneStrain_symm_ae G η₀] with y hsym
        have hG : modifiedMembraneStrain G η₀ β α y = modifiedMembraneStrain G η₀ α β y :=
          congrFun (congrFun hsym α) β
        rw [hG]; ring
      simp only [hswap, Fin.sum_univ_two]
      ring
    dsimp only [I_a]
    rw [elasticityQuadIntegral_def]
    have hsum4 :
        (∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
          ∫ y in (G.Ω : Set ℝ²),
            (elasticityTensor G lam mu y α β σ τ * areaElement G.θ y) *
              (G0 (α, β) y * Q1 (σ, τ) y)) =
        (4 * lam * mu / (lam + 2 * mu)) *
            (∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2, T1 α β σ τ) +
          (2 * mu) * (∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2, T2 α β σ τ) +
          (2 * mu) * (∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2, T3 α β σ τ) := by
      have hsum4_lin (c₁ c₂ c₃ : ℝ) (A B C : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ) :
          (∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
            (c₁ * A α β σ τ + c₂ * B α β σ τ + c₃ * C α β σ τ)) =
          c₁ * (∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2, A α β σ τ) +
            c₂ * (∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2, B α β σ τ) +
            c₃ * (∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2, C α β σ τ) := by
        simp only [Fin.sum_univ_two]; ring
      calc
        (∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
          ∫ y in (G.Ω : Set ℝ²),
            (elasticityTensor G lam mu y α β σ τ * areaElement G.θ y) *
              (G0 (α, β) y * Q1 (σ, τ) y))
          = ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
              ((4 * lam * mu / (lam + 2 * mu)) * T1 α β σ τ +
                (2 * mu) * T2 α β σ τ + (2 * mu) * T3 α β σ τ) :=
            Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
              Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ hterm_eq α β σ τ
        _ = _ := hsum4_lin _ _ _ T1 T2 T3
    exact (congrArg ((ε / 2) * ·) (hsum4.trans
      (congrArg ((4 * lam * mu / (lam + 2 * mu)) *
          (∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2, T1 α β σ τ) +
        (2 * mu) * (∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2, T2 α β σ τ) + ·)
        (congrArg ((2 * mu) * ·) hT3_eq)))).trans (by ring)
  have hfnA1 : (fun y ↦ ((ε / 2) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
        elasticityTensor G lam mu y α β σ τ *
          incrementMembraneStrain G η₀ ζ α β y * incrementMembraneStrain G η₀ ζ σ τ y) *
        areaElement G.θ y) =
      fun y ↦ ((ε / 2) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
        elasticityTensor G lam mu y α β σ τ * A1 (α, β) y * A1 (σ, τ) y) *
        areaElement G.θ y := by
    simp only [hA1]
  have hfnR1 : (fun y ↦ ((ε ^ 3 / 6) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
        elasticityTensor G lam mu y α β σ τ *
          modifiedBendingStrain G ζ α β y * modifiedBendingStrain G ζ σ τ y) *
        areaElement G.θ y) =
      fun y ↦ ((ε ^ 3 / 6) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
        elasticityTensor G lam mu y α β σ τ * R1 (α, β) y * R1 (σ, τ) y) *
        areaElement G.θ y := by
    simp only [hR1]
  have hfnA1_int :
      (∫ y in (G.Ω : Set ℝ²), ((ε / 2) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
        elasticityTensor G lam mu y α β σ τ *
          incrementMembraneStrain G η₀ ζ α β y * incrementMembraneStrain G η₀ ζ σ τ y) *
        areaElement G.θ y) = (ε / 2) * I_a A1 A1 :=
    (congrArg (fun g : ℝ² → ℝ ↦ ∫ y in (G.Ω : Set ℝ²), g y) hfnA1).trans
      (integral_elasticity_sum_eq G lam mu (ε / 2) A1 A1)
  have hfnR1_int :
      (∫ y in (G.Ω : Set ℝ²), ((ε ^ 3 / 6) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
        elasticityTensor G lam mu y α β σ τ *
          modifiedBendingStrain G ζ α β y * modifiedBendingStrain G ζ σ τ y) *
        areaElement G.θ y) = (ε ^ 3 / 6) * I_a R1 R1 :=
    (congrArg (fun g : ℝ² → ℝ ↦ ∫ y in (G.Ω : Set ℝ²), g y) hfnR1).trans
      (integral_elasticity_sum_eq G lam mu (ε ^ 3 / 6) R1 R1)
  have h_alg :
      totalEnergy G ε lam mu f (η₀ + ζ) =
        totalEnergy G ε lam mu f η₀ + firstVariation G ε lam mu f η₀ ζ +
          (ε / 2) * I_a A1 A1 + (ε / 2) * I_a G0 Q1 + (ε ^ 3 / 6) * I_a R1 R1 := by
    have h1' : totalEnergy G ε lam mu f (η₀ + ζ) =
        totalEnergy G ε lam mu f η₀ +
          (firstVariation G ε lam mu f η₀ ζ +
            ((ε / 2) * (I_a L1 L1 + I_a G0 Q1) + (ε ^ 3 / 6) * I_a R1 R1) +
            ((ε / 2) * I_a L1 Q1) + ((ε / 8) * I_a Q1 Q1)) :=
      sub_eq_iff_eq_add'.mp h1
    rw [h1', hA1_quad]
    ring
  have h_step2 :
      totalEnergy G ε lam mu f η₀ + firstVariation G ε lam mu f η₀ ζ +
        (ε / 2) * I_a A1 A1 + (ε / 2) * I_a G0 Q1 + (ε ^ 3 / 6) * I_a R1 R1 =
      totalEnergy G ε lam mu f η₀ + firstVariation G ε lam mu f η₀ ζ +
        (∫ y in (G.Ω : Set ℝ²),
          ((ε / 2) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
            elasticityTensor G lam mu y α β σ τ *
              incrementMembraneStrain G η₀ ζ α β y *
              incrementMembraneStrain G η₀ ζ σ τ y) * areaElement G.θ y) +
        (ε / 2) * (4 * lam * mu / (lam + 2 * mu)) *
          (∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
            ∫ y in (G.Ω : Set ℝ²),
              invFirstFundForm G.θ y α β * invFirstFundForm G.θ y σ τ *
                modifiedMembraneStrain G η₀ α β y *
                W1p.value (normalRot G ζ σ).1 y *
                W1p.value (normalRot G ζ τ).1 y * areaElement G.θ y) +
        2 * ε * mu *
          (∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
            ∫ y in (G.Ω : Set ℝ²),
              invFirstFundForm G.θ y α σ * invFirstFundForm G.θ y β τ *
                modifiedMembraneStrain G η₀ α β y *
                W1p.value (normalRot G ζ σ).1 y *
                W1p.value (normalRot G ζ τ).1 y * areaElement G.θ y) +
        (∫ y in (G.Ω : Set ℝ²),
          ((ε ^ 3 / 6) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
            elasticityTensor G lam mu y α β σ τ *
              modifiedBendingStrain G ζ α β y *
              modifiedBendingStrain G ζ σ τ y) * areaElement G.θ y) :=
    congrArg₂ (· + ·)
      ((congrArg₂ (· + ·)
        (congrArg (totalEnergy G ε lam mu f η₀ + firstVariation G ε lam mu f η₀ ζ + ·)
          hfnA1_int.symm)
        hQ1_decomp).trans (add_assoc _ _ _).symm)
      hfnR1_int.symm
  exact h_alg.trans h_step2

/-- Taylor expansion of `J_{BS}(η)` around a critical point `η₀ ∈ 𝕏₀` with increment
`ζ := η - η₀` (Section 4, Proof of Theorem 4.2, Step 2, `\eqref{s4-t2-e7}` of `main.tex`). -/
theorem totalEnergy_taylor_at_critical (G : ShellGeometry) (ε lam mu : ℝ) (f : ForceField G)
    {η₀ : AdmissibleSpace G} (hcrit : ∀ ζ : AdmissibleSpace G, firstVariation G ε lam mu f η₀ ζ = 0)
    (η : AdmissibleSpace G) :
    let ζ := η - η₀
    totalEnergy G ε lam mu f η =
      totalEnergy G ε lam mu f η₀ +
        (∫ y in (G.Ω : Set ℝ²),
          ((ε / 2) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
            elasticityTensor G lam mu y α β σ τ *
              incrementMembraneStrain G η₀ ζ α β y *
              incrementMembraneStrain G η₀ ζ σ τ y) * areaElement G.θ y) +
        (ε / 2) * (4 * lam * mu / (lam + 2 * mu)) *
          (∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
            ∫ y in (G.Ω : Set ℝ²),
              invFirstFundForm G.θ y α β * invFirstFundForm G.θ y σ τ *
                modifiedMembraneStrain G η₀ α β y *
                W1p.value (normalRot G ζ σ).1 y *
                W1p.value (normalRot G ζ τ).1 y * areaElement G.θ y) +
        2 * ε * mu *
          (∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
            ∫ y in (G.Ω : Set ℝ²),
              invFirstFundForm G.θ y α σ * invFirstFundForm G.θ y β τ *
                modifiedMembraneStrain G η₀ α β y *
                W1p.value (normalRot G ζ σ).1 y *
                W1p.value (normalRot G ζ τ).1 y * areaElement G.θ y) +
        (∫ y in (G.Ω : Set ℝ²),
          ((ε ^ 3 / 6) * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
            elasticityTensor G lam mu y α β σ τ *
              modifiedBendingStrain G ζ α β y *
              modifiedBendingStrain G ζ σ τ y) * areaElement G.θ y) := by
  intro ζ
  have heq := totalEnergy_add_eq G ε lam mu f η₀ ζ
  have hadd : η₀ + ζ = η := add_sub_cancel η₀ η
  rw [hadd, hcrit ζ, add_zero] at heq
  exact heq

end FirstVariationAndTaylor

end Papers.arxiv_2411_17405

end
