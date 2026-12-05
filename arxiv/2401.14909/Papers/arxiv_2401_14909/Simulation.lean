module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Aspeel, Necmiye Ozay, "A Simulation
   Preorder for Koopman-like Lifted Control Systems", arXiv:2401.14909 (v1),
   https://arxiv.org/abs/2401.14909. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2401_14909.LiftedSystem

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Simulation Preorder Between Lifted Systems, Behavior Containment, and Unlifted Simulation

Formalizes Section 3.2 (simulation and refinement relation $\preceq_\rho$ and $\preceq$ between
lifted control systems, domain inclusion, Remark 1 on the candidate map
$\psi_{\mathcal{Y}}(\psi_{\mathcal{Z}}^{-1}[z])$, the preorder theorem, open-loop behavior
inclusion, closed-loop behavior inclusion, and specification satisfaction transfer) and Section 3.3
(characterization of simulating an unlifted system via $\psi_{\mathcal{Z}}^{-1}$, together with
connections to Koopman over-approximations and approximate immersions) of Antoine Aspeel and
Necmiye Ozay, *A Simulation Preorder for Koopman-like Lifted Control Systems*
(`arXiv:2401.14909v1`).

## Main declarations

- `Papers.arxiv_2401_14909.setValuedId`, `Papers.arxiv_2401_14909.setValuedComp`,
  `Papers.arxiv_2401_14909.preimageRefinement`,
  `Papers.arxiv_2401_14909.LiftedSystem.RefinesWith`,
  `Papers.arxiv_2401_14909.LiftedSystem.Refines`
- `Papers.arxiv_2401_14909.LiftedSystem.RefinesWith.setValuedImage_domain_subset`,
  `Papers.arxiv_2401_14909.LiftedSystem.candidateRefinement`,
  `Papers.arxiv_2401_14909.LiftedSystem.candidateRefinement_psi_cond`,
  `Papers.arxiv_2401_14909.LiftedSystem.candidateRefinement_output_cond`,
  `Papers.arxiv_2401_14909.LiftedSystem.not_refinesWith_candidateRefinement_of_not_subset`,
  `Papers.arxiv_2401_14909.LiftedSystem.not_refinesWith_candidate_of_volume_pos`,
  `Papers.arxiv_2401_14909.LiftedSystem.not_refinesWith_candidate_of_diff_volume_pos`
- `Papers.arxiv_2401_14909.LiftedSystem.refinesWith_id`,
  `Papers.arxiv_2401_14909.LiftedSystem.RefinesWith.trans`,
  `Papers.arxiv_2401_14909.LiftedSystem.refines_refl`,
  `Papers.arxiv_2401_14909.LiftedSystem.Refines.trans`
- `Papers.arxiv_2401_14909.LiftedSystem.RefinesWith.exists_step`,
  `Papers.arxiv_2401_14909.LiftedSystem.RefinesWith.exists_solutionOn`,
  `Papers.arxiv_2401_14909.LiftedSystem.RefinesWith.behavior_subset`,
  `Papers.arxiv_2401_14909.LiftedSystem.Refines.behavior_subset`
- `Papers.arxiv_2401_14909.LiftedSystem.Refines.closedLoopBehavior_subset`,
  `Papers.arxiv_2401_14909.LiftedSystem.Refines.satisfies_of_satisfies`
- `Papers.arxiv_2401_14909.System.toLiftedSystem_refinesWith_preimage_iff`,
  `Papers.arxiv_2401_14909.LiftedSystem.IsUnlifted.refinesWith_preimage_iff`,
  `Papers.arxiv_2401_14909.System.toLiftedSystem_refines_of_unlifted_cond`,
  `Papers.arxiv_2401_14909.IsKoopmanOverApproximation`,
  `Papers.arxiv_2401_14909.IsApproximateImmersion`

## Source correspondence

In `arxiv_v2.tex` (`arXiv:2401.14909v1`):
- `\label{sec:simulation}`, `\label{eq:order:block}` (lines 152–163):
  `LiftedSystem.RefinesWith`, `LiftedSystem.Refines`.
- Quantifier form of `\eqref{eq:order:dyn}`, and non-blocking remark
  (lines 165–181): `LiftedSystem.dyn_cond_iff_forall`,
  `LiftedSystem.RefinesWith.setValuedImage_domain_subset`,
  `LiftedSystem.block_cond_of_nonempty`.
- Unlabeled Remark on $\rho(z) = \psi_{\mathcal{Y}}(\psi_{\mathcal{Z}}^{-1}[z])$ (lines 182–184):
  `LiftedSystem.candidateRefinement`, `LiftedSystem.candidateRefinement_psi_cond`,
  `LiftedSystem.candidateRefinement_output_cond`,
  `LiftedSystem.candidateRefinement_setValuedImage_subset_range`,
  `LiftedSystem.candidateRefinement_setValuedImage_subset_image_of_subset_domain`,
  `LiftedSystem.not_refinesWith_candidateRefinement_of_not_subset`,
  `LiftedSystem.not_refinesWith_candidate_of_diff_volume_pos`.
- Unlabeled Theorem that $\preceq$ is a preorder (lines 187–201): `LiftedSystem.refinesWith_id`,
  `LiftedSystem.RefinesWith.trans`, `LiftedSystem.refines_refl`, `LiftedSystem.Refines.trans`.
- `\label{thm:behavior}` and Statement (**S**) (lines 206–237):
  `LiftedSystem.RefinesWith.exists_step`, `LiftedSystem.RefinesWith.exists_solutionOn`,
  `LiftedSystem.RefinesWith.behavior_subset`, `LiftedSystem.Refines.behavior_subset`.
- `\label{thm:closedLoopBahavior}` (lines 241–251):
  `LiftedSystem.RefinesWith.closedLoopBehavior_subset`,
  `LiftedSystem.Refines.closedLoopBehavior_subset`.
- Unlabeled Corollary on specification satisfaction (lines 255–257):
  `LiftedSystem.RefinesWith.satisfies_of_satisfies`,
  `LiftedSystem.Refines.satisfies_of_satisfies`.
- `\label{thm:unlifted}`, `\label{eq:unlifted:aux}` (lines 264–291):
  `System.unliftedAuxCond`, `System.unliftedCond`, `System.unliftedCond_iff_unliftedAuxCond`,
  `System.toLiftedSystem_refinesWith_preimage_iff`,
  `LiftedSystem.IsUnlifted.refinesWith_preimage_iff`,
  `System.toLiftedSystem_refines_of_unlifted_cond`.
- Koopman over-approximation and approximate immersion bridges (lines 295–296):
  `IsKoopmanOverApproximation`, `IsApproximateImmersion`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2401_14909

open Set Function Matrix
open scoped Pointwise

/-! ### Set-Valued Identity, Composition, and Preimage Refinement Maps -/

section SetValuedMaps

variable {α β γ : Type*}

/-- The identity set-valued map `I : y ↦ {y}`. -/
def setValuedId (α : Type*) : α → Set α :=
  fun y ↦ {y}

@[simp, grind =]
theorem setValuedId_apply (y : α) :
    setValuedId α y = {y} := rfl

@[simp]
theorem setValuedImage_setValuedId (S : Set α) :
    setValuedImage (setValuedId α) S = S := by
  ext y
  simp

/-- Composition `(ρ₁₂ ∘ ρ₂₃)(z) = ⋃ y ∈ ρ₂₃(z), ρ₁₂(y)` of two set-valued maps
`ρ₁₂ : β → Set α` and `ρ₂₃ : γ → Set β`. -/
def setValuedComp (ρ₁₂ : β → Set α) (ρ₂₃ : γ → Set β) : γ → Set α :=
  fun z ↦ setValuedImage ρ₁₂ (ρ₂₃ z)

theorem setValuedComp_def (ρ₁₂ : β → Set α) (ρ₂₃ : γ → Set β) (z : γ) :
    setValuedComp ρ₁₂ ρ₂₃ z = setValuedImage ρ₁₂ (ρ₂₃ z) := rfl

@[simp, grind =]
theorem mem_setValuedComp_iff {ρ₁₂ : β → Set α} {ρ₂₃ : γ → Set β} {z : γ} {x : α} :
    x ∈ setValuedComp ρ₁₂ ρ₂₃ z ↔ ∃ y ∈ ρ₂₃ z, x ∈ ρ₁₂ y := by
  simp [setValuedComp]

@[simp]
theorem setValuedImage_setValuedComp (ρ₁₂ : β → Set α) (ρ₂₃ : γ → Set β) (S : Set γ) :
    setValuedImage (setValuedComp ρ₁₂ ρ₂₃) S =
      setValuedImage ρ₁₂ (setValuedImage ρ₂₃ S) := by
  ext x
  simp only [mem_setValuedImage_iff, mem_setValuedComp_iff]
  constructor
  · rintro ⟨z, hz, y, hyz, hxy⟩
    exact ⟨y, ⟨z, hz, hyz⟩, hxy⟩
  · rintro ⟨y, ⟨z, hz, hyz⟩, hxy⟩
    exact ⟨z, hz, y, hyz, hxy⟩

/-- The preimage set-valued map `ψ⁻¹ : z ↦ {x | ψ(x) = z}`. -/
def preimageRefinement (ψ : α → β) : β → Set α :=
  fun z ↦ ψ ⁻¹' {z}

@[simp, grind =]
theorem mem_preimageRefinement_iff {ψ : α → β} {z : β} {x : α} :
    x ∈ preimageRefinement ψ z ↔ ψ x = z := Iff.rfl

@[simp]
theorem setValuedImage_preimageRefinement (ψ : α → β) (S : Set β) :
    setValuedImage (preimageRefinement ψ) S = ψ ⁻¹' S := by
  ext x
  simp [preimageRefinement]

end SetValuedMaps

/-! ### Section 3.2: Simulation Between Lifted Systems -/

section SimulationRelation

variable {nX : ℕ} {U_amb : Type*} {X : Set (Fin nX → ℝ)} {U : Set U_amb}
variable {nY nZ n1 n2 n3 : ℕ}

/-- Given two lifted systems `LifSys_Y` and `LifSys_Z` with the same output set `X` and input set
`U`, `LifSys_Z` simulates `LifSys_Y` with refinement map `ρ : ℝ^{n_Z} ⇉ ℝ^{n_Y}` (or `LifSys_Y`
refines `LifSys_Z` via `ρ`, written `LifSys_Y ≼_ρ LifSys_Z`) if conditions (4a)–(4d) hold. -/
structure LiftedSystem.RefinesWith (lsysY : LiftedSystem X U nY)
    (lsysZ : LiftedSystem X U nZ) (ρ : (Fin nZ → ℝ) → Set (Fin nY → ℝ)) : Prop where
  /-- Condition (4a): `∀ x ∈ X, ψ_Y(x) ∈ ρ(ψ_Z(x))`. -/
  psi_cond : ∀ x ∈ X, lsysY.ψ x ∈ ρ (lsysZ.ψ x)
  /-- Condition (4b): `∀ (z, u) ∈ D_Z × U, f_Y(ρ(z), u) ⊆ ρ(f_Z(z, u))`. -/
  dyn_cond : ∀ z ∈ lsysZ.domain, ∀ u ∈ U,
    setValuedImage2 lsysY.f (ρ z) u ⊆ setValuedImage ρ (lsysZ.f z u)
  /-- Condition (4c): `∀ z ∈ ℝ^{n_Z}, g_Y(ρ(z)) ⊆ {g_Z(z)}`. -/
  output_cond : ∀ z : Fin nZ → ℝ, lsysY.g '' ρ z ⊆ {lsysZ.g z}
  /-- Condition (4d): `∀ (z, u) ∈ D_Z × U, ∀ y ∈ ρ(z), f_Y(y, u) = ∅ → f_Z(z, u) = ∅`. -/
  block_cond : ∀ z ∈ lsysZ.domain, ∀ u ∈ U, ∀ y ∈ ρ z,
    lsysY.f y u = ∅ → lsysZ.f z u = ∅

/-- `LifSys_Z` simulates `LifSys_Y` (written `LifSys_Y ≼ LifSys_Z`) if there exists a set-valued
refinement map `ρ : ℝ^{n_Z} ⇉ ℝ^{n_Y}` such that `LifSys_Y ≼_ρ LifSys_Z`. -/
def LiftedSystem.Refines (lsysY : LiftedSystem X U nY)
    (lsysZ : LiftedSystem X U nZ) : Prop :=
  ∃ ρ : (Fin nZ → ℝ) → Set (Fin nY → ℝ), lsysY.RefinesWith lsysZ ρ

theorem LiftedSystem.refines_def (lsysY : LiftedSystem X U nY)
    (lsysZ : LiftedSystem X U nZ) :
    lsysY.Refines lsysZ =
      ∃ ρ : (Fin nZ → ℝ) → Set (Fin nY → ℝ), lsysY.RefinesWith lsysZ ρ := rfl

@[simp, grind =]
theorem LiftedSystem.refines_iff {lsysY : LiftedSystem X U nY}
    {lsysZ : LiftedSystem X U nZ} :
    lsysY.Refines lsysZ ↔
      ∃ ρ : (Fin nZ → ℝ) → Set (Fin nY → ℝ), lsysY.RefinesWith lsysZ ρ := Iff.rfl

/-- Condition (4a) ensures that any initial states `y₀ = ψ_Y(x₀)` and `z₀ = ψ_Z(x₀)` corresponding
to the same initial output `x₀ ∈ X` satisfy `y₀ ∈ ρ(z₀)`. -/
theorem LiftedSystem.RefinesWith.init_mem_of_eq_ψ
    {lsysY : LiftedSystem X U nY} {lsysZ : LiftedSystem X U nZ}
    {ρ : (Fin nZ → ℝ) → Set (Fin nY → ℝ)} (href : lsysY.RefinesWith lsysZ ρ)
    {x₀ : Fin nX → ℝ} (hx₀ : x₀ ∈ X)
    {y₀ : Fin nY → ℝ} {z₀ : Fin nZ → ℝ}
    (hy₀ : y₀ = lsysY.ψ x₀) (hz₀ : z₀ = lsysZ.ψ x₀) :
    y₀ ∈ ρ z₀ := by
  rw [hy₀, hz₀]
  exact href.psi_cond x₀ hx₀

/-- Quantifier reformulation of condition (4b): `f_Y(ρ(z), u) ⊆ ρ(f_Z(z, u))` holds for all
`(z, u) ∈ D_Z × U` if and only if for all `(z, u) ∈ D_Z × U`, `y ∈ ρ(z)`, and `y⁺ ∈ f_Y(y, u)`,
there exists `z⁺ ∈ f_Z(z, u)` such that `y⁺ ∈ ρ(z⁺)`. -/
theorem LiftedSystem.dyn_cond_iff_forall (lsysY : LiftedSystem X U nY)
    (lsysZ : LiftedSystem X U nZ) (ρ : (Fin nZ → ℝ) → Set (Fin nY → ℝ)) :
    (∀ z ∈ lsysZ.domain, ∀ u ∈ U,
      setValuedImage2 lsysY.f (ρ z) u ⊆ setValuedImage ρ (lsysZ.f z u)) ↔
      (∀ z ∈ lsysZ.domain, ∀ u ∈ U, ∀ y ∈ ρ z, ∀ yPlus ∈ lsysY.f y u,
        ∃ zPlus ∈ lsysZ.f z u, yPlus ∈ ρ zPlus) := by
  constructor
  · intro h z hz u hu y hy yPlus hyPlus
    have hmem : yPlus ∈ setValuedImage ρ (lsysZ.f z u) :=
      h z hz u hu (mem_setValuedImage2_iff.mpr ⟨y, hy, hyPlus⟩)
    exact mem_setValuedImage_iff.mp hmem
  · intro h z hz u hu yPlus hyPlus
    rcases mem_setValuedImage2_iff.mp hyPlus with ⟨y, hy, hyPlus'⟩
    exact mem_setValuedImage_iff.mpr (h z hz u hu y hy yPlus hyPlus')

/-- Condition (4c) implies that any `y ∈ ρ(z)` has the same output as `z`: `g_Y(y) = g_Z(z)`. -/
theorem LiftedSystem.RefinesWith.g_eq_of_mem
    {lsysY : LiftedSystem X U nY} {lsysZ : LiftedSystem X U nZ}
    {ρ : (Fin nZ → ℝ) → Set (Fin nY → ℝ)} (href : lsysY.RefinesWith lsysZ ρ)
    {z : Fin nZ → ℝ} {y : Fin nY → ℝ} (hy : y ∈ ρ z) :
    lsysY.g y = lsysZ.g z := by
  have hmem : lsysY.g y ∈ ({lsysZ.g z} : Set (Fin nX → ℝ)) :=
    href.output_cond z ⟨y, hy, rfl⟩
  exact mem_singleton_iff.mp hmem

/-- Pointwise domain preservation: if `z ∈ D_Z` and `y ∈ ρ(z)`, then `y ∈ D_Y`. -/
theorem LiftedSystem.RefinesWith.mem_domain_of_mem
    {lsysY : LiftedSystem X U nY} {lsysZ : LiftedSystem X U nZ}
    {ρ : (Fin nZ → ℝ) → Set (Fin nY → ℝ)} (href : lsysY.RefinesWith lsysZ ρ)
    {z : Fin nZ → ℝ} (hz : z ∈ lsysZ.domain) {y : Fin nY → ℝ} (hy : y ∈ ρ z) :
    y ∈ lsysY.domain := by
  rw [LiftedSystem.mem_domain_iff, href.g_eq_of_mem hy]
  exact hz

/-- Equation (5): condition (4c) implies `ρ(D_Z) ⊆ D_Y`. -/
theorem LiftedSystem.RefinesWith.setValuedImage_domain_subset
    {lsysY : LiftedSystem X U nY} {lsysZ : LiftedSystem X U nZ}
    {ρ : (Fin nZ → ℝ) → Set (Fin nY → ℝ)} (href : lsysY.RefinesWith lsysZ ρ) :
    setValuedImage ρ lsysZ.domain ⊆ lsysY.domain := by
  intro y hy
  rcases mem_setValuedImage_iff.mp hy with ⟨z, hz, hyz⟩
  exact href.mem_domain_of_mem hz hyz

/-- If the dynamics `f_Y(y, u)` is non-blocking for all `y ∈ ℝ^{n_Y}` and `u ∈ U`, then blocking
condition (4d) holds automatically. -/
theorem LiftedSystem.block_cond_of_nonempty (lsysY : LiftedSystem X U nY)
    (lsysZ : LiftedSystem X U nZ) (ρ : (Fin nZ → ℝ) → Set (Fin nY → ℝ))
    (hnonempty : ∀ y : Fin nY → ℝ, ∀ u ∈ U, (lsysY.f y u).Nonempty) :
    ∀ z ∈ lsysZ.domain, ∀ u ∈ U, ∀ y ∈ ρ z, lsysY.f y u = ∅ → lsysZ.f z u = ∅ := by
  intro z _hz u hu y _hy hfy
  exact False.elim ((hnonempty y u hu).ne_empty hfy)

/-! #### Remark 1: The candidate refinement map `ρ(z) = ψ_Y(ψ_Z⁻¹[z])` -/

/-- The candidate refinement map `ρ(z) = ψ_Y(ψ_Z⁻¹[{z}])` discussed in Remark 1. -/
def LiftedSystem.candidateRefinement (lsysY : LiftedSystem X U nY)
    (lsysZ : LiftedSystem X U nZ) : (Fin nZ → ℝ) → Set (Fin nY → ℝ) :=
  fun z ↦ lsysY.ψ '' (lsysZ.ψ ⁻¹' {z})

theorem LiftedSystem.candidateRefinement_def (lsysY : LiftedSystem X U nY)
    (lsysZ : LiftedSystem X U nZ) :
    lsysY.candidateRefinement lsysZ = fun z ↦ lsysY.ψ '' (lsysZ.ψ ⁻¹' {z}) := rfl

@[simp, grind =]
theorem LiftedSystem.candidateRefinement_apply (lsysY : LiftedSystem X U nY)
    (lsysZ : LiftedSystem X U nZ) (z : Fin nZ → ℝ) :
    lsysY.candidateRefinement lsysZ z = lsysY.ψ '' (lsysZ.ψ ⁻¹' {z}) := rfl

/-- Remark 1: the candidate refinement map `ρ(z) = ψ_Y(ψ_Z⁻¹[{z}])` always satisfies condition
(4a). -/
theorem LiftedSystem.candidateRefinement_psi_cond (lsysY : LiftedSystem X U nY)
    (lsysZ : LiftedSystem X U nZ) :
    ∀ x ∈ X, lsysY.ψ x ∈ lsysY.candidateRefinement lsysZ (lsysZ.ψ x) := by
  intro x _hx
  exact ⟨x, rfl, rfl⟩

/-- Remark 1: the candidate refinement map `ρ(z) = ψ_Y(ψ_Z⁻¹[{z}])` always satisfies condition
(4c). -/
theorem LiftedSystem.candidateRefinement_output_cond (lsysY : LiftedSystem X U nY)
    (lsysZ : LiftedSystem X U nZ) :
    ∀ z : Fin nZ → ℝ, lsysY.g '' lsysY.candidateRefinement lsysZ z ⊆ {lsysZ.g z} := by
  rintro z _ ⟨y, ⟨x, hzx, rfl⟩, rfl⟩
  have hzx' : lsysZ.ψ x = z := hzx
  rw [mem_singleton_iff, lsysY.g_ψ, ← hzx', lsysZ.g_ψ]

/-- Remark 1: for any `S ⊆ ℝ^{n_Z}`, `ρ(S)` under `candidateRefinement` lies in `range ψ_Y`. -/
theorem LiftedSystem.candidateRefinement_setValuedImage_subset_range
    (lsysY : LiftedSystem X U nY) (lsysZ : LiftedSystem X U nZ)
    (S : Set (Fin nZ → ℝ)) :
    setValuedImage (lsysY.candidateRefinement lsysZ) S ⊆ range lsysY.ψ := by
  rintro y hy
  rcases mem_setValuedImage_iff.mp hy with ⟨z, _hz, x, _hx, rfl⟩
  exact mem_range_self x

/-- Remark 1: whenever `S ⊆ D_Z`, `ρ(S)` under `candidateRefinement` is included in `ψ_Y(X)`. -/
theorem LiftedSystem.candidateRefinement_setValuedImage_subset_image_of_subset_domain
    (lsysY : LiftedSystem X U nY) (lsysZ : LiftedSystem X U nZ)
    {S : Set (Fin nZ → ℝ)} (hS : S ⊆ lsysZ.domain) :
    setValuedImage (lsysY.candidateRefinement lsysZ) S ⊆ lsysY.ψ '' X := by
  rintro y hy
  rcases mem_setValuedImage_iff.mp hy with ⟨z, hz, x, hzx, rfl⟩
  have hzx' : lsysZ.ψ x = z := hzx
  have hxX : x ∈ X := by
    have hmem : lsysZ.ψ x ∈ lsysZ.domain := hzx' ▸ hS hz
    exact (lsysZ.ψ_mem_domain_iff).mp hmem
  exact ⟨x, hxX, rfl⟩

/-- Remark 1: for the candidate refinement map `ρ(z) = ψ_Y(ψ_Z⁻¹[{z}])`, the right-hand side
`ρ(f_Z(z, u))` of condition (4b) is always contained in `range(ψ_Y)` (and in `ψ_Y(X)` whenever
`f_Z(z, u) ⊆ D_Z`), so condition (4b) fails whenever `f_Y(ψ_Y(x), u) ⊄ range(ψ_Y)`. -/
theorem LiftedSystem.not_refinesWith_candidateRefinement_of_not_subset
    (lsysY : LiftedSystem X U nY) (lsysZ : LiftedSystem X U nZ)
    {x : Fin nX → ℝ} (hx : x ∈ X) {u : U_amb} (hu : u ∈ U)
    (hnotsub : ¬ (lsysY.f (lsysY.ψ x) u ⊆ range lsysY.ψ)) :
    ¬ lsysY.RefinesWith lsysZ (lsysY.candidateRefinement lsysZ) := by
  intro href
  apply hnotsub
  intro yPlus hyPlus
  have hz : lsysZ.ψ x ∈ lsysZ.domain := (lsysZ.ψ_mem_domain_iff).mpr hx
  have hy : lsysY.ψ x ∈ lsysY.candidateRefinement lsysZ (lsysZ.ψ x) :=
    lsysY.candidateRefinement_psi_cond lsysZ x hx
  have hmem : yPlus ∈ setValuedImage (lsysY.candidateRefinement lsysZ)
      (lsysZ.f (lsysZ.ψ x) u) :=
    href.dyn_cond (lsysZ.ψ x) hz u hu (mem_setValuedImage2_iff.mpr ⟨lsysY.ψ x, hy, hyPlus⟩)
  exact lsysY.candidateRefinement_setValuedImage_subset_range lsysZ _ hmem

/-- A differentiable map `ℝ^{n_X} → ℝ^{n_Y}` with `n_X < n_Y` has a Lebesgue-null range in
`ℝ^{n_Y}`. -/
theorem volume_range_eq_zero_of_differentiable {mX mY : ℕ} (hm : mX < mY)
    {ψ : (Fin mX → ℝ) → (Fin mY → ℝ)} (hdiff : Differentiable ℝ ψ) :
    MeasureTheory.volume (range ψ) = 0 := by
  let L : (Fin mY → ℝ) →L[ℝ] (Fin mX → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin mX ↦ ContinuousLinearMap.proj (Fin.castLE hm.le i)
  let Ψ : (Fin mY → ℝ) → (Fin mY → ℝ) := fun z ↦ ψ (L z)
  have hrange : range ψ = Ψ '' univ := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨fun j ↦ if hj : j.1 < mX then x ⟨j.1, hj⟩ else 0, mem_univ _, ?_⟩
      dsimp only [Ψ, L]
      congr 1
      ext i
      simp [i.2]
    · rintro ⟨z, _hz, rfl⟩
      exact ⟨L z, rfl⟩
  rw [hrange]
  refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero MeasureTheory.volume
    (f' := fun z ↦ (fderiv ℝ ψ (L z)).comp L) (fun z _hz ↦ ?_) (fun z _hz ↦ ?_)
  · exact (HasFDerivAt.comp z (hdiff (L z)).hasFDerivAt L.hasFDerivAt).hasFDerivWithinAt
  · let e : Fin mY → ℝ := Pi.single ⟨mX, hm⟩ (1 : ℝ)
    have he_ne : e ≠ 0 := by
      intro h0
      have h1 : e ⟨mX, hm⟩ = (0 : Fin mY → ℝ) ⟨mX, hm⟩ := congrFun h0 _
      simp [e] at h1
    have hLe : L e = 0 := by
      ext i
      have hne : Fin.castLE hm.le i ≠ ⟨mX, hm⟩ := by
        intro h
        have hv : i.1 = mX := congrArg Fin.val h
        omega
      dsimp only [L]
      simp [e, Pi.single_eq_of_ne hne]
    by_contra hdet
    let eqv := ((fderiv ℝ ψ (L z)).comp L).toContinuousLinearEquivOfDetNeZero hdet
    have heq : eqv e = eqv 0 := by
      simp [eqv, ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero_apply, hLe]
    exact he_ne (eqv.injective heq)

/-- Remark 1: if `LifSys_Y` has affine-type dynamics `{A_Y y + B_Y u} + W_Y` with `W_Y` of
positive Lebesgue volume, `X` and `U'` are nonempty, and `range ψ_Y` has Lebesgue measure zero, then
the candidate refinement map `ρ(z) = ψ_Y(ψ_Z⁻¹[z])` cannot satisfy `LifSys_Y ≼_ρ LifSys_Z`. -/
theorem LiftedSystem.not_refinesWith_candidate_of_volume_pos
    {nU : ℕ} {U' : Set (Fin nU → ℝ)}
    (lsysY : LiftedSystem X U' nY) (lsysZ : LiftedSystem X U' nZ)
    (hX : X.Nonempty) (hU : U'.Nonempty)
    (A_Y : Matrix (Fin nY) (Fin nY) ℝ) (B_Y : Matrix (Fin nY) (Fin nU) ℝ)
    (W_Y : Set (Fin nY → ℝ))
    (hfY : ∀ y u, lsysY.f y u = {A_Y *ᵥ y + B_Y *ᵥ u} + W_Y)
    (hvolW : 0 < MeasureTheory.volume W_Y)
    (hvolΨ : MeasureTheory.volume (range lsysY.ψ) = 0) :
    ¬ lsysY.RefinesWith lsysZ (lsysY.candidateRefinement lsysZ) := by
  rcases hX with ⟨x₀, hx₀⟩
  rcases hU with ⟨u₀, hu₀⟩
  refine lsysY.not_refinesWith_candidateRefinement_of_not_subset lsysZ hx₀ hu₀ ?_
  intro hsub
  have htranslate :
      lsysY.f (lsysY.ψ x₀) u₀ =
        ((A_Y *ᵥ lsysY.ψ x₀ + B_Y *ᵥ u₀) +ᵥ ·) '' W_Y := by
    rw [hfY]
    ext y
    simp [vadd_eq_add, add_comm]
  have hvol_eq : MeasureTheory.volume (lsysY.f (lsysY.ψ x₀) u₀) = MeasureTheory.volume W_Y := by
    rw [htranslate, Set.image_vadd, MeasureTheory.measure_vadd]
  have hle : MeasureTheory.volume W_Y ≤ 0 := by
    rw [← hvol_eq, ← hvolΨ]
    exact MeasureTheory.measure_mono hsub
  exact not_le_of_gt hvolW hle

/-- Remark 1 (`arxiv_v2.tex:184`): if `n_X < n_Y`, `ψ_Y` is differentiable (e.g., polynomial), `X`
and `U'` are nonempty, and `LifSys_Y` is affine with positive-volume disturbance set `W_Y`, then
the candidate refinement map `ρ(z) = ψ_Y(ψ_Z⁻¹[z])` cannot satisfy `LifSys_Y ≼_ρ LifSys_Z`. -/
theorem LiftedSystem.not_refinesWith_candidate_of_diff_volume_pos
    {nU : ℕ} {U' : Set (Fin nU → ℝ)}
    (lsysY : LiftedSystem X U' nY) (lsysZ : LiftedSystem X U' nZ)
    (hn : nX < nY) (hX : X.Nonempty) (hU : U'.Nonempty)
    (hdiff : Differentiable ℝ lsysY.ψ)
    (A_Y : Matrix (Fin nY) (Fin nY) ℝ) (B_Y : Matrix (Fin nY) (Fin nU) ℝ)
    (W_Y : Set (Fin nY → ℝ))
    (hfY : ∀ y u, lsysY.f y u = {A_Y *ᵥ y + B_Y *ᵥ u} + W_Y)
    (hvolW : 0 < MeasureTheory.volume W_Y) :
    ¬ lsysY.RefinesWith lsysZ (lsysY.candidateRefinement lsysZ) :=
  lsysY.not_refinesWith_candidate_of_volume_pos lsysZ hX hU A_Y B_Y W_Y hfY hvolW
    (volume_range_eq_zero_of_differentiable hn hdiff)


/-! #### Theorem 1: The simulation relation `≼` is a preorder -/

/-- Reflexivity of `≼_I`: every lifted system refines itself via the identity refinement map
`I(y) = {y}`. -/
theorem LiftedSystem.refinesWith_id (lsys : LiftedSystem X U nY) :
    lsys.RefinesWith lsys (setValuedId (Fin nY → ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x _hx
    simp
  · intro z _hz u _hu
    simp
  · intro z
    simp
  · intro z _hz u _hu y hy hfy
    rw [setValuedId_apply, mem_singleton_iff] at hy
    subst hy
    exact hfy

/-- Reflexivity of `≼`: `LifSys_Y ≼ LifSys_Y`. -/
theorem LiftedSystem.refines_refl (lsys : LiftedSystem X U nY) :
    lsys.Refines lsys :=
  ⟨setValuedId (Fin nY → ℝ), lsys.refinesWith_id⟩

/-- Transitivity of `≼_ρ`: if `LifSys_1 ≼_{ρ₁₂} LifSys_2` and `LifSys_2 ≼_{ρ₂₃} LifSys_3`, then
`LifSys_1 ≼_{ρ₁₂ ∘ ρ₂₃} LifSys_3`. -/
theorem LiftedSystem.RefinesWith.trans
    {lsys1 : LiftedSystem X U n1} {lsys2 : LiftedSystem X U n2}
    {lsys3 : LiftedSystem X U n3}
    {ρ₁₂ : (Fin n2 → ℝ) → Set (Fin n1 → ℝ)}
    {ρ₂₃ : (Fin n3 → ℝ) → Set (Fin n2 → ℝ)}
    (h12 : lsys1.RefinesWith lsys2 ρ₁₂) (h23 : lsys2.RefinesWith lsys3 ρ₂₃) :
    lsys1.RefinesWith lsys3 (setValuedComp ρ₁₂ ρ₂₃) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [mem_setValuedComp_iff]
    exact ⟨lsys2.ψ x, h23.psi_cond x hx, h12.psi_cond x hx⟩
  · intro z3 hz3 u hu y1Plus hy1Plus
    rcases mem_setValuedImage2_iff.mp hy1Plus with ⟨y1, hy1, hy1Plus'⟩
    rcases mem_setValuedComp_iff.mp hy1 with ⟨z2, hz2, hy1z2⟩
    have hz2_dom : z2 ∈ lsys2.domain := h23.mem_domain_of_mem hz3 hz2
    have hstep1 : y1Plus ∈ setValuedImage ρ₁₂ (lsys2.f z2 u) :=
      h12.dyn_cond z2 hz2_dom u hu (mem_setValuedImage2_iff.mpr ⟨y1, hy1z2, hy1Plus'⟩)
    rcases mem_setValuedImage_iff.mp hstep1 with ⟨z2Plus, hz2Plus, hy1z2Plus⟩
    have hstep2 : z2Plus ∈ setValuedImage ρ₂₃ (lsys3.f z3 u) :=
      h23.dyn_cond z3 hz3 u hu (mem_setValuedImage2_iff.mpr ⟨z2, hz2, hz2Plus⟩)
    rcases mem_setValuedImage_iff.mp hstep2 with ⟨z3Plus, hz3Plus, hz2z3Plus⟩
    rw [mem_setValuedImage_iff]
    exact ⟨z3Plus, hz3Plus, mem_setValuedComp_iff.mpr ⟨z2Plus, hz2z3Plus, hy1z2Plus⟩⟩
  · rintro z3 _ ⟨y1, hy1, rfl⟩
    rcases mem_setValuedComp_iff.mp hy1 with ⟨z2, hz2, hy1z2⟩
    rw [mem_singleton_iff, h12.g_eq_of_mem hy1z2, h23.g_eq_of_mem hz2]
  · intro z3 hz3 u hu z1 hz1 hf1
    rcases mem_setValuedComp_iff.mp hz1 with ⟨z2, hz2, hz1z2⟩
    have hz2_dom : z2 ∈ lsys2.domain := h23.mem_domain_of_mem hz3 hz2
    have hf2 : lsys2.f z2 u = ∅ := h12.block_cond z2 hz2_dom u hu z1 hz1z2 hf1
    exact h23.block_cond z3 hz3 u hu z2 hz2 hf2

/-- Transitivity of `≼`: if `LifSys_1 ≼ LifSys_2` and `LifSys_2 ≼ LifSys_3`, then
`LifSys_1 ≼ LifSys_3`. -/
theorem LiftedSystem.Refines.trans
    {lsys1 : LiftedSystem X U n1} {lsys2 : LiftedSystem X U n2}
    {lsys3 : LiftedSystem X U n3}
    (h12 : lsys1.Refines lsys2) (h23 : lsys2.Refines lsys3) :
    lsys1.Refines lsys3 := by
  rcases h12 with ⟨ρ₁₂, h12⟩
  rcases h23 with ⟨ρ₂₃, h23⟩
  exact ⟨setValuedComp ρ₁₂ ρ₂₃, h12.trans h23⟩

/-! #### Theorem 2, Theorem 3, and Corollary 1: Inclusion of Open- and Closed-Loop Behaviors -/

/-- Statement (**S**) in the proof of Theorem 2: if `z ∈ ℝ^{n_Z}` satisfies `y(t) ∈ ρ(z)` and
`g_Z(z) = x(t) ∈ X`, and if `y(t + 1) ∈ f_Y(y(t), u(t))` with `u(t) ∈ U` and
`x(t + 1) = g_Y(y(t + 1))`, then there exists `z⁺ ∈ f_Z(z, u(t))` such that `y(t + 1) ∈ ρ(z⁺)` and
`g_Z(z⁺) = x(t + 1)`. -/
theorem LiftedSystem.RefinesWith.exists_step
    {lsysY : LiftedSystem X U nY} {lsysZ : LiftedSystem X U nZ}
    {ρ : (Fin nZ → ℝ) → Set (Fin nY → ℝ)} (href : lsysY.RefinesWith lsysZ ρ)
    {x_t x_next : Fin nX → ℝ} (hx_t : x_t ∈ X)
    {u_t : U_amb} (hu_t : u_t ∈ U)
    {y_t y_next : Fin nY → ℝ} (hy_next : y_next ∈ lsysY.f y_t u_t)
    (hx_next : x_next = lsysY.g y_next)
    {z : Fin nZ → ℝ} (hyz : y_t ∈ ρ z) (hgz : lsysZ.g z = x_t) :
    ∃ zPlus ∈ lsysZ.f z u_t, y_next ∈ ρ zPlus ∧ lsysZ.g zPlus = x_next := by
  have hz_dom : z ∈ lsysZ.domain := by
    rw [LiftedSystem.mem_domain_iff, hgz]
    exact hx_t
  have hmem : y_next ∈ setValuedImage ρ (lsysZ.f z u_t) :=
    href.dyn_cond z hz_dom u_t hu_t (mem_setValuedImage2_iff.mpr ⟨y_t, hyz, hy_next⟩)
  rcases mem_setValuedImage_iff.mp hmem with ⟨zPlus, hzPlus, hy_next_zPlus⟩
  refine ⟨zPlus, hzPlus, hy_next_zPlus, ?_⟩
  rw [hx_next, href.g_eq_of_mem hy_next_zPlus]

/-- Recursive construction of a simulating state trajectory `z` on `[0; T[` from Statement (**S**)
in the proof of Theorem 2. -/
private noncomputable def liftTrajectoryAux
    {lsysY : LiftedSystem X U nY} {lsysZ : LiftedSystem X U nZ}
    {ρ : (Fin nZ → ℝ) → Set (Fin nY → ℝ)} (href : lsysY.RefinesWith lsysZ ρ)
    {T : ℕ∞} {hT : 0 < T}
    {x : discreteIco T → (Fin nX → ℝ)} {u : discreteIco T → U_amb}
    {y : discreteIco T → (Fin nY → ℝ)} (hsolY : lsysY.IsSolutionOn T hT x u y) :
    (t : ℕ) → (ht : (t : ℕ∞) < T) →
      {z : Fin nZ → ℝ // y ⟨t, ht⟩ ∈ ρ z ∧ lsysZ.g z = x ⟨t, ht⟩}
  | 0, ht =>
    ⟨lsysZ.ψ (x ⟨0, ht⟩),
      by
        have h0 : (⟨0, ht⟩ : discreteIco T) = ⟨0, hT⟩ := rfl
        rw [h0, hsolY.2.2.1]
        exact href.psi_cond (x ⟨0, hT⟩) (hsolY.1 ⟨0, hT⟩),
      lsysZ.g_ψ (x ⟨0, ht⟩)⟩
  | t + 1, ht1 =>
    let ht : (t : ℕ∞) < T := mem_discreteIco_of_succ ht1
    let prev := liftTrajectoryAux href hsolY t ht
    let hstep := href.exists_step
      (hsolY.1 ⟨t, ht⟩) (hsolY.2.1 ⟨t, ht⟩)
      (hsolY.2.2.2.1 t ht1) (hsolY.2.2.2.2 ⟨t + 1, ht1⟩)
      prev.2.1 prev.2.2
    ⟨Classical.choose hstep,
      (Classical.choose_spec hstep).2.1,
      (Classical.choose_spec hstep).2.2⟩

/-- Given `LifSys_Y ≼_ρ LifSys_Z` and any solution `(x, u, y)` of `LifSys_Y` on `[0; T[`, there
exists a state sequence `z : [0; T[ → ℝ^{n_Z}` such that `(x, u, z)` is a solution of `LifSys_Z`
on `[0; T[` and `y(t) ∈ ρ(z(t))` for all `t ∈ [0; T[`. -/
theorem LiftedSystem.RefinesWith.exists_solutionOn
    {lsysY : LiftedSystem X U nY} {lsysZ : LiftedSystem X U nZ}
    {ρ : (Fin nZ → ℝ) → Set (Fin nY → ℝ)} (href : lsysY.RefinesWith lsysZ ρ)
    {T : ℕ∞} {hT : 0 < T}
    {x : discreteIco T → (Fin nX → ℝ)} {u : discreteIco T → U_amb}
    {y : discreteIco T → (Fin nY → ℝ)} (hsolY : lsysY.IsSolutionOn T hT x u y) :
    ∃ z : discreteIco T → (Fin nZ → ℝ),
      lsysZ.IsSolutionOn T hT x u z ∧ ∀ t : discreteIco T, y t ∈ ρ (z t) := by
  let z : discreteIco T → (Fin nZ → ℝ) :=
    fun t ↦ (liftTrajectoryAux href hsolY t.1 t.2).1
  refine ⟨z, ⟨hsolY.1, hsolY.2.1, rfl, ?_, ?_⟩, ?_⟩
  · intro t ht1
    let ht : (t : ℕ∞) < T := mem_discreteIco_of_succ ht1
    let prev := liftTrajectoryAux href hsolY t ht
    have hstep := href.exists_step
      (hsolY.1 ⟨t, ht⟩) (hsolY.2.1 ⟨t, ht⟩)
      (hsolY.2.2.2.1 t ht1) (hsolY.2.2.2.2 ⟨t + 1, ht1⟩)
      prev.2.1 prev.2.2
    exact (Classical.choose_spec hstep).1
  · intro t
    exact ((liftTrajectoryAux href hsolY t.1 t.2).2.2).symm
  · intro t
    exact (liftTrajectoryAux href hsolY t.1 t.2).2.1

/-- In the proof of Theorem 2, if `(x, u, y)` is a maximal solution of `LifSys_Y` on `[0; T[` and
`(x, u, z)` is a solution of `LifSys_Z` on `[0; T[` with `y(t) ∈ ρ(z(t))` for all `t ∈ [0; T[`,
then `(x, u, z)` is a maximal solution of `LifSys_Z` on `[0; T[`. -/
theorem LiftedSystem.RefinesWith.isMaximalOn_of_solutionOn
    {lsysY : LiftedSystem X U nY} {lsysZ : LiftedSystem X U nZ}
    {ρ : (Fin nZ → ℝ) → Set (Fin nY → ℝ)} (href : lsysY.RefinesWith lsysZ ρ)
    {T : ℕ∞} {hT : 0 < T}
    {x : discreteIco T → (Fin nX → ℝ)} {u : discreteIco T → U_amb}
    {y : discreteIco T → (Fin nY → ℝ)} {z : discreteIco T → (Fin nZ → ℝ)}
    (hmaxY : lsysY.IsMaximalOn T hT x u y)
    (hsolZ : lsysZ.IsSolutionOn T hT x u z)
    (hyz : ∀ t : discreteIco T, y t ∈ ρ (z t)) :
    lsysZ.IsMaximalOn T hT x u z := by
  refine ⟨hsolZ, ?_⟩
  rcases hmaxY.2 with htop | ⟨N, hN, hlast, hblockY⟩ | ⟨N, hN, hlast, hdomY⟩
  · exact Or.inl htop
  · refine Or.inr (Or.inl ⟨N, hN, hlast, ?_⟩)
    exact href.block_cond (z ⟨N, hlast⟩) (hsolZ.y_mem_domain ⟨N, hlast⟩)
      (u ⟨N, hlast⟩) (hsolZ.2.1 ⟨N, hlast⟩)
      (y ⟨N, hlast⟩) (hyz ⟨N, hlast⟩) hblockY
  · refine Or.inr (Or.inr ⟨N, hN, hlast, ?_⟩)
    intro hsubZ
    apply hdomY
    have hsub_outputs :
        lsysY.g '' lsysY.f (y ⟨N, hlast⟩) (u ⟨N, hlast⟩) ⊆
          lsysZ.g '' lsysZ.f (z ⟨N, hlast⟩) (u ⟨N, hlast⟩) := by
      rintro _ ⟨yPlus, hyPlus, rfl⟩
      have hmem : yPlus ∈ setValuedImage ρ (lsysZ.f (z ⟨N, hlast⟩) (u ⟨N, hlast⟩)) :=
        href.dyn_cond (z ⟨N, hlast⟩) (hsolZ.y_mem_domain ⟨N, hlast⟩)
          (u ⟨N, hlast⟩) (hsolZ.2.1 ⟨N, hlast⟩)
          (mem_setValuedImage2_iff.mpr ⟨y ⟨N, hlast⟩, hyz ⟨N, hlast⟩, hyPlus⟩)
      rcases mem_setValuedImage_iff.mp hmem with ⟨zPlus, hzPlus, hyzPlus⟩
      exact ⟨zPlus, hzPlus, (href.g_eq_of_mem hyzPlus).symm⟩
    exact Subset.trans hsub_outputs hsubZ

/-- Theorem 2, explicit-refinement form: `LifSys_Y ≼_ρ LifSys_Z` implies
`B[LifSys_Y] ⊆ B[LifSys_Z]`. -/
theorem LiftedSystem.RefinesWith.behavior_subset
    {lsysY : LiftedSystem X U nY} {lsysZ : LiftedSystem X U nZ}
    {ρ : (Fin nZ → ℝ) → Set (Fin nY → ℝ)} (href : lsysY.RefinesWith lsysZ ρ) :
    lsysY.behavior ⊆ lsysZ.behavior := by
  rintro w ⟨y, hmaxY⟩
  rcases href.exists_solutionOn hmaxY.1 with ⟨z, hsolZ, hyz⟩
  exact ⟨z, href.isMaximalOn_of_solutionOn hmaxY hsolZ hyz⟩

/-- Theorem 2: if `LifSys_Y` refines `LifSys_Z` (`LifSys_Y ≼ LifSys_Z`),
then the open-loop behavior of `LifSys_Y` is included in the open-loop behavior of `LifSys_Z`
(`B[LifSys_Y] ⊆ B[LifSys_Z]`). -/
theorem LiftedSystem.Refines.behavior_subset
    {lsysY : LiftedSystem X U nY} {lsysZ : LiftedSystem X U nZ}
    (href : lsysY.Refines lsysZ) :
    lsysY.behavior ⊆ lsysZ.behavior := by
  rcases href with ⟨ρ, href⟩
  exact href.behavior_subset

/-- Theorem 3, explicit-refinement form: `LifSys_Y ≼_ρ LifSys_Z`
implies `B_π[LifSys_Y] ⊆ B_π[LifSys_Z]`. -/
theorem LiftedSystem.RefinesWith.closedLoopBehavior_subset
    {lsysY : LiftedSystem X U nY} {lsysZ : LiftedSystem X U nZ}
    {ρ : (Fin nZ → ℝ) → Set (Fin nY → ℝ)} (href : lsysY.RefinesWith lsysZ ρ)
    (π : FiniteSignal X → U_amb) :
    lsysY.closedLoopBehavior π ⊆ lsysZ.closedLoopBehavior π := by
  rw [lsysY.closedLoopBehavior_eq_inter_policySignalSet π,
    lsysZ.closedLoopBehavior_eq_inter_policySignalSet π]
  exact inter_subset_inter_left (policySignalSet X U π) href.behavior_subset

/-- Theorem 3: given two lifted systems `LifSys_Y`, `LifSys_Z`
and a policy `π : X^* → U_amb`, if `LifSys_Y ≼ LifSys_Z`, then
`B_π[LifSys_Y] ⊆ B_π[LifSys_Z]`. -/
theorem LiftedSystem.Refines.closedLoopBehavior_subset
    {lsysY : LiftedSystem X U nY} {lsysZ : LiftedSystem X U nZ}
    (href : lsysY.Refines lsysZ) (π : FiniteSignal X → U_amb) :
    lsysY.closedLoopBehavior π ⊆ lsysZ.closedLoopBehavior π := by
  rcases href with ⟨ρ, href⟩
  exact href.closedLoopBehavior_subset π

/-- Corollary 1, explicit-refinement form: if `LifSys_Y ≼_ρ LifSys_Z` and `LifSys_Z ⊨_π S`, then
`LifSys_Y ⊨_π S`. -/
theorem LiftedSystem.RefinesWith.satisfies_of_satisfies
    {lsysY : LiftedSystem X U nY} {lsysZ : LiftedSystem X U nZ}
    {ρ : (Fin nZ → ℝ) → Set (Fin nY → ℝ)} (href : lsysY.RefinesWith lsysZ ρ)
    {π : FiniteSignal X → U_amb} {S : Set (SignalPair nX U_amb)}
    (hsat : lsysZ.Satisfies π S) :
    lsysY.Satisfies π S :=
  Subset.trans (href.closedLoopBehavior_subset π) hsat

/-- Corollary 1: given two lifted systems `LifSys_Y`, `LifSys_Z`, a policy `π : X^* → U_amb`, and a
specification `S` over `X × U`, if `LifSys_Y ≼ LifSys_Z` and `LifSys_Z ⊨_π S`, then
`LifSys_Y ⊨_π S`. -/
theorem LiftedSystem.Refines.satisfies_of_satisfies
    {lsysY : LiftedSystem X U nY} {lsysZ : LiftedSystem X U nZ}
    (href : lsysY.Refines lsysZ)
    {π : FiniteSignal X → U_amb} {S : Set (SignalPair nX U_amb)}
    (hsat : lsysZ.Satisfies π S) :
    lsysY.Satisfies π S :=
  Subset.trans (href.closedLoopBehavior_subset π) hsat

end SimulationRelation

/-! ### Section 3.3: Simulating Unlifted Systems -/

section SimulatingUnliftedSystems

variable {nX : ℕ} {U_amb : Type*} {X : Set (Fin nX → ℝ)} {U : Set U_amb} {nZ : ℕ}

/-- Conditions (6a)–(6b) for a lifted system `LifSys_Z` to simulate an
unlifted system `Sys_X` with refinement map `ψ_Z⁻¹`:
(6a) `∀ (x, u) ∈ X × U, ψ_Z(f_X(x, u)) ⊆ f_Z(ψ_Z(x), u)`, and
(6b) `∀ (x, u) ∈ X × U, f_X(x, u) = ∅ → f_Z(ψ_Z(x), u) = ∅`. -/
def System.unliftedCond (sys : System X U) (lsysZ : LiftedSystem X U nZ) : Prop :=
  (∀ x ∈ X, ∀ u ∈ U, lsysZ.ψ '' sys.f x u ⊆ lsysZ.f (lsysZ.ψ x) u) ∧
    (∀ x ∈ X, ∀ u ∈ U, sys.f x u = ∅ → lsysZ.f (lsysZ.ψ x) u = ∅)

/-- Auxiliary conditions (7a)–(7b) in the proof of Theorem 4:
`∀ (z, u) ∈ D_Z × U`,
(7a) `f_X(ψ_Z⁻¹[z], u) ⊆ ψ_Z⁻¹[f_Z(z, u)]`, and
(7b) `∀ x ∈ ψ_Z⁻¹[z], f_X(x, u) = ∅ → f_Z(z, u) = ∅`. -/
def System.unliftedAuxCond (sys : System X U) (lsysZ : LiftedSystem X U nZ) : Prop :=
  (∀ z ∈ lsysZ.domain, ∀ u ∈ U,
    setValuedImage2 sys.f (preimageRefinement lsysZ.ψ z) u ⊆
      setValuedImage (preimageRefinement lsysZ.ψ) (lsysZ.f z u)) ∧
    (∀ z ∈ lsysZ.domain, ∀ u ∈ U, ∀ x ∈ preimageRefinement lsysZ.ψ z,
      sys.f x u = ∅ → lsysZ.f z u = ∅)

/-- Equivalence `(6) ↔ (7)` in the proof of Theorem 4. -/
theorem System.unliftedCond_iff_unliftedAuxCond
    (sys : System X U) (lsysZ : LiftedSystem X U nZ) :
    sys.unliftedCond lsysZ ↔ sys.unliftedAuxCond lsysZ := by
  constructor
  · rintro ⟨hdyn, hblock⟩
    refine ⟨?_, ?_⟩
    · intro z hz u hu xPlus hxPlus
      rcases mem_setValuedImage2_iff.mp hxPlus with ⟨x, hzx, hxPlus'⟩
      have hzx' : lsysZ.ψ x = z := hzx
      have hx_mem : x ∈ X := by
        have : lsysZ.g (lsysZ.ψ x) ∈ X := hzx'.symm ▸ hz
        simpa using this
      have hψxPlus : lsysZ.ψ xPlus ∈ lsysZ.f z u := by
        rw [← hzx']
        exact hdyn x hx_mem u hu ⟨xPlus, hxPlus', rfl⟩
      exact mem_setValuedImage_iff.mpr ⟨lsysZ.ψ xPlus, hψxPlus, rfl⟩
    · intro z hz u hu x hzx hfx
      have hzx' : lsysZ.ψ x = z := hzx
      have hx_mem : x ∈ X := by
        have : lsysZ.g (lsysZ.ψ x) ∈ X := hzx'.symm ▸ hz
        simpa using this
      rw [← hzx']
      exact hblock x hx_mem u hu hfx
  · rintro ⟨hdynAux, hblockAux⟩
    refine ⟨?_, ?_⟩
    · rintro x hx u hu _ ⟨xPlus, hxPlus, rfl⟩
      have hz : lsysZ.ψ x ∈ lsysZ.domain := (lsysZ.ψ_mem_domain_iff).mpr hx
      have hmem : xPlus ∈
          setValuedImage (preimageRefinement lsysZ.ψ) (lsysZ.f (lsysZ.ψ x) u) :=
        hdynAux (lsysZ.ψ x) hz u hu
          (mem_setValuedImage2_iff.mpr ⟨x, rfl, hxPlus⟩)
      rcases mem_setValuedImage_iff.mp hmem with ⟨zPlus, hzPlus, hzxPlus⟩
      have hzxPlus' : lsysZ.ψ xPlus = zPlus := hzxPlus
      rwa [hzxPlus']
    · intro x hx u hu hfx
      have hz : lsysZ.ψ x ∈ lsysZ.domain := (lsysZ.ψ_mem_domain_iff).mpr hx
      exact hblockAux (lsysZ.ψ x) hz u hu x rfl hfx

/-- Theorem 4: given an unlifted system `LifSys_X = sys.toLiftedSystem`
and a lifted system `LifSys_Z`, `LifSys_Z` simulates `LifSys_X` with refinement map `ψ_Z⁻¹`
(`LifSys_X ≼_{ψ_Z⁻¹} LifSys_Z`) if and only if conditions (6a) and (6b) hold for all
`(x, u) ∈ X × U`. -/
theorem System.toLiftedSystem_refinesWith_preimage_iff
    (sys : System X U) (lsysZ : LiftedSystem X U nZ) :
    sys.toLiftedSystem.RefinesWith lsysZ (preimageRefinement lsysZ.ψ) ↔
      (∀ x ∈ X, ∀ u ∈ U, lsysZ.ψ '' sys.f x u ⊆ lsysZ.f (lsysZ.ψ x) u) ∧
        (∀ x ∈ X, ∀ u ∈ U, sys.f x u = ∅ → lsysZ.f (lsysZ.ψ x) u = ∅) := by
  change sys.toLiftedSystem.RefinesWith lsysZ (preimageRefinement lsysZ.ψ) ↔
    sys.unliftedCond lsysZ
  rw [sys.unliftedCond_iff_unliftedAuxCond lsysZ]
  constructor
  · intro href
    exact ⟨href.dyn_cond, href.block_cond⟩
  · rintro ⟨hdynAux, hblockAux⟩
    refine ⟨?_, hdynAux, ?_, hblockAux⟩
    · intro x _hx
      exact rfl
    · rintro z _ ⟨x, hzx, rfl⟩
      have hzx' : lsysZ.ψ x = z := hzx
      simp [← hzx']

/-- If conditions (6a) and (6b) hold for an unlifted system `sys` and a lifted system `lsysZ`,
then `sys.toLiftedSystem ≼ lsysZ`. -/
theorem System.toLiftedSystem_refines_of_unlifted_cond
    (sys : System X U) (lsysZ : LiftedSystem X U nZ)
    (hdyn : ∀ x ∈ X, ∀ u ∈ U, lsysZ.ψ '' sys.f x u ⊆ lsysZ.f (lsysZ.ψ x) u)
    (hblock : ∀ x ∈ X, ∀ u ∈ U, sys.f x u = ∅ → lsysZ.f (lsysZ.ψ x) u = ∅) :
    sys.toLiftedSystem.Refines lsysZ :=
  ⟨preimageRefinement lsysZ.ψ,
    (sys.toLiftedSystem_refinesWith_preimage_iff lsysZ).mpr ⟨hdyn, hblock⟩⟩

/-- Theorem 4, arbitrary-unlifted-system form: if `lsysX` satisfies
`lsysX.IsUnlifted`, then `lsysX ≼_{ψ_Z⁻¹} lsysZ` if and only if conditions (6a) and (6b) hold for
all `(x, u) ∈ X × U`. -/
theorem LiftedSystem.IsUnlifted.refinesWith_preimage_iff
    {lsysX : LiftedSystem X U nX} (hunl : lsysX.IsUnlifted) (lsysZ : LiftedSystem X U nZ) :
    lsysX.RefinesWith lsysZ (preimageRefinement lsysZ.ψ) ↔
      (∀ x ∈ X, ∀ u ∈ U, lsysZ.ψ '' lsysX.f x u ⊆ lsysZ.f (lsysZ.ψ x) u) ∧
        (∀ x ∈ X, ∀ u ∈ U, lsysX.f x u = ∅ → lsysZ.f (lsysZ.ψ x) u = ∅) := by
  conv_lhs => rw [hunl.eq_toLiftedSystem]
  exact lsysX.toSystem.toLiftedSystem_refinesWith_preimage_iff lsysZ

/-- If `lsysX` is unlifted (`lsysX.IsUnlifted`) and satisfies conditions (6a) and (6b), then
`lsysX ≼ lsysZ`. -/
theorem LiftedSystem.IsUnlifted.refines_of_unlifted_cond
    {lsysX : LiftedSystem X U nX} (hunl : lsysX.IsUnlifted) (lsysZ : LiftedSystem X U nZ)
    (hdyn : ∀ x ∈ X, ∀ u ∈ U, lsysZ.ψ '' lsysX.f x u ⊆ lsysZ.f (lsysZ.ψ x) u)
    (hblock : ∀ x ∈ X, ∀ u ∈ U, lsysX.f x u = ∅ → lsysZ.f (lsysZ.ψ x) u = ∅) :
    lsysX.Refines lsysZ :=
  ⟨preimageRefinement lsysZ.ψ, (hunl.refinesWith_preimage_iff lsysZ).mpr ⟨hdyn, hblock⟩⟩

/-- Koopman over-approximation condition (Balim et al., 2023, Def. 2; Section 3.3, line 295):
an affine lifted system `LifSys_Z` with `f_Z(z, u) = A_Z z + B_Z u ⊕ W_Z` is a Koopman
over-approximation of `Sys_X` if `ψ_Z(f_X(x, u)) ⊆ A_Z ψ_Z(x) + B_Z u ⊕ W_Z` for all
`(x, u) ∈ X × U`. -/
def IsKoopmanOverApproximation {nU : ℕ} {U' : Set (Fin nU → ℝ)}
    (sys : System X U') (ψ : (Fin nX → ℝ) → (Fin nZ → ℝ))
    (A : Matrix (Fin nZ) (Fin nZ) ℝ) (B : Matrix (Fin nZ) (Fin nU) ℝ)
    (W : Set (Fin nZ → ℝ)) : Prop :=
  ∀ x ∈ X, ∀ u ∈ U', ψ '' sys.f x u ⊆ {A *ᵥ ψ x + B *ᵥ u} + W

theorem isKoopmanOverApproximation_def {nU : ℕ} {U' : Set (Fin nU → ℝ)}
    (sys : System X U') (ψ : (Fin nX → ℝ) → (Fin nZ → ℝ))
    (A : Matrix (Fin nZ) (Fin nZ) ℝ) (B : Matrix (Fin nZ) (Fin nU) ℝ)
    (W : Set (Fin nZ → ℝ)) :
    IsKoopmanOverApproximation sys ψ A B W =
      (∀ x ∈ X, ∀ u ∈ U', ψ '' sys.f x u ⊆ {A *ᵥ ψ x + B *ᵥ u} + W) := rfl

/-- For an affine lifted system `LiftedSystem.ofAffine`, condition (6a)
coincides with `IsKoopmanOverApproximation`. -/
theorem isKoopmanOverApproximation_iff_unlifted_dyn {nU : ℕ} {U' : Set (Fin nU → ℝ)}
    (sys : System X U') (ψ : (Fin nX → ℝ) → (Fin nZ → ℝ))
    (A : Matrix (Fin nZ) (Fin nZ) ℝ) (B : Matrix (Fin nZ) (Fin nU) ℝ)
    (C : Matrix (Fin nX) (Fin nZ) ℝ) (W : Set (Fin nZ → ℝ))
    (hleft : ∀ x : Fin nX → ℝ, C *ᵥ ψ x = x) :
    IsKoopmanOverApproximation sys ψ A B W ↔
      ∀ x ∈ X, ∀ u ∈ U',
        (LiftedSystem.ofAffine X U' ψ A B C W hleft).ψ '' sys.f x u ⊆
          (LiftedSystem.ofAffine X U' ψ A B C W hleft).f
            ((LiftedSystem.ofAffine X U' ψ A B C W hleft).ψ x) u := Iff.rfl

/-- Approximate immersion condition for autonomous systems (Wang et al., 2023, Def. 5;
Section 3.3, line 296): when `U = {0}`, `ψ_Z(f_X(x, 0)) ⊆ A_Z ψ_Z(x) ⊕ W_Z` for all `x ∈ X`. -/
def IsApproximateImmersion {nU : ℕ}
    (sys : System X ({0} : Set (Fin nU → ℝ))) (ψ : (Fin nX → ℝ) → (Fin nZ → ℝ))
    (A : Matrix (Fin nZ) (Fin nZ) ℝ) (W : Set (Fin nZ → ℝ)) : Prop :=
  ∀ x ∈ X, ψ '' sys.f x 0 ⊆ {A *ᵥ ψ x} + W

theorem isApproximateImmersion_def {nU : ℕ}
    (sys : System X ({0} : Set (Fin nU → ℝ))) (ψ : (Fin nX → ℝ) → (Fin nZ → ℝ))
    (A : Matrix (Fin nZ) (Fin nZ) ℝ) (W : Set (Fin nZ → ℝ)) :
    IsApproximateImmersion sys ψ A W =
      (∀ x ∈ X, ψ '' sys.f x 0 ⊆ {A *ᵥ ψ x} + W) := rfl

/-- When `U = {0}`, `IsKoopmanOverApproximation` reduces to `IsApproximateImmersion`. -/
@[simp]
theorem isKoopmanOverApproximation_singleton_zero_iff {nU : ℕ}
    (sys : System X ({0} : Set (Fin nU → ℝ))) (ψ : (Fin nX → ℝ) → (Fin nZ → ℝ))
    (A : Matrix (Fin nZ) (Fin nZ) ℝ) (B : Matrix (Fin nZ) (Fin nU) ℝ)
    (W : Set (Fin nZ → ℝ)) :
    IsKoopmanOverApproximation sys ψ A B W ↔ IsApproximateImmersion sys ψ A W := by
  simp [IsKoopmanOverApproximation, IsApproximateImmersion]

end SimulatingUnliftedSystems

end Papers.arxiv_2401_14909
