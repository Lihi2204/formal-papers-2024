module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilson C. Bernardes, "On the Stability of
   Generalized Hyperbolic Operators", arXiv:2404.10410, https://arxiv.org/abs/2404.10410.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10410.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import TauCeti.Topology.ContinuousMap.Bounded.UniformContinuous

import PaperLib.Dynamics.Hyperbolic.HartmanGrobman
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Periodic Banach Function Spaces, Cohomological Operators, and Nonlinear Perturbations

This module formalizes the skew-product spaces `X × ZMod p`, the periodic Banach function spaces
`ℱ`, `𝒢`, `ℱ_u`, `𝒢_u`, the cohomological difference operator `Ψ_R : ℱ →L[𝕜] 𝒢` and its explicit
two-sided series inverse `Ψ_R⁻¹ : 𝒢 →L[𝕜] ℱ`, and the Lipschitz nonlinear perturbation operators
`Φ₁, Φ₂ : ℱ → 𝒢` from Section 3 (`\label{Section3}`, lines 373–602 and Remark lines 910–923)
of Nilson C. Bernardes Jr., *"On the Stability of Generalized Hyperbolic Operators"*
(`arXiv:2404.10410`).

## Main declarations

* `Papers.arxiv_2404_10410.SpaceF`, `Papers.arxiv_2404_10410.SpaceG`: Banach spaces
  `ZMod p → (X →ᵇ Y)` and `ZMod p → (X →ᵇ X)` representing fiber-preserving bounded continuous
  maps on `X × ZMod p`.
* `Papers.arxiv_2404_10410.spaceFu`, `Papers.arxiv_2404_10410.spaceGu`: closed submodules of
  bounded uniformly continuous periodic maps (`Manuscript.tex:914-921`).
* `Papers.arxiv_2404_10410.spaceFToFiberMap`, `Papers.arxiv_2404_10410.spaceGToFiberMap`:
  bijections with fiber-preserving bounded continuous (resp. uniformly continuous) self-maps of
  `X × ZMod p`.
* `Papers.arxiv_2404_10410.fiberShiftUniformEquiv`,
  `Papers.arxiv_2404_10410.unperturbedFiberUniformEquiv`,
  `Papers.arxiv_2404_10410.perturbedStepUniformEquiv`,
  `Papers.arxiv_2404_10410.perturbedFiberUniformEquiv`: skew-product uniform equivalences
  `T̃` and `S` on `X × ZMod p` (`Manuscript.tex:373, 419-423`).
* `Papers.arxiv_2404_10410.cohomDiffCLM`, `Papers.arxiv_2404_10410.injective_cohomDiffCLM`,
  `Papers.arxiv_2404_10410.cohomInvCLM`, `Papers.arxiv_2404_10410.norm_cohomInvCLM_le`:
  the cohomological operator `Ψ_R(F) = F ∘ R - T̃ ∘ F`, its injectivity, its explicit two-sided
  series inverse `Ψ_R⁻¹`, the norm bound `‖Ψ_R⁻¹‖ ≤ a * b * (1 + t) / (1 - t)`, and invariance of
  `spaceFu` / `spaceGu` (`Manuscript.tex:423-574`).
* `Papers.arxiv_2404_10410.nonlinearPhi1`, `Papers.arxiv_2404_10410.nonlinearPhi2`:
  nonlinear perturbation operators on `SpaceF` with Lipschitz constant `≤ ε`
  (`Manuscript.tex:581-602`).

## Source correspondence

* `Manuscript.tex`:
  - Lines 373, 419–423: `fiberShiftUniformEquiv`, `unperturbedFiberUniformEquiv`,
    `perturbedStepUniformEquiv`, `perturbedFiberUniformEquiv`.
  - Lines 375–414, 910–923: `zmodDiscreteMetricSpace`, `SpaceF`, `SpaceG`, `spaceFu`,
    `spaceGu`, `spaceFToFiberMap`, `spaceGToFiberMap`.
  - Lines 423–535: `cohomDiffCLM`, `injective_cohomDiffCLM`.
  - Lines 536–574: `cohomInvCLM`, `cohomDiffCLM_cohomInvCLM`, `cohomInvCLM_cohomDiffCLM`,
    `norm_cohomInvCLM_le`, `cohomInvCLM_mem_spaceFu`.
  - Lines 581–602: `nonlinearPhi1`, `nonlinearPhi2`, `lipschitzWith_nonlinearPhi1`,
    `lipschitzWith_nonlinearPhi2`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function Metric Set Topology
open scoped BoundedContinuousFunction NNReal

namespace Papers.arxiv_2404_10410

/-! ### Discrete metric on `ZMod p` and periodic Banach function spaces -/

section PeriodicSpaces

/-- Discrete metric `d₀(j, j') = if j = j' then 0 else 1` on `ZMod p` (`[NeZero p]`), compatible
with the discrete topology on `ZMod p` (`Manuscript.tex:375-379`). -/
@[instance_reducible] def zmodDiscreteMetricSpace (p : ℕ) : MetricSpace (ZMod p) where
  dist j j' := if j = j' then 0 else 1
  dist_self j := by simp
  dist_comm j j' := by split_ifs <;> simp_all
  dist_triangle j₁ j₂ j₃ := by split_ifs <;> simp_all
  eq_of_dist_eq_zero {j j'} h := by split_ifs at h <;> simp_all

scoped[Papers.arxiv_2404_10410] attribute [instance] zmodDiscreteMetricSpace

private lemma zmod_discreteTopology (p : ℕ) : DiscreteTopology (ZMod p) := by
  rw [discreteTopology_iff_isOpen_singleton]
  refine fun j ↦ Metric.isOpen_singleton_iff.mpr ⟨1 / 2, by norm_num, fun j' hj' ↦ ?_⟩
  dsimp [dist] at hj'; split_ifs at hj' <;> [simp_all; linarith]

private lemma zmod_discreteUniformity (p : ℕ) : DiscreteUniformity (ZMod p) :=
  DiscreteUniformity.mk (bot_unique (le_principal_iff.mpr
    (Metric.mem_uniformity_dist.mpr ⟨1 / 2, by norm_num, fun {a b} hab ↦ by
      dsimp [dist] at hab; split_ifs at hab <;> [simp_all; linarith]⟩)))

scoped[Papers.arxiv_2404_10410] attribute [instance] zmod_discreteTopology
  zmod_discreteUniformity

/-- The Banach space `ℱ` of `p`-periodic bounded continuous `Y`-valued maps on `X`, modeled as
`ZMod p → (X →ᵇ Y)` (`Manuscript.tex:391-394, 402-410`). -/
abbrev SpaceF (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (Y : Submodule 𝕜 X) (p : ℕ) :=
  ZMod p → (X →ᵇ Y)

/-- The Banach space `𝒢` of `p`-periodic bounded continuous `X`-valued maps on `X`, modeled as
`ZMod p → (X →ᵇ X)` (`Manuscript.tex:395-398, 402-410`). -/
abbrev SpaceG (X : Type*) [NormedAddCommGroup X] (p : ℕ) :=
  ZMod p → (X →ᵇ X)

private def piUniformContinuousSubmodule (𝕜 X Z : Type*) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] (p : ℕ) :
    ClosedSubmodule 𝕜 (ZMod p → (X →ᵇ Z)) where
  toSubmodule := Submodule.pi Set.univ fun _ : ZMod p ↦
    (BoundedContinuousFunction.uniformContinuousSubmodule 𝕜 X Z).toSubmodule
  isClosed' := by
    have heq : ((Submodule.pi Set.univ fun _ : ZMod p ↦
        (BoundedContinuousFunction.uniformContinuousSubmodule 𝕜 X Z).toSubmodule :
          Submodule 𝕜 (ZMod p → (X →ᵇ Z))) : Set (ZMod p → (X →ᵇ Z))) =
        Set.pi Set.univ fun _ : ZMod p ↦
          ((BoundedContinuousFunction.uniformContinuousSubmodule 𝕜 X Z :
              ClosedSubmodule 𝕜 (X →ᵇ Z)) : Set (X →ᵇ Z)) := by
      ext f; simp
    change IsClosed ((Submodule.pi Set.univ fun _ : ZMod p ↦
        (BoundedContinuousFunction.uniformContinuousSubmodule 𝕜 X Z).toSubmodule :
          Submodule 𝕜 (ZMod p → (X →ᵇ Z))) : Set (ZMod p → (X →ᵇ Z)))
    rw [heq]
    exact isClosed_set_pi fun _ _ ↦
      (BoundedContinuousFunction.uniformContinuousSubmodule 𝕜 X Z).isClosed'

/-- The closed submodule `ℱ_u` of `SpaceF 𝕜 X Y p` consisting of `p`-tuples of bounded uniformly
continuous maps `X →ᵇ Y` (`Manuscript.tex:914-917`). -/
def spaceFu (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (Y : Submodule 𝕜 X) (p : ℕ) : ClosedSubmodule 𝕜 (SpaceF 𝕜 X Y p) :=
  piUniformContinuousSubmodule 𝕜 X Y p

/-- The closed submodule `𝒢_u` of `SpaceG X p` consisting of `p`-tuples of bounded uniformly
continuous maps `X →ᵇ X` (`Manuscript.tex:918-921`). -/
def spaceGu (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (p : ℕ) : ClosedSubmodule 𝕜 (SpaceG X p) :=
  piUniformContinuousSubmodule 𝕜 X X p

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Pointwise evaluation norm bound in `SpaceF 𝕜 X Y p`. -/
theorem norm_eval_le_norm_spaceF {Y : Submodule 𝕜 X} {p : ℕ} [NeZero p]
    (F : SpaceF 𝕜 X Y p) (j : ZMod p) (x : X) :
    ‖(F j x : X)‖ ≤ ‖F‖ :=
  ((F j).norm_coe_le_norm x).trans (norm_le_pi_norm F j)

omit [RCLike 𝕜] [NormedSpace 𝕜 X] in
/-- Pointwise evaluation norm bound in `SpaceG X p`. -/
theorem norm_eval_le_norm_spaceG {p : ℕ} [NeZero p]
    (G : SpaceG X p) (j : ZMod p) (x : X) :
    ‖G j x‖ ≤ ‖G‖ :=
  ((G j).norm_coe_le_norm x).trans (norm_le_pi_norm G j)

/-- Supremum norm upper bound in `SpaceF 𝕜 X Y p` from a uniform pointwise bound. -/
theorem spaceF_norm_le_of_forall {Y : Submodule 𝕜 X} {p : ℕ} [NeZero p]
    {F : SpaceF 𝕜 X Y p} {C : ℝ} (hC : 0 ≤ C) (h : ∀ j x, ‖(F j x : X)‖ ≤ C) :
    ‖F‖ ≤ C := by
  rw [pi_norm_le_iff_of_nonneg hC]; intro j; rw [BoundedContinuousFunction.norm_le hC]; exact h j

omit [RCLike 𝕜] [NormedSpace 𝕜 X] in
/-- Supremum norm upper bound in `SpaceG X p` from a uniform pointwise bound. -/
theorem spaceG_norm_le_of_forall {p : ℕ} [NeZero p]
    {G : SpaceG X p} {C : ℝ} (hC : 0 ≤ C) (h : ∀ j x, ‖G j x‖ ≤ C) :
    ‖G‖ ≤ C := by
  rw [pi_norm_le_iff_of_nonneg hC]; intro j; rw [BoundedContinuousFunction.norm_le hC]; exact h j

/-- Membership in `spaceFu` is equivalent to componentwise uniform continuity. -/
@[simp, grind =]
theorem mem_spaceFu {Y : Submodule 𝕜 X} {p : ℕ} (F : SpaceF 𝕜 X Y p) :
    F ∈ spaceFu 𝕜 X Y p ↔ ∀ j : ZMod p, UniformContinuous (F j) := by
  simp [spaceFu, piUniformContinuousSubmodule, Submodule.mem_pi]

/-- Membership in `spaceGu` is equivalent to componentwise uniform continuity. -/
@[simp, grind =]
theorem mem_spaceGu {p : ℕ} (G : SpaceG X p) :
    G ∈ spaceGu 𝕜 X p ↔ ∀ j : ZMod p, UniformContinuous (G j) := by
  simp [spaceGu, piUniformContinuousSubmodule, Submodule.mem_pi]

end PeriodicSpaces

/-! ### Fiber-preserving map equivalences on `X × ZMod p` -/

private theorem uniformContinuous_prod_zmod_right {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    {p : ℕ} [NeZero p] (f : X × ZMod p → Y)
    (hf : ∀ j : ZMod p, UniformContinuous fun x : X ↦ f (x, j)) :
    UniformContinuous f := by
  rw [uniformContinuous_def]
  intro U hU
  have hV : ∀ j : ZMod p, {q : X × X | (f (q.1, j), f (q.2, j)) ∈ U} ∈ uniformity X :=
    fun j ↦ uniformContinuous_def.mp (hf j) U hU
  have hW₁ : {r : (X × ZMod p) × (X × ZMod p) | r.1.2 = r.2.2} ∈ uniformity (X × ZMod p) := by
    rw [uniformity_prod_eq_comap_prod]
    exact Filter.mem_comap.mpr ⟨Set.univ ×ˢ SetRel.id,
      Filter.mem_prod_iff.mpr ⟨Set.univ, Filter.univ_mem, SetRel.id,
        DiscreteUniformity.relId_mem_uniformity (ZMod p), fun _ h ↦ h⟩,
      fun _ h ↦ h.2⟩
  have hW₂ : (⋂ j : ZMod p, {r : (X × ZMod p) × (X × ZMod p) |
      (f (r.1.1, j), f (r.2.1, j)) ∈ U}) ∈ uniformity (X × ZMod p) := by
    rw [Filter.iInter_mem]
    intro j
    rw [uniformity_prod_eq_comap_prod]
    exact Filter.mem_comap.mpr ⟨{q : X × X | (f (q.1, j), f (q.2, j)) ∈ U} ×ˢ Set.univ,
      Filter.mem_prod_iff.mpr ⟨_, hV j, Set.univ, Filter.univ_mem, fun _ h ↦ h⟩,
      fun _ h ↦ h.1⟩
  refine Filter.mem_of_superset (Filter.inter_mem hW₁ hW₂) ?_
  rintro ⟨⟨x₁, j₁⟩, ⟨x₂, j₂⟩⟩ ⟨hj, hx⟩
  simp only [Set.mem_ofPred_eq] at hj
  subst hj
  exact Set.mem_iInter.mp hx j₁

section FiberBridge

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- View `F : SpaceF 𝕜 X Y p` as a fiber-preserving bounded continuous map
`(x, j) ↦ ((F j x : X), j)` in `(X × ZMod p) →ᵇ (X × ZMod p)` (`Manuscript.tex:391-394`). -/
def spaceFToFiberMap {Y : Submodule 𝕜 X} {p : ℕ} [NeZero p]
    (F : SpaceF 𝕜 X Y p) : (X × ZMod p) →ᵇ (X × ZMod p) :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun q : X × ZMod p ↦ ((F q.2 q.1 : X), q.2),
      Continuous.prodMk
        (continuous_prod_of_discrete_right.mpr fun j ↦ continuous_subtype_val.comp (F j).continuous)
        continuous_snd⟩
    (max (2 * ‖F‖) 1)
    (fun q₁ q₂ ↦ by
      rw [Prod.dist_eq]
      refine max_le ?_ ?_
      · calc
          dist (F q₁.2 q₁.1 : X) (F q₂.2 q₂.1 : X)
            ≤ ‖(F q₁.2 q₁.1 : X)‖ + ‖(F q₂.2 q₂.1 : X)‖ := dist_le_norm_add_norm _ _
          _ ≤ ‖F‖ + ‖F‖ :=
              add_le_add (norm_eval_le_norm_spaceF F _ _) (norm_eval_le_norm_spaceF F _ _)
          _ = 2 * ‖F‖ := by ring
          _ ≤ max (2 * ‖F‖) 1 := le_max_left _ _
      · exact (show dist q₁.2 q₂.2 ≤ 1 by dsimp [dist]; split_ifs <;> norm_num).trans
          (le_max_right _ _))

/-- Pointwise evaluation of `spaceFToFiberMap`. -/
@[simp, grind =]
theorem spaceFToFiberMap_apply {Y : Submodule 𝕜 X} {p : ℕ} [NeZero p]
    (F : SpaceF 𝕜 X Y p) (x : X) (j : ZMod p) :
    spaceFToFiberMap F (x, j) = ((F j x : X), j) := by
  rfl

/-- `spaceFToFiberMap` is injective. -/
theorem spaceFToFiberMap_injective {Y : Submodule 𝕜 X} {p : ℕ} [NeZero p] :
    Function.Injective (spaceFToFiberMap (𝕜 := 𝕜) (X := X) (Y := Y) (p := p)) := by
  intro F₁ F₂ h
  ext j x
  exact congrArg (fun Φ ↦ (Φ (x, j)).1) h

/-- Characterization of the image of `spaceFToFiberMap`: bounded continuous self-maps of
`X × ZMod p` mapping each fiber `X × {j}` into `Y × {j}` (`Manuscript.tex:391-394`). -/
theorem mem_range_spaceFToFiberMap_iff {Y : Submodule 𝕜 X} {p : ℕ} [NeZero p]
    (Φ : (X × ZMod p) →ᵇ (X × ZMod p)) :
    Φ ∈ Set.range (spaceFToFiberMap (𝕜 := 𝕜) (X := X) (Y := Y) (p := p)) ↔
      ∀ (x : X) (j : ZMod p), (Φ (x, j)).1 ∈ Y ∧ (Φ (x, j)).2 = j := by
  constructor
  · rintro ⟨F, rfl⟩ x j
    exact ⟨(F j x).2, rfl⟩
  · intro hΦ
    obtain ⟨C, hC⟩ := Metric.isBounded_range_iff.mp Φ.isBounded_range
    refine ⟨fun j ↦ BoundedContinuousFunction.mkOfBound
      ⟨fun x : X ↦ (⟨(Φ (x, j)).1, (hΦ x j).1⟩ : Y),
        ((continuous_fst.comp Φ.continuous).comp (Continuous.prodMk_left j)).subtype_mk _⟩
      C
      (fun x₁ x₂ ↦ (le_max_left (dist (Φ (x₁, j)).1 (Φ (x₂, j)).1)
        (dist (Φ (x₁, j)).2 (Φ (x₂, j)).2)).trans (hC (x₁, j) (x₂, j))), ?_⟩
    ext ⟨x, j⟩
    · exact rfl
    · exact (hΦ x j).2.symm

/-- `F ∈ spaceFu` iff `spaceFToFiberMap F` is uniformly continuous (`Manuscript.tex:914-917`). -/
theorem mem_spaceFu_iff_uniformContinuous_spaceFToFiberMap
    {Y : Submodule 𝕜 X} {p : ℕ} [NeZero p] (F : SpaceF 𝕜 X Y p) :
    F ∈ spaceFu 𝕜 X Y p ↔ UniformContinuous (spaceFToFiberMap F) := by
  rw [mem_spaceFu]
  constructor
  · intro hFu
    change UniformContinuous (fun q : X × ZMod p ↦ ((F q.2 q.1 : X), q.2))
    refine UniformContinuous.prodMk ?_ uniformContinuous_snd
    exact uniformContinuous_prod_zmod_right (fun q : X × ZMod p ↦ (F q.2 q.1 : X)) fun j ↦
      uniformContinuous_subtype_val.comp (hFu j)
  · intro huc j
    have hcomp : UniformContinuous (fun x : X ↦ ((F j x : X))) :=
      uniformContinuous_fst.comp (huc.comp (uniformContinuous_id.prodMk uniformContinuous_const))
    exact hcomp.subtype_mk _

omit [RCLike 𝕜] [NormedSpace 𝕜 X] in
/-- View `G : SpaceG X p` as a fiber-shifting bounded continuous map
`(x, j) ↦ (G j x, j + 1)` in `(X × ZMod p) →ᵇ (X × ZMod p)` (`Manuscript.tex:395-398`). -/
def spaceGToFiberMap {p : ℕ} [NeZero p]
    (G : SpaceG X p) : (X × ZMod p) →ᵇ (X × ZMod p) :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun q : X × ZMod p ↦ (G q.2 q.1, q.2 + 1),
      Continuous.prodMk
        (continuous_prod_of_discrete_right.mpr fun j ↦ (G j).continuous)
        ((continuous_of_discreteTopology (f := fun j : ZMod p ↦ j + 1)).comp continuous_snd)⟩
    (max (2 * ‖G‖) 1)
    (fun q₁ q₂ ↦ by
      rw [Prod.dist_eq]
      refine max_le ?_ ?_
      · calc
          dist (G q₁.2 q₁.1) (G q₂.2 q₂.1)
            ≤ ‖G q₁.2 q₁.1‖ + ‖G q₂.2 q₂.1‖ := dist_le_norm_add_norm _ _
          _ ≤ ‖G‖ + ‖G‖ :=
              add_le_add (norm_eval_le_norm_spaceG G _ _) (norm_eval_le_norm_spaceG G _ _)
          _ = 2 * ‖G‖ := by ring
          _ ≤ max (2 * ‖G‖) 1 := le_max_left _ _
      · exact (show dist (q₁.2 + 1) (q₂.2 + 1) ≤ 1 by dsimp [dist]; split_ifs <;> norm_num).trans
          (le_max_right _ _))

omit [RCLike 𝕜] [NormedSpace 𝕜 X] in
/-- Pointwise evaluation of `spaceGToFiberMap`. -/
@[simp, grind =]
theorem spaceGToFiberMap_apply {p : ℕ} [NeZero p]
    (G : SpaceG X p) (x : X) (j : ZMod p) :
    spaceGToFiberMap G (x, j) = (G j x, j + 1) := by
  rfl

omit [RCLike 𝕜] [NormedSpace 𝕜 X] in
/-- `spaceGToFiberMap` is injective. -/
theorem spaceGToFiberMap_injective {p : ℕ} [NeZero p] :
    Function.Injective (spaceGToFiberMap (X := X) (p := p)) := by
  intro G₁ G₂ h
  ext j x
  exact congrArg (fun Φ ↦ (Φ (x, j)).1) h

omit [RCLike 𝕜] [NormedSpace 𝕜 X] in
/-- Characterization of the image of `spaceGToFiberMap`: bounded continuous self-maps of
`X × ZMod p` mapping each fiber `X × {j}` into `X × {j + 1}` (`Manuscript.tex:395-398`). -/
theorem mem_range_spaceGToFiberMap_iff {p : ℕ} [NeZero p]
    (Φ : (X × ZMod p) →ᵇ (X × ZMod p)) :
    Φ ∈ Set.range (spaceGToFiberMap (X := X) (p := p)) ↔
      ∀ (x : X) (j : ZMod p), (Φ (x, j)).2 = j + 1 := by
  constructor
  · rintro ⟨G, rfl⟩ x j
    rfl
  · intro hΦ
    obtain ⟨C, hC⟩ := Metric.isBounded_range_iff.mp Φ.isBounded_range
    refine ⟨fun j ↦ BoundedContinuousFunction.mkOfBound
      ⟨fun x : X ↦ (Φ (x, j)).1,
        (continuous_fst.comp Φ.continuous).comp (Continuous.prodMk_left j)⟩
      C
      (fun x₁ x₂ ↦ (le_max_left (dist (Φ (x₁, j)).1 (Φ (x₂, j)).1)
        (dist (Φ (x₁, j)).2 (Φ (x₂, j)).2)).trans (hC (x₁, j) (x₂, j))), ?_⟩
    ext ⟨x, j⟩
    · exact rfl
    · exact (hΦ x j).symm

/-- `G ∈ spaceGu` iff `spaceGToFiberMap G` is uniformly continuous (`Manuscript.tex:918-921`). -/
theorem mem_spaceGu_iff_uniformContinuous_spaceGToFiberMap
    {p : ℕ} [NeZero p] (G : SpaceG X p) :
    G ∈ spaceGu 𝕜 X p ↔ UniformContinuous (spaceGToFiberMap G) := by
  rw [mem_spaceGu]
  constructor
  · intro hGu
    change UniformContinuous (fun q : X × ZMod p ↦ (G q.2 q.1, q.2 + 1))
    refine UniformContinuous.prodMk
      (uniformContinuous_prod_zmod_right (fun q : X × ZMod p ↦ G q.2 q.1) hGu) ?_
    exact (DiscreteUniformity.uniformContinuous (X := ZMod p) (fun j : ZMod p ↦ j + 1)).comp
      uniformContinuous_snd
  · intro huc j
    exact uniformContinuous_fst.comp
      (huc.comp (uniformContinuous_id.prodMk uniformContinuous_const))

end FiberBridge

/-! ### Fibered shifts and perturbed step uniform equivalences -/

section FiberShifts

private lemma uniformContinuous_zmod (p : ℕ) (f : ZMod p → ZMod p) :
    UniformContinuous f :=
  DiscreteUniformity.uniformContinuous (X := ZMod p) f

/-- Skew-product uniform equivalence `(x, j) ↦ (R j x, j + 1)` on `X × ZMod p` associated to a
periodic family `R : ZMod p → (X ≃ᵤ X)` (`Manuscript.tex:419-423`). -/
def fiberShiftUniformEquiv {X : Type*} [UniformSpace X] (p : ℕ) [NeZero p]
    (R : ZMod p → (X ≃ᵤ X)) : (X × ZMod p) ≃ᵤ (X × ZMod p) where
  toFun q := (R q.2 q.1, q.2 + 1)
  invFun q := ((R (q.2 - 1)).symm q.1, q.2 - 1)
  left_inv q := by simp
  right_inv q := by simp
  uniformContinuous_toFun :=
    (uniformContinuous_prod_zmod_right (fun q : X × ZMod p ↦ R q.2 q.1)
      fun j ↦ (R j).uniformContinuous).prodMk
      ((uniformContinuous_zmod p (· + 1)).comp uniformContinuous_snd)
  uniformContinuous_invFun :=
    (uniformContinuous_prod_zmod_right (fun q : X × ZMod p ↦ (R (q.2 - 1)).symm q.1)
      fun j ↦ (R (j - 1)).symm.uniformContinuous).prodMk
      ((uniformContinuous_zmod p (· - 1)).comp uniformContinuous_snd)

/-- Pointwise evaluation of `fiberShiftUniformEquiv`. -/
@[simp, grind =]
theorem fiberShiftUniformEquiv_apply {X : Type*} [UniformSpace X] (p : ℕ) [NeZero p]
    (R : ZMod p → (X ≃ᵤ X)) (x : X) (j : ZMod p) :
    fiberShiftUniformEquiv p R (x, j) = (R j x, j + 1) := by
  rfl

/-- Pointwise evaluation of `(fiberShiftUniformEquiv p R).symm`. -/
@[simp, grind =]
theorem fiberShiftUniformEquiv_symm_apply {X : Type*} [UniformSpace X] (p : ℕ) [NeZero p]
    (R : ZMod p → (X ≃ᵤ X)) (x : X) (j : ZMod p) :
    (fiberShiftUniformEquiv p R).symm (x, j) = ((R (j - 1)).symm x, j - 1) := by
  rfl

private def fiberIterNat {X : Type*} [UniformSpace X] {p : ℕ} [NeZero p]
    (R₀ : ZMod p → (X ≃ᵤ X)) : ℕ → ZMod p → (X ≃ᵤ X)
  | 0, _ => UniformEquiv.refl X
  | n + 1, j => (fiberIterNat R₀ n j).trans (R₀ (j + (n : ZMod p)))

private lemma fiberIterNat_succ_shift {X : Type*} [UniformSpace X] {p : ℕ} [NeZero p]
    (R₀ : ZMod p → (X ≃ᵤ X)) (n : ℕ) (j : ZMod p) :
    fiberIterNat R₀ (n + 1) j = (R₀ j).trans (fiberIterNat R₀ n (j + 1)) := by
  induction n generalizing j with
  | zero =>
    ext x
    simp [fiberIterNat]
  | succ k ih =>
    ext x
    change (R₀ (j + ((k + 1 : ℕ) : ZMod p))) (fiberIterNat R₀ (k + 1) j x) =
      (fiberIterNat R₀ (k + 1) (j + 1)) (R₀ j x)
    rw [ih j]
    simp only [UniformEquiv.trans_apply]
    have hidx : j + ((k + 1 : ℕ) : ZMod p) = j + 1 + (k : ZMod p) := by push_cast; ring
    rw [hidx]
    rfl

/-- Fibered uniform equivalence `R₀(j + m - 1) ∘ ⋯ ∘ R₀(j)` governing the `m`-th iterate of
`fiberShiftUniformEquiv p R₀` starting in fiber `j` (`m : ℤ`). -/
def fiberIter {X : Type*} [UniformSpace X] {p : ℕ} [NeZero p]
    (R₀ : ZMod p → (X ≃ᵤ X)) : ℤ → ZMod p → (X ≃ᵤ X)
  | Int.ofNat n, j => fiberIterNat R₀ n j
  | Int.negSucc n, j => (fiberIterNat R₀ (n + 1) (j - ((n + 1 : ℕ) : ZMod p))).symm

/-- `fiberIter R₀ 0 j` is the identity uniform equivalence. -/
@[simp]
theorem fiberIter_zero {X : Type*} [UniformSpace X] {p : ℕ} [NeZero p]
    (R₀ : ZMod p → (X ≃ᵤ X)) (j : ZMod p) :
    fiberIter R₀ 0 j = UniformEquiv.refl X := by rfl

/-- `fiberIter R₀ 1 j` is `R₀ j`. -/
@[simp]
theorem fiberIter_one {X : Type*} [UniformSpace X] {p : ℕ} [NeZero p]
    (R₀ : ZMod p → (X ≃ᵤ X)) (j : ZMod p) :
    fiberIter R₀ 1 j = R₀ j := by ext x; simp [fiberIter, fiberIterNat]

/-- `fiberIter R₀ (-1) j` is `(R₀ (j - 1)).symm`. -/
@[simp]
theorem fiberIter_neg_one {X : Type*} [UniformSpace X] {p : ℕ} [NeZero p]
    (R₀ : ZMod p → (X ≃ᵤ X)) (j : ZMod p) :
    fiberIter R₀ (-1) j = (R₀ (j - 1)).symm := by
  have hrefl : ∀ e : X ≃ᵤ X, (UniformEquiv.refl X).trans e = e :=
    fun _ ↦ UniformEquiv.ext fun _ ↦ rfl
  change ((UniformEquiv.refl X).trans (R₀ (j - (1 : ℕ) + (0 : ℕ)))).symm = (R₀ (j - 1)).symm
  rw [hrefl]; push_cast; simp

/-- Forward step law `fiberIter R₀ (m + 1) j = (fiberIter R₀ m j).trans (R₀ (j + m))`. -/
theorem fiberIter_add_one {X : Type*} [UniformSpace X] {p : ℕ} [NeZero p]
    (R₀ : ZMod p → (X ≃ᵤ X)) (m : ℤ) (j : ZMod p) :
    fiberIter R₀ (m + 1) j = (fiberIter R₀ m j).trans (R₀ (j + (m : ZMod p))) := by
  cases m with
  | ofNat n =>
    rw [show Int.ofNat n + 1 = Int.ofNat (n + 1) from rfl]
    change (fiberIterNat R₀ n j).trans (R₀ (j + (n : ZMod p))) =
      (fiberIterNat R₀ n j).trans (R₀ (j + ((n : ℤ) : ZMod p)))
    simp
  | negSucc n =>
    cases n with
    | zero =>
      have hrefl : ∀ e : X ≃ᵤ X, (UniformEquiv.refl X).trans e = e :=
        fun _ ↦ UniformEquiv.ext fun _ ↦ rfl
      rw [show Int.negSucc 0 + 1 = 0 from rfl]; ext x
      simp only [fiberIter, fiberIterNat, hrefl, UniformEquiv.trans_apply, UniformEquiv.refl_apply,
        Int.negSucc_eq]
      push_cast; simp only [id_eq, add_zero, ← sub_eq_add_neg]
      exact ((R₀ (j - 1)).apply_symm_apply x).symm
    | succ k =>
      rw [show Int.negSucc (k + 1) + 1 = Int.negSucc k from rfl]
      ext x
      simp only [fiberIter, UniformEquiv.trans_apply]
      rw [fiberIterNat_succ_shift R₀ (k + 1) (j - ((k + 1 + 1 : ℕ) : ZMod p))]
      have hidx1 : j - ((k + 1 + 1 : ℕ) : ZMod p) = j + (Int.negSucc (k + 1) : ZMod p) := by
        rw [Int.negSucc_eq]; push_cast; ring
      have hidx2 : j + (Int.negSucc (k + 1) : ZMod p) + 1 = j - ((k + 1 : ℕ) : ZMod p) := by
        rw [Int.negSucc_eq]; push_cast; ring
      rw [hidx1, hidx2]
      exact ((R₀ (j + (Int.negSucc (k + 1) : ZMod p))).apply_symm_apply _).symm

/-- Backward step law `fiberIter R₀ (m - 1) j = (fiberIter R₀ m j).trans (R₀ (j + m - 1)).symm`. -/
theorem fiberIter_sub_one {X : Type*} [UniformSpace X] {p : ℕ} [NeZero p]
    (R₀ : ZMod p → (X ≃ᵤ X)) (m : ℤ) (j : ZMod p) :
    fiberIter R₀ (m - 1) j =
      (fiberIter R₀ m j).trans (R₀ (j + (m : ZMod p) - 1)).symm := by
  have h := fiberIter_add_one R₀ (m - 1) j
  rw [sub_add_cancel] at h
  ext x
  have hx := congrArg (fun e ↦ e x) h
  simp only [UniformEquiv.trans_apply] at hx
  have hidx : j + ((m - 1 : ℤ) : ZMod p) = j + (m : ZMod p) - 1 := by push_cast; ring
  rw [hidx] at hx
  simp only [UniformEquiv.trans_apply]
  exact ((R₀ (j + (m : ZMod p) - 1)).toEquiv.symm_apply_eq.mpr hx).symm

/-- Cocycle addition law
`fiberIter R₀ (m + n) j = (fiberIter R₀ n j).trans (fiberIter R₀ m (j + n))`. -/
theorem fiberIter_add {X : Type*} [UniformSpace X] {p : ℕ} [NeZero p]
    (R₀ : ZMod p → (X ≃ᵤ X)) (m n : ℤ) (j : ZMod p) :
    fiberIter R₀ (m + n) j =
      (fiberIter R₀ n j).trans (fiberIter R₀ m (j + (n : ZMod p))) := by
  induction m using Int.induction_on with
  | zero => ext x; simp
  | succ k ih =>
    rw [show (k : ℤ) + 1 + n = (k + n) + 1 by ring, fiberIter_add_one, fiberIter_add_one, ih]
    ext x; simp only [UniformEquiv.trans_apply]
    have hidx : j + ((k + n : ℤ) : ZMod p) = j + (n : ZMod p) + (k : ZMod p) := by
      push_cast; ring
    rw [hidx]; simp only [Int.cast_natCast]
  | pred k ih =>
    rw [show -(k : ℤ) - 1 + n = (-(k : ℤ) + n) - 1 by ring,
      fiberIter_sub_one, fiberIter_sub_one, ih]
    ext x; simp only [UniformEquiv.trans_apply]
    have hidx : j + ((-(k : ℤ) + n : ℤ) : ZMod p) - 1 =
        j + (n : ZMod p) + (-(k : ℤ) : ZMod p) - 1 := by
      push_cast; ring
    rw [hidx]; simp only [Int.cast_neg, Int.cast_natCast]

/-- Action of integer iterates `(fiberShiftUniformEquiv p R₀).toHomeomorph ^ m` on `X × ZMod p`. -/
theorem homeomorph_zpow_fiberShiftUniformEquiv_apply {X : Type*} [UniformSpace X]
    {p : ℕ} [NeZero p] (R₀ : ZMod p → (X ≃ᵤ X)) (m : ℤ) (x : X) (j : ZMod p) :
    (((fiberShiftUniformEquiv p R₀).toHomeomorph ^ m) (x, j)) =
      (fiberIter R₀ m j x, j + (m : ZMod p)) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have hz : ((fiberShiftUniformEquiv p R₀).toHomeomorph ^ ((k : ℤ) + 1)) =
        (fiberShiftUniformEquiv p R₀).toHomeomorph *
          ((fiberShiftUniformEquiv p R₀).toHomeomorph ^ (k : ℤ)) := by
      rw [add_comm, zpow_add, zpow_one]
    rw [hz, Homeomorph.mul_apply, ih, fiberIter_add_one]
    simp only [UniformEquiv.toHomeomorph_apply, fiberShiftUniformEquiv_apply,
      UniformEquiv.trans_apply, Prod.mk.injEq, true_and]
    push_cast; ring
  | pred k ih =>
    have hz : ((fiberShiftUniformEquiv p R₀).toHomeomorph ^ (-(k : ℤ) - 1)) =
        ((fiberShiftUniformEquiv p R₀).toHomeomorph)⁻¹ *
          ((fiberShiftUniformEquiv p R₀).toHomeomorph ^ (-(k : ℤ))) := by
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one]
    rw [hz, Homeomorph.mul_apply, ih, fiberIter_sub_one]
    change (fiberShiftUniformEquiv p R₀).symm ((fiberIter R₀ (-(k : ℤ)) j) x, j + _) = _
    rw [fiberShiftUniformEquiv_symm_apply]
    simp only [UniformEquiv.trans_apply, Prod.mk.injEq, true_and]
    push_cast; ring

section LinearAndPerturbedShifts

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private def cleUniformEquiv (T : X ≃L[𝕜] X) : X ≃ᵤ X where
  toEquiv := T.toLinearEquiv.toEquiv
  uniformContinuous_toFun := (T : X →L[𝕜] X).uniformContinuous
  uniformContinuous_invFun := (T.symm : X →L[𝕜] X).uniformContinuous

/-- Unperturbed skew-product uniform equivalence `T̃(x, j) = (T x, j + 1)` on `X × ZMod p`
(`Manuscript.tex:419-421`). -/
def unperturbedFiberUniformEquiv (T : X ≃L[𝕜] X) (p : ℕ) [NeZero p] :
    (X × ZMod p) ≃ᵤ (X × ZMod p) :=
  fiberShiftUniformEquiv p fun _ ↦ cleUniformEquiv T

/-- Pointwise evaluation of `unperturbedFiberUniformEquiv`. -/
@[simp, grind =]
theorem unperturbedFiberUniformEquiv_apply (T : X ≃L[𝕜] X) (p : ℕ) [NeZero p]
    (x : X) (j : ZMod p) :
    unperturbedFiberUniformEquiv T p (x, j) = (T x, j + 1) := by
  rfl

/-- On a Banach space `X` over `𝕜` (`ℝ` or `ℂ`), if `L : X → X` is Lipschitz with
`Metric.lipschitzSeminorm L * ‖(T.symm : X →L[𝕜] X)‖ < 1`, then `x ↦ T x + L x` defines a
bi-Lipschitz uniform equivalence `X ≃ᵤ X` (`Manuscript.tex:373`). -/
noncomputable def perturbedStepUniformEquiv [CompleteSpace X] (T : X ≃L[𝕜] X) {L : X → X}
    (hLLip : Metric.IsLipschitz L)
    (hLT : Metric.lipschitzSeminorm L * ‖(T.symm : X →L[𝕜] X)‖ < 1) : X ≃ᵤ X :=
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  let Tℝ : X ≃L[ℝ] X := T.restrictScalars ℝ
  let K : ℝ≥0 := ⟨Metric.lipschitzSeminorm L, Metric.lipschitzSeminorm_nonneg L⟩
  have hLip : LipschitzWith K L := hLLip.lipschitzWith_lipschitzSeminorm
  have hnorm_symm : ‖(Tℝ.symm : X →L[ℝ] X)‖ = ‖(T.symm : X →L[𝕜] X)‖ := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
      exact (T.symm : X →L[𝕜] X).le_opNorm x
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
      exact (Tℝ.symm : X →L[ℝ] X).le_opNorm x
  have hLTℝ : (K : ℝ) * ‖(Tℝ.symm : X →L[ℝ] X)‖ < 1 := by
    rw [hnorm_symm]
    exact hLT
  let e : X ≃ₜ X := Dynamics.perturbedHyperbolicHomeomorph Tℝ hLip hLTℝ
  { toEquiv := e.toEquiv
    uniformContinuous_toFun :=
      (Dynamics.lipschitzWith_perturbedHyperbolicMap Tℝ hLip).uniformContinuous
    uniformContinuous_invFun :=
      (Dynamics.lipschitzWith_perturbedHyperbolicHomeomorph_symm Tℝ hLip hLTℝ).uniformContinuous }

/-- Pointwise evaluation of `perturbedStepUniformEquiv`. -/
@[simp, grind =]
theorem perturbedStepUniformEquiv_apply [CompleteSpace X] (T : X ≃L[𝕜] X) {L : X → X}
    (hLLip : Metric.IsLipschitz L)
    (hLT : Metric.lipschitzSeminorm L * ‖(T.symm : X →L[𝕜] X)‖ < 1) (x : X) :
    perturbedStepUniformEquiv T hLLip hLT x = T x + L x := by
  rfl

/-- Perturbed skew-product uniform equivalence `S(x, j) = (T x + L j x, j + 1)` on `X × ZMod p`
(`Manuscript.tex:373, 419-422`). -/
noncomputable def perturbedFiberUniformEquiv [CompleteSpace X] (T : X ≃L[𝕜] X)
    {p : ℕ} [NeZero p] {L : ZMod p → X → X}
    (hLLip : ∀ j, Metric.IsLipschitz (L j))
    (hLT : ∀ j, Metric.lipschitzSeminorm (L j) * ‖(T.symm : X →L[𝕜] X)‖ < 1) :
    (X × ZMod p) ≃ᵤ (X × ZMod p) :=
  fiberShiftUniformEquiv p fun j ↦ perturbedStepUniformEquiv T (hLLip j) (hLT j)

/-- Pointwise evaluation of `perturbedFiberUniformEquiv`. -/
@[simp, grind =]
theorem perturbedFiberUniformEquiv_apply [CompleteSpace X] (T : X ≃L[𝕜] X)
    {p : ℕ} [NeZero p] {L : ZMod p → X → X}
    (hLLip : ∀ j, Metric.IsLipschitz (L j))
    (hLT : ∀ j, Metric.lipschitzSeminorm (L j) * ‖(T.symm : X →L[𝕜] X)‖ < 1)
    (x : X) (j : ZMod p) :
    perturbedFiberUniformEquiv T hLLip hLT (x, j) = (T x + L j x, j + 1) := by
  rfl

end LinearAndPerturbedShifts

end FiberShifts

/-! ### Cohomological operator `Ψ_R` and its two-sided series inverse `Ψ_R⁻¹` -/

section CohomologicalOperator

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private noncomputable def cohomDiffFun (T : X ≃L[𝕜] X) (Y : Submodule 𝕜 X) (p : ℕ) [NeZero p]
    (R₀ : ZMod p → (X ≃ᵤ X)) (F : SpaceF 𝕜 X Y p) : SpaceG X p :=
  fun j ↦ BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : X ↦ (F (j + 1) (R₀ j x) : X) - T (F j x))
    ((continuous_subtype_val.comp ((F (j + 1)).continuous.comp (R₀ j).continuous)).sub
      (T.continuous.comp (continuous_subtype_val.comp (F j).continuous)))
    ((1 + ‖(T : X →L[𝕜] X)‖) * ‖F‖)
    (fun x ↦ by
      calc
        ‖(F (j + 1) (R₀ j x) : X) - T (F j x)‖
          ≤ ‖(F (j + 1) (R₀ j x) : X)‖ + ‖T (F j x)‖ := norm_sub_le _ _
        _ ≤ ‖F‖ + ‖(T : X →L[𝕜] X)‖ * ‖(F j x : X)‖ :=
          add_le_add (norm_eval_le_norm_spaceF F (j + 1) (R₀ j x))
            ((T : X →L[𝕜] X).le_opNorm _)
        _ ≤ ‖F‖ + ‖(T : X →L[𝕜] X)‖ * ‖F‖ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (norm_eval_le_norm_spaceF F j x) (norm_nonneg _))
        _ = (1 + ‖(T : X →L[𝕜] X)‖) * ‖F‖ := by ring)

/-- The continuous linear cohomological difference operator
`Ψ_R(F)(x, j) = F(R(x, j)) - T̃(F(x, j))` from `SpaceF 𝕜 X Y p` to `SpaceG X p`
(`Manuscript.tex:423-428`). -/
noncomputable def cohomDiffCLM (T : X ≃L[𝕜] X) (Y : Submodule 𝕜 X) (p : ℕ) [NeZero p]
    (R₀ : ZMod p → (X ≃ᵤ X)) : SpaceF 𝕜 X Y p →L[𝕜] SpaceG X p :=
  LinearMap.mkContinuous
    { toFun := cohomDiffFun T Y p R₀
      map_add' := fun F₁ F₂ ↦ by ext j x; simp [cohomDiffFun, sub_add_sub_comm]
      map_smul' := fun c F ↦ by ext j x; simp [cohomDiffFun, smul_sub] }
    (1 + ‖(T : X →L[𝕜] X)‖)
    (fun F ↦ spaceG_norm_le_of_forall (by positivity) fun j x ↦ by
      change ‖(cohomDiffFun T Y p R₀ F j) x‖ ≤ (1 + ‖(T : X →L[𝕜] X)‖) * ‖F‖
      have hT0 : 0 ≤ ‖(T : X →L[𝕜] X)‖ := norm_nonneg _
      exact ((cohomDiffFun T Y p R₀ F j).norm_coe_le_norm x).trans
        (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _))

/-- Pointwise evaluation of `cohomDiffCLM`. -/
@[simp, grind =]
theorem cohomDiffCLM_apply (T : X ≃L[𝕜] X) (Y : Submodule 𝕜 X) (p : ℕ) [NeZero p]
    (R₀ : ZMod p → (X ≃ᵤ X)) (F : SpaceF 𝕜 X Y p) (j : ZMod p) (x : X) :
    cohomDiffCLM T Y p R₀ F j x = (F (j + 1) (R₀ j x) : X) - T (F j x) := by
  rfl

/-- Operator norm bound `‖cohomDiffCLM T Y p R₀‖ ≤ 1 + ‖T‖`. -/
theorem norm_cohomDiffCLM_le (T : X ≃L[𝕜] X) (Y : Submodule 𝕜 X) (p : ℕ) [NeZero p]
    (R₀ : ZMod p → (X ≃ᵤ X)) :
    ‖cohomDiffCLM T Y p R₀‖ ≤ 1 + ‖(T : X →L[𝕜] X)‖ := by
  have hT0 : 0 ≤ ‖(T : X →L[𝕜] X)‖ := norm_nonneg _
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- `cohomDiffCLM` preserves `spaceFu` into `spaceGu`. -/
theorem cohomDiffCLM_mem_spaceGu (T : X ≃L[𝕜] X) (Y : Submodule 𝕜 X) (p : ℕ) [NeZero p]
    (R₀ : ZMod p → (X ≃ᵤ X)) {F : SpaceF 𝕜 X Y p} (hF : F ∈ spaceFu 𝕜 X Y p) :
    cohomDiffCLM T Y p R₀ F ∈ spaceGu 𝕜 X p := by
  rw [mem_spaceFu] at hF
  rw [mem_spaceGu]
  intro j
  change UniformContinuous (fun x : X ↦ (F (j + 1) (R₀ j x) : X) - T (F j x))
  exact (uniformContinuous_subtype_val.comp ((hF (j + 1)).comp (R₀ j).uniformContinuous)).sub
    ((T : X →L[𝕜] X).uniformContinuous.comp (uniformContinuous_subtype_val.comp (hF j)))

private lemma ker_eq_zero_iterate {T : X ≃L[𝕜] X} {Y : Submodule 𝕜 X} {p : ℕ} [NeZero p]
    {R₀ : ZMod p → (X ≃ᵤ X)} {F : SpaceF 𝕜 X Y p}
    (hker : cohomDiffCLM T Y p R₀ F = 0) (m : ℤ) (j : ZMod p) (x : X) :
    (F (j + (m : ZMod p)) (fiberIter R₀ m j x) : X) = ((T ^ m : X ≃L[𝕜] X) (F j x)) := by
  have hstep : ∀ (j' : ZMod p) (x' : X), (F (j' + 1) (R₀ j' x') : X) = T (F j' x') := by
    intro j' x'
    have h0 := congrArg (fun G : SpaceG X p ↦ G j' x') hker
    simp only [cohomDiffCLM_apply, Pi.zero_apply, FunLike.coe_zero, sub_eq_zero] at h0
    exact h0
  induction m using Int.induction_on with
  | zero => simp; rfl
  | succ k ih =>
    rw [fiberIter_add_one, UniformEquiv.trans_apply]
    simp only [Int.cast_natCast] at ih ⊢
    have hidx : j + (((k : ℤ) + 1 : ℤ) : ZMod p) = (j + (k : ZMod p)) + 1 := by push_cast; ring
    rw [hidx, hstep, ih, add_comm, zpow_add, zpow_one]; rfl
  | pred k ih =>
    rw [fiberIter_sub_one, UniformEquiv.trans_apply]
    have hidx1 : j + (-(k : ℤ) : ZMod p) = (j + ((-(k : ℤ) - 1 : ℤ) : ZMod p)) + 1 := by
      push_cast; ring
    have hidx2 : j + -((k : ℤ) : ZMod p) - 1 = j + ((-(k : ℤ) - 1 : ℤ) : ZMod p) := by
      push_cast; ring
    have hsub := hstep (j + ((-(k : ℤ) - 1 : ℤ) : ZMod p))
      ((R₀ (j + ((-(k : ℤ) - 1 : ℤ) : ZMod p))).symm (fiberIter R₀ (-(k : ℤ)) j x))
    rw [(R₀ (j + ((-(k : ℤ) - 1 : ℤ) : ZMod p))).apply_symm_apply, ← hidx1] at hsub
    simp only [Int.cast_neg, Int.cast_natCast] at ih hsub hidx2 ⊢
    rw [ih] at hsub
    have hT := congrArg T.symm hsub
    rw [T.symm_apply_apply] at hT
    have hzpow : ((T ^ (-(k : ℤ) - 1) : X ≃L[𝕜] X) (F j x)) =
        T.symm ((T ^ (-(k : ℤ)) : X ≃L[𝕜] X) (F j x)) := by
      rw [show (-(k : ℤ) - 1) = (-1) + -(k : ℤ) by ring, zpow_add, zpow_neg_one]; rfl
    rw [hidx2, hzpow]; exact hT.symm

private lemma norm_eq_zero_of_le_mul_pow
    {C t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) (w : X) (h : ∀ n : ℕ, ‖w‖ ≤ C * t ^ n) : w = 0 := by
  have ht := tendsto_const_nhds (x := C).mul (tendsto_pow_atTop_nhds_zero_of_lt_one ht₀.le ht₁)
  rw [mul_zero] at ht
  exact norm_le_zero_iff.mp (ge_of_tendsto' ht h)

/-- Injectivity of `cohomDiffCLM` (`Manuscript.tex:430-535`). -/
theorem injective_cohomDiffCLM (T : X ≃L[𝕜] X) {M N Y : Submodule 𝕜 X}
    (hcompl : Submodule.IsTopCompl M N)
    (hM_inv : ∀ y ∈ M, T y ∈ M) (hN_inv : ∀ z ∈ N, T.symm z ∈ N)
    (hM_sub_Y : M ≤ Y) (hY_projN : ∀ w ∈ Y, T (N.projectionL M hcompl.symm w) ∈ N)
    {a t b : ℝ} (ha : 1 ≤ a) (ht₀ : 0 < t) (ht₁ : t < 1)
    (hM_decay : ∀ (n : ℕ) (y : X), y ∈ M → ‖((T ^ n : X ≃L[𝕜] X) y)‖ ≤ a * t ^ n * ‖y‖)
    (hN_decay : ∀ (n : ℕ) (z : X), z ∈ N → ‖((T.symm ^ n : X ≃L[𝕜] X) z)‖ ≤ a * t ^ n * ‖z‖)
    (hbM : ‖M.projectionL N hcompl‖ ≤ b) (hbN : ‖N.projectionL M hcompl.symm‖ ≤ b)
    (p : ℕ) [NeZero p] (R₀ : ZMod p → (X ≃ᵤ X)) :
    Function.Injective (cohomDiffCLM T Y p R₀) := by
  rw [injective_iff_map_eq_zero]
  intro F hker
  let PM : X →L[𝕜] X := M.projectionL N hcompl
  let PN : X →L[𝕜] X := N.projectionL M hcompl.symm
  have hT_pow_M : ∀ (n : ℕ) {y : X}, y ∈ M → ((T ^ n : X ≃L[𝕜] X) y) ∈ M := by
    intro n y hy
    induction n with | zero => exact hy | succ k ih => rw [pow_succ']; exact hM_inv _ ih
  have hT_symm_pow_N : ∀ (n : ℕ) {z : X}, z ∈ N → ((T.symm ^ n : X ≃L[𝕜] X) z) ∈ N := by
    intro n z hz
    induction n with | zero => exact hz | succ k ih => rw [pow_succ']; exact hN_inv _ ih
  have hF_fwd : ∀ (n : ℕ) (j : ZMod p) (x : X),
      (F j x : X) =
        ((T ^ n : X ≃L[𝕜] X) (PM (F (j - (n : ZMod p)) (fiberIter R₀ (-(n : ℤ)) j x)))) +
        ((T ^ n : X ≃L[𝕜] X) (PN (F (j - (n : ZMod p)) (fiberIter R₀ (-(n : ℤ)) j x)))) := by
    intro n j x
    have hit := ker_eq_zero_iterate hker (n : ℤ) (j - (n : ZMod p)) (fiberIter R₀ (-(n : ℤ)) j x)
    have hidx : j - (n : ZMod p) + ((n : ℤ) : ZMod p) = j := by push_cast; ring
    have hpt : fiberIter R₀ (n : ℤ) (j - (n : ZMod p)) (fiberIter R₀ (-(n : ℤ)) j x) = x := by
      have hadd := fiberIter_add R₀ (n : ℤ) (-(n : ℤ)) j
      rw [add_neg_cancel, fiberIter_zero, Int.cast_neg, Int.cast_natCast, ← sub_eq_add_neg] at hadd
      exact (DFunLike.congr_fun hadd x).symm
    rw [hidx, hpt, zpow_natCast] at hit
    rw [hit, ← map_add, Submodule.projectionL_add_projectionL_eq_self hcompl]
  have hA3 : ∀ (n : ℕ) (j : ZMod p) (x : X),
      T (((T ^ n : X ≃L[𝕜] X) (PN (F (j - (n : ZMod p)) (fiberIter R₀ (-(n : ℤ)) j x))))) ∈ N := by
    intro n
    induction n with
    | zero =>
      intro j x
      simp only [Nat.cast_zero, sub_zero, neg_zero, fiberIter_zero, UniformEquiv.refl_apply,
        pow_zero]
      change T (PN (F j x)) ∈ N
      exact hY_projN (F j x) (F j x).2
    | succ k ih =>
      intro j x
      let qx := fiberIter R₀ (-((k + 1 : ℕ) : ℤ)) j x
      let qj := j - ((k + 1 : ℕ) : ZMod p)
      let α : X := ((T ^ (k + 1) : X ≃L[𝕜] X) (PM (F qj qx)))
      let β : X := ((T ^ (k + 1) : X ≃L[𝕜] X) (PN (F qj qx)))
      have hα_mem : α ∈ M := hT_pow_M (k + 1) (Submodule.projectionL_apply_mem hcompl _)
      have hβ_in_N : β ∈ N := by
        have hstep1 : β = T (((T ^ k : X ≃L[𝕜] X)
            (PN ((F ((j - 1) - (k : ZMod p)) (fiberIter R₀ (-(k : ℤ)) (j - 1)
              (fiberIter R₀ (-1) j x))))))) := by
          dsimp [β, qj, qx]
          rw [pow_succ', show -((k : ℤ) + 1) = -(k : ℤ) - 1 by ring]
          change T (((T ^ k : X ≃L[𝕜] X) _)) = T (((T ^ k : X ≃L[𝕜] X) _))
          congr 2
          have hj_eq : j - ((k + 1 : ℕ) : ZMod p) = (j - 1) - (k : ZMod p) := by push_cast; ring
          have hx_eq : fiberIter R₀ (-(k : ℤ) - 1) j x =
              fiberIter R₀ (-(k : ℤ)) (j - 1) (fiberIter R₀ (-1) j x) := by
            have hadd := fiberIter_add R₀ (-(k : ℤ)) (-1) j
            rw [show (-(k : ℤ)) + (-1) = -(k : ℤ) - 1 by ring,
              show j + ((-1 : ℤ) : ZMod p) = j - 1 by push_cast; ring] at hadd
            exact DFunLike.congr_fun hadd x
          rw [hj_eq, hx_eq]
        rw [hstep1]; exact ih (j - 1) (fiberIter R₀ (-1) j x)
      have hβ_in_Y : β ∈ Y := by
        have hF1 := hF_fwd (k + 1) j x
        change (F j x : X) = α + β at hF1
        rw [eq_sub_of_add_eq' hF1.symm]
        exact Y.sub_mem (F j x).2 (hM_sub_Y hα_mem)
      change T β ∈ N
      rw [← (Submodule.projectionL_eq_self_iff hcompl.symm β).mpr hβ_in_N]
      exact hY_projN β hβ_in_Y
  have hPM_zero : ∀ (j : ZMod p) (x : X), PM (F j x) = 0 := by
    intro j x
    refine norm_eq_zero_of_le_mul_pow (C := a * (b * ‖F‖)) ht₀ ht₁ _ fun n ↦ ?_
    let qx := fiberIter R₀ (-(n : ℤ)) j x
    let qj := j - (n : ZMod p)
    have hPM_eq : PM (F j x) = ((T ^ n : X ≃L[𝕜] X) (PM (F qj qx))) := by
      rw [hF_fwd n j x, map_add]
      have h1 : PM ((T ^ n : X ≃L[𝕜] X) (PM (F qj qx))) = ((T ^ n : X ≃L[𝕜] X) (PM (F qj qx))) :=
        (Submodule.projectionL_eq_self_iff hcompl _).mpr
          (hT_pow_M n (Submodule.projectionL_apply_mem hcompl _))
      have h2 : PM ((T ^ n : X ≃L[𝕜] X) (PN (F qj qx))) = 0 := by
        have hmem : ((T ^ n : X ≃L[𝕜] X) (PN (F qj qx))) ∈ N := by
          simpa only [T.symm_apply_apply] using hN_inv _ (hA3 n j x)
        exact (Submodule.projectionL_apply_eq_zero_iff hcompl).mpr hmem
      rw [h1, h2, add_zero]
    rw [hPM_eq]
    have hb0 : 0 ≤ b := (norm_nonneg PM).trans hbM
    refine (hM_decay n _ (Submodule.projectionL_apply_mem hcompl _)).trans ?_
    have hbd : ‖PM (F qj qx)‖ ≤ b * ‖F‖ :=
      (PM.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hbM (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (norm_eval_le_norm_spaceF F qj qx) hb0))
    exact (mul_le_mul_of_nonneg_left hbd (by positivity)).trans_eq (by ring)
  have hF_bwd : ∀ (n : ℕ) (j : ZMod p) (x : X),
      (F j x : X) =
        ((T.symm ^ n : X ≃L[𝕜] X) (PM (F (j + (n : ZMod p)) (fiberIter R₀ (n : ℤ) j x)))) +
        ((T.symm ^ n : X ≃L[𝕜] X) (PN (F (j + (n : ZMod p)) (fiberIter R₀ (n : ℤ) j x)))) := by
    intro n j x
    have hit := ker_eq_zero_iterate hker (-(n : ℤ)) (j + (n : ZMod p)) (fiberIter R₀ (n : ℤ) j x)
    have hidx : j + (n : ZMod p) + (-(n : ℤ) : ZMod p) = j := by push_cast; ring
    have hpt : fiberIter R₀ (-(n : ℤ)) (j + (n : ZMod p)) (fiberIter R₀ (n : ℤ) j x) = x := by
      have hadd := fiberIter_add R₀ (-(n : ℤ)) (n : ℤ) j
      rw [neg_add_cancel, fiberIter_zero, Int.cast_natCast] at hadd
      exact (DFunLike.congr_fun hadd x).symm
    have hTpow : ∀ w : X, ((T ^ (-(n : ℤ)) : X ≃L[𝕜] X) w) = ((T.symm ^ n : X ≃L[𝕜] X) w) :=
      fun w ↦ by rw [zpow_neg, zpow_natCast, ← inv_pow]; rfl
    simp only [Int.cast_neg, Int.cast_natCast] at hidx hit
    rw [hidx, hpt] at hit
    rw [hit, hTpow, ← map_add, Submodule.projectionL_add_projectionL_eq_self hcompl]
  have hψ_T : ∀ (n : ℕ) (j : ZMod p) (x : X),
      T (((T.symm ^ n : X ≃L[𝕜] X) (PN (F (j + (n : ZMod p))
        (fiberIter R₀ (n : ℤ) j x))))) ∈ N := by
    intro n j x
    cases n with
    | zero =>
      simp only [Nat.cast_zero, add_zero, fiberIter_zero, UniformEquiv.refl_apply, pow_zero]
      change T (PN (F j x)) ∈ N; exact hY_projN (F j x) (F j x).2
    | succ k =>
      have h0 : PN (F (j + ((k + 1 : ℕ) : ZMod p)) (fiberIter R₀ ((k + 1 : ℕ) : ℤ) j x)) ∈ N :=
        Submodule.projectionL_apply_mem hcompl.symm _
      rw [pow_succ']; change T (T.symm (((T.symm ^ k : X ≃L[𝕜] X) _))) ∈ N
      rw [T.apply_symm_apply]; exact hT_symm_pow_N k h0
  have hB3 : ∀ (n : ℕ) (j : ZMod p) (x : X),
      ((T.symm ^ n : X ≃L[𝕜] X) (PM (F (j + (n : ZMod p)) (fiberIter R₀ (n : ℤ) j x)))) ∈ M := by
    intro n; induction n with
    | zero =>
      intro j x
      simp only [Nat.cast_zero, add_zero, fiberIter_zero, UniformEquiv.refl_apply, pow_zero]
      exact Submodule.projectionL_apply_mem hcompl (F j x)
    | succ k ih =>
      intro j x
      let rx := fiberIter R₀ ((k + 1 : ℕ) : ℤ) j x; let rj := j + ((k + 1 : ℕ) : ZMod p)
      let φ : X := ((T.symm ^ (k + 1) : X ≃L[𝕜] X) (PM (F rj rx)))
      let ψ : X := ((T.symm ^ (k + 1) : X ≃L[𝕜] X) (PN (F rj rx)))
      have hTφ_M : T φ ∈ M := by
        have hstep1 : T φ = ((T.symm ^ k : X ≃L[𝕜] X)
            (PM (F ((j + 1) + (k : ZMod p)) (fiberIter R₀ (k : ℤ) (j + 1) (R₀ j x))))) := by
          dsimp [φ, rj, rx]; rw [pow_succ']
          change T (T.symm (((T.symm ^ k : X ≃L[𝕜] X) _))) = _; rw [T.apply_symm_apply]; congr 2
          have hj_eq : j + ((k + 1 : ℕ) : ZMod p) = (j + 1) + (k : ZMod p) := by push_cast; ring
          have hx_eq : fiberIter R₀ ((k : ℤ) + 1) j x =
              fiberIter R₀ (k : ℤ) (j + 1) (R₀ j x) := by
            have hadd := fiberIter_add R₀ (k : ℤ) 1 j
            rw [show j + ((1 : ℤ) : ZMod p) = j + 1 by push_cast; ring, fiberIter_one] at hadd
            exact DFunLike.congr_fun hadd x
          rw [hj_eq, hx_eq]
        rw [hstep1]; exact ih (j + 1) (R₀ j x)
      have hTPN_M : T (PN φ) ∈ M := by
        rw [show T (PN φ) = T φ - T (PM φ) by
          rw [← map_sub, Submodule.projectionL_eq_self_sub_projectionL hcompl]]
        exact M.sub_mem hTφ_M (hM_inv _ (Submodule.projectionL_apply_mem hcompl φ))
      have hψ_N : ψ ∈ N := by simpa [ψ, rj, rx] using hN_inv _ (hψ_T (k + 1) j x)
      have hsum_Y : PN φ + ψ ∈ Y := by
        have hF_eq : (F j x : X) = PM φ + (PN φ + ψ) :=
          (hF_bwd (k + 1) j x).trans (by
            rw [← add_assoc]; congr 1
            exact (Submodule.projectionL_add_projectionL_eq_self hcompl φ).symm)
        rw [eq_sub_of_add_eq' hF_eq.symm]
        exact Y.sub_mem (F j x).2 (hM_sub_Y (Submodule.projectionL_apply_mem hcompl φ))
      have hTsum_N : T (PN φ + ψ) ∈ N := by
        rw [← (Submodule.projectionL_eq_self_iff hcompl.symm _).mpr
          (N.add_mem (Submodule.projectionL_apply_mem hcompl.symm φ) hψ_N)]
        exact hY_projN _ hsum_Y
      have hTPN_N : T (PN φ) ∈ N := by
        rw [show T (PN φ) = T (PN φ + ψ) - T ψ by rw [map_add, add_sub_cancel_right]]
        exact N.sub_mem hTsum_N (hψ_T (k + 1) j x)
      have hTPN_zero : T (PN φ) = 0 := by
        have hmem : T (PN φ) ∈ M ⊓ N := ⟨hTPN_M, hTPN_N⟩
        rwa [hcompl.isCompl.inf_eq_bot, Submodule.mem_bot] at hmem
      have hPN_zero : PN φ = 0 := T.injective (by simpa using hTPN_zero)
      have hφ_eq : φ = PM φ :=
        (Submodule.projectionL_add_projectionL_eq_self hcompl φ).symm.trans
          (by rw [hPN_zero, add_zero])
      change φ ∈ M; rw [hφ_eq]; exact Submodule.projectionL_apply_mem hcompl φ
  have hPN_zero : ∀ (j : ZMod p) (x : X), PN (F j x) = 0 := by
    intro j x
    refine norm_eq_zero_of_le_mul_pow (C := a * (b * ‖F‖)) ht₀ ht₁ _ fun n ↦ ?_
    let rx := fiberIter R₀ (n : ℤ) j x
    let rj := j + (n : ZMod p)
    have h1 : PN ((T.symm ^ n : X ≃L[𝕜] X) (PM (F rj rx))) = 0 :=
      (Submodule.projectionL_apply_eq_zero_iff hcompl.symm).mpr (hB3 n j x)
    have h2 : PN ((T.symm ^ n : X ≃L[𝕜] X) (PN (F rj rx))) =
        ((T.symm ^ n : X ≃L[𝕜] X) (PN (F rj rx))) := by
      have hmem : ((T.symm ^ n : X ≃L[𝕜] X) (PN (F rj rx))) ∈ N := by
        simpa only [T.symm_apply_apply] using hN_inv _ (hψ_T n j x)
      exact (Submodule.projectionL_eq_self_iff hcompl.symm _).mpr hmem
    have hPN_eq : PN (F j x) = ((T.symm ^ n : X ≃L[𝕜] X) (PN (F rj rx))) := by
      rw [hF_bwd n j x, map_add, h1, h2, zero_add]
    rw [hPN_eq]
    have hb0 : 0 ≤ b := (norm_nonneg PN).trans hbN
    refine (hN_decay n _ (Submodule.projectionL_apply_mem hcompl.symm _)).trans ?_
    have hbd : ‖PN (F rj rx)‖ ≤ b * ‖F‖ :=
      (PN.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hbN (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (norm_eval_le_norm_spaceF F rj rx) hb0))
    exact (mul_le_mul_of_nonneg_left hbd (by positivity)).trans_eq (by ring)
  ext j x; change (F j x : X) = 0
  rw [← Submodule.projectionL_add_projectionL_eq_self hcompl (F j x), hPM_zero j x, hPN_zero j x,
    add_zero]

section CohomologicalInverse

variable [CompleteSpace X]

private def invTermM (T : X ≃L[𝕜] X) {M N : Submodule 𝕜 X} (hcompl : Submodule.IsTopCompl M N)
    {a t b : ℝ} (ha : 1 ≤ a) (ht₀ : 0 < t)
    (hM_decay : ∀ (n : ℕ) (y : X), y ∈ M → ‖((T ^ n : X ≃L[𝕜] X) y)‖ ≤ a * t ^ n * ‖y‖)
    (hbM : ‖M.projectionL N hcompl‖ ≤ b)
    {p : ℕ} [NeZero p] (R₀ : ZMod p → (X ≃ᵤ X))
    (G : SpaceG X p) (j : ZMod p) (k : ℕ) : X →ᵇ X :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : X ↦ ((T ^ k : X ≃L[𝕜] X)
      (M.projectionL N hcompl (G (j - 1 - (k : ZMod p)) (fiberIter R₀ (-(k : ℤ) - 1) j x)))))
    ((T ^ k : X ≃L[𝕜] X).continuous.comp
      ((M.projectionL N hcompl).continuous.comp
        ((G (j - 1 - (k : ZMod p))).continuous.comp (fiberIter R₀ (-(k : ℤ) - 1) j).continuous)))
    (a * b * ‖G‖ * t ^ k)
    (fun x ↦ by
      have hb0 : 0 ≤ b := (norm_nonneg _).trans hbM
      have hbd : ‖M.projectionL N hcompl (G (j - 1 - (k : ZMod p))
          (fiberIter R₀ (-(k : ℤ) - 1) j x))‖ ≤ b * ‖G‖ :=
        ((M.projectionL N hcompl).le_opNorm _).trans
          ((mul_le_mul_of_nonneg_right hbM (norm_nonneg _)).trans
            (mul_le_mul_of_nonneg_left (norm_eval_le_norm_spaceG G _ _) hb0))
      exact ((hM_decay k _ (Submodule.projectionL_apply_mem hcompl _)).trans
        (mul_le_mul_of_nonneg_left hbd (by positivity))).trans_eq (by ring))

private def invTermN (T : X ≃L[𝕜] X) {M N : Submodule 𝕜 X} (hcompl : Submodule.IsTopCompl M N)
    {a t b : ℝ} (ha : 1 ≤ a) (ht₀ : 0 < t)
    (hN_decay : ∀ (n : ℕ) (z : X), z ∈ N → ‖((T.symm ^ n : X ≃L[𝕜] X) z)‖ ≤ a * t ^ n * ‖z‖)
    (hbN : ‖N.projectionL M hcompl.symm‖ ≤ b)
    {p : ℕ} [NeZero p] (R₀ : ZMod p → (X ≃ᵤ X))
    (G : SpaceG X p) (j : ZMod p) (k : ℕ) : X →ᵇ X :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : X ↦ ((T.symm ^ (k + 1) : X ≃L[𝕜] X)
      (N.projectionL M hcompl.symm (G (j + (k : ZMod p)) (fiberIter R₀ (k : ℤ) j x)))))
    ((T.symm ^ (k + 1) : X ≃L[𝕜] X).continuous.comp
      ((N.projectionL M hcompl.symm).continuous.comp
        ((G (j + (k : ZMod p))).continuous.comp (fiberIter R₀ (k : ℤ) j).continuous)))
    (a * b * ‖G‖ * t ^ (k + 1))
    (fun x ↦ by
      have hb0 : 0 ≤ b := (norm_nonneg _).trans hbN
      have hbd : ‖N.projectionL M hcompl.symm (G (j + (k : ZMod p))
          (fiberIter R₀ (k : ℤ) j x))‖ ≤ b * ‖G‖ :=
        ((N.projectionL M hcompl.symm).le_opNorm _).trans
          ((mul_le_mul_of_nonneg_right hbN (norm_nonneg _)).trans
            (mul_le_mul_of_nonneg_left (norm_eval_le_norm_spaceG G _ _) hb0))
      exact ((hN_decay (k + 1) _ (Submodule.projectionL_apply_mem hcompl.symm _)).trans
        (mul_le_mul_of_nonneg_left hbd (by positivity))).trans_eq (by ring))

omit [CompleteSpace X] in
private lemma norm_invTermM_le (T : X ≃L[𝕜] X) {M N : Submodule 𝕜 X}
    (hcompl : Submodule.IsTopCompl M N) {a t b : ℝ} (ha : 1 ≤ a) (ht₀ : 0 < t)
    (hM_decay : ∀ (n : ℕ) (y : X), y ∈ M → ‖((T ^ n : X ≃L[𝕜] X) y)‖ ≤ a * t ^ n * ‖y‖)
    (hbM : ‖M.projectionL N hcompl‖ ≤ b) {p : ℕ} [NeZero p] (R₀ : ZMod p → (X ≃ᵤ X))
    (G : SpaceG X p) (j : ZMod p) (k : ℕ) :
    ‖invTermM T hcompl ha ht₀ hM_decay hbM R₀ G j k‖ ≤ (a * b * ‖G‖) * t ^ k := by
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hbM
  exact (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _).trans_eq
    (by ring)

omit [CompleteSpace X] in
private lemma norm_invTermN_le (T : X ≃L[𝕜] X) {M N : Submodule 𝕜 X}
    (hcompl : Submodule.IsTopCompl M N) {a t b : ℝ} (ha : 1 ≤ a) (ht₀ : 0 < t)
    (hN_decay : ∀ (n : ℕ) (z : X), z ∈ N → ‖((T.symm ^ n : X ≃L[𝕜] X) z)‖ ≤ a * t ^ n * ‖z‖)
    (hbN : ‖N.projectionL M hcompl.symm‖ ≤ b) {p : ℕ} [NeZero p] (R₀ : ZMod p → (X ≃ᵤ X))
    (G : SpaceG X p) (j : ZMod p) (k : ℕ) :
    ‖invTermN T hcompl ha ht₀ hN_decay hbN R₀ G j k‖ ≤ (a * b * ‖G‖ * t) * t ^ k := by
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hbN
  exact (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _).trans_eq
    (by ring)

private lemma summable_invTermM (T : X ≃L[𝕜] X) {M N : Submodule 𝕜 X}
    (hcompl : Submodule.IsTopCompl M N)
    {a t b : ℝ} (ha : 1 ≤ a) (ht₀ : 0 < t) (ht₁ : t < 1)
    (hM_decay : ∀ (n : ℕ) (y : X), y ∈ M → ‖((T ^ n : X ≃L[𝕜] X) y)‖ ≤ a * t ^ n * ‖y‖)
    (hbM : ‖M.projectionL N hcompl‖ ≤ b)
    {p : ℕ} [NeZero p] (R₀ : ZMod p → (X ≃ᵤ X))
    (G : SpaceG X p) (j : ZMod p) :
    Summable (invTermM T hcompl ha ht₀ hM_decay hbM R₀ G j) :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one ht₀.le ht₁).mul_left _)
    (norm_invTermM_le T hcompl ha ht₀ hM_decay hbM R₀ G j)

private lemma summable_invTermN (T : X ≃L[𝕜] X) {M N : Submodule 𝕜 X}
    (hcompl : Submodule.IsTopCompl M N)
    {a t b : ℝ} (ha : 1 ≤ a) (ht₀ : 0 < t) (ht₁ : t < 1)
    (hN_decay : ∀ (n : ℕ) (z : X), z ∈ N → ‖((T.symm ^ n : X ≃L[𝕜] X) z)‖ ≤ a * t ^ n * ‖z‖)
    (hbN : ‖N.projectionL M hcompl.symm‖ ≤ b)
    {p : ℕ} [NeZero p] (R₀ : ZMod p → (X ≃ᵤ X))
    (G : SpaceG X p) (j : ZMod p) :
    Summable (invTermN T hcompl ha ht₀ hN_decay hbN R₀ G j) :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one ht₀.le ht₁).mul_left _)
    (norm_invTermN_le T hcompl ha ht₀ hN_decay hbN R₀ G j)

private lemma tsum_invTermM_mem_Y (T : X ≃L[𝕜] X) {M N Y : Submodule 𝕜 X}
    (hcompl : Submodule.IsTopCompl M N)
    (hM_inv : ∀ y ∈ M, T y ∈ M)
    (hM_sub_Y : M ≤ Y)
    {a t b : ℝ} (ha : 1 ≤ a) (ht₀ : 0 < t) (ht₁ : t < 1)
    (hM_decay : ∀ (n : ℕ) (y : X), y ∈ M → ‖((T ^ n : X ≃L[𝕜] X) y)‖ ≤ a * t ^ n * ‖y‖)
    (hbM : ‖M.projectionL N hcompl‖ ≤ b)
    {p : ℕ} [NeZero p] (R₀ : ZMod p → (X ≃ᵤ X))
    (G : SpaceG X p) (j : ZMod p) (x : X) :
    (∑' k : ℕ, invTermM T hcompl ha ht₀ hM_decay hbM R₀ G j k) x ∈ Y := by
  apply hM_sub_Y
  have hM_closed : IsClosed (M : Set X) := by
    have hM_eq : (M : Set X) = (N.projectionL M hcompl.symm) ⁻¹' {0} := by ext y; simp
    rw [hM_eq]; exact isClosed_singleton.preimage (N.projectionL M hcompl.symm).continuous
  have hsum := summable_invTermM T hcompl ha ht₀ ht₁ hM_decay hbM R₀ G j
  change (BoundedContinuousFunction.evalCLM 𝕜 x)
    (∑' k : ℕ, invTermM T hcompl ha ht₀ hM_decay hbM R₀ G j k) ∈ M
  rw [(BoundedContinuousFunction.evalCLM 𝕜 x).map_tsum hsum]
  refine hM_closed.mem_of_tendsto (hsum.map (BoundedContinuousFunction.evalCLM 𝕜 x)
    (BoundedContinuousFunction.evalCLM 𝕜 x).continuous).hasSum
    (Filter.Eventually.of_forall fun s ↦ M.sum_mem fun k _ ↦ ?_)
  change ((T ^ k : X ≃L[𝕜] X) _) ∈ M
  suffices ∀ (m : ℕ) (y : X), y ∈ M → ((T ^ m : X ≃L[𝕜] X) y) ∈ M from
    this k _ (Submodule.projectionL_apply_mem hcompl _)
  intro m y hy
  induction m with | zero => exact hy | succ r ihr => rw [pow_succ']; exact hM_inv _ ihr

private lemma tsum_invTermN_mem_Y (T : X ≃L[𝕜] X) {M N Y : Submodule 𝕜 X}
    (hcompl : Submodule.IsTopCompl M N) (hN_inv : ∀ z ∈ N, T.symm z ∈ N)
    (hNT_sub_Y : N.comap ((T : X →L[𝕜] X) : X →ₗ[𝕜] X) ≤ Y)
    {a t b : ℝ} (ha : 1 ≤ a) (ht₀ : 0 < t) (ht₁ : t < 1)
    (hN_decay : ∀ (n : ℕ) (z : X), z ∈ N → ‖((T.symm ^ n : X ≃L[𝕜] X) z)‖ ≤ a * t ^ n * ‖z‖)
    (hbN : ‖N.projectionL M hcompl.symm‖ ≤ b) {p : ℕ} [NeZero p] (R₀ : ZMod p → (X ≃ᵤ X))
    (G : SpaceG X p) (j : ZMod p) (x : X) :
    (∑' k : ℕ, invTermN T hcompl ha ht₀ hN_decay hbN R₀ G j k) x ∈ Y := by
  apply hNT_sub_Y
  have hN_closed : IsClosed (N : Set X) := by
    have hN_eq : (N : Set X) = (M.projectionL N hcompl) ⁻¹' {0} := by ext z; simp
    rw [hN_eq]; exact isClosed_singleton.preimage (M.projectionL N hcompl).continuous
  have hNT_closed :
      IsClosed ((N.comap ((T : X →L[𝕜] X) : X →ₗ[𝕜] X) : Submodule 𝕜 X) : Set X) :=
    hN_closed.preimage (T : X →L[𝕜] X).continuous
  have hsum := summable_invTermN T hcompl ha ht₀ ht₁ hN_decay hbN R₀ G j
  change (BoundedContinuousFunction.evalCLM 𝕜 x)
    (∑' k : ℕ, invTermN T hcompl ha ht₀ hN_decay hbN R₀ G j k) ∈ _
  rw [(BoundedContinuousFunction.evalCLM 𝕜 x).map_tsum hsum]
  refine hNT_closed.mem_of_tendsto (hsum.map (BoundedContinuousFunction.evalCLM 𝕜 x)
    (BoundedContinuousFunction.evalCLM 𝕜 x).continuous).hasSum
    (Filter.Eventually.of_forall fun s ↦
      (N.comap ((T : X →L[𝕜] X) : X →ₗ[𝕜] X)).sum_mem fun k _ ↦ ?_)
  change T (((T.symm ^ (k + 1) : X ≃L[𝕜] X) _)) ∈ N
  rw [pow_succ']; change T (T.symm (((T.symm ^ k : X ≃L[𝕜] X) _))) ∈ N; rw [T.apply_symm_apply]
  suffices ∀ (m : ℕ) (z : X), z ∈ N → ((T.symm ^ m : X ≃L[𝕜] X) z) ∈ N from
    this k _ (Submodule.projectionL_apply_mem hcompl.symm _)
  intro m z hz
  induction m with | zero => exact hz | succ r ihr => rw [pow_succ']; exact hN_inv _ ihr

omit [CompleteSpace X] in
private lemma norm_tsum_invTerm_sub_le (T : X ≃L[𝕜] X) {M N : Submodule 𝕜 X}
    (hcompl : Submodule.IsTopCompl M N) {a t b : ℝ} (ha : 1 ≤ a) (ht₀ : 0 < t) (ht₁ : t < 1)
    (hM_decay : ∀ (n : ℕ) (y : X), y ∈ M → ‖((T ^ n : X ≃L[𝕜] X) y)‖ ≤ a * t ^ n * ‖y‖)
    (hN_decay : ∀ (n : ℕ) (z : X), z ∈ N → ‖((T.symm ^ n : X ≃L[𝕜] X) z)‖ ≤ a * t ^ n * ‖z‖)
    (hbM : ‖M.projectionL N hcompl‖ ≤ b) (hbN : ‖N.projectionL M hcompl.symm‖ ≤ b)
    {p : ℕ} [NeZero p] (R₀ : ZMod p → (X ≃ᵤ X)) (G : SpaceG X p) (j : ZMod p) :
    ‖(∑' k : ℕ, invTermM T hcompl ha ht₀ hM_decay hbM R₀ G j k) -
      (∑' k : ℕ, invTermN T hcompl ha ht₀ hN_decay hbN R₀ G j k)‖ ≤
      a * b * (1 + t) / (1 - t) * ‖G‖ := by
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hbM
  have hden : 0 < 1 - t := sub_pos.mpr ht₁
  have hgeom := summable_geometric_of_lt_one ht₀.le ht₁
  have hbound : ∀ {u : ℕ → (X →ᵇ X)} {c : ℝ},
      (∀ k, ‖u k‖ ≤ c * t ^ k) → ‖∑' k, u k‖ ≤ c * (1 - t)⁻¹ := by
    intro u c hu
    have hsu := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hu (hgeom.mul_left c)
    exact (norm_tsum_le_tsum_norm hsu).trans ((Summable.tsum_le_tsum hu hsu
      (hgeom.mul_left c)).trans_eq (by rw [tsum_mul_left, tsum_geometric_of_lt_one ht₀.le ht₁]))
  have hsub := (norm_sub_le _ _).trans (add_le_add
    (hbound (norm_invTermM_le T hcompl ha ht₀ hM_decay hbM R₀ G j))
    (hbound (norm_invTermN_le T hcompl ha ht₀ hN_decay hbN R₀ G j)))
  exact hsub.trans_eq (by rw [div_eq_mul_inv]; ring)

/-- Explicit continuous linear inverse `Ψ_R⁻¹ : SpaceG X p →L[𝕜] SpaceF 𝕜 X Y p` of
`cohomDiffCLM T Y p R₀`, given by the convergent two-sided series
`Ψ_R⁻¹(G)(x, j) = ∑_{k=0}^∞ T̃^k(Q_M(G(R^{-k-1}(x, j)))) - ∑_{k=1}^∞ T̃^{-k}(Q_N(G(R^{k-1}(x, j))))`
(`Manuscript.tex:536-573`). -/
noncomputable def cohomInvCLM (T : X ≃L[𝕜] X) {M N Y : Submodule 𝕜 X}
    (hcompl : Submodule.IsTopCompl M N)
    (hM_inv : ∀ y ∈ M, T y ∈ M) (hN_inv : ∀ z ∈ N, T.symm z ∈ N)
    (hM_sub_Y : M ≤ Y) (hNT_sub_Y : N.comap ((T : X →L[𝕜] X) : X →ₗ[𝕜] X) ≤ Y)
    {a t b : ℝ} (ha : 1 ≤ a) (ht₀ : 0 < t) (ht₁ : t < 1)
    (hM_decay : ∀ (n : ℕ) (y : X), y ∈ M → ‖((T ^ n : X ≃L[𝕜] X) y)‖ ≤ a * t ^ n * ‖y‖)
    (hN_decay : ∀ (n : ℕ) (z : X), z ∈ N → ‖((T.symm ^ n : X ≃L[𝕜] X) z)‖ ≤ a * t ^ n * ‖z‖)
    (hbM : ‖M.projectionL N hcompl‖ ≤ b) (hbN : ‖N.projectionL M hcompl.symm‖ ≤ b)
    (p : ℕ) [NeZero p] (R₀ : ZMod p → (X ≃ᵤ X)) :
    SpaceG X p →L[𝕜] SpaceF 𝕜 X Y p :=
  LinearMap.mkContinuous
    { toFun := fun G j ↦
        ((∑' k : ℕ, invTermM T hcompl ha ht₀ hM_decay hbM R₀ G j k) -
          (∑' k : ℕ, invTermN T hcompl ha ht₀ hN_decay hbN R₀ G j k)).codRestrict (Y : Set X)
          fun x ↦ Y.sub_mem
            (tsum_invTermM_mem_Y T hcompl hM_inv hM_sub_Y ha ht₀ ht₁ hM_decay hbM R₀ G j x)
            (tsum_invTermN_mem_Y T hcompl hN_inv hNT_sub_Y ha ht₀ ht₁ hN_decay hbN R₀ G j x)
      map_add' := fun G₁ G₂ ↦ by
        ext j x
        have hM_eq : invTermM T hcompl ha ht₀ hM_decay hbM R₀ (G₁ + G₂) j =
            invTermM T hcompl ha ht₀ hM_decay hbM R₀ G₁ j +
            invTermM T hcompl ha ht₀ hM_decay hbM R₀ G₂ j := by ext y; simp [invTermM, map_add]
        have hN_eq : invTermN T hcompl ha ht₀ hN_decay hbN R₀ (G₁ + G₂) j =
            invTermN T hcompl ha ht₀ hN_decay hbN R₀ G₁ j +
            invTermN T hcompl ha ht₀ hN_decay hbN R₀ G₂ j := by ext y; simp [invTermN, map_add]
        change ((∑' k : ℕ, invTermM T hcompl ha ht₀ hM_decay hbM R₀ (G₁ + G₂) j k) -
            (∑' k : ℕ, invTermN T hcompl ha ht₀ hN_decay hbN R₀ (G₁ + G₂) j k)) x =
          ((∑' k : ℕ, invTermM T hcompl ha ht₀ hM_decay hbM R₀ G₁ j k) -
            (∑' k : ℕ, invTermN T hcompl ha ht₀ hN_decay hbN R₀ G₁ j k)) x +
          ((∑' k : ℕ, invTermM T hcompl ha ht₀ hM_decay hbM R₀ G₂ j k) -
            (∑' k : ℕ, invTermN T hcompl ha ht₀ hN_decay hbN R₀ G₂ j k)) x
        simp only [hM_eq, hN_eq, Pi.add_apply]
        rw [(summable_invTermM T hcompl ha ht₀ ht₁ hM_decay hbM R₀ G₁ j).tsum_add
              (summable_invTermM T hcompl ha ht₀ ht₁ hM_decay hbM R₀ G₂ j),
            (summable_invTermN T hcompl ha ht₀ ht₁ hN_decay hbN R₀ G₁ j).tsum_add
              (summable_invTermN T hcompl ha ht₀ ht₁ hN_decay hbN R₀ G₂ j)]
        simp only [sub_apply, add_apply]; abel
      map_smul' := fun c G ↦ by
        ext j x
        have hM_eq : invTermM T hcompl ha ht₀ hM_decay hbM R₀ (c • G) j =
            c • invTermM T hcompl ha ht₀ hM_decay hbM R₀ G j := by ext y; simp [invTermM, map_smul]
        have hN_eq : invTermN T hcompl ha ht₀ hN_decay hbN R₀ (c • G) j =
            c • invTermN T hcompl ha ht₀ hN_decay hbN R₀ G j := by ext y; simp [invTermN, map_smul]
        change ((∑' k : ℕ, invTermM T hcompl ha ht₀ hM_decay hbM R₀ (c • G) j k) -
            (∑' k : ℕ, invTermN T hcompl ha ht₀ hN_decay hbN R₀ (c • G) j k)) x =
          c • ((∑' k : ℕ, invTermM T hcompl ha ht₀ hM_decay hbM R₀ G j k) -
            (∑' k : ℕ, invTermN T hcompl ha ht₀ hN_decay hbN R₀ G j k)) x
        simp only [hM_eq, hN_eq, Pi.smul_apply]
        rw [(summable_invTermM T hcompl ha ht₀ ht₁ hM_decay hbM R₀ G j).tsum_const_smul c,
            (summable_invTermN T hcompl ha ht₀ ht₁ hN_decay hbN R₀ G j).tsum_const_smul c]
        simp only [sub_apply, smul_apply, smul_sub] }
    (a * b * (1 + t) / (1 - t))
    (fun G ↦ by
      have hb0 : 0 ≤ b := (norm_nonneg _).trans hbM
      have hden : 0 < 1 - t := sub_pos.mpr ht₁
      refine spaceF_norm_le_of_forall (by positivity) fun j x ↦ ?_
      exact ((_ : X →ᵇ X).norm_coe_le_norm x).trans
        (norm_tsum_invTerm_sub_le T hcompl ha ht₀ ht₁ hM_decay hN_decay hbM hbN R₀ G j))

/-- Pointwise series expansion of `cohomInvCLM` (`Manuscript.tex:538-539`). -/
theorem cohomInvCLM_apply (T : X ≃L[𝕜] X) {M N Y : Submodule 𝕜 X}
    (hcompl : Submodule.IsTopCompl M N)
    (hM_inv : ∀ y ∈ M, T y ∈ M) (hN_inv : ∀ z ∈ N, T.symm z ∈ N)
    (hM_sub_Y : M ≤ Y) (hNT_sub_Y : N.comap ((T : X →L[𝕜] X) : X →ₗ[𝕜] X) ≤ Y)
    {a t b : ℝ} (ha : 1 ≤ a) (ht₀ : 0 < t) (ht₁ : t < 1)
    (hM_decay : ∀ (n : ℕ) (y : X), y ∈ M → ‖((T ^ n : X ≃L[𝕜] X) y)‖ ≤ a * t ^ n * ‖y‖)
    (hN_decay : ∀ (n : ℕ) (z : X), z ∈ N → ‖((T.symm ^ n : X ≃L[𝕜] X) z)‖ ≤ a * t ^ n * ‖z‖)
    (hbM : ‖M.projectionL N hcompl‖ ≤ b) (hbN : ‖N.projectionL M hcompl.symm‖ ≤ b)
    (p : ℕ) [NeZero p] (R₀ : ZMod p → (X ≃ᵤ X)) (G : SpaceG X p) (j : ZMod p) (x : X) :
    (cohomInvCLM T hcompl hM_inv hN_inv hM_sub_Y hNT_sub_Y ha ht₀ ht₁ hM_decay hN_decay
      hbM hbN p R₀ G j x : X) =
      (∑' k : ℕ, ((T ^ k : X ≃L[𝕜] X)
        (M.projectionL N hcompl (G (j - 1 - (k : ZMod p))
          (fiberIter R₀ (-(k : ℤ) - 1) j x))))) -
      (∑' k : ℕ, ((T.symm ^ (k + 1) : X ≃L[𝕜] X)
        (N.projectionL M hcompl.symm (G (j + (k : ZMod p))
          (fiberIter R₀ (k : ℤ) j x))))) := by
  have hsumM := summable_invTermM T hcompl ha ht₀ ht₁ hM_decay hbM R₀ G j
  have hsumN := summable_invTermN T hcompl ha ht₀ ht₁ hN_decay hbN R₀ G j
  change (BoundedContinuousFunction.evalCLM 𝕜 x)
      (∑' k : ℕ, invTermM T hcompl ha ht₀ hM_decay hbM R₀ G j k) -
    (BoundedContinuousFunction.evalCLM 𝕜 x)
      (∑' k : ℕ, invTermN T hcompl ha ht₀ hN_decay hbN R₀ G j k) = _
  rw [(BoundedContinuousFunction.evalCLM 𝕜 x).map_tsum hsumM,
    (BoundedContinuousFunction.evalCLM 𝕜 x).map_tsum hsumN]
  rfl

/-- Operator norm bound `‖Ψ_R⁻¹‖ ≤ a * b * (1 + t) / (1 - t)` (`Manuscript.tex:571-573`). -/
theorem norm_cohomInvCLM_le (T : X ≃L[𝕜] X) {M N Y : Submodule 𝕜 X}
    (hcompl : Submodule.IsTopCompl M N)
    (hM_inv : ∀ y ∈ M, T y ∈ M) (hN_inv : ∀ z ∈ N, T.symm z ∈ N)
    (hM_sub_Y : M ≤ Y) (hNT_sub_Y : N.comap ((T : X →L[𝕜] X) : X →ₗ[𝕜] X) ≤ Y)
    {a t b : ℝ} (ha : 1 ≤ a) (ht₀ : 0 < t) (ht₁ : t < 1)
    (hM_decay : ∀ (n : ℕ) (y : X), y ∈ M → ‖((T ^ n : X ≃L[𝕜] X) y)‖ ≤ a * t ^ n * ‖y‖)
    (hN_decay : ∀ (n : ℕ) (z : X), z ∈ N → ‖((T.symm ^ n : X ≃L[𝕜] X) z)‖ ≤ a * t ^ n * ‖z‖)
    (hbM : ‖M.projectionL N hcompl‖ ≤ b) (hbN : ‖N.projectionL M hcompl.symm‖ ≤ b)
    (p : ℕ) [NeZero p] (R₀ : ZMod p → (X ≃ᵤ X)) :
    ‖cohomInvCLM T hcompl hM_inv hN_inv hM_sub_Y hNT_sub_Y ha ht₀ ht₁ hM_decay hN_decay
      hbM hbN p R₀‖ ≤ a * b * (1 + t) / (1 - t) := by
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hbM
  have hden : 0 < 1 - t := sub_pos.mpr ht₁
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Right-inverse identity `Ψ_R (Ψ_R⁻¹ G) = G` (`Manuscript.tex:558-569`). -/
theorem cohomDiffCLM_cohomInvCLM (T : X ≃L[𝕜] X) {M N Y : Submodule 𝕜 X}
    (hcompl : Submodule.IsTopCompl M N)
    (hM_inv : ∀ y ∈ M, T y ∈ M) (hN_inv : ∀ z ∈ N, T.symm z ∈ N)
    (hM_sub_Y : M ≤ Y) (hNT_sub_Y : N.comap ((T : X →L[𝕜] X) : X →ₗ[𝕜] X) ≤ Y)
    {a t b : ℝ} (ha : 1 ≤ a) (ht₀ : 0 < t) (ht₁ : t < 1)
    (hM_decay : ∀ (n : ℕ) (y : X), y ∈ M → ‖((T ^ n : X ≃L[𝕜] X) y)‖ ≤ a * t ^ n * ‖y‖)
    (hN_decay : ∀ (n : ℕ) (z : X), z ∈ N → ‖((T.symm ^ n : X ≃L[𝕜] X) z)‖ ≤ a * t ^ n * ‖z‖)
    (hbM : ‖M.projectionL N hcompl‖ ≤ b) (hbN : ‖N.projectionL M hcompl.symm‖ ≤ b)
    (p : ℕ) [NeZero p] (R₀ : ZMod p → (X ≃ᵤ X)) (G : SpaceG X p) :
    cohomDiffCLM T Y p R₀
      (cohomInvCLM T hcompl hM_inv hN_inv hM_sub_Y hNT_sub_Y ha ht₀ ht₁ hM_decay hN_decay
        hbM hbN p R₀ G) = G := by
  ext j x
  rw [cohomDiffCLM_apply,
    cohomInvCLM_apply T hcompl hM_inv hN_inv hM_sub_Y hNT_sub_Y ha ht₀ ht₁ hM_decay hN_decay
      hbM hbN p R₀ G (j + 1) (R₀ j x),
    cohomInvCLM_apply T hcompl hM_inv hN_inv hM_sub_Y hNT_sub_Y ha ht₀ ht₁ hM_decay hN_decay
      hbM hbN p R₀ G j x]
  let uM : ℕ → X := fun k ↦ ((T ^ k : X ≃L[𝕜] X)
    (M.projectionL N hcompl (G (j - 1 - (k : ZMod p)) (fiberIter R₀ (-(k : ℤ) - 1) j x))))
  let uM1 : ℕ → X := fun k ↦ ((T ^ k : X ≃L[𝕜] X)
    (M.projectionL N hcompl (G ((j + 1) - 1 - (k : ZMod p))
      (fiberIter R₀ (-(k : ℤ) - 1) (j + 1) (R₀ j x)))))
  let uN : ℕ → X := fun k ↦ ((T.symm ^ (k + 1) : X ≃L[𝕜] X)
    (N.projectionL M hcompl.symm (G (j + (k : ZMod p)) (fiberIter R₀ (k : ℤ) j x))))
  let uN1 : ℕ → X := fun k ↦ ((T.symm ^ (k + 1) : X ≃L[𝕜] X)
    (N.projectionL M hcompl.symm (G ((j + 1) + (k : ZMod p))
      (fiberIter R₀ (k : ℤ) (j + 1) (R₀ j x)))))
  have hsumM_j : Summable uM := (summable_invTermM T hcompl ha ht₀ ht₁ hM_decay hbM R₀ G j).map
    (BoundedContinuousFunction.evalCLM 𝕜 x) (BoundedContinuousFunction.evalCLM 𝕜 x).continuous
  have hsumM_j1 : Summable uM1 :=
    (summable_invTermM T hcompl ha ht₀ ht₁ hM_decay hbM R₀ G (j + 1)).map
      (BoundedContinuousFunction.evalCLM 𝕜 (R₀ j x))
      (BoundedContinuousFunction.evalCLM 𝕜 (R₀ j x)).continuous
  have hsumN_j : Summable uN := (summable_invTermN T hcompl ha ht₀ ht₁ hN_decay hbN R₀ G j).map
    (BoundedContinuousFunction.evalCLM 𝕜 x) (BoundedContinuousFunction.evalCLM 𝕜 x).continuous
  have hTM_shift : T (∑' k, uM k) = ∑' k, T (uM k) :=
    (T : X →L[𝕜] X).map_tsum hsumM_j
  have hM_head : ∑' k, uM1 k = M.projectionL N hcompl (G j x) + ∑' k, T (uM k) := by
    rw [hsumM_j1.tsum_eq_zero_add]
    congr 1
    · dsimp [uM1]; simp [pow_zero, fiberIter_neg_one]; rfl
    · refine tsum_congr fun k ↦ ?_
      dsimp [uM1, uM]; rw [pow_succ']
      change T (((T ^ k : X ≃L[𝕜] X) _)) = T (((T ^ k : X ≃L[𝕜] X) _))
      congr 2
      have hidx : (j + 1) - 1 - ((k + 1 : ℕ) : ZMod p) = j - 1 - (k : ZMod p) := by push_cast; ring
      have hpt : fiberIter R₀ (-((k : ℤ) + 1) - 1) (j + 1) (R₀ j x) =
          fiberIter R₀ (-(k : ℤ) - 1) j x := by
        have hadd := fiberIter_add R₀ (-((k : ℤ) + 1) - 1) 1 j
        rw [show (-((k : ℤ) + 1) - 1) + 1 = -(k : ℤ) - 1 by ring,
          show j + ((1 : ℤ) : ZMod p) = j + 1 by push_cast; ring, fiberIter_one] at hadd
        exact (DFunLike.congr_fun hadd x).symm
      rw [hidx, hpt]
  have hTN_shift : T (∑' k, uN k) = N.projectionL M hcompl.symm (G j x) + ∑' k, uN1 k := by
    have hstep : ∀ k : ℕ, (T : X →L[𝕜] X) (uN k) = ((T.symm ^ k : X ≃L[𝕜] X)
        (N.projectionL M hcompl.symm (G (j + (k : ZMod p)) (fiberIter R₀ (k : ℤ) j x)))) := by
      intro k; dsimp [uN]; rw [pow_succ']
      change T (T.symm (((T.symm ^ k : X ≃L[𝕜] X) _))) = _; rw [T.apply_symm_apply]
    have hsumTN : Summable (fun k ↦ (T : X →L[𝕜] X) (uN k)) :=
      hsumN_j.map (T : X →L[𝕜] X) (T : X →L[𝕜] X).continuous
    change (T : X →L[𝕜] X) (∑' k, uN k) = _
    rw [(T : X →L[𝕜] X).map_tsum hsumN_j, tsum_congr hstep, (hsumTN.congr hstep).tsum_eq_zero_add]
    congr 1
    · simp [pow_zero, fiberIter_zero]; rfl
    · refine tsum_congr fun k ↦ ?_
      dsimp [uN1]; congr 2
      have hidx : j + ((k + 1 : ℕ) : ZMod p) = (j + 1) + (k : ZMod p) := by push_cast; ring
      have hpt : fiberIter R₀ ((k : ℤ) + 1) j x = fiberIter R₀ (k : ℤ) (j + 1) (R₀ j x) := by
        have hadd := fiberIter_add R₀ (k : ℤ) 1 j
        rw [show j + ((1 : ℤ) : ZMod p) = j + 1 by push_cast; ring, fiberIter_one] at hadd
        exact DFunLike.congr_fun hadd x
      rw [hidx, hpt]
  change (∑' k, uM1 k) - (∑' k, uN1 k) - T ((∑' k, uM k) - (∑' k, uN k)) = G j x
  rw [map_sub, hTM_shift, hM_head, hTN_shift]
  conv_rhs => rw [← Submodule.projectionL_add_projectionL_eq_self hcompl (G j x)]
  abel

/-- Left-inverse identity `Ψ_R⁻¹ (Ψ_R F) = F` (`Manuscript.tex:569`). -/
theorem cohomInvCLM_cohomDiffCLM (T : X ≃L[𝕜] X) {M N Y : Submodule 𝕜 X}
    (hcompl : Submodule.IsTopCompl M N)
    (hM_inv : ∀ y ∈ M, T y ∈ M) (hN_inv : ∀ z ∈ N, T.symm z ∈ N)
    (hM_sub_Y : M ≤ Y) (hNT_sub_Y : N.comap ((T : X →L[𝕜] X) : X →ₗ[𝕜] X) ≤ Y)
    (hY_projN : ∀ w ∈ Y, T (N.projectionL M hcompl.symm w) ∈ N)
    {a t b : ℝ} (ha : 1 ≤ a) (ht₀ : 0 < t) (ht₁ : t < 1)
    (hM_decay : ∀ (n : ℕ) (y : X), y ∈ M → ‖((T ^ n : X ≃L[𝕜] X) y)‖ ≤ a * t ^ n * ‖y‖)
    (hN_decay : ∀ (n : ℕ) (z : X), z ∈ N → ‖((T.symm ^ n : X ≃L[𝕜] X) z)‖ ≤ a * t ^ n * ‖z‖)
    (hbM : ‖M.projectionL N hcompl‖ ≤ b) (hbN : ‖N.projectionL M hcompl.symm‖ ≤ b)
    (p : ℕ) [NeZero p] (R₀ : ZMod p → (X ≃ᵤ X)) (F : SpaceF 𝕜 X Y p) :
    cohomInvCLM T hcompl hM_inv hN_inv hM_sub_Y hNT_sub_Y ha ht₀ ht₁ hM_decay hN_decay
      hbM hbN p R₀ (cohomDiffCLM T Y p R₀ F) = F :=
  injective_cohomDiffCLM T hcompl hM_inv hN_inv hM_sub_Y hY_projN ha ht₀ ht₁
    hM_decay hN_decay hbM hbN p R₀
    (cohomDiffCLM_cohomInvCLM T hcompl hM_inv hN_inv hM_sub_Y hNT_sub_Y ha ht₀ ht₁
      hM_decay hN_decay hbM hbN p R₀ (cohomDiffCLM T Y p R₀ F))

/-- `cohomInvCLM` preserves `spaceGu` into `spaceFu` (`Manuscript.tex:910-923`). -/
theorem cohomInvCLM_mem_spaceFu (T : X ≃L[𝕜] X) {M N Y : Submodule 𝕜 X}
    (hcompl : Submodule.IsTopCompl M N)
    (hM_inv : ∀ y ∈ M, T y ∈ M) (hN_inv : ∀ z ∈ N, T.symm z ∈ N)
    (hM_sub_Y : M ≤ Y) (hNT_sub_Y : N.comap ((T : X →L[𝕜] X) : X →ₗ[𝕜] X) ≤ Y)
    {a t b : ℝ} (ha : 1 ≤ a) (ht₀ : 0 < t) (ht₁ : t < 1)
    (hM_decay : ∀ (n : ℕ) (y : X), y ∈ M → ‖((T ^ n : X ≃L[𝕜] X) y)‖ ≤ a * t ^ n * ‖y‖)
    (hN_decay : ∀ (n : ℕ) (z : X), z ∈ N → ‖((T.symm ^ n : X ≃L[𝕜] X) z)‖ ≤ a * t ^ n * ‖z‖)
    (hbM : ‖M.projectionL N hcompl‖ ≤ b) (hbN : ‖N.projectionL M hcompl.symm‖ ≤ b)
    (p : ℕ) [NeZero p] (R₀ : ZMod p → (X ≃ᵤ X))
    {G : SpaceG X p} (hG : G ∈ spaceGu 𝕜 X p) :
    cohomInvCLM T hcompl hM_inv hN_inv hM_sub_Y hNT_sub_Y ha ht₀ ht₁ hM_decay hN_decay
      hbM hbN p R₀ G ∈ spaceFu 𝕜 X Y p := by
  rw [mem_spaceGu] at hG
  rw [mem_spaceFu]
  intro j
  let U := BoundedContinuousFunction.uniformContinuousSubmodule 𝕜 X X
  have hM_uc : (∑' k : ℕ, invTermM T hcompl ha ht₀ hM_decay hbM R₀ G j k) ∈ U := by
    refine U.isClosed'.mem_of_tendsto
      (summable_invTermM T hcompl ha ht₀ ht₁ hM_decay hbM R₀ G j).hasSum
      (Filter.Eventually.of_forall fun s ↦ U.toSubmodule.sum_mem fun k _ ↦ ?_)
    change invTermM T hcompl ha ht₀ hM_decay hbM R₀ G j k ∈
      BoundedContinuousFunction.uniformContinuousSubmodule 𝕜 X X
    rw [BoundedContinuousFunction.mem_uniformContinuousSubmodule]
    exact (((T ^ k : X ≃L[𝕜] X) : X →L[𝕜] X)).uniformContinuous.comp
      ((M.projectionL N hcompl).uniformContinuous.comp
        ((hG (j - 1 - (k : ZMod p))).comp (fiberIter R₀ (-(k : ℤ) - 1) j).uniformContinuous))
  have hN_uc : (∑' k : ℕ, invTermN T hcompl ha ht₀ hN_decay hbN R₀ G j k) ∈ U := by
    refine U.isClosed'.mem_of_tendsto
      (summable_invTermN T hcompl ha ht₀ ht₁ hN_decay hbN R₀ G j).hasSum
      (Filter.Eventually.of_forall fun s ↦ U.toSubmodule.sum_mem fun k _ ↦ ?_)
    change invTermN T hcompl ha ht₀ hN_decay hbN R₀ G j k ∈
      BoundedContinuousFunction.uniformContinuousSubmodule 𝕜 X X
    rw [BoundedContinuousFunction.mem_uniformContinuousSubmodule]
    exact (((T.symm ^ (k + 1) : X ≃L[𝕜] X) : X →L[𝕜] X)).uniformContinuous.comp
      ((N.projectionL M hcompl.symm).uniformContinuous.comp
        ((hG (j + (k : ZMod p))).comp (fiberIter R₀ (k : ℤ) j).uniformContinuous))
  have hcomp : UniformContinuous
      (fun x : X ↦ (((∑' k : ℕ, invTermM T hcompl ha ht₀ hM_decay hbM R₀ G j k) -
        (∑' k : ℕ, invTermN T hcompl ha ht₀ hN_decay hbN R₀ G j k)) x : X)) :=
    (BoundedContinuousFunction.mem_uniformContinuousSubmodule _).mp (U.sub_mem hM_uc hN_uc)
  exact hcomp.subtype_mk _

end CohomologicalInverse

end CohomologicalOperator

/-! ### Nonlinear perturbation operators `Φ₁`, `Φ₂` -/

section NonlinearOperators

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Nonlinear perturbation operator `Φ₁(F)(x, j) = L_j(x + F_j(x))` mapping `SpaceF 𝕜 X Y p`
into `SpaceG X p` (`Manuscript.tex:585-588`). -/
@[expose] noncomputable def nonlinearPhi1 {Y : Submodule 𝕜 X} {p : ℕ}
    (L : SpaceG X p) (F : SpaceF 𝕜 X Y p) : SpaceG X p :=
  fun j ↦ BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : X ↦ L j (x + (F j x : X)))
    ((L j).continuous.comp (continuous_id.add (continuous_subtype_val.comp (F j).continuous)))
    ‖L j‖ (fun _ ↦ (L j).norm_coe_le_norm _)

/-- Pointwise evaluation of `nonlinearPhi1`. -/
@[simp, grind =]
theorem nonlinearPhi1_apply {Y : Submodule 𝕜 X} {p : ℕ}
    (L : SpaceG X p) (F : SpaceF 𝕜 X Y p) (j : ZMod p) (x : X) :
    nonlinearPhi1 L F j x = L j (x + (F j x : X)) := rfl

/-- Centered nonlinear perturbation operator `Φ₂(F) = Φ₁(F) - L` (`Manuscript.tex:585-588`). -/
@[expose] noncomputable def nonlinearPhi2 {Y : Submodule 𝕜 X} {p : ℕ}
    (L : SpaceG X p) (F : SpaceF 𝕜 X Y p) : SpaceG X p :=
  nonlinearPhi1 L F - L

/-- Pointwise evaluation of `nonlinearPhi2`. -/
@[simp, grind =]
theorem nonlinearPhi2_apply {Y : Submodule 𝕜 X} {p : ℕ}
    (L : SpaceG X p) (F : SpaceF 𝕜 X Y p) (j : ZMod p) (x : X) :
    nonlinearPhi2 L F j x = L j (x + (F j x : X)) - L j x := sub_apply _ _ x

/-- `nonlinearPhi2 L 0 = 0` (`Manuscript.tex:729`). -/
@[simp]
theorem nonlinearPhi2_zero (Y : Submodule 𝕜 X) {p : ℕ} (L : SpaceG X p) :
    nonlinearPhi2 (Y := Y) L (0 : SpaceF 𝕜 X Y p) = 0 := by ext j x; simp

/-- Supremum norm bound `‖nonlinearPhi1 L F‖ ≤ ‖L‖` (`Manuscript.tex:749`). -/
theorem norm_nonlinearPhi1_le {Y : Submodule 𝕜 X} {p : ℕ} [NeZero p]
    (L : SpaceG X p) (F : SpaceF 𝕜 X Y p) : ‖nonlinearPhi1 L F‖ ≤ ‖L‖ :=
  spaceG_norm_le_of_forall (norm_nonneg L) fun j _ ↦
    ((L j).norm_coe_le_norm _).trans (norm_le_pi_norm L j)

/-- Lipschitz bound `Lip(Φ₁) ≤ ε` when each `L j` has `Metric.lipschitzSeminorm (⇑(L j)) ≤ ε`
(`Manuscript.tex:589-601`). -/
theorem lipschitzWith_nonlinearPhi1 (Y : Submodule 𝕜 X) {p : ℕ} [NeZero p]
    (L : SpaceG X p) {ε : ℝ} (hε : 0 ≤ ε)
    (hLLip : ∀ j, Metric.IsLipschitz (⇑(L j)))
    (hLLip_le : ∀ j, Metric.lipschitzSeminorm (⇑(L j)) ≤ ε) :
    LipschitzWith (⟨ε, hε⟩ : ℝ≥0) (nonlinearPhi1 (Y := Y) L) := by
  refine LipschitzWith.of_dist_le_mul fun F₁ F₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine spaceG_norm_le_of_forall (mul_nonneg hε (norm_nonneg _)) fun j x ↦ ?_
  have h1 : ‖nonlinearPhi1 (Y := Y) L F₁ j x - nonlinearPhi1 (Y := Y) L F₂ j x‖ ≤
      Metric.lipschitzSeminorm (⇑(L j)) * ‖(F₁ - F₂) j x‖ := by
    rw [← dist_eq_norm]
    exact (Metric.dist_le_lipschitzSeminorm_mul_dist (hLLip j) _ _).trans_eq
      (by rw [dist_add_left, dist_eq_norm]; rfl)
  exact h1.trans (mul_le_mul (hLLip_le j) (norm_eval_le_norm_spaceF (F₁ - F₂) j x)
    (norm_nonneg _) hε)

/-- Lipschitz bound `Lip(Φ₂) ≤ ε` (`Manuscript.tex:589-601`). -/
theorem lipschitzWith_nonlinearPhi2 (Y : Submodule 𝕜 X) {p : ℕ} [NeZero p]
    (L : SpaceG X p) {ε : ℝ} (hε : 0 ≤ ε)
    (hLLip : ∀ j, Metric.IsLipschitz (⇑(L j)))
    (hLLip_le : ∀ j, Metric.lipschitzSeminorm (⇑(L j)) ≤ ε) :
    LipschitzWith (⟨ε, hε⟩ : ℝ≥0) (nonlinearPhi2 (Y := Y) L) := by
  refine LipschitzWith.of_dist_le_mul fun F₁ F₂ ↦ ?_
  rw [dist_eq_norm, show nonlinearPhi2 (Y := Y) L F₁ - nonlinearPhi2 (Y := Y) L F₂ =
    nonlinearPhi1 (Y := Y) L F₁ - nonlinearPhi1 (Y := Y) L F₂ from sub_sub_sub_cancel_right _ _ _,
    ← dist_eq_norm]
  exact (lipschitzWith_nonlinearPhi1 Y L hε hLLip hLLip_le).dist_le_mul F₁ F₂

/-- Joint Lipschitz-supremum estimate
`‖Φ_{L, 1}(F) - Φ_{L', 1}(F')‖ ≤ ε * ‖F - F'‖ + ‖L - L'‖` (`Manuscript.tex:889`). -/
theorem norm_nonlinearPhi1_sub_le {Y : Submodule 𝕜 X} {p : ℕ} [NeZero p]
    (L L' : SpaceG X p) (F F' : SpaceF 𝕜 X Y p) {ε : ℝ} (hε : 0 ≤ ε)
    (hLLip : ∀ j, Metric.IsLipschitz (⇑(L j)))
    (hLLip_le : ∀ j, Metric.lipschitzSeminorm (⇑(L j)) ≤ ε) :
    ‖nonlinearPhi1 L F - nonlinearPhi1 L' F'‖ ≤ ε * ‖F - F'‖ + ‖L - L'‖ := by
  have hlip := (lipschitzWith_nonlinearPhi1 Y L hε hLLip hLLip_le).dist_le_mul F F'
  rw [dist_eq_norm, dist_eq_norm] at hlip
  rw [← sub_add_sub_cancel (nonlinearPhi1 L F) (nonlinearPhi1 L F') (nonlinearPhi1 L' F')]
  exact (norm_add_le _ _).trans (add_le_add hlip (spaceG_norm_le_of_forall (norm_nonneg _)
    fun j x ↦ norm_eval_le_norm_spaceG (L - L') j (x + (F' j x : X))))

/-- `nonlinearPhi1 L` maps `spaceFu` into `spaceGu` (`Manuscript.tex:910-923`). -/
theorem nonlinearPhi1_mem_spaceGu {Y : Submodule 𝕜 X} {p : ℕ}
    {L : SpaceG X p} (hL : L ∈ spaceGu 𝕜 X p) {F : SpaceF 𝕜 X Y p} (hF : F ∈ spaceFu 𝕜 X Y p) :
    nonlinearPhi1 L F ∈ spaceGu 𝕜 X p := by
  rw [mem_spaceGu] at hL ⊢; rw [mem_spaceFu] at hF
  exact fun j ↦ (hL j).comp (uniformContinuous_id.add (uniformContinuous_subtype_val.comp (hF j)))

/-- `nonlinearPhi2 L` maps `spaceFu` into `spaceGu` (`Manuscript.tex:910-923`). -/
theorem nonlinearPhi2_mem_spaceGu {Y : Submodule 𝕜 X} {p : ℕ}
    {L : SpaceG X p} (hL : L ∈ spaceGu 𝕜 X p) {F : SpaceF 𝕜 X Y p} (hF : F ∈ spaceFu 𝕜 X Y p) :
    nonlinearPhi2 L F ∈ spaceGu 𝕜 X p :=
  (spaceGu 𝕜 X p).sub_mem (nonlinearPhi1_mem_spaceGu hL hF) hL

end NonlinearOperators

end Papers.arxiv_2404_10410
