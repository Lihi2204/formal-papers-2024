module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. L. Salcedo, "Reduction of unitary
   operators, quantum graphs and quantum channels", arXiv:2407.19536 (v1),
   https://arxiv.org/abs/2407.19536v1, DOI: https://doi.org/10.1088/1751-8121/ada2c8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19536.Defs
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.LinearAlgebra.Projection

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Non-Unitary Operator Reduction

This module formalizes Section 4.1 of the paper on non-unitary operator reduction over
non-orthogonal direct-sum decompositions `H = H₀ ⊕ H₁` and `F = F₀ ⊕ F₁` of finite-dimensional
complex vector spaces.

## Main declarations

* `Papers.arxiv_2407_19536.NonUnitarySystem` — defining equations `(4.1)` (`eq:1.38`) of
  non-unitary reduction.
* `Papers.arxiv_2407_19536.nonUnitaryFixedSubspace` — the fixed subspace `V₁` in `(4.2)`
  (`eq:3.3`).
* `Papers.arxiv_2407_19536.nonUnitarySystem_existsUnique_iff` — Proposition 8 (`pr:6a`)
  giving necessary and sufficient conditions for existence and uniqueness of `φ₀`, together with
  linearity of the induced map and `(4.4)` (`eq:1.43`).
* `Papers.arxiv_2407_19536.unitary_v1_ne_bot_counterexample` — unitary counterexample showing
  `V₁ = ⊥` is sufficient but not necessary for Proposition 8.
* `Papers.arxiv_2407_19536.nonUnitaryIter0`, `Papers.arxiv_2407_19536.nonUnitaryIter1` —
  iterative series `(4.5)` (`eq:3.6a`), norm equivalence independence, and Definition 4 (`df:7`)
  `Papers.arxiv_2407_19536.nonUnitaryReduction`.
* `Papers.arxiv_2407_19536.existsUnique_without_series_convergence`,
  `Papers.arxiv_2407_19536.series_convergence_without_uniqueness` — counterexamples separating
  uniqueness of `φ₀` from absolute convergence of the iterative series.
* `Papers.arxiv_2407_19536.nonUnitary_projector_pow_identity`,
  `Papers.arxiv_2407_19536.tendsto_nonUnitary_projector_pow` — Proposition 9 (`pr:13`),
  equations `(4.9)` (line 2037) and `(4.8)` (`eq:1.43a`).
* `Papers.arxiv_2407_19536.summable_norm_nonUnitaryIter1_of_subspace_contraction`,
  `Papers.arxiv_2407_19536.nonUnitaryFixedSubspace_eq_bot_of_top_contraction` — Theorem 5
  (`th:6`) and the `W = F₁` uniqueness remark.

## Source correspondence

* `paper.v2.tex` Section 4.1 (`sec:2.a`, lines 1894-2066): `(4.1)` (`eq:1.38`), `(4.2)` (`eq:3.3`),
  `(4.4)` (`eq:1.43`), `(4.5)` (`eq:3.6a`), `(4.8)` (`eq:1.43a`), `(4.9)` (line 2037),
  Proposition 8 (`pr:6a`), unitary footnote (line 1956), separation counterexamples (lines
  2006-2013), Definition 4 (`df:7`), Proposition 9 (`pr:13`), and Theorem 5 (`th:6`),
  `arXiv:2407.19536v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_19536

open Filter Topology

section AlgebraicSetup

variable {H F : Type*} [AddCommGroup H] [Module ℂ H] [AddCommGroup F] [Module ℂ F]

/-- The defining system of non-unitary reduction equations `(4.1)` (`eq:1.38`) for `A` and
`B : F₁ →ₗ[ℂ] H₁`: `φ₀ + φ₁ = A (ψ₀ + ψ₁)` and `ψ₁ = B φ₁`. -/
def NonUnitarySystem {H₀ H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁)
    (ψ₀ : H₀) (ψ₁ : H₁) (φ₀ : F₀) (φ₁ : F₁) : Prop :=
  (φ₀ : F) + (φ₁ : F) = A ((ψ₀ : H) + (ψ₁ : H)) ∧ (ψ₁ : H) = B φ₁

theorem nonUnitarySystem_def {H₀ H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁) (ψ₀ : H₀) (ψ₁ : H₁) (φ₀ : F₀) (φ₁ : F₁) :
    NonUnitarySystem A B ψ₀ ψ₁ φ₀ φ₁ ↔
      (φ₀ : F) + (φ₁ : F) = A ((ψ₀ : H) + (ψ₁ : H)) ∧ (ψ₁ : H) = B φ₁ := by rfl

/-- The loop operator `F₁ A B : F₁ →ₗ[ℂ] F₁` along `F = F₀ ⊕ F₁`. -/
noncomputable def nonUnitaryLoopOp {H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁) : F₁ →ₗ[ℂ] F₁ :=
  (F₁.projectionOnto F₀ hF.symm).comp (A.comp (H₁.subtype.comp B))

theorem nonUnitaryLoopOp_def {H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁) :
    nonUnitaryLoopOp hF A B =
      (F₁.projectionOnto F₀ hF.symm).comp (A.comp (H₁.subtype.comp B)) := by rfl

@[simp]
theorem nonUnitaryLoopOp_apply {H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁) (φ₁ : F₁) :
    nonUnitaryLoopOp hF A B φ₁ = F₁.projectionOnto F₀ hF.symm (A (B φ₁ : H)) := by rfl

/-- The block map `F₀ A H₀ : H₀ →ₗ[ℂ] F₀`. -/
noncomputable def nonUnitaryBlock00 {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (H₀ : Submodule ℂ H) : H₀ →ₗ[ℂ] F₀ :=
  (F₀.projectionOnto F₁ hF).comp (A.comp H₀.subtype)

theorem nonUnitaryBlock00_def {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (H₀ : Submodule ℂ H) :
    nonUnitaryBlock00 hF A H₀ = (F₀.projectionOnto F₁ hF).comp (A.comp H₀.subtype) := by rfl

@[simp]
theorem nonUnitaryBlock00_apply {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (H₀ : Submodule ℂ H) (ψ₀ : H₀) :
    nonUnitaryBlock00 hF A H₀ ψ₀ = F₀.projectionOnto F₁ hF (A (ψ₀ : H)) := by rfl

/-- The block map `F₀ A B : F₁ →ₗ[ℂ] F₀`. -/
noncomputable def nonUnitaryBlock01 {H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁) : F₁ →ₗ[ℂ] F₀ :=
  (F₀.projectionOnto F₁ hF).comp (A.comp (H₁.subtype.comp B))

theorem nonUnitaryBlock01_def {H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁) :
    nonUnitaryBlock01 hF A B =
      (F₀.projectionOnto F₁ hF).comp (A.comp (H₁.subtype.comp B)) := by rfl

@[simp]
theorem nonUnitaryBlock01_apply {H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁) (φ₁ : F₁) :
    nonUnitaryBlock01 hF A B φ₁ = F₀.projectionOnto F₁ hF (A (B φ₁ : H)) := by rfl

/-- The block map `F₁ A H₀ : H₀ →ₗ[ℂ] F₁`. -/
noncomputable def nonUnitaryBlock10 {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (H₀ : Submodule ℂ H) : H₀ →ₗ[ℂ] F₁ :=
  (F₁.projectionOnto F₀ hF.symm).comp (A.comp H₀.subtype)

theorem nonUnitaryBlock10_def {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (H₀ : Submodule ℂ H) :
    nonUnitaryBlock10 hF A H₀ = (F₁.projectionOnto F₀ hF.symm).comp (A.comp H₀.subtype) := by rfl

@[simp]
theorem nonUnitaryBlock10_apply {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (H₀ : Submodule ℂ H) (ψ₀ : H₀) :
    nonUnitaryBlock10 hF A H₀ ψ₀ = F₁.projectionOnto F₀ hF.symm (A (ψ₀ : H)) := by rfl

/-- The ambient loop operator `A B F₁ : F →ₗ[ℂ] F`. -/
noncomputable def ambientLoopOp {H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁) : F →ₗ[ℂ] F :=
  A.comp (H₁.subtype.comp (B.comp (F₁.projectionOnto F₀ hF.symm)))

theorem ambientLoopOp_def {H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁) :
    ambientLoopOp hF A B =
      A.comp (H₁.subtype.comp (B.comp (F₁.projectionOnto F₀ hF.symm))) := by rfl

@[simp]
theorem ambientLoopOp_apply {H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁) (x : F) :
    ambientLoopOp hF A B x = A (B (F₁.projectionOnto F₀ hF.symm x) : H) := by rfl

/-- The fixed subspace `V₁ = {φ₁ ∈ F₁ | F₁ A B φ₁ = φ₁} = ker(I - F₁ A B)` of `(4.2)` (`eq:3.3`). -/
noncomputable def nonUnitaryFixedSubspace {H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁) : Submodule ℂ F₁ :=
  LinearMap.ker (LinearMap.id (R := ℂ) (M := F₁) - nonUnitaryLoopOp hF A B)

theorem nonUnitaryFixedSubspace_def {H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁) :
    nonUnitaryFixedSubspace hF A B =
      LinearMap.ker (LinearMap.id (R := ℂ) (M := F₁) - nonUnitaryLoopOp hF A B) := by rfl

@[simp]
theorem mem_nonUnitaryFixedSubspace_iff {H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁) (φ₁ : F₁) :
    φ₁ ∈ nonUnitaryFixedSubspace hF A B ↔ nonUnitaryLoopOp hF A B φ₁ = φ₁ := by
  rw [nonUnitaryFixedSubspace_def, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, sub_eq_zero, eq_comm]

/-- Block characterization of `NonUnitarySystem` along `F = F₀ ⊕ F₁`. -/
theorem nonUnitarySystem_iff_block {H₀ H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁)
    (ψ₀ : H₀) (ψ₁ : H₁) (φ₀ : F₀) (φ₁ : F₁) :
    NonUnitarySystem A B ψ₀ ψ₁ φ₀ φ₁ ↔
      (ψ₁ : H) = B φ₁ ∧
        φ₀ = nonUnitaryBlock00 hF A H₀ ψ₀ + nonUnitaryBlock01 hF A B φ₁ ∧
        (LinearMap.id (R := ℂ) (M := F₁) - nonUnitaryLoopOp hF A B) φ₁ =
          nonUnitaryBlock10 hF A H₀ ψ₀ := by
  rw [nonUnitarySystem_def]
  constructor
  · rintro ⟨heq, hψ⟩
    refine ⟨hψ, ?_, ?_⟩
    · have h0 := congrArg (F₀.projectionOnto F₁ hF) heq
      rw [map_add, Submodule.projectionOnto_apply_left hF φ₀,
        Submodule.projectionOnto_apply_right hF φ₁, add_zero, hψ, map_add, map_add] at h0
      exact h0
    · have h1 := congrArg (F₁.projectionOnto F₀ hF.symm) heq
      rw [map_add, Submodule.projectionOnto_apply_right hF.symm φ₀,
        Submodule.projectionOnto_apply_left hF.symm φ₁, zero_add, hψ, map_add, map_add] at h1
      rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_iff_eq_add]
      exact h1
  · rintro ⟨hψ, hφ₀, hφ₁⟩
    refine ⟨?_, hψ⟩
    have hsplit := F₀.projection_add_projection_eq_self hF (A ((ψ₀ : H) + (ψ₁ : H)))
    rw [← hsplit]
    have hp0 : F₀.projection F₁ hF (A ((ψ₀ : H) + (ψ₁ : H))) = (φ₀ : F) := by
      rw [Submodule.projection_apply, hψ, map_add, map_add, hφ₀]
      simp [nonUnitaryBlock00_apply, nonUnitaryBlock01_apply]
    have hp1 : F₁.projection F₀ hF.symm (A ((ψ₀ : H) + (ψ₁ : H))) = (φ₁ : F) := by
      rw [Submodule.projection_apply, hψ, map_add, map_add]
      have hb : F₁.projectionOnto F₀ hF.symm (A (ψ₀ : H)) = nonUnitaryBlock10 hF A H₀ ψ₀ := by
        rfl
      have hl : F₁.projectionOnto F₀ hF.symm (A (B φ₁ : H)) = nonUnitaryLoopOp hF A B φ₁ := by
        rfl
      rw [hb, hl, ← hφ₁, LinearMap.sub_apply, LinearMap.id_apply, sub_add_cancel]
    rw [hp0, hp1]

end AlgebraicSetup

section PropositionSix

variable {H F : Type*} [AddCommGroup H] [Module ℂ H] [AddCommGroup F] [Module ℂ F]

/-- Proposition 8 (`pr:6a`): necessary and sufficient conditions for `(4.1)` (`eq:1.38`) to define a
unique value `φ₀` for every input `ψ₀ ∈ H₀`. -/
theorem nonUnitarySystem_existsUnique_iff {H₀ H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁) :
    (∀ ψ₀ : H₀, ∃! φ₀ : F₀, ∃ (ψ₁ : H₁) (φ₁ : F₁), NonUnitarySystem A B ψ₀ ψ₁ φ₀ φ₁) ↔
      (LinearMap.range (nonUnitaryBlock10 hF A H₀) ≤
          LinearMap.range (LinearMap.id (R := ℂ) (M := F₁) - nonUnitaryLoopOp hF A B)) ∧
        (∀ φ₁ ∈ nonUnitaryFixedSubspace hF A B, nonUnitaryBlock01 hF A B φ₁ = 0) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro _ ⟨ψ₀, rfl⟩
      rcases (h ψ₀).exists with ⟨φ₀, ψ₁, φ₁, hsys⟩
      rw [nonUnitarySystem_iff_block hF] at hsys
      exact ⟨φ₁, hsys.2.2⟩
    · intro φ₁ hφ₁
      have h0 : NonUnitarySystem A B (0 : H₀) (0 : H₁) (0 : F₀) (0 : F₁) := by
        rw [nonUnitarySystem_def]; simp
      have h1 : NonUnitarySystem A B (0 : H₀) (B φ₁) (nonUnitaryBlock01 hF A B φ₁) φ₁ := by
        rw [nonUnitarySystem_iff_block hF]
        refine ⟨rfl, by simp, ?_⟩
        rw [nonUnitaryFixedSubspace_def, LinearMap.mem_ker] at hφ₁
        simp [hφ₁]
      exact ((h 0).unique ⟨0, 0, h0⟩ ⟨B φ₁, φ₁, h1⟩).symm
  · rintro ⟨hrange, hker⟩ ψ₀
    rcases hrange ⟨ψ₀, rfl⟩ with ⟨φ₁, hφ₁⟩
    refine ⟨nonUnitaryBlock00 hF A H₀ ψ₀ + nonUnitaryBlock01 hF A B φ₁, ?_, ?_⟩
    · refine ⟨B φ₁, φ₁, ?_⟩
      rw [nonUnitarySystem_iff_block hF]
      exact ⟨rfl, rfl, hφ₁⟩
    · rintro φ₀' ⟨ψ₁', φ₁', hsys'⟩
      rw [nonUnitarySystem_iff_block hF] at hsys'
      have hdiff : φ₁' - φ₁ ∈ nonUnitaryFixedSubspace hF A B := by
        rw [nonUnitaryFixedSubspace_def, LinearMap.mem_ker, map_sub, hsys'.2.2, hφ₁, sub_self]
      have hkill := hker (φ₁' - φ₁) hdiff
      rw [map_sub, sub_eq_zero] at hkill
      rw [hsys'.2.1, hkill]

/-- The linear map `H₀ →ₗ[ℂ] F₀` induced by `(4.1)` (`eq:1.38`) when `φ₀` is unique
holds. -/
noncomputable def nonUnitaryMapOfExistsUnique {H₀ H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁)
    (h : ∀ ψ₀ : H₀, ∃! φ₀ : F₀, ∃ (ψ₁ : H₁) (φ₁ : F₁), NonUnitarySystem A B ψ₀ ψ₁ φ₀ φ₁) :
    H₀ →ₗ[ℂ] F₀ :=
  let toFun : H₀ → F₀ := fun ψ₀ ↦ Classical.choose (h ψ₀).exists
  have hspec (ψ₀ : H₀) :
      ∃ (ψ₁ : H₁) (φ₁ : F₁), NonUnitarySystem A B ψ₀ ψ₁ (toFun ψ₀) φ₁ :=
    Classical.choose_spec (h ψ₀).exists
  { toFun := toFun
    map_add' := fun x y ↦ by
      rcases hspec x with ⟨ψ₁x, φ₁x, hx⟩
      rcases hspec y with ⟨ψ₁y, φ₁y, hy⟩
      rcases hspec (x + y) with ⟨ψ₁xy, φ₁xy, hxy⟩
      have hsum : NonUnitarySystem A B (x + y) (ψ₁x + ψ₁y) (toFun x + toFun y) (φ₁x + φ₁y) := by
        rw [nonUnitarySystem_def] at hx hy ⊢
        refine ⟨?_, by simp only [Submodule.coe_add, map_add, hx.2, hy.2]⟩
        calc
          ((toFun x + toFun y : F₀) : F) + ((φ₁x + φ₁y : F₁) : F) =
              ((toFun x : F) + (φ₁x : F)) + ((toFun y : F) + (φ₁y : F)) := by
                simp only [Submodule.coe_add]; abel
          _ = A ((x : H) + (ψ₁x : H)) + A ((y : H) + (ψ₁y : H)) := by rw [hx.1, hy.1]
          _ = A (((x + y : H₀) : H) + ((ψ₁x + ψ₁y : H₁) : H)) := by
              rw [← map_add]; congr 1; simp only [Submodule.coe_add]; abel
      exact (h (x + y)).unique ⟨ψ₁xy, φ₁xy, hxy⟩ ⟨ψ₁x + ψ₁y, φ₁x + φ₁y, hsum⟩
    map_smul' := fun c x ↦ by
      rcases hspec x with ⟨ψ₁x, φ₁x, hx⟩
      rcases hspec (c • x) with ⟨ψ₁cx, φ₁cx, hcx⟩
      have hsm : NonUnitarySystem A B (c • x) (c • ψ₁x) (c • toFun x) (c • φ₁x) := by
        rw [nonUnitarySystem_def] at hx ⊢
        exact ⟨by simp only [Submodule.coe_smul, map_smul, ← smul_add, hx.1],
          by simp only [Submodule.coe_smul, map_smul, hx.2]⟩
      exact (h (c • x)).unique ⟨ψ₁cx, φ₁cx, hcx⟩ ⟨c • ψ₁x, c • φ₁x, hsm⟩ }

theorem nonUnitaryMapOfExistsUnique_spec {H₀ H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁)
    (h : ∀ ψ₀ : H₀, ∃! φ₀ : F₀, ∃ (ψ₁ : H₁) (φ₁ : F₁), NonUnitarySystem A B ψ₀ ψ₁ φ₀ φ₁)
    (ψ₀ : H₀) :
    ∃ (ψ₁ : H₁) (φ₁ : F₁),
      NonUnitarySystem A B ψ₀ ψ₁ (nonUnitaryMapOfExistsUnique A B h ψ₀) φ₁ :=
  Classical.choose_spec (h ψ₀).exists

theorem eq_nonUnitaryMapOfExistsUnique {H₀ H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    {A : H →ₗ[ℂ] F} {B : F₁ →ₗ[ℂ] H₁}
    (h : ∀ ψ₀ : H₀, ∃! φ₀ : F₀, ∃ (ψ₁ : H₁) (φ₁ : F₁), NonUnitarySystem A B ψ₀ ψ₁ φ₀ φ₁)
    {ψ₀ : H₀} {ψ₁ : H₁} {φ₀ : F₀} {φ₁ : F₁} (hsys : NonUnitarySystem A B ψ₀ ψ₁ φ₀ φ₁) :
    φ₀ = nonUnitaryMapOfExistsUnique A B h ψ₀ :=
  (h ψ₀).unique ⟨ψ₁, φ₁, hsys⟩ (nonUnitaryMapOfExistsUnique_spec A B h ψ₀)

/-- If `I - F₁ A B` is a unit on `F₁`, then `I - A B F₁` is a unit on `F`. -/
theorem isUnit_id_sub_ambientLoopOp_of_loopOp {H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁)
    (hu : IsUnit (LinearMap.id (R := ℂ) (M := F₁) - nonUnitaryLoopOp hF A B)) :
    IsUnit (LinearMap.id (R := ℂ) (M := F) - ambientLoopOp hF A B) := by
  rcases hu with ⟨u, hu⟩
  let R₁ : F₁ →ₗ[ℂ] F₁ := (u⁻¹ : (F₁ →ₗ[ℂ] F₁)ˣ).val
  let S : F →ₗ[ℂ] F :=
    LinearMap.id + A.comp (H₁.subtype.comp (B.comp (R₁.comp (F₁.projectionOnto F₀ hF.symm))))
  have hSR : R₁.comp (LinearMap.id (R := ℂ) (M := F₁) - nonUnitaryLoopOp hF A B) =
      LinearMap.id := by
    simpa [R₁, hu, Module.End.mul_eq_comp, Module.End.one_eq_id] using Units.inv_mul u
  have hRS : (LinearMap.id (R := ℂ) (M := F₁) - nonUnitaryLoopOp hF A B).comp R₁ =
      LinearMap.id := by
    simpa [R₁, hu, Module.End.mul_eq_comp, Module.End.one_eq_id] using Units.mul_inv u
  refine isUnit_iff_exists.mpr ⟨S, ?_, ?_⟩
  · ext y
    set z : F₁ := R₁ (F₁.projectionOnto F₀ hF.symm y)
    have hz : F₁.projectionOnto F₀ hF.symm (y + A (B z : H)) = z := by
      have heq := LinearMap.congr_fun hRS (F₁.projectionOnto F₀ hF.symm y)
      rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
        nonUnitaryLoopOp_apply] at heq
      change z - F₁.projectionOnto F₀ hF.symm (A (B z : H)) =
        F₁.projectionOnto F₀ hF.symm y at heq
      rw [map_add]
      exact (sub_eq_iff_eq_add.mp heq).symm
    rw [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.id_apply, ambientLoopOp_apply]
    change S y - A (B (F₁.projectionOnto F₀ hF.symm (S y)) : H) = y
    have hSy : S y = y + A (B z : H) := rfl
    rw [hSy, hz, add_sub_cancel_right]
  · ext x
    have h1 := LinearMap.congr_fun hSR (F₁.projectionOnto F₀ hF.symm x)
    rw [LinearMap.comp_apply, LinearMap.id_apply] at h1
    have hproj : F₁.projectionOnto F₀ hF.symm
        ((LinearMap.id (R := ℂ) (M := F) - ambientLoopOp hF A B) x) =
        (LinearMap.id (R := ℂ) (M := F₁) - nonUnitaryLoopOp hF A B)
          (F₁.projectionOnto F₀ hF.symm x) := by
      simp [LinearMap.sub_apply, nonUnitaryLoopOp_apply, ambientLoopOp_apply]
    rw [mul_apply_eq_comp, one_apply_eq_self]
    change (LinearMap.id (R := ℂ) (M := F) - ambientLoopOp hF A B) x +
        A (B (R₁ (F₁.projectionOnto F₀ hF.symm
          ((LinearMap.id (R := ℂ) (M := F) - ambientLoopOp hF A B) x))) : H) = x
    rw [hproj, h1, LinearMap.sub_apply, LinearMap.id_apply, ambientLoopOp_apply, sub_add_cancel]

/-- Closed-form expression `(4.4)` (`eq:1.43`): `B · A = F₀ (I - A B F₁)⁻¹ A H₀` when
`I - A B F₁` is invertible. -/
theorem eq_inv_ambient_of_nonUnitarySystem {H₀ H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁)
    (u : (F →ₗ[ℂ] F)ˣ)
    (hu : (u : F →ₗ[ℂ] F) = LinearMap.id (R := ℂ) (M := F) - ambientLoopOp hF A B)
    {ψ₀ : H₀} {ψ₁ : H₁} {φ₀ : F₀} {φ₁ : F₁}
    (hsys : NonUnitarySystem A B ψ₀ ψ₁ φ₀ φ₁) :
    φ₀ = F₀.projectionOnto F₁ hF ((u⁻¹ : (F →ₗ[ℂ] F)ˣ).val (A (ψ₀ : H))) := by
  rw [nonUnitarySystem_def] at hsys
  have heq : (u : F →ₗ[ℂ] F) ((φ₀ : F) + (φ₁ : F)) = A (ψ₀ : H) := by
    rw [hu, LinearMap.sub_apply, LinearMap.id_apply, ambientLoopOp_apply, map_add,
      Submodule.projectionOnto_apply_right hF.symm φ₀,
      Submodule.projectionOnto_apply_left hF.symm φ₁, zero_add, hsys.1, ← hsys.2, map_add,
      add_sub_cancel_right]
  have hinv := congrArg (u⁻¹ : (F →ₗ[ℂ] F)ˣ).val heq
  change ((u⁻¹ * u : (F →ₗ[ℂ] F)ˣ).val) ((φ₀ : F) + (φ₁ : F)) =
    (u⁻¹ : (F →ₗ[ℂ] F)ˣ).val (A (ψ₀ : H)) at hinv
  rw [inv_mul_cancel, Units.val_one, one_apply_eq_self] at hinv
  have hp := congrArg (F₀.projectionOnto F₁ hF) hinv
  rw [map_add, Submodule.projectionOnto_apply_left hF φ₀,
    Submodule.projectionOnto_apply_right hF φ₁, add_zero] at hp
  exact hp

/-- Sufficiency of `V₁ = ⊥` in finite dimensions: `V₁ = ⊥` implies both conditions of
Proposition 8 (`pr:6a`) and existence and uniqueness of `φ₀` in `(4.1)` (`eq:1.38`). -/
theorem pr6a_of_nonUnitaryFixedSubspace_eq_bot [FiniteDimensional ℂ F]
    (H₀ : Submodule ℂ H) {H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁)
    (hV : nonUnitaryFixedSubspace hF A B = ⊥) :
    (LinearMap.range (nonUnitaryBlock10 hF A H₀) ≤
        LinearMap.range (LinearMap.id (R := ℂ) (M := F₁) - nonUnitaryLoopOp hF A B)) ∧
      (∀ φ₁ ∈ nonUnitaryFixedSubspace hF A B, nonUnitaryBlock01 hF A B φ₁ = 0) := by
  have hrange : LinearMap.range (LinearMap.id (R := ℂ) (M := F₁) - nonUnitaryLoopOp hF A B) =
      ⊤ := by
    rw [← LinearMap.ker_eq_bot_iff_range_eq_top]
    exact hV
  refine ⟨hrange ▸ le_top, fun φ₁ hφ₁ ↦ ?_⟩
  rw [hV, Submodule.mem_bot] at hφ₁
  simp [hφ₁]

theorem nonUnitarySystem_existsUnique_of_fixedSubspace_eq_bot [FiniteDimensional ℂ F]
    {H₀ H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁)
    (hV : nonUnitaryFixedSubspace hF A B = ⊥) (ψ₀ : H₀) :
    ∃! φ₀ : F₀, ∃ (ψ₁ : H₁) (φ₁ : F₁), NonUnitarySystem A B ψ₀ ψ₁ φ₀ φ₁ :=
  (nonUnitarySystem_existsUnique_iff hF A B).mpr
    (pr6a_of_nonUnitaryFixedSubspace_eq_bot H₀ hF A B hV) ψ₀

theorem nonUnitaryMapOfExistsUnique_eq_inv_ambient [FiniteDimensional ℂ F]
    {H₀ H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁)
    (hV : nonUnitaryFixedSubspace hF A B = ⊥)
    (u : (F →ₗ[ℂ] F)ˣ)
    (hu : (u : F →ₗ[ℂ] F) = LinearMap.id (R := ℂ) (M := F) - ambientLoopOp hF A B) (ψ₀ : H₀) :
    nonUnitaryMapOfExistsUnique A B
        (nonUnitarySystem_existsUnique_of_fixedSubspace_eq_bot hF A B hV) ψ₀ =
      F₀.projectionOnto F₁ hF ((u⁻¹ : (F →ₗ[ℂ] F)ˣ).val (A (ψ₀ : H))) := by
  rcases nonUnitaryMapOfExistsUnique_spec A B
    (nonUnitarySystem_existsUnique_of_fixedSubspace_eq_bot hF A B hV) ψ₀ with ⟨ψ₁, φ₁, hsys⟩
  exact eq_inv_ambient_of_nonUnitarySystem hF A B u hu hsys

end PropositionSix

section UnitaryComparison

section UnitaryBasic

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- In the unitary case, `NonUnitarySystem` agrees with `ReductionSystem`. -/
theorem nonUnitarySystem_unitary_iff (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (ψ₀ : ↥H₁ᗮ) (ψ₁ : H₁) (φ₀ : ↥F₁ᗮ) (φ₁ : F₁) :
    NonUnitarySystem U.toLinearMap Ω.toLinearMap ψ₀ ψ₁ φ₀ φ₁ ↔
      ReductionSystem U Ω ψ₀ ψ₁ φ₀ φ₁ := by
  rw [nonUnitarySystem_def, reductionSystem_def]
  rfl

end UnitaryBasic

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- Footnote (line 1956): in the unitary case, `V₁` of `(4.2)` (`eq:3.3`) coincides with
`fixedSubspace U Ω`. -/
theorem nonUnitaryFixedSubspace_unitary_eq (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    nonUnitaryFixedSubspace F₁.isCompl_orthogonal.symm U.toLinearMap Ω.toLinearMap =
      fixedSubspace U Ω := by
  rw [nonUnitaryFixedSubspace_def, fixedSubspace_def]
  ext φ₁
  rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply]
  change (φ₁ - nonUnitaryLoopOp F₁.isCompl_orthogonal.symm U.toLinearMap Ω.toLinearMap φ₁ = 0) ↔
    ((ContinuousLinearMap.id ℂ F₁ - loopOp U Ω) φ₁ = 0)
  rw [sub_apply, ContinuousLinearMap.id_apply, loopOp_apply,
    nonUnitaryLoopOp_apply, F₁.orthogonalProjectionOnto_apply_eq_projectionOnto]
  rfl

/-- Every unitary pair `(U, Ω)` satisfies both conditions of Proposition 8 (`pr:6a`). -/
theorem nonUnitary_pr6a_of_unitary (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    (LinearMap.range (nonUnitaryBlock10 F₁.isCompl_orthogonal.symm U.toLinearMap H₁ᗮ) ≤
        LinearMap.range (LinearMap.id (R := ℂ) (M := F₁) -
          nonUnitaryLoopOp F₁.isCompl_orthogonal.symm U.toLinearMap Ω.toLinearMap)) ∧
      (∀ φ₁ ∈ nonUnitaryFixedSubspace F₁.isCompl_orthogonal.symm U.toLinearMap Ω.toLinearMap,
        nonUnitaryBlock01 F₁.isCompl_orthogonal.symm U.toLinearMap Ω.toLinearMap φ₁ = 0) := by
  rw [← nonUnitarySystem_existsUnique_iff]
  intro ψ₀
  rcases reductionSystem_exists_unique U Ω ψ₀ with ⟨⟨ψ₁, φ₀, φ₁, hsys⟩, huniq, _⟩
  refine ⟨φ₀, ⟨ψ₁, φ₁, (nonUnitarySystem_unitary_iff U Ω ψ₀ ψ₁ φ₀ φ₁).mpr hsys⟩, ?_⟩
  rintro φ₀' ⟨ψ₁', φ₁', hsys'⟩
  exact huniq ψ₁' ψ₁ φ₀' φ₀ φ₁' φ₁
    ((nonUnitarySystem_unitary_iff U Ω ψ₀ ψ₁' φ₀' φ₁').mp hsys') hsys

/-- Counterexample (lines 1954-1956): taking `U = id` and `Ω = id` on `ℂ²` with a nontrivial
subspace `H₁ = F₁ ≠ ⊥` (and `H₁ᗮ ≠ ⊥`), we have `V₁ ≠ ⊥` while Proposition 8 (`pr:6a`)
nevertheless holds. -/
theorem unitary_v1_ne_bot_counterexample :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : FiniteDimensional ℂ H) (H₁ : Submodule ℂ H) (U : H ≃ₗᵢ[ℂ] H)
      (Ω : H₁ ≃ₗᵢ[ℂ] H₁),
      H₁ ≠ ⊥ ∧ H₁ᗮ ≠ ⊥ ∧
        nonUnitaryFixedSubspace H₁.isCompl_orthogonal.symm U.toLinearMap Ω.toLinearMap ≠ ⊥ ∧
        (LinearMap.range (nonUnitaryBlock10 H₁.isCompl_orthogonal.symm U.toLinearMap H₁ᗮ) ≤
          LinearMap.range (LinearMap.id (R := ℂ) (M := H₁) -
            nonUnitaryLoopOp H₁.isCompl_orthogonal.symm U.toLinearMap Ω.toLinearMap)) ∧
        (∀ φ₁ ∈ nonUnitaryFixedSubspace H₁.isCompl_orthogonal.symm U.toLinearMap Ω.toLinearMap,
          nonUnitaryBlock01 H₁.isCompl_orthogonal.symm U.toLinearMap Ω.toLinearMap φ₁ = 0) := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let H₁ : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) := Submodule.span ℂ {e₀}
  let U := LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Fin 2))
  let Ω := LinearIsometryEquiv.refl ℂ H₁
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    have h0 : e₀ 0 = (0 : ℂ) := congrFun (congrArg WithLp.ofLp h) 0
    simp [e₀] at h0
  have he₁_ne : e₁ ≠ 0 := by
    intro h
    have h1 : e₁ 1 = (0 : ℂ) := congrFun (congrArg WithLp.ofLp h) 1
    simp [e₁] at h1
  have hH₁_ne : H₁ ≠ ⊥ := by
    intro h
    have hmem : e₀ ∈ H₁ := Submodule.subset_span (Set.mem_singleton e₀)
    rw [h, Submodule.mem_bot] at hmem
    exact he₀_ne hmem
  have hH₀_ne : H₁ᗮ ≠ ⊥ := by
    intro h
    have he₁_orth : e₁ ∈ H₁ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
      rw [inner_smul_left, PiLp.inner_apply]
      simp [e₀, e₁]
    rw [h, Submodule.mem_bot] at he₁_orth
    exact he₁_ne he₁_orth
  have hv1 : nonUnitaryFixedSubspace H₁.isCompl_orthogonal.symm U.toLinearMap Ω.toLinearMap ≠
      ⊥ := by
    intro h
    let v : H₁ := ⟨e₀, Submodule.subset_span (Set.mem_singleton e₀)⟩
    have hv_mem : v ∈
        nonUnitaryFixedSubspace H₁.isCompl_orthogonal.symm U.toLinearMap Ω.toLinearMap := by
      rw [mem_nonUnitaryFixedSubspace_iff, nonUnitaryLoopOp_apply]
      change H₁.projectionOnto H₁ᗮ H₁.isCompl_orthogonal (v : EuclideanSpace ℂ (Fin 2)) = v
      exact Submodule.projectionOnto_apply_left H₁.isCompl_orthogonal v
    rw [h, Submodule.mem_bot] at hv_mem
    exact he₀_ne (congrArg Subtype.val hv_mem)
  exact ⟨EuclideanSpace ℂ (Fin 2), inferInstance, inferInstance, inferInstance, H₁, U, Ω,
    hH₁_ne, hH₀_ne, hv1, nonUnitary_pr6a_of_unitary U Ω⟩

end UnitaryComparison

section IterativeSeries

section IterDefs

variable {H F : Type*} [AddCommGroup H] [Module ℂ H] [AddCommGroup F] [Module ℂ F]

/-- The `F₁`-iterates `φ₁^{(n+1)} = (F₁ A B)^n (F₁ A ψ₀)` of `(4.5)` (`eq:3.6a`), indexed so
`n = 0` gives `φ₁^{(1)} = F₁ A ψ₀`. -/
noncomputable def nonUnitaryIter1 {H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁) (H₀ : Submodule ℂ H) (n : ℕ) :
    H₀ →ₗ[ℂ] F₁ :=
  (nonUnitaryLoopOp hF A B ^ n).comp (nonUnitaryBlock10 hF A H₀)

/-- The `F₀`-iterates `φ₀^{(n+1)}` of `(4.5)` (`eq:3.6a`), indexed by `n : ℕ` so `n = 0` gives
`φ₀^{(1)} = F₀ A ψ₀` and `n + 1` gives `F₀ A B φ₁^{(n+1)}`. -/
noncomputable def nonUnitaryIter0 {H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁) (H₀ : Submodule ℂ H) :
    ℕ → H₀ →ₗ[ℂ] F₀
  | 0 => nonUnitaryBlock00 hF A H₀
  | n + 1 => (nonUnitaryBlock01 hF A B).comp (nonUnitaryIter1 hF A B H₀ n)

@[simp]
theorem nonUnitaryIter1_zero {H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁) (H₀ : Submodule ℂ H) :
    nonUnitaryIter1 hF A B H₀ 0 = nonUnitaryBlock10 hF A H₀ := by
  ext ψ₀
  simp [nonUnitaryIter1]

@[simp]
theorem nonUnitaryIter1_succ {H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁) (H₀ : Submodule ℂ H) (n : ℕ) :
    nonUnitaryIter1 hF A B H₀ (n + 1) =
      (nonUnitaryLoopOp hF A B).comp (nonUnitaryIter1 hF A B H₀ n) := by
  rw [nonUnitaryIter1, nonUnitaryIter1, pow_succ', Module.End.mul_eq_comp, LinearMap.comp_assoc]

@[simp]
theorem nonUnitaryIter0_zero {H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁) (H₀ : Submodule ℂ H) :
    nonUnitaryIter0 hF A B H₀ 0 = nonUnitaryBlock00 hF A H₀ := by rfl

@[simp]
theorem nonUnitaryIter0_succ {H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁) (H₀ : Submodule ℂ H) (n : ℕ) :
    nonUnitaryIter0 hF A B H₀ (n + 1) =
      (nonUnitaryBlock01 hF A B).comp (nonUnitaryIter1 hF A B H₀ n) := by rfl

end IterDefs

section NormConvergence

variable {H F : Type*} [AddCommGroup H] [Module ℂ H]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- Norm comparison `(4.7)` (line 2000): `‖φ₀^{(n+2)}‖ ≤ ‖F₀ A B‖ ‖φ₁^{(n+1)}‖`. -/
theorem norm_nonUnitaryIter0_succ_le {H₀ H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁) (n : ℕ) (ψ₀ : H₀) :
    ‖nonUnitaryIter0 hF A B H₀ (n + 1) ψ₀‖ ≤
      ‖(nonUnitaryBlock01 hF A B).toContinuousLinearMap‖ * ‖nonUnitaryIter1 hF A B H₀ n ψ₀‖ := by
  rw [nonUnitaryIter0_succ, LinearMap.comp_apply]
  exact (nonUnitaryBlock01 hF A B).toContinuousLinearMap.le_opNorm _

/-- Absolute convergence of the `φ₁` series implies absolute convergence of the `φ₀` series
(lines 1996-2003). -/
theorem summable_norm_nonUnitaryIter0_of_iter1 {H₀ H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁) {ψ₀ : H₀}
    (hconv : Summable fun n ↦ ‖nonUnitaryIter1 hF A B H₀ n ψ₀‖) :
    Summable fun n ↦ ‖nonUnitaryIter0 hF A B H₀ n ψ₀‖ := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ norm_nonUnitaryIter0_succ_le hF A B n ψ₀) ?_
  exact hconv.mul_left _

theorem summable_nonUnitaryIter1_of_summable_norm {H₀ H₁ : Submodule ℂ H}
    {F₀ F₁ : Submodule ℂ F} (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁) {ψ₀ : H₀}
    (hconv : Summable fun n ↦ ‖nonUnitaryIter1 hF A B H₀ n ψ₀‖) :
    Summable fun n ↦ nonUnitaryIter1 hF A B H₀ n ψ₀ := by
  have := FiniteDimensional.completeSpace ℂ F₁
  exact Summable.of_norm hconv

theorem summable_nonUnitaryIter0_of_summable_norm {H₀ H₁ : Submodule ℂ H}
    {F₀ F₁ : Submodule ℂ F} (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁) {ψ₀ : H₀}
    (hconv : Summable fun n ↦ ‖nonUnitaryIter1 hF A B H₀ n ψ₀‖) :
    Summable fun n ↦ nonUnitaryIter0 hF A B H₀ n ψ₀ := by
  have := FiniteDimensional.completeSpace ℂ F₀
  exact Summable.of_norm (summable_norm_nonUnitaryIter0_of_iter1 hF A B hconv)

/-- Under absolute convergence of `φ₁`, the series sums `(∑' n, φ₀^{(n)}, ∑' n, φ₁^{(n)})`
solve the non-unitary reduction equations `(4.1)` (`eq:1.38`). -/
theorem nonUnitaryIter_tsum_solves_system {H₀ H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁) {ψ₀ : H₀}
    (hconv : Summable fun n ↦ ‖nonUnitaryIter1 hF A B H₀ n ψ₀‖) :
    NonUnitarySystem A B ψ₀
      (B (∑' n, nonUnitaryIter1 hF A B H₀ n ψ₀))
      (∑' n, nonUnitaryIter0 hF A B H₀ n ψ₀)
      (∑' n, nonUnitaryIter1 hF A B H₀ n ψ₀) := by
  have hsum1 := summable_nonUnitaryIter1_of_summable_norm hF A B hconv
  have hsum0 := summable_nonUnitaryIter0_of_summable_norm hF A B hconv
  rw [nonUnitarySystem_iff_block hF]
  refine ⟨rfl, ?_, ?_⟩
  · rw [hsum0.tsum_eq_zero_add, nonUnitaryIter0_zero]
    congr 1
    simp only [nonUnitaryIter0_succ, LinearMap.comp_apply]
    exact ((nonUnitaryBlock01 hF A B).toContinuousLinearMap.map_tsum hsum1).symm
  · have hsplit := hsum1.tsum_eq_zero_add
    rw [nonUnitaryIter1_zero] at hsplit
    have hloop : (∑' n, nonUnitaryIter1 hF A B H₀ (n + 1) ψ₀) =
        nonUnitaryLoopOp hF A B (∑' n, nonUnitaryIter1 hF A B H₀ n ψ₀) := by
      simp only [nonUnitaryIter1_succ, LinearMap.comp_apply]
      exact ((nonUnitaryLoopOp hF A B).toContinuousLinearMap.map_tsum hsum1).symm
    rw [hloop] at hsplit
    rw [LinearMap.sub_apply, LinearMap.id_apply]
    exact sub_eq_of_eq_add hsplit

end NormConvergence

section NormIndependence

/-- Finite-dimensional norm equivalence (lines 1993-1995): any linear map `f : F →ₗ[ℂ] F'`
from a finite-dimensional complex normed space satisfies `‖f v‖ ≤ K * ‖v‖` for some `K > 0`. -/
theorem exists_pos_norm_le_mul_of_finiteDimensional
    {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup F'] [NormedSpace ℂ F'] (f : F →ₗ[ℂ] F') :
    ∃ K : ℝ, 0 < K ∧ ∀ v : F, ‖f v‖ ≤ K * ‖v‖ := by
  let fL : F →L[ℂ] F' := f.toContinuousLinearMap
  refine ⟨‖fL‖ + 1, add_pos_of_nonneg_of_pos (norm_nonneg fL) zero_lt_one, fun v ↦ ?_⟩
  exact (fL.le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg v))

theorem isCompl_map_linearEquiv {F F' : Type*} [AddCommGroup F] [Module ℂ F]
    [AddCommGroup F'] [Module ℂ F'] {F₀ F₁ : Submodule ℂ F} (hF : IsCompl F₀ F₁)
    (e : F ≃ₗ[ℂ] F') : IsCompl (F₀.map e.toLinearMap) (F₁.map e.toLinearMap) := by
  constructor
  · rw [disjoint_iff_inf_le]
    rintro y ⟨⟨x₀, hx₀, rfl⟩, ⟨x₁, hx₁, hxeq⟩⟩
    have hxmem : x₀ ∈ F₀ ⊓ F₁ := ⟨hx₀, (e.injective hxeq.symm) ▸ hx₁⟩
    rw [hF.inf_eq_bot, Submodule.mem_bot] at hxmem
    simp [hxmem]
  · rw [codisjoint_iff_le_sup]
    intro y _
    obtain ⟨x₀, hx₀, x₁, hx₁, hsum⟩ := Submodule.mem_sup.mp (hF.sup_eq_top ▸ Submodule.mem_top :
      e.symm y ∈ F₀ ⊔ F₁)
    refine Submodule.mem_sup.mpr ⟨e x₀, Submodule.mem_map_of_mem hx₀,
      e x₁, Submodule.mem_map_of_mem hx₁, ?_⟩
    rw [← map_add, hsum, e.apply_symm_apply]

private lemma projectionOnto_map_linearEquiv {F F' : Type*} [AddCommGroup F] [Module ℂ F]
    [AddCommGroup F'] [Module ℂ F'] {F₀ F₁ : Submodule ℂ F} (hF : IsCompl F₀ F₁)
    (e : F ≃ₗ[ℂ] F') (x : F) :
    ((F₀.map e.toLinearMap).projectionOnto (F₁.map e.toLinearMap)
        (isCompl_map_linearEquiv hF e) (e x) : F') =
      e (F₀.projectionOnto F₁ hF x : F) := by
  let hF' := isCompl_map_linearEquiv hF e
  have heq := congrArg e (F₀.projection_add_projection_eq_self hF x)
  rw [map_add] at heq
  have hp := congrArg ((F₀.map e.toLinearMap).projectionOnto (F₁.map e.toLinearMap) hF') heq
  have hm0 : e (F₀.projection F₁ hF x) ∈ F₀.map e.toLinearMap :=
    ⟨F₀.projection F₁ hF x, F₀.projection_apply_mem hF x, rfl⟩
  have hm1 : e (F₁.projection F₀ hF.symm x) ∈ F₁.map e.toLinearMap :=
    ⟨F₁.projection F₀ hF.symm x, F₁.projection_apply_mem hF.symm x, rfl⟩
  rw [map_add,
    Submodule.projectionOnto_apply_of_mem_left hF' hm0,
    Submodule.projectionOnto_apply_of_mem_right hF' hm1, add_zero] at hp
  exact (congrArg Subtype.val hp).symm

private lemma nonUnitaryIter1_map_linearEquiv {H F F' : Type*} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup F] [Module ℂ F] [AddCommGroup F'] [Module ℂ F']
    {H₀ H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F} (hF : IsCompl F₀ F₁)
    (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁) (e : F ≃ₗ[ℂ] F') (n : ℕ) (ψ₀ : H₀) :
    (nonUnitaryIter1 (isCompl_map_linearEquiv hF e) (e.toLinearMap.comp A)
        (B.comp (e.submoduleMap F₁).symm.toLinearMap) H₀ n ψ₀ : F') =
      e (nonUnitaryIter1 hF A B H₀ n ψ₀ : F) := by
  let e₁ : F₁ ≃ₗ[ℂ] F₁.map e.toLinearMap := e.submoduleMap F₁
  let hF' := isCompl_map_linearEquiv hF e
  induction n with
  | zero =>
    simp only [nonUnitaryIter1_zero, nonUnitaryBlock10_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe]
    exact projectionOnto_map_linearEquiv hF.symm e (A (ψ₀ : H))
  | succ n ih =>
    simp only [nonUnitaryIter1_succ, LinearMap.comp_apply, nonUnitaryLoopOp_apply]
    have ih' :
        nonUnitaryIter1 hF' (e.toLinearMap.comp A) (B.comp e₁.symm.toLinearMap) H₀ n ψ₀ =
          e₁ (nonUnitaryIter1 hF A B H₀ n ψ₀) := Subtype.ext ih
    rw [ih']
    simp only [LinearEquiv.coe_coe]
    change ((F₁.map e.toLinearMap).projectionOnto (F₀.map e.toLinearMap) hF'.symm
      (e (A (B (e₁.symm (e₁ (nonUnitaryIter1 hF A B H₀ n ψ₀))) : H))) : F') =
      e (F₁.projectionOnto F₀ hF.symm (A (B (nonUnitaryIter1 hF A B H₀ n ψ₀) : H)) : F)
    rw [e₁.symm_apply_apply]
    exact projectionOnto_map_linearEquiv hF.symm e _

private lemma nonUnitaryIter0_map_linearEquiv {H F F' : Type*} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup F] [Module ℂ F] [AddCommGroup F'] [Module ℂ F']
    {H₀ H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F} (hF : IsCompl F₀ F₁)
    (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁) (e : F ≃ₗ[ℂ] F') (n : ℕ) (ψ₀ : H₀) :
    (nonUnitaryIter0 (isCompl_map_linearEquiv hF e) (e.toLinearMap.comp A)
        (B.comp (e.submoduleMap F₁).symm.toLinearMap) H₀ n ψ₀ : F') =
      e (nonUnitaryIter0 hF A B H₀ n ψ₀ : F) := by
  let e₁ : F₁ ≃ₗ[ℂ] F₁.map e.toLinearMap := e.submoduleMap F₁
  let hF' := isCompl_map_linearEquiv hF e
  cases n with
  | zero =>
    simp only [nonUnitaryIter0_zero, nonUnitaryBlock00_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe]
    exact projectionOnto_map_linearEquiv hF e (A (ψ₀ : H))
  | succ n =>
    simp only [nonUnitaryIter0_succ, LinearMap.comp_apply, nonUnitaryBlock01_apply]
    have ih' :
        nonUnitaryIter1 hF' (e.toLinearMap.comp A) (B.comp e₁.symm.toLinearMap) H₀ n ψ₀ =
          e₁ (nonUnitaryIter1 hF A B H₀ n ψ₀) :=
      Subtype.ext (nonUnitaryIter1_map_linearEquiv hF A B e n ψ₀)
    rw [ih']
    simp only [LinearEquiv.coe_coe]
    change ((F₀.map e.toLinearMap).projectionOnto (F₁.map e.toLinearMap) hF'
      (e (A (B (e₁.symm (e₁ (nonUnitaryIter1 hF A B H₀ n ψ₀))) : H))) : F') =
      e (F₀.projectionOnto F₁ hF (A (B (nonUnitaryIter1 hF A B H₀ n ψ₀) : H)) : F)
    rw [e₁.symm_apply_apply]
    exact projectionOnto_map_linearEquiv hF e _

/-- Independence of norm choice (lines 1992-1995): transporting `F` via any linear equivalence
`e : F ≃ₗ[ℂ] F'` to another finite-dimensional complex normed space preserves absolute convergence
of the iterative series `(4.5)` (`eq:3.6a`). -/
theorem summable_norm_nonUnitaryIter1_congr {H F F' : Type*}
    [AddCommGroup H] [Module ℂ H]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
    {H₀ H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F} (hF : IsCompl F₀ F₁)
    (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁) (e : F ≃ₗ[ℂ] F') (ψ₀ : H₀) :
    let e₁ : F₁ ≃ₗ[ℂ] F₁.map e.toLinearMap := e.submoduleMap F₁
    let hF' := isCompl_map_linearEquiv hF e
    (Summable fun n ↦ ‖nonUnitaryIter1 hF A B H₀ n ψ₀‖) ↔
      (Summable fun n ↦
        ‖nonUnitaryIter1 hF' (e.toLinearMap.comp A) (B.comp e₁.symm.toLinearMap) H₀ n ψ₀‖) := by
  intro e₁ hF'
  have heq : ∀ n : ℕ,
      (nonUnitaryIter1 hF' (e.toLinearMap.comp A) (B.comp e₁.symm.toLinearMap) H₀ n ψ₀ : F') =
        e (nonUnitaryIter1 hF A B H₀ n ψ₀ : F) :=
    fun n ↦ nonUnitaryIter1_map_linearEquiv hF A B e n ψ₀
  obtain ⟨K₁, _, hK₁⟩ := exists_pos_norm_le_mul_of_finiteDimensional e.toLinearMap
  obtain ⟨K₂, _, hK₂⟩ := exists_pos_norm_le_mul_of_finiteDimensional e.symm.toLinearMap
  constructor
  · intro h
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (h.mul_left K₁)
    change ‖(nonUnitaryIter1 hF' (e.toLinearMap.comp A)
      (B.comp e₁.symm.toLinearMap) H₀ n ψ₀ : F')‖ ≤ K₁ * ‖(nonUnitaryIter1 hF A B H₀ n ψ₀ : F)‖
    rw [heq n]
    exact hK₁ _
  · intro h
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (h.mul_left K₂)
    change ‖(nonUnitaryIter1 hF A B H₀ n ψ₀ : F)‖ ≤
      K₂ * ‖(nonUnitaryIter1 hF' (e.toLinearMap.comp A)
        (B.comp e₁.symm.toLinearMap) H₀ n ψ₀ : F')‖
    rw [heq n]
    simpa using hK₂ (e (nonUnitaryIter1 hF A B H₀ n ψ₀ : F))

end NormIndependence

section DefinitionSeven

variable {H F : Type*} [AddCommGroup H] [Module ℂ H]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- Definition 4 (`df:7`): the reduction `B · A : H₀ →ₗ[ℂ] F₀` defined via `(4.5)`
(`eq:3.6a`) whenever the series defining `φ₁` is absolutely convergent for every `ψ₀ ∈ H₀`. -/
noncomputable def nonUnitaryReduction {H₀ H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁)
    (hconv : ∀ ψ₀ : H₀, Summable fun n ↦ ‖nonUnitaryIter1 hF A B H₀ n ψ₀‖) : H₀ →ₗ[ℂ] F₀ where
  toFun ψ₀ := ∑' n, nonUnitaryIter0 hF A B H₀ n ψ₀
  map_add' x y := by
    have hx := summable_nonUnitaryIter0_of_summable_norm hF A B (hconv x)
    have hy := summable_nonUnitaryIter0_of_summable_norm hF A B (hconv y)
    simp only [map_add]
    exact hx.tsum_add hy
  map_smul' c x := by
    have hx := summable_nonUnitaryIter0_of_summable_norm hF A B (hconv x)
    simp only [map_smul, RingHom.id_apply]
    exact ((c • ContinuousLinearMap.id ℂ F₀).map_tsum hx).symm

theorem nonUnitaryReduction_def {H₀ H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁)
    (hconv : ∀ ψ₀ : H₀, Summable fun n ↦ ‖nonUnitaryIter1 hF A B H₀ n ψ₀‖) :
    (nonUnitaryReduction hF A B hconv : H₀ → F₀) =
      fun ψ₀ ↦ ∑' n, nonUnitaryIter0 hF A B H₀ n ψ₀ := by rfl

@[simp]
theorem nonUnitaryReduction_apply {H₀ H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁)
    (hconv : ∀ ψ₀ : H₀, Summable fun n ↦ ‖nonUnitaryIter1 hF A B H₀ n ψ₀‖) (ψ₀ : H₀) :
    nonUnitaryReduction hF A B hconv ψ₀ = ∑' n, nonUnitaryIter0 hF A B H₀ n ψ₀ := by rfl

/-- `nonUnitaryReduction` produces a solution to `(4.1)` (`eq:1.38`) for every `ψ₀ ∈ H₀`. -/
theorem nonUnitaryReduction_spec {H₀ H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁)
    (hconv : ∀ ψ₀ : H₀, Summable fun n ↦ ‖nonUnitaryIter1 hF A B H₀ n ψ₀‖) (ψ₀ : H₀) :
    ∃ (ψ₁ : H₁) (φ₁ : F₁),
      NonUnitarySystem A B ψ₀ ψ₁ (nonUnitaryReduction hF A B hconv ψ₀) φ₁ :=
  ⟨B (∑' n, nonUnitaryIter1 hF A B H₀ n ψ₀), ∑' n, nonUnitaryIter1 hF A B H₀ n ψ₀,
    nonUnitaryIter_tsum_solves_system hF A B (hconv ψ₀)⟩

/-- When `I - A B F₁` is invertible, `nonUnitaryReduction` agrees with the closed-form formula
`(4.4)` (`eq:1.43`) `F₀ (I - A B F₁)⁻¹ A H₀`. -/
theorem nonUnitaryReduction_eq_inv_ambient {H₀ H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁)
    (hconv : ∀ ψ₀ : H₀, Summable fun n ↦ ‖nonUnitaryIter1 hF A B H₀ n ψ₀‖)
    (u : (F →ₗ[ℂ] F)ˣ)
    (hu : (u : F →ₗ[ℂ] F) = LinearMap.id (R := ℂ) (M := F) - ambientLoopOp hF A B) (ψ₀ : H₀) :
    nonUnitaryReduction hF A B hconv ψ₀ =
      F₀.projectionOnto F₁ hF ((u⁻¹ : (F →ₗ[ℂ] F)ˣ).val (A (ψ₀ : H))) := by
  rcases nonUnitaryReduction_spec hF A B hconv ψ₀ with ⟨ψ₁, φ₁, hsys⟩
  exact eq_inv_ambient_of_nonUnitarySystem hF A B u hu hsys

/-- Norm-independence of `nonUnitaryReduction` (`df:7`): transporting `F` via a linear equivalence
`e : F ≃ₗ[ℂ] F'` to another finite-dimensional complex normed space commutes with the series
reduction. -/
theorem nonUnitaryReduction_congr {F' : Type*}
    [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
    {H₀ H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F} (hF : IsCompl F₀ F₁)
    (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁) (e : F ≃ₗ[ℂ] F')
    (hconv : ∀ ψ₀ : H₀, Summable fun n ↦ ‖nonUnitaryIter1 hF A B H₀ n ψ₀‖)
    (hconv' : ∀ ψ₀ : H₀, Summable fun n ↦
      ‖nonUnitaryIter1 (isCompl_map_linearEquiv hF e) (e.toLinearMap.comp A)
        (B.comp (e.submoduleMap F₁).symm.toLinearMap) H₀ n ψ₀‖)
    (ψ₀ : H₀) :
    (nonUnitaryReduction (isCompl_map_linearEquiv hF e) (e.toLinearMap.comp A)
        (B.comp (e.submoduleMap F₁).symm.toLinearMap) hconv' ψ₀ : F') =
      e (nonUnitaryReduction hF A B hconv ψ₀ : F) := by
  let e₁ := e.submoduleMap F₁
  let hF' := isCompl_map_linearEquiv hF e
  have hsum0 := summable_nonUnitaryIter0_of_summable_norm hF A B (hconv ψ₀)
  have hsum0' := summable_nonUnitaryIter0_of_summable_norm hF' (e.toLinearMap.comp A)
    (B.comp e₁.symm.toLinearMap) (hconv' ψ₀)
  rw [nonUnitaryReduction_apply, nonUnitaryReduction_apply]
  have hL : ((∑' n, nonUnitaryIter0 hF' (e.toLinearMap.comp A)
      (B.comp e₁.symm.toLinearMap) H₀ n ψ₀ : F₀.map e.toLinearMap) : F') =
      ∑' n, (nonUnitaryIter0 hF' (e.toLinearMap.comp A)
        (B.comp e₁.symm.toLinearMap) H₀ n ψ₀ : F') :=
    (F₀.map e.toLinearMap).subtypeL.map_tsum hsum0'
  have hR : e ((∑' n, nonUnitaryIter0 hF A B H₀ n ψ₀ : F₀) : F) =
      ∑' n, e (nonUnitaryIter0 hF A B H₀ n ψ₀ : F) :=
    (e.toLinearMap.toContinuousLinearMap.comp F₀.subtypeL).map_tsum hsum0
  rw [hL, hR]
  congr 1
  funext n
  exact nonUnitaryIter0_map_linearEquiv hF A B e n ψ₀

end DefinitionSeven

end IterativeSeries

section SeparationCounterexamples

/-- Counterexample 1 (lines 2008-2009): Proposition 8 (`pr:6a`) holds with unique `φ₀` for every
`ψ₀ ∈ H₀`, yet the iterative series `∑ ‖φ₁^{(n)}‖` diverges for some `ψ₀ ∈ H₀`. -/
theorem existsUnique_without_series_convergence :
    ∃ (H F : Type) (_ : AddCommGroup H) (_ : Module ℂ H)
      (_ : NormedAddCommGroup F) (_ : NormedSpace ℂ F) (_ : FiniteDimensional ℂ F)
      (H₀ H₁ : Submodule ℂ H) (F₀ F₁ : Submodule ℂ F) (hF : IsCompl F₀ F₁)
      (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁),
      (∀ ψ₀ : H₀, ∃! φ₀ : F₀, ∃ (ψ₁ : H₁) (φ₁ : F₁), NonUnitarySystem A B ψ₀ ψ₁ φ₀ φ₁) ∧
      (∃ ψ₀ : H₀, ¬ Summable fun n ↦ ‖nonUnitaryIter1 hF A B H₀ n ψ₀‖) := by
  let H₀ : Submodule ℂ (ℂ × ℂ) := LinearMap.ker (LinearMap.snd ℂ ℂ ℂ)
  let H₁ : Submodule ℂ (ℂ × ℂ) := LinearMap.ker (LinearMap.fst ℂ ℂ ℂ)
  have hcompl : IsCompl H₀ H₁ := by
    constructor
    · rw [disjoint_iff_inf_le]
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      change y = 0 at hx
      change x = 0 at hy
      simp [hx, hy]
    · rw [codisjoint_iff_le_sup]
      rintro ⟨x, y⟩ _
      refine Submodule.mem_sup.mpr ⟨(x, 0), ?_, (0, y), ?_, by simp⟩ <;>
        simp [H₀, H₁, LinearMap.mem_ker]
  let A : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) :=
    { toFun := fun p ↦ (0, p.1 + 2 * p.2)
      map_add' := fun p q ↦ by ext <;> simp; ring
      map_smul' := fun c p ↦ by ext <;> simp; ring }
  let B : H₁ →ₗ[ℂ] H₁ := LinearMap.id
  have hloop : ∀ φ₁ : H₁, nonUnitaryLoopOp hcompl A B φ₁ = (2 : ℂ) • φ₁ := by
    intro φ₁
    apply Subtype.ext
    have hfst : φ₁.1.1 = 0 := φ₁.2
    have hmem : (0, (2 : ℂ) * φ₁.1.2) ∈ H₁ := by simp [H₁, LinearMap.mem_ker]
    change (H₁.projectionOnto H₀ hcompl.symm (0, φ₁.1.1 + 2 * φ₁.1.2) : ℂ × ℂ) =
      (2 : ℂ) • φ₁.1
    rw [hfst, zero_add]
    have hp : H₁.projectionOnto H₀ hcompl.symm (0, 2 * φ₁.1.2) = ⟨(0, 2 * φ₁.1.2), hmem⟩ :=
      Submodule.projectionOnto_apply_left hcompl.symm ⟨(0, 2 * φ₁.1.2), hmem⟩
    rw [hp]
    ext <;> simp [hfst]
  have hv : nonUnitaryFixedSubspace hcompl A B = ⊥ := by
    rw [eq_bot_iff]
    intro φ₁ hφ₁
    rw [mem_nonUnitaryFixedSubspace_iff, hloop] at hφ₁
    have h2 : ((2 : ℂ) • φ₁).1.2 = φ₁.1.2 := congrArg (fun p : H₁ ↦ p.1.2) hφ₁
    simp only [SetLike.val_smul, Prod.smul_snd, smul_eq_mul] at h2
    have h0 : φ₁.1.2 = 0 := by linear_combination h2
    rw [Submodule.mem_bot]
    exact Subtype.ext (Prod.ext φ₁.2 h0)
  refine ⟨ℂ × ℂ, ℂ × ℂ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, H₀, H₁, H₀, H₁, hcompl, A, B, ?_, ?_⟩
  · exact nonUnitarySystem_existsUnique_of_fixedSubspace_eq_bot hcompl A B hv
  · let ψ₀ : H₀ := ⟨(1, 0), by simp [H₀, LinearMap.mem_ker]⟩
    refine ⟨ψ₀, fun hsum ↦ ?_⟩
    have hiter : ∀ n : ℕ, (nonUnitaryIter1 hcompl A B H₀ n ψ₀ : ℂ × ℂ) = (0, (2 : ℂ) ^ n) := by
      intro n
      induction n with
      | zero =>
        rw [nonUnitaryIter1_zero, nonUnitaryBlock10_apply]
        have hmem : ((0 : ℂ), (1 : ℂ)) ∈ H₁ := by simp [H₁, LinearMap.mem_ker]
        have hA : A (ψ₀ : ℂ × ℂ) = (0, 1) := by simp [A, ψ₀]
        rw [hA]
        exact congrArg Subtype.val
          (Submodule.projectionOnto_apply_left hcompl.symm ⟨(0, 1), hmem⟩)
      | succ n ih =>
        rw [nonUnitaryIter1_succ, LinearMap.comp_apply, hloop]
        simp [ih, pow_succ']
    have htend := hsum.tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop] at htend
    have hge : ∀ n : ℕ, 1 ≤ ‖nonUnitaryIter1 hcompl A B H₀ n ψ₀‖ := by
      intro n
      have hn : ‖nonUnitaryIter1 hcompl A B H₀ n ψ₀‖ = ‖((0 : ℂ), (2 : ℂ) ^ n)‖ :=
        congrArg norm (hiter n)
      rw [hn, Prod.norm_def]
      simp only [norm_zero, norm_pow, Complex.norm_ofNat, le_max_iff]
      right
      exact one_le_pow₀ (by norm_num)
    have hlim : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds htend
      (Eventually.of_forall hge)
    linarith

/-- Counterexample 2 (lines 2009-2011): the iterative series `∑ ‖φ₁^{(n)}‖` converges absolutely
for all `ψ₀ ∈ H₀`, yet Proposition 8 (`pr:6a`) condition (ii) fails and `φ₀` in
`(4.1)` (`eq:1.38`) is not unique. -/
theorem series_convergence_without_uniqueness :
    ∃ (H F : Type) (_ : AddCommGroup H) (_ : Module ℂ H)
      (_ : NormedAddCommGroup F) (_ : NormedSpace ℂ F) (_ : FiniteDimensional ℂ F)
      (H₀ H₁ : Submodule ℂ H) (F₀ F₁ : Submodule ℂ F) (hF : IsCompl F₀ F₁)
      (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁),
      (∀ ψ₀ : H₀, Summable fun n ↦ ‖nonUnitaryIter1 hF A B H₀ n ψ₀‖) ∧
      (∃ φ₁ ∈ nonUnitaryFixedSubspace hF A B, nonUnitaryBlock01 hF A B φ₁ ≠ 0) ∧
      (∃ (ψ₀ : H₀) (ψ₁ ψ₁' : H₁) (φ₀ φ₀' : F₀) (φ₁ φ₁' : F₁),
        NonUnitarySystem A B ψ₀ ψ₁ φ₀ φ₁ ∧ NonUnitarySystem A B ψ₀ ψ₁' φ₀' φ₁' ∧ φ₀ ≠ φ₀') := by
  let S := ℂ × (ℂ × ℂ)
  let H₀ : Submodule ℂ S := LinearMap.ker (LinearMap.snd ℂ ℂ (ℂ × ℂ))
  let H₁ : Submodule ℂ S := LinearMap.ker (LinearMap.fst ℂ ℂ (ℂ × ℂ))
  have hcompl : IsCompl H₀ H₁ := by
    constructor
    · rw [disjoint_iff_inf_le]
      rintro ⟨x, u, v⟩ ⟨hx, hy⟩
      change (u, v) = (0, 0) at hx
      change x = 0 at hy
      subst hy
      rcases Prod.ext_iff.mp hx with ⟨rfl, rfl⟩
      rfl
    · rw [codisjoint_iff_le_sup]
      rintro ⟨x, u, v⟩ _
      refine Submodule.mem_sup.mpr ⟨(x, (0, 0)), ?_, (0, (u, v)), ?_,
        Prod.ext (add_zero x) (Prod.ext (zero_add u) (zero_add v))⟩
      · change (LinearMap.snd ℂ ℂ (ℂ × ℂ)) (x, (0, 0)) = 0; rfl
      · change (LinearMap.fst ℂ ℂ (ℂ × ℂ)) (0, (u, v)) = 0; rfl
  let A : S →ₗ[ℂ] S :=
    { toFun := fun p ↦ (p.2.2, (p.1, p.2.2))
      map_add' := fun p q ↦ Prod.ext rfl (Prod.ext rfl rfl)
      map_smul' := fun c p ↦ Prod.ext rfl (Prod.ext rfl rfl) }
  let B : H₁ →ₗ[ℂ] H₁ := LinearMap.id
  have hiter_zero : ∀ (ψ₀ : H₀) (n : ℕ), nonUnitaryIter1 hcompl A B H₀ (n + 1) ψ₀ = 0 := by
    intro ψ₀ n
    induction n with
    | zero =>
      rw [nonUnitaryIter1_succ, nonUnitaryIter1_zero, LinearMap.comp_apply,
        nonUnitaryLoopOp_apply, nonUnitaryBlock10_apply]
      apply Subtype.ext
      have hψ₀ : ψ₀.1.2 = (0, 0) := ψ₀.2
      have hA0 : A (ψ₀ : S) = (0, (ψ₀.1.1, 0)) := by
        refine Prod.ext ?_ (Prod.ext rfl ?_) <;> simp [A, hψ₀]
      have hm1 : (0, (ψ₀.1.1, (0 : ℂ))) ∈ H₁ := by
        change (LinearMap.fst ℂ ℂ (ℂ × ℂ)) (0, (ψ₀.1.1, (0 : ℂ))) = 0; rfl
      have hp1 : H₁.projectionOnto H₀ hcompl.symm (A (ψ₀ : S)) =
          ⟨(0, (ψ₀.1.1, 0)), hm1⟩ := by
        rw [hA0]
        exact Submodule.projectionOnto_apply_left hcompl.symm ⟨(0, (ψ₀.1.1, 0)), hm1⟩
      rw [hp1]
      have hA1 : A ((B ⟨(0, (ψ₀.1.1, 0)), hm1⟩ : H₁) : S) = 0 := by
        refine Prod.ext rfl (Prod.ext rfl rfl)
      rw [hA1, map_zero, Submodule.coe_zero]
    | succ n ih =>
      rw [nonUnitaryIter1_succ, LinearMap.comp_apply, ih, map_zero]
  refine ⟨S, S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    H₀, H₁, H₀, H₁, hcompl, A, B, ?_, ?_, ?_⟩
  · intro ψ₀
    have hzero : (fun n ↦ ‖nonUnitaryIter1 hcompl A B H₀ (n + 1) ψ₀‖) = fun _ ↦ 0 := by
      funext n
      rw [hiter_zero ψ₀ n, norm_zero]
    rw [← summable_nat_add_iff 1, hzero]
    exact summable_zero
  · have hm_phi : ((0 : ℂ), ((0 : ℂ), (1 : ℂ))) ∈ H₁ := by
      change (LinearMap.fst ℂ ℂ (ℂ × ℂ)) (0, (0, 1)) = 0; rfl
    let φ₁ : H₁ := ⟨(0, (0, 1)), hm_phi⟩
    have hm0 : ((1 : ℂ), ((0 : ℂ), (0 : ℂ))) ∈ H₀ := by
      change (LinearMap.snd ℂ ℂ (ℂ × ℂ)) (1, (0, 0)) = 0; rfl
    have hA : A ((B φ₁ : H₁) : S) = (1, (0, 1)) := rfl
    have hdec : ((1 : ℂ), ((0 : ℂ), (1 : ℂ))) = (1, (0, 0)) + (0, (0, 1)) := by simp
    refine ⟨φ₁, ?_, ?_⟩
    · rw [mem_nonUnitaryFixedSubspace_iff, nonUnitaryLoopOp_apply, hA]
      apply Subtype.ext
      rw [hdec, map_add, Submodule.projectionOnto_apply_right hcompl.symm ⟨_, hm0⟩, zero_add]
      exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hcompl.symm φ₁)
    · intro h0
      have hval := congrArg Subtype.val h0
      rw [nonUnitaryBlock01_apply, hA, hdec, map_add,
        Submodule.projectionOnto_apply_left hcompl ⟨_, hm0⟩,
        Submodule.projectionOnto_apply_right hcompl φ₁, add_zero] at hval
      exact one_ne_zero (congrArg Prod.fst hval)
  · have hm_phi : ((0 : ℂ), ((0 : ℂ), (1 : ℂ))) ∈ H₁ := by
      change (LinearMap.fst ℂ ℂ (ℂ × ℂ)) (0, (0, 1)) = 0; rfl
    have hm_psi : ((1 : ℂ), ((0 : ℂ), (0 : ℂ))) ∈ H₀ := by
      change (LinearMap.snd ℂ ℂ (ℂ × ℂ)) (1, (0, 0)) = 0; rfl
    let φ₁' : H₁ := ⟨(0, (0, 1)), hm_phi⟩
    let φ₀' : H₀ := ⟨(1, (0, 0)), hm_psi⟩
    refine ⟨0, 0, B φ₁', 0, φ₀', 0, φ₁', ?_, ?_, ?_⟩
    · rw [nonUnitarySystem_def]; refine ⟨?_, rfl⟩; simp
    · rw [nonUnitarySystem_def]
      refine ⟨?_, rfl⟩
      simp only [ZeroMemClass.coe_zero, zero_add]
      exact Prod.ext (add_zero 1) (Prod.ext (add_zero 0) (zero_add 1))
    · intro h
      exact zero_ne_one (congrArg (fun p : H₀ ↦ p.1.1) h)

end SeparationCounterexamples

section PropositionSeven

section AlgebraicIdentity

variable {H F : Type*} [AddCommGroup H] [Module ℂ H] [AddCommGroup F] [Module ℂ F]

private lemma ambient_projector_pow_eq {H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁) (n : ℕ) :
    (F₀.projection F₁ hF + ambientLoopOp hF A B) ^ n =
      (F₁.projection F₀ hF.symm) * (ambientLoopOp hF A B ^ n) +
        ∑ k ∈ Finset.range (n + 1), (F₀.projection F₁ hF) * (ambientLoopOp hF A B ^ k) := by
  let F₀p := F₀.projection F₁ hF
  let F₁p := F₁.projection F₀ hF.symm
  let K := ambientLoopOp hF A B
  have h00 : F₀p * F₀p = F₀p := F₀.isIdempotentElem_projection hF
  have h01 : F₀p * F₁p = 0 := by
    ext x
    exact F₀.projection_apply_right hF ⟨F₁p x, F₁.projection_apply_mem hF.symm x⟩
  have hK0 : K * F₀p = 0 := by
    ext x
    change A (B (F₁.projectionOnto F₀ hF.symm (F₀p x)) : H) = 0
    have hz : F₁.projectionOnto F₀ hF.symm (F₀p x) = 0 :=
      Submodule.projectionOnto_apply_right hF.symm ⟨F₀p x, F₀.projection_apply_mem hF x⟩
    simp [hz]
  have hK1 : K * F₁p = K := by
    ext x
    change A (B (F₁.projectionOnto F₀ hF.symm (F₁p x)) : H) =
      A (B (F₁.projectionOnto F₀ hF.symm x) : H)
    rw [Submodule.projectionOnto_projection hF.symm x]
  have hsum : F₀p + F₁p = 1 := F₀.projection_add_projection_eq_id hF
  induction n with
  | zero =>
    rw [pow_zero, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, mul_one, add_comm]
    exact hsum.symm
  | succ n ih =>
    have hs0 : F₀p * ∑ k ∈ Finset.range (n + 1), F₀p * K ^ k =
        ∑ k ∈ Finset.range (n + 1), F₀p * K ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_assoc, h00]
    have hsK : K * ∑ k ∈ Finset.range (n + 1), F₀p * K ^ k = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [← mul_assoc, hK0, zero_mul]
    have ht1 : F₀p * (F₁p * K ^ n) = 0 := by rw [← mul_assoc, h01, zero_mul]
    have ht2 : K * (F₁p * K ^ n) = K ^ (n + 1) := by
      rw [← mul_assoc, hK1, ← pow_succ']
    have hsplit : K ^ (n + 1) = F₁p * K ^ (n + 1) + F₀p * K ^ (n + 1) := by
      calc
        K ^ (n + 1) = 1 * K ^ (n + 1) := (one_mul _).symm
        _ = (F₀p + F₁p) * K ^ (n + 1) := by rw [hsum]
        _ = F₁p * K ^ (n + 1) + F₀p * K ^ (n + 1) := by rw [add_mul, add_comm]
    calc
      (F₀p + K) ^ (n + 1) =
          (F₀p + K) * (F₁p * K ^ n + ∑ k ∈ Finset.range (n + 1), F₀p * K ^ k) := by
        rw [pow_succ', ih]
      _ = (F₀p * (F₁p * K ^ n) + F₀p * ∑ k ∈ Finset.range (n + 1), F₀p * K ^ k) +
          (K * (F₁p * K ^ n) + K * ∑ k ∈ Finset.range (n + 1), F₀p * K ^ k) := by
        rw [add_mul, mul_add, mul_add]
      _ = (∑ k ∈ Finset.range (n + 1), F₀p * K ^ k) + K ^ (n + 1) := by
        rw [ht1, hs0, ht2, hsK, zero_add, add_zero]
      _ = (∑ k ∈ Finset.range (n + 1), F₀p * K ^ k) +
          (F₁p * K ^ (n + 1) + F₀p * K ^ (n + 1)) := by
        conv_lhs => rw [hsplit]
      _ = F₁p * K ^ (n + 1) + ∑ k ∈ Finset.range (n + 1 + 1), F₀p * K ^ k := by
        conv_rhs => rw [Finset.sum_range_succ]
        abel

/-- Algebraic projector identity `(4.9)` (line 2037) of Proposition 9 (`pr:13`). -/
theorem nonUnitary_projector_pow_identity {H₀ H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁) (n : ℕ) :
    ((F₀.projection F₁ hF + ambientLoopOp hF A B) ^ n).comp (A.comp H₀.subtype) =
      ((F₁.projection F₀ hF.symm).comp (ambientLoopOp hF A B ^ n)).comp (A.comp H₀.subtype) +
        ∑ k ∈ Finset.range (n + 1),
          ((F₀.projection F₁ hF).comp (ambientLoopOp hF A B ^ k)).comp (A.comp H₀.subtype) := by
  rw [ambient_projector_pow_eq hF A B n]
  ext x
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.coe_sum, Finset.sum_apply,
    Module.End.mul_eq_comp]

private lemma ambient_pow_apply_iter1 {H₀ H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁) (n : ℕ) (ψ₀ : H₀) :
    F₁.projection F₀ hF.symm ((ambientLoopOp hF A B ^ n) (A (ψ₀ : H))) =
      (nonUnitaryIter1 hF A B H₀ n ψ₀ : F) := by
  induction n with
  | zero =>
    rw [pow_zero, one_apply_eq_self, Submodule.projection_apply, nonUnitaryIter1_zero,
      nonUnitaryBlock10_apply]
  | succ n ih =>
    have ih' : F₁.projectionOnto F₀ hF.symm ((ambientLoopOp hF A B ^ n) (A (ψ₀ : H))) =
        nonUnitaryIter1 hF A B H₀ n ψ₀ := by
      apply Subtype.ext
      simpa only [Submodule.projection_apply] using ih
    rw [pow_succ', mul_apply_eq_comp, ambientLoopOp_apply, ih',
      nonUnitaryIter1_succ, LinearMap.comp_apply, nonUnitaryLoopOp_apply,
      Submodule.projection_apply]

private lemma ambient_pow_apply_iter0 {H₀ H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁) (k : ℕ) (ψ₀ : H₀) :
    F₀.projection F₁ hF ((ambientLoopOp hF A B ^ k) (A (ψ₀ : H))) =
      (nonUnitaryIter0 hF A B H₀ k ψ₀ : F) := by
  cases k with
  | zero =>
    rw [pow_zero, one_apply_eq_self, Submodule.projection_apply, nonUnitaryIter0_zero,
      nonUnitaryBlock00_apply]
  | succ k =>
    have hk := ambient_pow_apply_iter1 hF A B k ψ₀
    have hk' : F₁.projectionOnto F₀ hF.symm ((ambientLoopOp hF A B ^ k) (A (ψ₀ : H))) =
        nonUnitaryIter1 hF A B H₀ k ψ₀ := by
      apply Subtype.ext
      simpa only [Submodule.projection_apply] using hk
    rw [pow_succ', mul_apply_eq_comp, ambientLoopOp_apply, hk',
      nonUnitaryIter0_succ, LinearMap.comp_apply, nonUnitaryBlock01_apply,
      Submodule.projection_apply]

end AlgebraicIdentity

section SeriesLimit

variable {H F : Type*} [AddCommGroup H] [Module ℂ H]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- Proposition 9 (`pr:13`, equation `(4.8)` / `eq:1.43a`): when `nonUnitaryReduction` is defined,
`((F₀ + A B F₁)^n) (A ψ₀) → B · A (ψ₀)` in `F` as `n → ∞`. -/
theorem tendsto_nonUnitary_projector_pow {H₀ H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁)
    (hconv : ∀ ψ₀ : H₀, Summable fun n ↦ ‖nonUnitaryIter1 hF A B H₀ n ψ₀‖) (ψ₀ : H₀) :
    Tendsto (fun n ↦ ((F₀.projection F₁ hF + ambientLoopOp hF A B) ^ n) (A (ψ₀ : H)))
      atTop (𝓝 (nonUnitaryReduction hF A B hconv ψ₀ : F)) := by
  have heq : ∀ n : ℕ,
      ((F₀.projection F₁ hF + ambientLoopOp hF A B) ^ n) (A (ψ₀ : H)) =
        (nonUnitaryIter1 hF A B H₀ n ψ₀ : F) +
          ∑ k ∈ Finset.range (n + 1), (nonUnitaryIter0 hF A B H₀ k ψ₀ : F) := by
    intro n
    have hid := LinearMap.congr_fun (nonUnitary_projector_pow_identity hF A B n) ψ₀
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.coe_sum, Finset.sum_apply,
      Submodule.coe_subtype] at hid
    rw [hid, ambient_pow_apply_iter1 hF A B n ψ₀]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ambient_pow_apply_iter0 hF A B k ψ₀
  simp_rw [heq]
  have hsum1 := summable_nonUnitaryIter1_of_summable_norm hF A B (hconv ψ₀)
  have hsum0 := summable_nonUnitaryIter0_of_summable_norm hF A B (hconv ψ₀)
  have ht1 : Tendsto (fun n ↦ (nonUnitaryIter1 hF A B H₀ n ψ₀ : F)) atTop (𝓝 (0 : F)) := by
    have hz : Tendsto (fun n ↦ nonUnitaryIter1 hF A B H₀ n ψ₀) atTop (𝓝 (0 : F₁)) := by
      simpa [Nat.cofinite_eq_atTop] using hsum1.tendsto_cofinite_zero
    exact (F₁.subtypeL.continuous.tendsto 0).comp hz
  have ht0 : Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), (nonUnitaryIter0 hF A B H₀ k ψ₀ : F))
      atTop (𝓝 (nonUnitaryReduction hF A B hconv ψ₀ : F)) := by
    have hs : Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), nonUnitaryIter0 hF A B H₀ k ψ₀)
        atTop (𝓝 (nonUnitaryReduction hF A B hconv ψ₀)) :=
      hsum0.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have hc := (F₀.subtypeL.continuous.tendsto _).comp hs
    have hfun : (fun n ↦ F₀.subtypeL (∑ k ∈ Finset.range (n + 1),
        nonUnitaryIter0 hF A B H₀ k ψ₀)) =
        fun n ↦ ∑ k ∈ Finset.range (n + 1), (nonUnitaryIter0 hF A B H₀ k ψ₀ : F) := by
      funext n
      rw [map_sum]
      rfl
    have hlim : F₀.subtypeL (nonUnitaryReduction hF A B hconv ψ₀) =
        (nonUnitaryReduction hF A B hconv ψ₀ : F) := rfl
    change Tendsto (fun n ↦ F₀.subtypeL (∑ k ∈ Finset.range (n + 1),
        nonUnitaryIter0 hF A B H₀ k ψ₀)) atTop
      (𝓝 (F₀.subtypeL (nonUnitaryReduction hF A B hconv ψ₀))) at hc
    rwa [hfun, hlim] at hc
  simpa using ht1.add ht0

end SeriesLimit

end PropositionSeven

section TheoremFour

variable {H F : Type*} [AddCommGroup H] [Module ℂ H]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- Restriction of the loop operator `F₁ A B` to an invariant subspace `W ≤ F₁` as a
continuous linear endomorphism on `W` with the norm induced from `F`. -/
noncomputable def restrictedLoopOp {H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁)
    {W : Submodule ℂ F₁} (hW : W.map (nonUnitaryLoopOp hF A B) ≤ W) : W →L[ℂ] W :=
  ((nonUnitaryLoopOp hF A B).restrict fun _ hx ↦
    hW (Submodule.mem_map_of_mem hx)).toContinuousLinearMap

theorem restrictedLoopOp_def {H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁)
    {W : Submodule ℂ F₁} (hW : W.map (nonUnitaryLoopOp hF A B) ≤ W) :
    restrictedLoopOp hF A B hW =
      ((nonUnitaryLoopOp hF A B).restrict fun _ hx ↦
        hW (Submodule.mem_map_of_mem hx)).toContinuousLinearMap := by rfl

@[simp]
theorem restrictedLoopOp_apply {H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁)
    {W : Submodule ℂ F₁} (hW : W.map (nonUnitaryLoopOp hF A B) ≤ W) (w : W) :
    ((restrictedLoopOp hF A B hW w : W) : F₁) = nonUnitaryLoopOp hF A B (w : F₁) := by rfl

private lemma summable_pow_div_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {k : ℕ}
    (hk : 1 ≤ k) : Summable fun n : ℕ ↦ r ^ (n / k) := by
  refine summable_of_sum_range_le (fun _ ↦ pow_nonneg hr0 _) (c := k * (1 - r)⁻¹) fun N ↦ ?_
  have hle : ∑ n ∈ Finset.range N, r ^ (n / k) ≤
      ∑ m ∈ Finset.range N, ∑ _j ∈ Finset.range k, r ^ m := by
    let f : ℕ → ℕ × ℕ := fun n ↦ (n / k, n % k)
    have hinj : ∀ a ∈ Finset.range N, ∀ b ∈ Finset.range N, f a = f b → a = b := by
      intro a _ b _ hab
      have h1 : a / k = b / k := congrArg Prod.fst hab
      have h2 : a % k = b % k := congrArg Prod.snd hab
      rw [← Nat.div_add_mod a k, ← Nat.div_add_mod b k, h1, h2]
    have hmem : ∀ n ∈ Finset.range N, f n ∈ Finset.range N ×ˢ Finset.range k := by
      intro n hn
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨(Nat.div_le_self n k).trans_lt (Finset.mem_range.mp hn), Nat.mod_lt n hk⟩
    have hmap := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun p : ℕ × ℕ ↦ r ^ p.1)
      (s := (Finset.range N).image f) (t := Finset.range N ×ˢ Finset.range k)
      (Finset.image_subset_iff.mpr hmem) (fun p _ _ ↦ pow_nonneg hr0 p.1)
    rw [Finset.sum_image (fun a ha b hb ↦ hinj a ha b hb), Finset.sum_product] at hmap
    exact hmap
  have hsum : ∑ m ∈ Finset.range N, ∑ _j ∈ Finset.range k, r ^ m =
      (k : ℝ) * ∑ m ∈ Finset.range N, r ^ m := by
    simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  have hgeom : ∑ m ∈ Finset.range N, r ^ m ≤ (1 - r)⁻¹ := by
    have := (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum (Finset.range N)
      (fun _ _ ↦ pow_nonneg hr0 _)
    rwa [tsum_geometric_of_lt_one hr0 hr1] at this
  calc
    ∑ n ∈ Finset.range N, r ^ (n / k) ≤ (k : ℝ) * ∑ m ∈ Finset.range N, r ^ m := hsum ▸ hle
    _ ≤ (k : ℝ) * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg k)

private lemma norm_pow_apply_le_of_pow_lt_one {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℂ W] (T : W →L[ℂ] W) (w₀ : W) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ‖(T ^ n) w₀‖ ≤ ((∑ j ∈ Finset.range k, ‖T ^ j‖) * ‖w₀‖) * ‖T ^ k‖ ^ (n / k) := by
  have hdecomp : T ^ n = (T ^ k) ^ (n / k) * T ^ (n % k) := by
    conv_lhs => rw [← Nat.div_add_mod n k]
    rw [pow_add, pow_mul]
  have hpow : ‖(T ^ k) ^ (n / k)‖ ≤ ‖T ^ k‖ ^ (n / k) := by
    rcases Nat.eq_zero_or_pos (n / k) with h0 | hpos
    · rw [h0, pow_zero, pow_zero]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
    · exact norm_pow_le' (T ^ k) hpos
  have hrem : ‖T ^ (n % k)‖ ≤ ∑ j ∈ Finset.range k, ‖T ^ j‖ :=
    Finset.single_le_sum (f := fun j ↦ ‖T ^ j‖) (fun j _ ↦ norm_nonneg (T ^ j))
      (Finset.mem_range.mpr (Nat.mod_lt n hk))
  have hmul : ‖(T ^ n) w₀‖ ≤ (‖T ^ k‖ ^ (n / k) * ∑ j ∈ Finset.range k, ‖T ^ j‖) * ‖w₀‖ := by
    calc
      ‖(T ^ n) w₀‖ ≤ ‖T ^ n‖ * ‖w₀‖ := (T ^ n).le_opNorm w₀
      _ = ‖(T ^ k) ^ (n / k) * T ^ (n % k)‖ * ‖w₀‖ := by rw [hdecomp]
      _ ≤ (‖(T ^ k) ^ (n / k)‖ * ‖T ^ (n % k)‖) * ‖w₀‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg w₀)
      _ ≤ (‖T ^ k‖ ^ (n / k) * ∑ j ∈ Finset.range k, ‖T ^ j‖) * ‖w₀‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hpow hrem (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)) (norm_nonneg w₀)
  refine hmul.trans_eq ?_
  rw [mul_assoc, mul_comm (‖T ^ k‖ ^ (n / k))]

private lemma summable_norm_pow_apply_of_pow_lt_one {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℂ W] (T : W →L[ℂ] W) (w₀ : W) {k : ℕ} (hk : 1 ≤ k) (hr : ‖T ^ k‖ < 1) :
    Summable fun n ↦ ‖(T ^ n) w₀‖ := by
  let M : ℝ := (∑ j ∈ Finset.range k, ‖T ^ j‖) * ‖w₀‖
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ norm_pow_apply_le_of_pow_lt_one T w₀ hk n)
    ((summable_pow_div_of_lt_one (norm_nonneg _) hr hk).mul_left M)

/-- Theorem 5 (`th:6`): if `W ≤ F₁` contains `range (F₁ A H₀)`, is invariant under `F₁ A B`,
and `‖(F₁ A B|_W)^k‖ < 1` for some `k ≥ 1`, then the iterative series converges absolutely for
every `ψ₀ ∈ H₀`, so `nonUnitaryReduction` is well-defined. -/
theorem summable_norm_nonUnitaryIter1_of_subspace_contraction
    {H₀ H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁)
    (W : Submodule ℂ F₁) (hW0 : LinearMap.range (nonUnitaryBlock10 hF A H₀) ≤ W)
    (hW1 : W.map (nonUnitaryLoopOp hF A B) ≤ W)
    (hk : ∃ k : ℕ, 1 ≤ k ∧ ‖restrictedLoopOp hF A B hW1 ^ k‖ < 1) (ψ₀ : H₀) :
    Summable fun n ↦ ‖nonUnitaryIter1 hF A B H₀ n ψ₀‖ := by
  rcases hk with ⟨k, hk1, hk_lt⟩
  let T : W →L[ℂ] W := restrictedLoopOp hF A B hW1
  let w₀ : W := ⟨nonUnitaryBlock10 hF A H₀ ψ₀, hW0 ⟨ψ₀, rfl⟩⟩
  have hval : ∀ n : ℕ, nonUnitaryIter1 hF A B H₀ n ψ₀ = ((T ^ n) w₀ : F₁) := by
    intro n
    induction n with
    | zero =>
      simp only [nonUnitaryIter1_zero, pow_zero, one_apply_eq_self]
      rfl
    | succ n ih =>
      rw [nonUnitaryIter1_succ, LinearMap.comp_apply, ih, pow_succ', mul_apply_eq_comp]
      exact (restrictedLoopOp_apply hF A B hW1 ((T ^ n) w₀)).symm
  have hnorm : ∀ n : ℕ, ‖nonUnitaryIter1 hF A B H₀ n ψ₀‖ = ‖(T ^ n) w₀‖ := by
    intro n
    rw [hval n, Submodule.norm_coe]
  simp_rw [hnorm]
  exact summable_norm_pow_apply_of_pow_lt_one T w₀ hk1 hk_lt

/-- Remark (lines 2065-2066): when `W = F₁` (`W = ⊤`), necessarily `V₁ = ⊥`, and the solution
`φ₀` to `(4.1)` (`eq:1.38`) is also unique. -/
theorem nonUnitaryFixedSubspace_eq_bot_of_top_contraction
    {H₀ H₁ : Submodule ℂ H} {F₀ F₁ : Submodule ℂ F}
    (hF : IsCompl F₀ F₁) (A : H →ₗ[ℂ] F) (B : F₁ →ₗ[ℂ] H₁)
    {W : Submodule ℂ F₁} (hW_top : W = ⊤) (hW1 : W.map (nonUnitaryLoopOp hF A B) ≤ W)
    (hk : ∃ k : ℕ, 1 ≤ k ∧ ‖restrictedLoopOp hF A B hW1 ^ k‖ < 1) :
    nonUnitaryFixedSubspace hF A B = ⊥ ∧
      (∀ ψ₀ : H₀, ∃! φ₀ : F₀, ∃ (ψ₁ : H₁) (φ₁ : F₁), NonUnitarySystem A B ψ₀ ψ₁ φ₀ φ₁) := by
  rcases hk with ⟨k, hk1, hk_lt⟩
  set T : W →L[ℂ] W := restrictedLoopOp hF A B hW1
  have hpow : ∀ (m : ℕ) (w : W), ((T ^ m) w : F₁) = (nonUnitaryLoopOp hF A B ^ m) (w : F₁) := by
    intro m w
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, restrictedLoopOp_apply, ih, pow_succ', mul_apply_eq_comp]
  have hv : nonUnitaryFixedSubspace hF A B = ⊥ := by
    rw [eq_bot_iff]
    intro φ₁ hφ₁
    rw [mem_nonUnitaryFixedSubspace_iff] at hφ₁
    have hfix : ∀ m : ℕ, (nonUnitaryLoopOp hF A B ^ m) φ₁ = φ₁ := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ', mul_apply_eq_comp, ih, hφ₁]
    let w : W := ⟨φ₁, hW_top ▸ Submodule.mem_top⟩
    have hle : ‖w‖ ≤ ‖T ^ k‖ * ‖w‖ := by
      have heq : (T ^ k) w = w := by
        apply Subtype.ext
        rw [hpow k w]
        exact hfix k
      conv_lhs => rw [← heq]
      exact (T ^ k).le_opNorm w
    have hw0 : ‖w‖ = 0 := by nlinarith [norm_nonneg w]
    rw [Submodule.mem_bot]
    exact norm_eq_zero.mp hw0
  exact ⟨hv, nonUnitarySystem_existsUnique_of_fixedSubspace_eq_bot hF A B hv⟩

end TheoremFour

end Papers.arxiv_2407_19536
