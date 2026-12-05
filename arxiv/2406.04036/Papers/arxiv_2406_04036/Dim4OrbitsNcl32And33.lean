module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Ladra, Bernardo Leite da Cunha,
   Samuel A. Lopes, "A classification of nilpotent compatible Lie algebras", arXiv:2406.04036v2,
   https://arxiv.org/abs/2406.04036, DOI: https://doi.org/10.1007/s12215-024-01126-z. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.CompatibleLie.Basic
public import PaperLib.Algebra.Lie.CompatibleLie.Cohomology
public import PaperLib.LinearAlgebra.Grassmannian.Basic
public import Papers.arxiv_2406_04036.CohomologyOrbits
public import Papers.arxiv_2406_04036.Dim3Classification
public import Papers.arxiv_2406_04036.LowDimModels
public import Papers.arxiv_2406_04036.SkjelbredSund
public import Papers.arxiv_2406_04036.SwitchCopy

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Extensions of `NCL₃,₂` and `NCL₃,₃` and Unified Rank-2 Base Reduction

This module formalizes the `1`-dimensional central extensions of `NCL₃,₂` and `NCL₃,₃` in Section
4.4 of Manuel Ladra, Bernardo Leite da Cunha, and Samuel A. Lopes, *A classification of nilpotent
compatible Lie algebras* (`arXiv:2406.04036v2`), over standard Lean axioms (for any field `K`):

* **Second cohomology of `NCL₃,₂`, `NCL₃,₃`, and `NCL₃,₄^α` (`finrank_secondCohomology_ncl3_4`,
  `finrank_secondCohomology_ncl3_2`, `finrank_secondCohomology_ncl3_3`)**:
  computation `H²(-, K) ≃ₗ[K] (Fin 5 → K)` (`dim = 5`), admissibility characterization via the four
  non-`Δ₀₁` cocycle coordinates (`coord3_1_α_admissible_iff`), and absence of central components for
  every admissible `1`-dimensional extension.
* **Unified `NCL₃,₄^α` (`α` arbitrary) extension reduction
  (`coord3_1_α_admissible_ext_classification`)**:
  every admissible `1`-dimensional central extension of
  `CoordCompatibleLie K 3 (mkBilin3Param K 1) (mkBilin3Param K α)` is isomorphic to `ncl4_16 K α`,
  `ncl4_17 K α`, `ncl4_18 K α β` (`β ≠ 0`), `ncl4_19 K α 1`, or `ncl4_21 K α`.
* **Extensions of `NCL₃,₂` (`ncl3_2_admissible_ext_classification`)**:
  setting `α = 0` yields `ncl4_6 K`, `ncl4_7 K`, `ncl4_8 K β` (`β ≠ 0`), `ncl4_9 K 1`, or
  `ncl4_10 K`.
* **Extensions of `NCL₃,₃` (`ncl3_3_admissible_ext_classification`)**:
  applying the Section 4.1 bracket-switching transport (`SwitchCopy`) from `NCL₃,₂` yields
  `ncl4_11 K`, `ncl4_12 K`, `ncl4_13 K β` (`β ≠ 0`), `ncl4_14 K 1`, or `ncl4_15 K`.
-/

public section

namespace Papers.arxiv_2406_04036

open CompatibleLie CompatibleLieAlgebra
open scoped CompatibleLie

section Coord31AlphaReduction

universe u

private abbrev Coord31 (K : Type u) [CommRing K] (α : K) : Type u :=
  CoordCompatibleLie K 3 (mkBilin3Param K 1) (mkBilin3Param K α)

private theorem coord31_eval₁ {K : Type u} [Field K] (α : K)
    (ω : CompatibleTwoCocycle K (Coord31 K α) K) (x y : Coord31 K α) :
    ω.val₁ x y =
      ω.val₁ ⟨vec3 0 1 0⟩ ⟨vec3 0 0 1⟩ * (x.val 1 * y.val 2 - x.val 2 * y.val 1) +
      ω.val₁ ⟨vec3 1 0 0⟩ ⟨vec3 0 0 1⟩ * (x.val 0 * y.val 2 - x.val 2 * y.val 0) +
      ω.val₁ ⟨vec3 1 0 0⟩ ⟨vec3 0 1 0⟩ * (x.val 0 * y.val 1 - x.val 1 * y.val 0) := by
  let e₀ : Coord31 K α := ⟨vec3 1 0 0⟩
  let e₁ : Coord31 K α := ⟨vec3 0 1 0⟩
  let e₂ : Coord31 K α := ⟨vec3 0 0 1⟩
  have hcoord : ∀ z : Coord31 K α, z = z.val 0 • e₀ + z.val 1 • e₁ + z.val 2 • e₂ := fun z ↦ by
    ext i; fin_cases i <;> simp [e₀, e₁, e₂]
  have hs01 : ω.val₁ e₁ e₀ = -ω.val₁ e₀ e₁ := ω.val₁_skew _ _
  have hs02 : ω.val₁ e₂ e₀ = -ω.val₁ e₀ e₂ := ω.val₁_skew _ _
  have hs12 : ω.val₁ e₂ e₁ = -ω.val₁ e₁ e₂ := ω.val₁_skew _ _
  rw [hcoord x, hcoord y]
  simp only [CompatibleTwoCocycle.val₁_add_left, CompatibleTwoCocycle.val₁_add_right,
    CompatibleTwoCocycle.val₁_smul_left, CompatibleTwoCocycle.val₁_smul_right,
    CompatibleTwoCocycle.val₁_self, hs01, hs02, hs12,
    CoordCompatibleLie.add_val, CoordCompatibleLie.smul_val, Pi.add_apply, Pi.smul_apply,
    e₀, e₁, e₂, vec3_zero, vec3_one, vec3_two, smul_eq_mul]
  ring

private theorem coord31_eval₂ {K : Type u} [Field K] (α : K)
    (ω : CompatibleTwoCocycle K (Coord31 K α) K) (x y : Coord31 K α) :
    ω.val₂ x y =
      ω.val₂ ⟨vec3 0 1 0⟩ ⟨vec3 0 0 1⟩ * (x.val 1 * y.val 2 - x.val 2 * y.val 1) +
      ω.val₂ ⟨vec3 1 0 0⟩ ⟨vec3 0 0 1⟩ * (x.val 0 * y.val 2 - x.val 2 * y.val 0) +
      ω.val₂ ⟨vec3 1 0 0⟩ ⟨vec3 0 1 0⟩ * (x.val 0 * y.val 1 - x.val 1 * y.val 0) := by
  let e₀ : Coord31 K α := ⟨vec3 1 0 0⟩
  let e₁ : Coord31 K α := ⟨vec3 0 1 0⟩
  let e₂ : Coord31 K α := ⟨vec3 0 0 1⟩
  have hcoord : ∀ z : Coord31 K α, z = z.val 0 • e₀ + z.val 1 • e₁ + z.val 2 • e₂ := fun z ↦ by
    ext i; fin_cases i <;> simp [e₀, e₁, e₂]
  have hs01 : ω.val₂ e₁ e₀ = -ω.val₂ e₀ e₁ := ω.val₂_skew _ _
  have hs02 : ω.val₂ e₂ e₀ = -ω.val₂ e₀ e₂ := ω.val₂_skew _ _
  have hs12 : ω.val₂ e₂ e₁ = -ω.val₂ e₁ e₂ := ω.val₂_skew _ _
  rw [hcoord x, hcoord y]
  simp only [CompatibleTwoCocycle.val₂_add_left, CompatibleTwoCocycle.val₂_add_right,
    CompatibleTwoCocycle.val₂_smul_left, CompatibleTwoCocycle.val₂_smul_right,
    CompatibleTwoCocycle.val₂_self, hs01, hs02, hs12,
    CoordCompatibleLie.add_val, CoordCompatibleLie.smul_val, Pi.add_apply, Pi.smul_apply,
    e₀, e₁, e₂, vec3_zero, vec3_one, vec3_two, smul_eq_mul]
  ring

private theorem coord31_mem_center_iff {K : Type u} [Field K] (α : K) (x : Coord31 K α) :
    x ∈ (center K (Coord31 K α)).toSubmodule ↔ x.val 0 = 0 ∧ x.val 1 = 0 := by
  rw [mem_center_iff]
  refine ⟨fun ⟨h1, _⟩ ↦ ⟨?_, ?_⟩, fun ⟨h0, h1⟩ ↦ ⟨fun y ↦ ?_, fun y ↦ ?_⟩⟩
  · have h := congr_arg (fun z ↦ z.val 2) (h1 ⟨vec3 0 1 0⟩)
    simp only [bracket₁_coord3Param_val] at h
    simpa [mkBilin3Param_apply] using h
  · have h := congr_arg (fun z ↦ z.val 2) (h1 ⟨vec3 1 0 0⟩)
    simp only [bracket₁_coord3Param_val] at h
    simpa [mkBilin3Param_apply] using h
  · ext i; simp only [bracket₁_coord3Param_val, CoordCompatibleLie.zero_val, Pi.zero_apply]
    fin_cases i <;> simp [mkBilin3Param_apply, h0, h1]
  · ext i; simp only [bracket₂_coord3Param_val, CoordCompatibleLie.zero_val, Pi.zero_apply]
    fin_cases i <;> simp [mkBilin3Param_apply, h0, h1]

/-- **Section 4.4 (`Coord31` admissibility criterion)**: a `2`-cocycle on `ncl3_2 K` or
`ncl3_4 K α` is admissible iff at least one of its four non-`Δ₀₁` basis coordinates is nonzero. -/
theorem coord3_1_α_admissible_iff {K : Type u} [Field K] (α : K)
    (ω : CompatibleTwoCocycle K (ncl3_4 K α) K) :
    ω.IsAdmissible ↔
      ω.val₁ ⟨vec3 0 1 0⟩ ⟨vec3 0 0 1⟩ ≠ 0 ∨
      ω.val₁ ⟨vec3 1 0 0⟩ ⟨vec3 0 0 1⟩ ≠ 0 ∨
      ω.val₂ ⟨vec3 0 1 0⟩ ⟨vec3 0 0 1⟩ ≠ 0 ∨
      ω.val₂ ⟨vec3 1 0 0⟩ ⟨vec3 0 0 1⟩ ≠ 0 := by
  rw [isAdmissible_iff_center_inf_annihilator_eq_bot]
  constructor
  · intro hbot
    by_contra h0
    push Not at h0
    rcases h0 with ⟨ha1, hb1, ha2, hb2⟩
    let e₂ : Coord31 K α := ⟨vec3 0 0 1⟩
    have he₂Z : e₂ ∈ (center K (Coord31 K α)).toSubmodule :=
      (coord31_mem_center_iff α e₂).mpr ⟨rfl, rfl⟩
    have he₂ann : e₂ ∈ ω.annihilator := by
      rw [CompatibleTwoCocycle.mem_annihilator_iff]
      refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
      · rw [coord31_eval₁]; simp [e₂, ha1, hb1]
      · rw [coord31_eval₂]; simp [e₂, ha2, hb2]
    have hmem : e₂ ∈ (center K (Coord31 K α)).toSubmodule ⊓ ω.annihilator := ⟨he₂Z, he₂ann⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact one_ne_zero (congr_arg (fun z ↦ z.val 2) hmem)
  · intro hne
    rw [eq_bot_iff]
    rintro x ⟨hxZ, hxann⟩
    rcases (coord31_mem_center_iff α x).mp hxZ with ⟨hx0, hx1⟩
    change x ∈ ω.annihilator at hxann
    rw [CompatibleTwoCocycle.mem_annihilator_iff] at hxann
    have hx2 : x.val 2 = 0 := by
      have ha1 : x.val 2 * ω.val₁ ⟨vec3 0 1 0⟩ ⟨vec3 0 0 1⟩ = 0 := by
        have h := hxann.1 ⟨vec3 0 1 0⟩
        rw [coord31_eval₁] at h
        simp only [hx0, hx1, vec3_zero, vec3_one, vec3_two] at h
        linear_combination -h
      have hb1 : x.val 2 * ω.val₁ ⟨vec3 1 0 0⟩ ⟨vec3 0 0 1⟩ = 0 := by
        have h := hxann.1 ⟨vec3 1 0 0⟩
        rw [coord31_eval₁] at h
        simp only [hx0, hx1, vec3_zero, vec3_one, vec3_two] at h
        linear_combination -h
      have ha2 : x.val 2 * ω.val₂ ⟨vec3 0 1 0⟩ ⟨vec3 0 0 1⟩ = 0 := by
        have h := hxann.2 ⟨vec3 0 1 0⟩
        rw [coord31_eval₂] at h
        simp only [hx0, hx1, vec3_zero, vec3_one, vec3_two] at h
        linear_combination -h
      have hb2 : x.val 2 * ω.val₂ ⟨vec3 1 0 0⟩ ⟨vec3 0 0 1⟩ = 0 := by
        have h := hxann.2 ⟨vec3 1 0 0⟩
        rw [coord31_eval₂] at h
        simp only [hx0, hx1, vec3_zero, vec3_one, vec3_two] at h
        linear_combination -h
      rcases hne with h | h | h | h
      · exact (mul_eq_zero.mp ha1).resolve_right h
      · exact (mul_eq_zero.mp hb1).resolve_right h
      · exact (mul_eq_zero.mp ha2).resolve_right h
      · exact (mul_eq_zero.mp hb2).resolve_right h
    rw [Submodule.mem_bot]
    ext i; fin_cases i <;> assumption

private def coord31AltBilin {K : Type u} [Field K] (α a b c : K) :
    Coord31 K α →ₗ[K] Coord31 K α →ₗ[K] K where
  toFun x :=
    { toFun := fun y ↦
        a * (x.val 1 * y.val 2 - x.val 2 * y.val 1) +
        b * (x.val 0 * y.val 2 - x.val 2 * y.val 0) +
        c * (x.val 0 * y.val 1 - x.val 1 * y.val 0)
      map_add' := fun _ _ ↦ by simp; ring
      map_smul' := fun _ _ ↦ by simp; ring }
  map_add' _ _ := by ext y; simp; ring
  map_smul' _ _ := by ext y; simp; ring

private def cocycleCoord31OfVec {K : Type u} [Field K] (α : K) (v : Fin 5 → K) :
    CompatibleTwoCocycle K (Coord31 K α) K :=
  CompatibleTwoCocycle.ofBilin
    (coord31AltBilin α (v 0) (v 1) 0)
    (coord31AltBilin α (v 2) (v 3) (v 4))
    (fun x ↦ by simp only [LinearMap.coe_mk, AddHom.coe_mk, coord31AltBilin]; ring)
    (fun x ↦ by simp only [LinearMap.coe_mk, AddHom.coe_mk, coord31AltBilin]; ring)
    (fun x y z ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, coord31AltBilin, bracket₁_coord3Param_val,
        mkBilin3Param_apply, vec3_zero, vec3_one, vec3_two]
      ring)
    (fun x y z ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, coord31AltBilin, bracket₂_coord3Param_val,
        mkBilin3Param_apply, vec3_zero, vec3_one, vec3_two]
      ring)
    (fun x y z ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, coord31AltBilin, bracket₁_coord3Param_val,
        bracket₂_coord3Param_val, mkBilin3Param_apply, vec3_zero, vec3_one, vec3_two]
      ring)

@[simp]
private theorem cocycleCoord31OfVec_val₁ {K : Type u} [Field K] (α : K) (v : Fin 5 → K)
    (x y : Coord31 K α) :
    (cocycleCoord31OfVec α v).val₁ x y =
      v 0 * (x.val 1 * y.val 2 - x.val 2 * y.val 1) +
      v 1 * (x.val 0 * y.val 2 - x.val 2 * y.val 0) := by
  simp [cocycleCoord31OfVec, coord31AltBilin]

@[simp]
private theorem cocycleCoord31OfVec_val₂ {K : Type u} [Field K] (α : K) (v : Fin 5 → K)
    (x y : Coord31 K α) :
    (cocycleCoord31OfVec α v).val₂ x y =
      v 2 * (x.val 1 * y.val 2 - x.val 2 * y.val 1) +
      v 3 * (x.val 0 * y.val 2 - x.val 2 * y.val 0) +
      v 4 * (x.val 0 * y.val 1 - x.val 1 * y.val 0) := by
  simp [cocycleCoord31OfVec, coord31AltBilin]

/-- **Section 4.4 (`H²(NCL₃,₄^α, K) ≃ₗ[K] (Fin 5 → K)`)**: explicit 5-dimensional linear
identification of the second cohomology of `ncl3_4 K α` (and `ncl3_2 K` at `α = 0`). -/
noncomputable def secondCohomologyNcl34Equiv {K : Type u} [Field K] (α : K) :
    CompatibleSecondCohomology K (ncl3_4 K α) K ≃ₗ[K] (Fin 5 → K) :=
  let φ : CompatibleTwoCocycle K (Coord31 K α) K →ₗ[K] (Fin 5 → K) :=
    { toFun := fun ω ↦
        ![ω.val₁ ⟨vec3 0 1 0⟩ ⟨vec3 0 0 1⟩,
          ω.val₁ ⟨vec3 1 0 0⟩ ⟨vec3 0 0 1⟩,
          ω.val₂ ⟨vec3 0 1 0⟩ ⟨vec3 0 0 1⟩,
          ω.val₂ ⟨vec3 1 0 0⟩ ⟨vec3 0 0 1⟩,
          ω.val₂ ⟨vec3 1 0 0⟩ ⟨vec3 0 1 0⟩ - α * ω.val₁ ⟨vec3 1 0 0⟩ ⟨vec3 0 1 0⟩]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring }
  have hker : LinearMap.ker φ = CompatibleTwoCoboundary K (Coord31 K α) K := by
    ext ω
    rw [LinearMap.mem_ker, mem_compatibleTwoCoboundary_iff]
    constructor
    · intro h0
      have ha1 : ω.val₁ ⟨vec3 0 1 0⟩ ⟨vec3 0 0 1⟩ = 0 := congr_fun h0 0
      have hb1 : ω.val₁ ⟨vec3 1 0 0⟩ ⟨vec3 0 0 1⟩ = 0 := congr_fun h0 1
      have ha2 : ω.val₂ ⟨vec3 0 1 0⟩ ⟨vec3 0 0 1⟩ = 0 := congr_fun h0 2
      have hb2 : ω.val₂ ⟨vec3 1 0 0⟩ ⟨vec3 0 0 1⟩ = 0 := congr_fun h0 3
      have hc : ω.val₂ ⟨vec3 1 0 0⟩ ⟨vec3 0 1 0⟩ =
          α * ω.val₁ ⟨vec3 1 0 0⟩ ⟨vec3 0 1 0⟩ :=
        sub_eq_zero.mp (congr_fun h0 4)
      let c₁ := ω.val₁ ⟨vec3 1 0 0⟩ ⟨vec3 0 1 0⟩
      refine ⟨{ toFun := fun x ↦ c₁ * x.val 2
                map_add' := fun _ _ ↦ by simp [mul_add]
                map_smul' := fun _ _ ↦ by simp; ring }, ?_⟩
      ext x y
      · rw [d₁₂Compatible_val₁, coord31_eval₁]
        simp only [LinearMap.coe_mk, AddHom.coe_mk, bracket₁_coord3Param_val, mkBilin3Param_apply,
          vec3_two, one_mul, ha1, hb1, zero_mul, zero_add]
        dsimp only [c₁]
      · rw [d₁₂Compatible_val₂, coord31_eval₂]
        simp only [LinearMap.coe_mk, AddHom.coe_mk, bracket₂_coord3Param_val, mkBilin3Param_apply,
          vec3_two, ha2, hb2, zero_mul, zero_add, hc]
        dsimp only [c₁]; ring
    · rintro ⟨ψ, rfl⟩
      have hz1 : (⁅(⟨vec3 0 1 0⟩ : Coord31 K α), ⟨vec3 0 0 1⟩⁆₁ : Coord31 K α) = 0 := by
        ext k
        simp only [bracket₁_coord3Param_val, mkBilin3Param_apply,
          CoordCompatibleLie.zero_val, Pi.zero_apply]
        fin_cases k <;> simp
      have hz2 : (⁅(⟨vec3 1 0 0⟩ : Coord31 K α), ⟨vec3 0 0 1⟩⁆₁ : Coord31 K α) = 0 := by
        ext k
        simp only [bracket₁_coord3Param_val, mkBilin3Param_apply,
          CoordCompatibleLie.zero_val, Pi.zero_apply]
        fin_cases k <;> simp
      have hz3 : (⁅(⟨vec3 0 1 0⟩ : Coord31 K α), ⟨vec3 0 0 1⟩⁆₂ : Coord31 K α) = 0 := by
        ext k
        simp only [bracket₂_coord3Param_val, mkBilin3Param_apply,
          CoordCompatibleLie.zero_val, Pi.zero_apply]
        fin_cases k <;> simp
      have hz4 : (⁅(⟨vec3 1 0 0⟩ : Coord31 K α), ⟨vec3 0 0 1⟩⁆₂ : Coord31 K α) = 0 := by
        ext k
        simp only [bracket₂_coord3Param_val, mkBilin3Param_apply,
          CoordCompatibleLie.zero_val, Pi.zero_apply]
        fin_cases k <;> simp
      have h5 : (⁅(⟨vec3 1 0 0⟩ : Coord31 K α), ⟨vec3 0 1 0⟩⁆₂ : Coord31 K α) =
          α • (⁅(⟨vec3 1 0 0⟩ : Coord31 K α), ⟨vec3 0 1 0⟩⁆₁ : Coord31 K α) := by
        ext k; simp only [bracket₁_coord3Param_val, bracket₂_coord3Param_val, mkBilin3Param_apply,
          CoordCompatibleLie.smul_val, Pi.smul_apply, smul_eq_mul]; fin_cases k <;> simp
      ext i; fin_cases i <;>
        simp [φ, d₁₂Compatible_val₁, d₁₂Compatible_val₂, hz1, hz2, hz3, hz4, h5]
  have hsurj : Function.Surjective φ := fun v ↦
    ⟨cocycleCoord31OfVec α v, by ext i; fin_cases i <;> simp [φ]⟩
  let qMap : CompatibleSecondCohomology K (Coord31 K α) K →ₗ[K] (Fin 5 → K) :=
    Submodule.liftQ (CompatibleTwoCoboundary K (Coord31 K α) K) φ (le_of_eq hker.symm)
  LinearEquiv.ofBijective qMap
    ⟨by
      dsimp only [qMap]
      rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ_eq_bot _ _ _ (le_of_eq hker)],
     fun v ↦ by
      obtain ⟨ω, rfl⟩ := hsurj v
      exact ⟨secondCohomologyMk K (Coord31 K α) K ω, by
        rw [secondCohomologyMk_apply]; exact Submodule.liftQ_apply _ _ _⟩⟩

/-- **Section 4.4 (`dim H²(NCL₃,₄^α, K) = 5`)**. -/
theorem finrank_secondCohomology_ncl3_4 {K : Type u} [Field K] (α : K) :
    Module.finrank K (CompatibleSecondCohomology K (ncl3_4 K α) K) = 5 := by
  rw [(secondCohomologyNcl34Equiv α).finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- **Section 4.4 (`dim H²(NCL₃,₂, K) = 5`)**. -/
theorem finrank_secondCohomology_ncl3_2 {K : Type u} [Field K] :
    Module.finrank K (CompatibleSecondCohomology K (ncl3_2 K) K) = 5 :=
  finrank_secondCohomology_ncl3_4 0

/-- **Section 4.4 (`dim H²(NCL₃,₃, K) = 5`)**. -/
theorem finrank_secondCohomology_ncl3_3 {K : Type u} [Field K] :
    Module.finrank K (CompatibleSecondCohomology K (ncl3_3 K) K) = 5 := by
  let φ : CompatibleLieSkewEquiv K (ncl3_3 K) (ncl3_2 K) :=
    { toFun := fun x ↦ ⟨x.val⟩
      invFun := fun y ↦ ⟨y.val⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r x ↦ by ext i; simp
      map_bracket₁₂' := fun _ _ ↦ by ext i; dsimp
      map_bracket₂₁' := fun _ _ ↦ by ext i; dsimp }
  rw [(switchSecondCohomologySkewEquiv (V := K) φ).symm.finrank_eq]
  exact finrank_secondCohomology_ncl3_2

/-- Every admissible `1`-dimensional central extension of `ncl3_4 K α` (and `ncl3_2 K` at `α = 0`)
has no central components. -/
theorem coord3_1_α_admissible_not_hasCentralComponent {K : Type u} [Field K] (α : K)
    (ω : CompatibleTwoCocycle K (ncl3_4 K α) K) (hω : ω.IsAdmissible) :
    ¬ HasCentralComponent K (CompatibleCentralExtension K (ncl3_4 K α) K ω) := by
  let e1 : K ≃ₗ[K] (Fin 1 → K) := (LinearEquiv.funUnique (Fin 1) K K).symm
  let ω' := cocycleTransport CompatibleLieEquiv.refl e1 ω
  have hω' : ω'.IsAdmissible := cocycleTransport_isAdmissible CompatibleLieEquiv.refl e1 hω
  let Φ : CompatibleLieEquiv K (CompatibleCentralExtension K (ncl3_4 K α) K ω)
      (CompatibleCentralExtension K (ncl3_4 K α) (Fin 1 → K) ω') :=
    centralExtensionTransportEquiv CompatibleLieEquiv.refl e1 ω
  intro hc
  have hc' := hasCentralComponent_of_equiv Φ hc
  rw [hasCentralComponent_centralExtension_iff (Pi.basisFun K (Fin 1)) hω'] at hc'
  apply hc'
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  fin_cases i
  have hmk : secondCohomologyMk K (ncl3_4 K α) K
      (cocycleComponent (Pi.basisFun K (Fin 1)) ω' 0) ≠ 0 := by
    intro h0
    obtain ⟨ψ, hψ⟩ := (secondCohomologyMk_eq_iff (R := K) (L := ncl3_4 K α) (V := K)).mp
      (h0.trans (map_zero _).symm)
    have hsub : cocycleComponent (Pi.basisFun K (Fin 1)) ω' 0 =
        d₁₂Compatible K (ncl3_4 K α) K ψ := by
      simpa using hψ.symm
    have hrefl : ∀ z : ncl3_4 K α, (CompatibleLieEquiv.refl (R := K)).symm z = z := fun z ↦ by
      have h := (CompatibleLieEquiv.refl (R := K) (L := ncl3_4 K α)).symm_apply_apply z
      rwa [CompatibleLieEquiv.refl_apply] at h
    have heq : cocycleComponent (Pi.basisFun K (Fin 1)) ω' 0 = ω := by
      ext x y <;> simp [ω', e1, hrefl, cocycleComponent_val₁, cocycleComponent_val₂]
    rw [heq] at hsub
    have hz11 : (⁅(⟨vec3 0 1 0⟩ : ncl3_4 K α), ⟨vec3 0 0 1⟩⁆₁ : ncl3_4 K α) = 0 := by
      ext k; simp only [bracket₁_coord3Param_val, mkBilin3Param_apply, CoordCompatibleLie.zero_val,
        Pi.zero_apply]; fin_cases k <;> simp
    have hz01 : (⁅(⟨vec3 1 0 0⟩ : ncl3_4 K α), ⟨vec3 0 0 1⟩⁆₁ : ncl3_4 K α) = 0 := by
      ext k; simp only [bracket₁_coord3Param_val, mkBilin3Param_apply, CoordCompatibleLie.zero_val,
        Pi.zero_apply]; fin_cases k <;> simp
    have hz12 : (⁅(⟨vec3 0 1 0⟩ : ncl3_4 K α), ⟨vec3 0 0 1⟩⁆₂ : ncl3_4 K α) = 0 := by
      ext k; simp only [bracket₂_coord3Param_val, mkBilin3Param_apply, CoordCompatibleLie.zero_val,
        Pi.zero_apply]; fin_cases k <;> simp
    have hz02 : (⁅(⟨vec3 1 0 0⟩ : ncl3_4 K α), ⟨vec3 0 0 1⟩⁆₂ : ncl3_4 K α) = 0 := by
      ext k; simp only [bracket₂_coord3Param_val, mkBilin3Param_apply, CoordCompatibleLie.zero_val,
        Pi.zero_apply]; fin_cases k <;> simp
    have h12 : ω.val₁ ⟨vec3 0 1 0⟩ ⟨vec3 0 0 1⟩ = 0 := by
      have h := congr_arg (fun θ ↦ θ.val₁ ⟨vec3 0 1 0⟩ ⟨vec3 0 0 1⟩) hsub
      simpa [d₁₂Compatible_val₁, hz11] using h
    have h02 : ω.val₁ ⟨vec3 1 0 0⟩ ⟨vec3 0 0 1⟩ = 0 := by
      have h := congr_arg (fun θ ↦ θ.val₁ ⟨vec3 1 0 0⟩ ⟨vec3 0 0 1⟩) hsub
      simpa [d₁₂Compatible_val₁, hz01] using h
    have h12_2 : ω.val₂ ⟨vec3 0 1 0⟩ ⟨vec3 0 0 1⟩ = 0 := by
      have h := congr_arg (fun θ ↦ θ.val₂ ⟨vec3 0 1 0⟩ ⟨vec3 0 0 1⟩) hsub
      simpa [d₁₂Compatible_val₂, hz12] using h
    have h02_2 : ω.val₂ ⟨vec3 1 0 0⟩ ⟨vec3 0 0 1⟩ = 0 := by
      have h := congr_arg (fun θ ↦ θ.val₂ ⟨vec3 1 0 0⟩ ⟨vec3 0 0 1⟩) hsub
      simpa [d₁₂Compatible_val₂, hz02] using h
    rcases (coord3_1_α_admissible_iff α ω).mp hω with h | h | h | h
    · exact h h12
    · exact h h02
    · exact h h12_2
    · exact h h02_2
  have hg0 : g 0 • secondCohomologyMk K (ncl3_4 K α) K
      (cocycleComponent (Pi.basisFun K (Fin 1)) ω' 0) = 0 := by
    simpa using hg
  exact (smul_eq_zero.mp hg0).resolve_right hmk

private theorem mkCoord31ExtIso {K : Type u} [Field K] {α : K}
    {ω : CompatibleTwoCocycle K (Coord31 K α) K}
    (p₀ p₁ p₂ : CompatibleCentralExtension K (Coord31 K α) K ω)
    (s : K) (hs : s ≠ 0) (hp₂_ne : p₂.base.val 2 ≠ 0)
    (d₁ c' d'₁ d'₂ d'₃ : K)
    (h01_1 : (⁅p₀, p₁⁆₁ : CompatibleCentralExtension K (Coord31 K α) K ω) = p₂)
    (h12_1 : (⁅p₁, p₂⁆₁ : CompatibleCentralExtension K (Coord31 K α) K ω) = d₁ • ⟨0, s⟩)
    (h02_1 : (⁅p₀, p₂⁆₁ : CompatibleCentralExtension K (Coord31 K α) K ω) = 0)
    (h01_2 : (⁅p₀, p₁⁆₂ : CompatibleCentralExtension K (Coord31 K α) K ω) =
      c' • p₂ + d'₃ • ⟨0, s⟩)
    (h12_2 : (⁅p₁, p₂⁆₂ : CompatibleCentralExtension K (Coord31 K α) K ω) = d'₁ • ⟨0, s⟩)
    (h02_2 : (⁅p₀, p₂⁆₂ : CompatibleCentralExtension K (Coord31 K α) K ω) = d'₂ • ⟨0, s⟩) :
    Nonempty (CompatibleLieEquiv K
      (CompatibleCentralExtension K (Coord31 K α) K ω)
      (CoordCompatibleLie K 4 (mkBilin4Param K 1 d₁ 0 0) (mkBilin4Param K c' d'₁ d'₂ d'₃))) := by
  let L4 := CoordCompatibleLie K 4 (mkBilin4Param K 1 d₁ 0 0) (mkBilin4Param K c' d'₁ d'₂ d'₃)
  let e₃ : CompatibleCentralExtension K (Coord31 K α) K ω := ⟨0, s⟩
  let g : L4 →ₗ[K] CompatibleCentralExtension K (Coord31 K α) K ω :=
    { toFun := fun q ↦ q.val 0 • p₀ + q.val 1 • p₁ + q.val 2 • p₂ + q.val 3 • e₃
      map_add' := fun x y ↦ by
        simp only [L4, CoordCompatibleLie.add_val, Pi.add_apply, add_smul]
        abel
      map_smul' := fun r x ↦ by
        simp only [L4, CoordCompatibleLie.smul_val, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        module }
  have hp₂_0 : p₂.base.val 0 = 0 := by
    have h := congr_arg (fun p ↦ p.base.val 0) h01_1
    simpa [CompatibleCentralExtension.bracket₁_apply, bracket₁_coord3Param_val] using h.symm
  have hp₂_1 : p₂.base.val 1 = 0 := by
    have h := congr_arg (fun p ↦ p.base.val 1) h01_1
    simpa [CompatibleCentralExtension.bracket₁_apply, bracket₁_coord3Param_val] using h.symm
  have hdet : p₀.base.val 0 * p₁.base.val 1 - p₀.base.val 1 * p₁.base.val 0 = p₂.base.val 2 := by
    have h := congr_arg (fun p ↦ p.base.val 2) h01_1
    simpa [CompatibleCentralExtension.bracket₁_apply, bracket₁_coord3Param_val,
      mkBilin3Param_apply] using h
  have hdet_ne : p₀.base.val 0 * p₁.base.val 1 - p₀.base.val 1 * p₁.base.val 0 ≠ 0 := by
    rwa [hdet]
  have hg_inj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    have hbase : q.val 0 • p₀.base + q.val 1 • p₁.base + q.val 2 • p₂.base = 0 := by
      have h := congr_arg CompatibleCentralExtension.base hq
      simpa [g, e₃] using h
    have hrow0 : q.val 0 * p₀.base.val 0 + q.val 1 * p₁.base.val 0 = 0 := by
      have h := congr_arg (fun z : Coord31 K α ↦ z.val 0) hbase
      simpa [hp₂_0] using h
    have hrow1 : q.val 0 * p₀.base.val 1 + q.val 1 * p₁.base.val 1 = 0 := by
      have h := congr_arg (fun z : Coord31 K α ↦ z.val 1) hbase
      simpa [hp₂_1] using h
    have hq0 : q.val 0 = 0 := by
      have hm : (p₀.base.val 0 * p₁.base.val 1 - p₀.base.val 1 * p₁.base.val 0) * q.val 0 = 0 := by
        linear_combination p₁.base.val 1 * hrow0 - p₁.base.val 0 * hrow1
      exact (mul_eq_zero.mp hm).resolve_left hdet_ne
    have hq1 : q.val 1 = 0 := by
      have hm : (p₀.base.val 0 * p₁.base.val 1 - p₀.base.val 1 * p₁.base.val 0) * q.val 1 = 0 := by
        linear_combination p₀.base.val 0 * hrow1 - p₀.base.val 1 * hrow0
      exact (mul_eq_zero.mp hm).resolve_left hdet_ne
    have hq2 : q.val 2 = 0 := by
      have hrow2 := congr_arg (fun z : Coord31 K α ↦ z.val 2) hbase
      simp only [CoordCompatibleLie.add_val, CoordCompatibleLie.smul_val, Pi.add_apply,
        Pi.smul_apply, hq0, hq1, zero_mul, zero_add, smul_eq_mul,
        CoordCompatibleLie.zero_val, Pi.zero_apply] at hrow2
      exact (mul_eq_zero.mp hrow2).resolve_right hp₂_ne
    have hq3 : q.val 3 = 0 := by
      have hfib := congr_arg CompatibleCentralExtension.fiber hq
      simp only [g, LinearMap.coe_mk, AddHom.coe_mk, hq0, hq1, hq2, zero_smul, zero_add,
        CompatibleCentralExtension.smul_fiber, smul_eq_mul, e₃,
        CompatibleCentralExtension.zero_fiber] at hfib
      exact (mul_eq_zero.mp hfib).resolve_right hs
    ext i; fin_cases i <;> assumption
  have : FiniteDimensional K (CompatibleCentralExtension K (Coord31 K α) K ω) :=
    (CompatibleCentralExtension.linearEquiv ω).symm.finiteDimensional
  have hfin : Module.finrank K L4 =
      Module.finrank K (CompatibleCentralExtension K (Coord31 K α) K ω) := by
    rw [CoordCompatibleLie.finrank_eq, (CompatibleCentralExtension.linearEquiv ω).finrank_eq,
      Module.finrank_prod, CoordCompatibleLie.finrank_eq, Module.finrank_self]
  let eLin : L4 ≃ₗ[K] CompatibleCentralExtension K (Coord31 K α) K ω :=
    LinearEquiv.ofBijective g
      ⟨hg_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hg_inj⟩
  have he₃Z : e₃ ∈ (center K (CompatibleCentralExtension K (Coord31 K α) K ω)).toSubmodule := by
    rw [mem_center_compatibleCentralExtension]
    exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  have he₃_l1 : ∀ z, (⁅e₃, z⁆₁ : CompatibleCentralExtension K (Coord31 K α) K ω) = 0 :=
    ((mem_center_iff K _ e₃).mp he₃Z).1
  have he₃_r1 : ∀ z, (⁅z, e₃⁆₁ : CompatibleCentralExtension K (Coord31 K α) K ω) = 0 := fun z ↦ by
    rw [bracket₁_skew, he₃_l1, neg_zero]
  have he₃_l2 : ∀ z, (⁅e₃, z⁆₂ : CompatibleCentralExtension K (Coord31 K α) K ω) = 0 :=
    ((mem_center_iff K _ e₃).mp he₃Z).2
  have he₃_r2 : ∀ z, (⁅z, e₃⁆₂ : CompatibleCentralExtension K (Coord31 K α) K ω) = 0 := fun z ↦ by
    rw [bracket₂_skew, he₃_l2, neg_zero]
  have h10_1 : (⁅p₁, p₀⁆₁ : CompatibleCentralExtension K (Coord31 K α) K ω) = -p₂ := by
    rw [bracket₁_skew, h01_1]
  have h21_1 : (⁅p₂, p₁⁆₁ : CompatibleCentralExtension K (Coord31 K α) K ω) = -(d₁ • e₃) := by
    rw [bracket₁_skew, h12_1]
  have h20_1 : (⁅p₂, p₀⁆₁ : CompatibleCentralExtension K (Coord31 K α) K ω) = 0 := by
    rw [bracket₁_skew, h02_1, neg_zero]
  have h10_2 : (⁅p₁, p₀⁆₂ : CompatibleCentralExtension K (Coord31 K α) K ω) =
      -(c' • p₂ + d'₃ • e₃) := by
    rw [bracket₂_skew, h01_2]
  have h21_2 : (⁅p₂, p₁⁆₂ : CompatibleCentralExtension K (Coord31 K α) K ω) = -(d'₁ • e₃) := by
    rw [bracket₂_skew, h12_2]
  have h20_2 : (⁅p₂, p₀⁆₂ : CompatibleCentralExtension K (Coord31 K α) K ω) = -(d'₂ • e₃) := by
    rw [bracket₂_skew, h02_2]
  let Φ : CompatibleLieEquiv K L4 (CompatibleCentralExtension K (Coord31 K α) K ω) :=
    { toLinearEquiv := eLin
      map_bracket₁' := fun x y ↦ by
        change g ⁅x, y⁆₁ = ⁅g x, g y⁆₁
        have hl : (⁅x, y⁆₁ : L4).val = vec4 0 0 (x.val 0 * y.val 1 - x.val 1 * y.val 0)
            (d₁ * (x.val 1 * y.val 2 - x.val 2 * y.val 1)) := by
          simp [L4]
        have hgxy : g ⁅x, y⁆₁ =
            (x.val 0 * y.val 1 - x.val 1 * y.val 0) • p₂ +
            (d₁ * (x.val 1 * y.val 2 - x.val 2 * y.val 1)) • e₃ := by
          change (⁅x, y⁆₁ : L4).val 0 • p₀ + (⁅x, y⁆₁ : L4).val 1 • p₁ +
            (⁅x, y⁆₁ : L4).val 2 • p₂ + (⁅x, y⁆₁ : L4).val 3 • e₃ = _
          rw [hl, vec4_zero, vec4_one, vec4_two, vec4_three, zero_smul, zero_smul,
            zero_add, zero_add]
        rw [hgxy]
        dsimp only [g, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [map_add, AddMonoidHom.add_apply, smul_bracket₁, bracket₁_smul,
          bracket₁_self_apply, he₃_l1, he₃_r1, h01_1, h10_1, h12_1, h21_1, h02_1, h20_1,
          smul_zero, add_zero, zero_add]
        module
      map_bracket₂' := fun x y ↦ by
        change g ⁅x, y⁆₂ = ⁅g x, g y⁆₂
        have hl : (⁅x, y⁆₂ : L4).val = vec4 0 0 (c' * (x.val 0 * y.val 1 - x.val 1 * y.val 0))
            (d'₁ * (x.val 1 * y.val 2 - x.val 2 * y.val 1) +
             d'₂ * (x.val 0 * y.val 2 - x.val 2 * y.val 0) +
             d'₃ * (x.val 0 * y.val 1 - x.val 1 * y.val 0)) := by
          simp [L4]
        have hgxy : g ⁅x, y⁆₂ =
            (c' * (x.val 0 * y.val 1 - x.val 1 * y.val 0)) • p₂ +
            (d'₁ * (x.val 1 * y.val 2 - x.val 2 * y.val 1) +
             d'₂ * (x.val 0 * y.val 2 - x.val 2 * y.val 0) +
             d'₃ * (x.val 0 * y.val 1 - x.val 1 * y.val 0)) • e₃ := by
          change (⁅x, y⁆₂ : L4).val 0 • p₀ + (⁅x, y⁆₂ : L4).val 1 • p₁ +
            (⁅x, y⁆₂ : L4).val 2 • p₂ + (⁅x, y⁆₂ : L4).val 3 • e₃ = _
          rw [hl, vec4_zero, vec4_one, vec4_two, vec4_three, zero_smul, zero_smul,
            zero_add, zero_add]
        rw [hgxy]
        dsimp only [g, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [map_add, AddMonoidHom.add_apply, smul_bracket₂, bracket₂_smul,
          bracket₂_self_apply, he₃_l2, he₃_r2, h01_2, h10_2, h12_2, h21_2, h02_2, h20_2,
          smul_zero, add_zero, zero_add]
        module }
  exact ⟨Φ.symm⟩

private def coord4SecondBracketIsoOfEq {K : Type u} [Field K]
    {c d₁ d₂ d₃ a₁ b₁ a₂ b₂ : K}
    (hc : a₁ = a₂) (hd : b₁ = b₂) :
    CompatibleLieEquiv K
      (CoordCompatibleLie K 4 (mkBilin4Param K c d₁ d₂ d₃) (mkBilin4Param K a₁ b₁ 0 0))
      (CoordCompatibleLie K 4 (mkBilin4Param K c d₁ d₂ d₃) (mkBilin4Param K a₂ b₂ 0 0)) := by
  subst hc; subst hd
  exact CompatibleLieEquiv.refl

private theorem coord31_base_norm {K : Type u} [Field K] (α : K)
    (ω : CompatibleTwoCocycle K (Coord31 K α) K)
    (h1 : ω.val₁ ⟨vec3 0 1 0⟩ ⟨vec3 0 0 1⟩ ≠ 0 ∨ ω.val₁ ⟨vec3 1 0 0⟩ ⟨vec3 0 0 1⟩ ≠ 0) :
    ∃ f₀ f₁ : Coord31 K α,
      (⁅f₀, f₁⁆₁ : Coord31 K α) = ⟨vec3 0 0 1⟩ ∧
      (⁅f₀, f₁⁆₂ : Coord31 K α) = α • ⟨vec3 0 0 1⟩ ∧
      ω.val₁ f₀ ⟨vec3 0 0 1⟩ = 0 ∧
      ω.val₁ f₁ ⟨vec3 0 0 1⟩ ≠ 0 := by
  let e₀ : Coord31 K α := ⟨vec3 1 0 0⟩
  let e₁ : Coord31 K α := ⟨vec3 0 1 0⟩
  let e₂ : Coord31 K α := ⟨vec3 0 0 1⟩
  let a₁ := ω.val₁ e₁ e₂
  let b₁ := ω.val₁ e₀ e₂
  by_cases ha : a₁ ≠ 0
  · have hsub : (e₀ - (b₁ / a₁) • e₁).val = vec3 1 (-(b₁ / a₁)) 0 := by
      ext j
      simp only [sub_eq_add_neg, CoordCompatibleLie.add_val, CoordCompatibleLie.neg_val,
        CoordCompatibleLie.smul_val, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      fin_cases j <;> simp [e₀, e₁]
    refine ⟨e₀ - (b₁ / a₁) • e₁, e₁, ?_, ?_, ?_, ha⟩
    · ext i; simp only [bracket₁_coord3Param_val, hsub]; fin_cases i <;> simp [e₁]
    · ext i
      simp only [bracket₂_coord3Param_val, hsub, CoordCompatibleLie.smul_val, Pi.smul_apply,
        smul_eq_mul]
      fin_cases i <;> simp [e₁]
    · rw [sub_eq_add_neg, ω.val₁_add_left, ω.val₁_neg_left, ω.val₁_smul_left, smul_eq_mul]
      change b₁ + -((b₁ / a₁) * a₁) = 0
      field_simp [ha]; ring
  · push Not at ha
    have hb : b₁ ≠ 0 := h1.resolve_left (not_not.mpr ha)
    refine ⟨e₁, -e₀, ?_, ?_, ha, ?_⟩
    · ext i; simp only [bracket₁_coord3Param_val]; fin_cases i <;> simp [e₀, e₁]
    · ext i; simp only [bracket₂_coord3Param_val, CoordCompatibleLie.smul_val, Pi.smul_apply]
      fin_cases i <;> simp [e₀, e₁]
    · simp only [ω.val₁_neg_left]; exact neg_ne_zero.mpr hb

/-- **Unified Section 4.4 orbit classification for `Coord31`**: every admissible `1`-dimensional
central extension of `ncl3_4 K α` (and `ncl3_2 K` at `α = 0`) is isomorphic to `ncl4_16 K α`,
`ncl4_17 K α`, `ncl4_18 K α β` (`β ≠ 0`), `ncl4_19 K α 1`, or `ncl4_21 K α`. -/
theorem coord3_1_α_admissible_ext_classification {K : Type u} [Field K] (α : K)
    (ω : CompatibleTwoCocycle K (ncl3_4 K α) K) (hω : ω.IsAdmissible) :
    Nonempty (CompatibleLieEquiv K
      (CompatibleCentralExtension K (ncl3_4 K α) K ω) (ncl4_16 K α)) ∨
    Nonempty (CompatibleLieEquiv K
      (CompatibleCentralExtension K (ncl3_4 K α) K ω) (ncl4_17 K α)) ∨
    (∃ β : K, β ≠ 0 ∧ Nonempty (CompatibleLieEquiv K
      (CompatibleCentralExtension K (ncl3_4 K α) K ω) (ncl4_18 K α β))) ∨
    Nonempty (CompatibleLieEquiv K
      (CompatibleCentralExtension K (ncl3_4 K α) K ω) (ncl4_19 K α 1)) ∨
    Nonempty (CompatibleLieEquiv K
      (CompatibleCentralExtension K (ncl3_4 K α) K ω) (ncl4_21 K α)) := by
  let e₀ : Coord31 K α := ⟨vec3 1 0 0⟩
  let e₁ : Coord31 K α := ⟨vec3 0 1 0⟩
  let e₂ : Coord31 K α := ⟨vec3 0 0 1⟩
  have he₂_2 : e₂.val 2 ≠ 0 := one_ne_zero
  have hz₁₂ : (⁅e₁, e₂⁆₁ : Coord31 K α) = 0 := by
    ext i; simp only [bracket₁_coord3Param_val]; fin_cases i <;> simp [e₁, e₂]
  have hz₀₂ : (⁅e₀, e₂⁆₁ : Coord31 K α) = 0 := by
    ext i; simp only [bracket₁_coord3Param_val]; fin_cases i <;> simp [e₀, e₂]
  have hz₁₂_2 : (⁅e₁, e₂⁆₂ : Coord31 K α) = 0 := by
    ext i; simp only [bracket₂_coord3Param_val]; fin_cases i <;> simp [e₁, e₂]
  have hz₀₂_2 : (⁅e₀, e₂⁆₂ : Coord31 K α) = 0 := by
    ext i; simp only [bracket₂_coord3Param_val]; fin_cases i <;> simp [e₀, e₂]
  by_cases h1 : ω.val₁ e₁ e₂ ≠ 0 ∨ ω.val₁ e₀ e₂ ≠ 0
  · obtain ⟨f₀, f₁, hf1, hf2, hf₀₂, hf₁₂⟩ := coord31_base_norm α ω h1
    have hfz₀ : (⁅f₀, e₂⁆₁ : Coord31 K α) = 0 := by
      ext i; simp only [bracket₁_coord3Param_val]; fin_cases i <;> simp [e₂]
    have hfz₁ : (⁅f₁, e₂⁆₁ : Coord31 K α) = 0 := by
      ext i; simp only [bracket₁_coord3Param_val]; fin_cases i <;> simp [e₂]
    have hfz₀_2 : (⁅f₀, e₂⁆₂ : Coord31 K α) = 0 := by
      ext i; simp only [bracket₂_coord3Param_val]; fin_cases i <;> simp [e₂]
    have hfz₁_2 : (⁅f₁, e₂⁆₂ : Coord31 K α) = 0 := by
      ext i; simp only [bracket₂_coord3Param_val]; fin_cases i <;> simp [e₂]
    let s₁ := ω.val₁ f₁ e₂
    let s₂ := ω.val₂ f₁ e₂
    let t₂ := ω.val₂ f₀ e₂
    have hs1_ne : s₁ ≠ 0 := hf₁₂
    by_cases ht2 : t₂ ≠ 0
    · right; right; right; left
      let f₁' := f₁ - (s₂ / t₂) • f₀
      have hf1' : (⁅f₀, f₁'⁆₁ : Coord31 K α) = e₂ := by
        simp only [f₁', map_sub, bracket₁_smul, bracket₁_self_apply, smul_zero, sub_zero, hf1]
        rfl
      have hf2' : (⁅f₀, f₁'⁆₂ : Coord31 K α) = α • e₂ := by
        simp only [f₁', map_sub, bracket₂_smul, bracket₂_self_apply, smul_zero, sub_zero, hf2]
        rfl
      have hfz₁' : (⁅f₁', e₂⁆₁ : Coord31 K α) = 0 := by
        ext i; simp only [bracket₁_coord3Param_val]; fin_cases i <;> simp [e₂]
      have hfz₁'_2 : (⁅f₁', e₂⁆₂ : Coord31 K α) = 0 := by
        ext i; simp only [bracket₂_coord3Param_val]; fin_cases i <;> simp [e₂]
      have hf₁'₂_1 : ω.val₁ f₁' e₂ = s₁ := by
        dsimp only [f₁', s₁]
        rw [sub_eq_add_neg, ω.val₁_add_left, ω.val₁_neg_left, ω.val₁_smul_left, smul_eq_mul,
          hf₀₂, mul_zero, neg_zero, add_zero]
      have hf₁'₂_2 : ω.val₂ f₁' e₂ = 0 := by
        dsimp only [f₁']
        rw [sub_eq_add_neg, ω.val₂_add_left, ω.val₂_neg_left, ω.val₂_smul_left, smul_eq_mul]
        change s₂ + -(s₂ / t₂ * t₂) = 0
        rw [div_mul_cancel₀ _ ht2, add_neg_cancel]
      let c₁' := ω.val₁ f₀ f₁'
      let c₂' := ω.val₂ f₀ f₁'
      let g₀ := f₀ + (c₁' / s₁) • e₂
      let g₁ := f₁' - (c₂' / t₂) • e₂
      let q := s₁ / t₂
      have hq : q ≠ 0 := div_ne_zero hf₁₂ ht2
      let p₀ : CompatibleCentralExtension K (Coord31 K α) K ω := ⟨q • g₀, 0⟩
      let p₁ : CompatibleCentralExtension K (Coord31 K α) K ω := ⟨g₁, 0⟩
      let p₂ : CompatibleCentralExtension K (Coord31 K α) K ω := ⟨q • e₂, 0⟩
      have hg01_1 : (⁅g₀, g₁⁆₁ : Coord31 K α) = e₂ := by
        have hz1 : (⁅e₂, f₁'⁆₁ : Coord31 K α) = 0 := by rw [bracket₁_skew, hfz₁', neg_zero]
        have hz2 : (⁅f₀, e₂⁆₁ : Coord31 K α) = 0 := hfz₀
        have hz3 : (⁅e₂, e₂⁆₁ : Coord31 K α) = 0 := bracket₁_self_apply e₂
        simp only [g₀, g₁, map_add, map_sub, AddMonoidHom.add_apply,
          smul_bracket₁, bracket₁_smul, hf1', hz1, hz2, hz3, smul_zero, add_zero, sub_zero]
      have hg01_2 : (⁅g₀, g₁⁆₂ : Coord31 K α) = α • e₂ := by
        have hz1 : (⁅e₂, f₁'⁆₂ : Coord31 K α) = 0 := by rw [bracket₂_skew, hfz₁'_2, neg_zero]
        have hz2 : (⁅f₀, e₂⁆₂ : Coord31 K α) = 0 := hfz₀_2
        have hz3 : (⁅e₂, e₂⁆₂ : Coord31 K α) = 0 := bracket₂_self_apply e₂
        simp only [g₀, g₁, map_add, map_sub, AddMonoidHom.add_apply,
          smul_bracket₂, bracket₂_smul, hf2', hz1, hz2, hz3, smul_zero, add_zero, sub_zero]
      have hω1_g01 : ω.val₁ g₀ g₁ = 0 := by
        have h1 : ω.val₁ f₀ g₁ = c₁' := by
          dsimp only [g₁]
          rw [sub_eq_add_neg, ω.val₁_add_right, ω.val₁_neg_right, ω.val₁_smul_right,
            hf₀₂, smul_zero, neg_zero, add_zero]
        have h2 : ω.val₁ e₂ g₁ = -s₁ := by
          dsimp only [g₁]
          rw [sub_eq_add_neg, ω.val₁_add_right, ω.val₁_neg_right, ω.val₁_smul_right,
            ω.val₁_self, smul_zero, neg_zero, add_zero, ω.val₁_skew, hf₁'₂_1]
        dsimp only [g₀]
        rw [ω.val₁_add_left, ω.val₁_smul_left, h1, h2, smul_eq_mul]
        change c₁' + (c₁' / s₁) * -s₁ = 0
        rw [mul_neg, div_mul_cancel₀ _ hs1_ne, add_neg_cancel]
      have hω2_g01 : ω.val₂ g₀ g₁ = 0 := by
        have h1 : ω.val₂ f₀ g₁ = 0 := by
          dsimp only [g₁]
          rw [sub_eq_add_neg, ω.val₂_add_right, ω.val₂_neg_right, ω.val₂_smul_right, smul_eq_mul]
          change c₂' + -((c₂' / t₂) * t₂) = 0
          rw [div_mul_cancel₀ _ ht2, add_neg_cancel]
        have h2 : ω.val₂ e₂ g₁ = 0 := by
          dsimp only [g₁]
          rw [sub_eq_add_neg, ω.val₂_add_right, ω.val₂_neg_right, ω.val₂_smul_right,
            ω.val₂_self, smul_zero, neg_zero, add_zero, ω.val₂_skew, hf₁'₂_2, neg_zero]
        dsimp only [g₀]
        rw [ω.val₂_add_left, ω.val₂_smul_left, h1, h2, smul_zero, add_zero]
      have hω1_g1_e2 : ω.val₁ g₁ e₂ = s₁ := by
        dsimp only [g₁]
        rw [sub_eq_add_neg, ω.val₁_add_left, ω.val₁_neg_left, ω.val₁_smul_left,
          ω.val₁_self, smul_zero, neg_zero, add_zero, hf₁'₂_1]
      have hω1_g0_e2 : ω.val₁ g₀ e₂ = 0 := by
        dsimp only [g₀]
        rw [ω.val₁_add_left, ω.val₁_smul_left, ω.val₁_self, smul_zero, add_zero, hf₀₂]
      have hω2_g1_e2 : ω.val₂ g₁ e₂ = 0 := by
        dsimp only [g₁]
        rw [sub_eq_add_neg, ω.val₂_add_left, ω.val₂_neg_left, ω.val₂_smul_left,
          ω.val₂_self, smul_zero, neg_zero, add_zero, hf₁'₂_2]
      have hω2_g0_e2 : ω.val₂ g₀ e₂ = t₂ := by
        dsimp only [g₀]
        rw [ω.val₂_add_left, ω.val₂_smul_left, ω.val₂_self, smul_zero, add_zero]
      exact mkCoord31ExtIso p₀ p₁ p₂ (q * s₁) (mul_ne_zero hq hf₁₂) (by simp [p₂, e₂, hq])
        1 α 0 1 0
        (by
          refine CompatibleCentralExtension.ext ?_ ?_
          · simp [p₀, p₁, p₂, smul_bracket₁, hg01_1]
          · simp [p₀, p₁, p₂, hω1_g01])
        (by
          refine CompatibleCentralExtension.ext ?_ ?_
          · simp [p₁, p₂, bracket₁_smul, g₁, hfz₁']
          · simp [p₁, p₂, hω1_g1_e2, smul_eq_mul])
        (by
          refine CompatibleCentralExtension.ext ?_ ?_
          · ext i; simp only [CompatibleCentralExtension.bracket₁_apply, bracket₁_coord3Param_val,
              CompatibleCentralExtension.zero_base, CoordCompatibleLie.zero_val, Pi.zero_apply]
            fin_cases i <;> simp [p₀, p₂, e₂]
          · simp [p₀, p₂, hω1_g0_e2])
        (by
          refine CompatibleCentralExtension.ext ?_ ?_
          · simp [p₀, p₁, p₂, smul_bracket₂, hg01_2, smul_comm q α]
          · simp [p₀, p₁, p₂, hω2_g01])
        (by
          refine CompatibleCentralExtension.ext ?_ ?_
          · ext i; simp only [CompatibleCentralExtension.bracket₂_apply, bracket₂_coord3Param_val,
              CompatibleCentralExtension.smul_base,
              CoordCompatibleLie.smul_val, CoordCompatibleLie.zero_val, Pi.smul_apply,
              Pi.zero_apply, smul_eq_mul]
            fin_cases i <;> simp [p₁, p₂, e₂]
          · simp [p₁, p₂, hω2_g1_e2])
        (by
          refine CompatibleCentralExtension.ext ?_ ?_
          · ext i; simp only [CompatibleCentralExtension.bracket₂_apply, bracket₂_coord3Param_val,
              CompatibleCentralExtension.smul_base,
              CoordCompatibleLie.smul_val, CoordCompatibleLie.zero_val, Pi.smul_apply,
              Pi.zero_apply, smul_eq_mul]
            fin_cases i <;> simp [p₀, p₂, e₂]
          · change ω.val₂ (q • g₀) (q • e₂) = (1 : K) * (q * s₁)
            rw [ω.val₂_smul_left, ω.val₂_smul_right, hω2_g0_e2, smul_eq_mul, smul_eq_mul, one_mul]
            dsimp only [q]
            rw [div_mul_cancel₀ _ ht2])
    · push Not at ht2
      let c₁ := ω.val₁ f₀ f₁
      let c₂ := ω.val₂ f₀ f₁
      let g₀ := f₀ + (c₁ / s₁) • e₂
      have hg01_1 : (⁅g₀, f₁⁆₁ : Coord31 K α) = e₂ := by
        have hz : (⁅e₂, f₁⁆₁ : Coord31 K α) = 0 := by rw [bracket₁_skew, hfz₁, neg_zero]
        simp only [g₀, map_add, AddMonoidHom.add_apply, smul_bracket₁, hf1, hz, smul_zero,
          add_zero]
        rfl
      have hg01_2 : (⁅g₀, f₁⁆₂ : Coord31 K α) = α • e₂ := by
        have hz : (⁅e₂, f₁⁆₂ : Coord31 K α) = 0 := by rw [bracket₂_skew, hfz₁_2, neg_zero]
        simp only [g₀, map_add, AddMonoidHom.add_apply, smul_bracket₂, hf2, hz, smul_zero,
          add_zero]
        rfl
      have hω1_g0_f1 : ω.val₁ g₀ f₁ = 0 := by
        have hs_e2_f1 : ω.val₁ e₂ f₁ = -s₁ := by rw [ω.val₁_skew]
        dsimp only [g₀]
        rw [ω.val₁_add_left, ω.val₁_smul_left, hs_e2_f1, smul_eq_mul]
        change c₁ + (c₁ / s₁) * -s₁ = 0
        rw [mul_neg, div_mul_cancel₀ _ hs1_ne, add_neg_cancel]
      let d' := ω.val₂ g₀ f₁
      have hω1_g0_e2 : ω.val₁ g₀ e₂ = 0 := by
        dsimp only [g₀]
        rw [ω.val₁_add_left, ω.val₁_smul_left, ω.val₁_self, smul_zero, add_zero, hf₀₂]
      have hω2_g0_e2 : ω.val₂ g₀ e₂ = 0 := by
        dsimp only [g₀]
        rw [ω.val₂_add_left, ω.val₂_smul_left, ω.val₂_self, smul_zero, add_zero,
          show ω.val₂ f₀ e₂ = 0 from ht2]
      have hgz₀_1 : (⁅g₀, e₂⁆₁ : Coord31 K α) = 0 := by
        ext i; simp only [bracket₁_coord3Param_val]; fin_cases i <;> simp [e₂]
      have hgz₀_2 : (⁅g₀, e₂⁆₂ : Coord31 K α) = 0 := by
        ext i; simp only [bracket₂_coord3Param_val]; fin_cases i <;> simp [e₂]
      by_cases hne : α * s₁ - s₂ ≠ 0
      · let v := -d' / (α * s₁ - s₂)
        let p₀ : CompatibleCentralExtension K (Coord31 K α) K ω := ⟨g₀ + v • e₂, 0⟩
        let p₁ : CompatibleCentralExtension K (Coord31 K α) K ω := ⟨f₁, 0⟩
        let p₂ : CompatibleCentralExtension K (Coord31 K α) K ω := ⟨e₂, -(v * s₁)⟩
        have h01_1' : (⁅p₀, p₁⁆₁ : CompatibleCentralExtension K (Coord31 K α) K ω) = p₂ := by
          refine CompatibleCentralExtension.ext ?_ ?_
          · dsimp only [p₀, p₁, p₂]
            rw [CompatibleCentralExtension.bracket₁_apply]
            simp only [map_add, AddMonoidHom.add_apply, smul_bracket₁, hg01_1]
            rw [bracket₁_skew, hfz₁, neg_zero, smul_zero, add_zero]
          · dsimp only [p₀, p₁, p₂]
            change ω.val₁ (g₀ + v • e₂) f₁ = -(v * s₁)
            rw [ω.val₁_add_left, ω.val₁_smul_left, hω1_g0_f1, ω.val₁_skew e₂ f₁,
              smul_eq_mul, zero_add]
            ring
        have h01_2' : (⁅p₀, p₁⁆₂ : CompatibleCentralExtension K (Coord31 K α) K ω) =
            α • p₂ + (0 : K) • ⟨0, s₁⟩ := by
          refine CompatibleCentralExtension.ext ?_ ?_
          · dsimp only [p₀, p₁, p₂]
            rw [CompatibleCentralExtension.bracket₂_apply, CompatibleCentralExtension.add_base,
              CompatibleCentralExtension.smul_base, CompatibleCentralExtension.smul_base,
              smul_zero, add_zero]
            simp only [map_add, AddMonoidHom.add_apply, smul_bracket₂, hg01_2]
            rw [bracket₂_skew, hfz₁_2, neg_zero, smul_zero, add_zero]
          · dsimp only [p₀, p₁, p₂]
            change ω.val₂ (g₀ + v • e₂) f₁ = α * -(v * s₁) + (0 : K) * s₁
            rw [ω.val₂_add_left, ω.val₂_smul_left, ω.val₂_skew e₂ f₁, smul_eq_mul]
            change d' + v * -s₂ = α * -(v * s₁) + 0 * s₁
            dsimp only [v]
            field_simp [hne]; ring
        have hext := mkCoord31ExtIso p₀ p₁ p₂ s₁ hf₁₂ he₂_2 1 α (s₂ / s₁) 0 0 h01_1'
          (by
            refine CompatibleCentralExtension.ext ?_ ?_
            · simp [p₁, p₂, hfz₁]
            · simp [p₁, p₂, s₁])
          (by
            refine CompatibleCentralExtension.ext ?_ ?_
            · ext i; simp only [CompatibleCentralExtension.bracket₁_apply, bracket₁_coord3Param_val,
                CompatibleCentralExtension.zero_base, CoordCompatibleLie.zero_val, Pi.zero_apply]
              fin_cases i <;> simp [p₀, p₂, e₂]
            · dsimp only [p₀, p₂]
              change ω.val₁ (g₀ + v • e₂) e₂ = 0
              rw [ω.val₁_add_left, ω.val₁_smul_left, ω.val₁_self, hω1_g0_e2,
                smul_zero, add_zero])
          h01_2'
          (by
            refine CompatibleCentralExtension.ext ?_ ?_
            · simp [p₁, p₂, hfz₁_2]
            · dsimp only [p₁, p₂]
              change ω.val₂ f₁ e₂ = (s₂ / s₁) * s₁
              change s₂ = (s₂ / s₁) * s₁
              exact (div_mul_cancel₀ _ hs1_ne).symm)
          (by
            refine CompatibleCentralExtension.ext ?_ ?_
            · ext i; simp only [CompatibleCentralExtension.bracket₂_apply, bracket₂_coord3Param_val]
              fin_cases i <;> simp [p₀, p₂, e₂]
            · dsimp only [p₀, p₂]
              change ω.val₂ (g₀ + v • e₂) e₂ = (0 : K) * s₁
              rw [ω.val₂_add_left, ω.val₂_smul_left, ω.val₂_self, hω2_g0_e2,
                smul_zero, add_zero, zero_mul])
        by_cases hs2 : s₂ = 0
        · left
          exact Nonempty.map (·.trans (coord4SecondBracketIsoOfEq rfl (by rw [hs2, zero_div]))) hext
        · right; right; left
          exact ⟨s₂ / s₁, div_ne_zero hs2 hf₁₂, hext⟩
      · push Not at hne
        have hs2_eq : s₂ = α * s₁ := (sub_eq_zero.mp hne).symm
        by_cases hd0 : d' = 0
        · let p₀ : CompatibleCentralExtension K (Coord31 K α) K ω := ⟨g₀, 0⟩
          let p₁ : CompatibleCentralExtension K (Coord31 K α) K ω := ⟨f₁, 0⟩
          let p₂ : CompatibleCentralExtension K (Coord31 K α) K ω := ⟨e₂, 0⟩
          have hext := mkCoord31ExtIso p₀ p₁ p₂ s₁ hf₁₂ he₂_2 1 α α 0 0
            (by
              refine CompatibleCentralExtension.ext ?_ ?_
              · simp [p₀, p₁, p₂, hg01_1]
              · simp [p₀, p₁, p₂, hω1_g0_f1])
            (by
              refine CompatibleCentralExtension.ext ?_ ?_
              · simp [p₁, p₂, hfz₁]
              · simp [p₁, p₂, s₁])
            (by
              refine CompatibleCentralExtension.ext ?_ ?_
              · simp [p₀, p₂, hgz₀_1]
              · simp [p₀, p₂, hω1_g0_e2])
            (by
              refine CompatibleCentralExtension.ext ?_ ?_
              · simp [p₀, p₁, p₂, hg01_2]
              · simp [p₀, p₁, p₂, d', hd0])
            (by
              refine CompatibleCentralExtension.ext ?_ ?_
              · simp [p₁, p₂, hfz₁_2]
              · simp [p₁, p₂, s₂, hs2_eq])
            (by
              refine CompatibleCentralExtension.ext ?_ ?_
              · simp [p₀, p₂, hgz₀_2]
              · simp [p₀, p₂, hω2_g0_e2])
          by_cases hα : α = 0
          · left
            exact Nonempty.map (·.trans (coord4SecondBracketIsoOfEq rfl hα)) hext
          · right; right; left
            exact ⟨α, hα, hext⟩
        · right; right; right; right
          let r := d' / s₁
          have hr : r ≠ 0 := div_ne_zero hd0 hf₁₂
          let p₀ : CompatibleCentralExtension K (Coord31 K α) K ω := ⟨g₀, 0⟩
          let p₁ : CompatibleCentralExtension K (Coord31 K α) K ω := ⟨r • f₁, 0⟩
          let p₂ : CompatibleCentralExtension K (Coord31 K α) K ω := ⟨r • e₂, 0⟩
          exact mkCoord31ExtIso p₀ p₁ p₂ (r ^ 2 * s₁) (mul_ne_zero (pow_ne_zero 2 hr) hf₁₂)
            (by simp [p₂, e₂, hr]) 1 α α 0 1
            (by
              refine CompatibleCentralExtension.ext ?_ ?_
              · simp [p₀, p₁, p₂, bracket₁_smul, hg01_1]
              · simp [p₀, p₁, p₂, hω1_g0_f1])
            (by
              refine CompatibleCentralExtension.ext ?_ ?_
              · simp [p₁, p₂, smul_bracket₁, bracket₁_smul, hfz₁]
              · simp [p₁, p₂, smul_eq_mul, s₁]; ring)
            (by
              refine CompatibleCentralExtension.ext ?_ ?_
              · simp [p₀, p₂, bracket₁_smul, hgz₀_1]
              · simp [p₀, p₂, hω1_g0_e2])
            (by
              refine CompatibleCentralExtension.ext ?_ ?_
              · simp [p₀, p₁, p₂, bracket₂_smul, hg01_2, smul_comm r α]
              · dsimp only [p₀, p₁, p₂]
                change ω.val₂ g₀ (r • f₁) = α * 0 + (1 : K) * (r ^ 2 * s₁)
                rw [ω.val₂_smul_right, smul_eq_mul]
                change r * d' = α * 0 + 1 * (r ^ 2 * s₁)
                dsimp only [r]; field_simp [hf₁₂]; ring)
            (by
              refine CompatibleCentralExtension.ext ?_ ?_
              · simp [p₁, p₂, smul_bracket₂, bracket₂_smul, hfz₁_2]
              · simp [p₁, p₂, smul_eq_mul, s₂, hs2_eq]; ring)
            (by
              refine CompatibleCentralExtension.ext ?_ ?_
              · simp [p₀, p₂, bracket₂_smul, hgz₀_2]
              · simp [p₀, p₂, hω2_g0_e2])
  · push Not at h1
    rcases h1 with ⟨ha1, hb1⟩
    right; left
    have h2 : ω.val₂ e₁ e₂ ≠ 0 ∨ ω.val₂ e₀ e₂ ≠ 0 := by
      rcases (coord3_1_α_admissible_iff α ω).mp hω with h | h | h | h
      · exact absurd ha1 h
      · exact absurd hb1 h
      · exact Or.inl h
      · exact Or.inr h
    let c₁ := ω.val₁ e₀ e₁
    let c₂ := ω.val₂ e₀ e₁
    by_cases ha2 : ω.val₂ e₁ e₂ ≠ 0
    · let a₂ := ω.val₂ e₁ e₂
      have ha2' : a₂ ≠ 0 := ha2
      let b₂ := ω.val₂ e₀ e₂
      let u := (c₂ - α * c₁) / a₂
      let p₀ : CompatibleCentralExtension K (Coord31 K α) K ω := ⟨e₀ - (b₂ / a₂) • e₁ + u • e₂, 0⟩
      let p₁ : CompatibleCentralExtension K (Coord31 K α) K ω := ⟨e₁, 0⟩
      let p₂ : CompatibleCentralExtension K (Coord31 K α) K ω := ⟨e₂, c₁⟩
      have h01_1' : (⁅p₀, p₁⁆₁ : CompatibleCentralExtension K (Coord31 K α) K ω) = p₂ := by
        refine CompatibleCentralExtension.ext ?_ ?_
        · ext i
          simp only [CompatibleCentralExtension.bracket₁_apply, bracket₁_coord3Param_val,
            mkBilin3Param_apply, sub_eq_add_neg, CoordCompatibleLie.add_val,
            CoordCompatibleLie.neg_val, CoordCompatibleLie.smul_val, Pi.add_apply, Pi.neg_apply,
            Pi.smul_apply, smul_eq_mul, p₀, p₁, p₂]
          fin_cases i <;> simp [e₀, e₁, e₂]
        · dsimp only [p₀, p₁, p₂]
          change ω.val₁ (e₀ - (b₂ / a₂) • e₁ + u • e₂) e₁ = c₁
          rw [ω.val₁_add_left, sub_eq_add_neg, ω.val₁_add_left, ω.val₁_neg_left,
            ω.val₁_smul_left, ω.val₁_self, ω.val₁_smul_left, ω.val₁_skew e₂ e₁,
            ha1, neg_zero, smul_zero, neg_zero, add_zero, smul_zero, add_zero]
      have h01_2' : (⁅p₀, p₁⁆₂ : CompatibleCentralExtension K (Coord31 K α) K ω) =
          α • p₂ + (0 : K) • ⟨0, a₂⟩ := by
        refine CompatibleCentralExtension.ext ?_ ?_
        · ext i
          simp only [CompatibleCentralExtension.bracket₂_apply, bracket₂_coord3Param_val,
            mkBilin3Param_apply, CompatibleCentralExtension.add_base,
            CompatibleCentralExtension.smul_base,
            sub_eq_add_neg, CoordCompatibleLie.add_val, CoordCompatibleLie.neg_val,
            CoordCompatibleLie.smul_val, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
            smul_eq_mul, p₀, p₁, p₂]
          fin_cases i <;> simp [e₀, e₁, e₂]
        · dsimp only [p₀, p₁, p₂]
          change ω.val₂ (e₀ - (b₂ / a₂) • e₁ + u • e₂) e₁ = α * c₁ + (0 : K) * a₂
          rw [ω.val₂_add_left, sub_eq_add_neg, ω.val₂_add_left, ω.val₂_neg_left,
            ω.val₂_smul_left, ω.val₂_self, ω.val₂_smul_left, ω.val₂_skew e₂ e₁,
            smul_zero, neg_zero, add_zero, smul_eq_mul]
          change c₂ + u * -a₂ = α * c₁ + (0 : K) * a₂
          dsimp only [u]; rw [mul_neg, div_mul_cancel₀ _ ha2', zero_mul, add_zero]; ring
      exact mkCoord31ExtIso p₀ p₁ p₂ a₂ ha2 he₂_2 0 α 1 0 0 h01_1'
        (by
          refine CompatibleCentralExtension.ext ?_ ?_
          · simp [p₁, p₂, hz₁₂]
          · simp [p₁, p₂, ha1])
        (by
          refine CompatibleCentralExtension.ext ?_ ?_
          · ext i
            simp only [CompatibleCentralExtension.bracket₁_apply, bracket₁_coord3Param_val,
              sub_eq_add_neg, CoordCompatibleLie.add_val, CoordCompatibleLie.neg_val,
              CoordCompatibleLie.smul_val, CompatibleCentralExtension.zero_base,
              CoordCompatibleLie.zero_val, Pi.zero_apply, p₀, p₂]
            fin_cases i <;> simp [e₀, e₁, e₂]
          · dsimp only [p₀, p₂]
            change ω.val₁ (e₀ - (b₂ / a₂) • e₁ + u • e₂) e₂ = 0
            rw [ω.val₁_add_left, sub_eq_add_neg, ω.val₁_add_left, ω.val₁_neg_left,
              ω.val₁_smul_left, ω.val₁_smul_left, ω.val₁_self, ha1, hb1, smul_zero, neg_zero,
              add_zero, smul_zero, add_zero])
        h01_2'
        (by
          refine CompatibleCentralExtension.ext ?_ ?_
          · simp [p₁, p₂, hz₁₂_2]
          · simp [p₁, p₂, a₂])
        (by
          refine CompatibleCentralExtension.ext ?_ ?_
          · ext i
            simp only [CompatibleCentralExtension.bracket₂_apply, bracket₂_coord3Param_val,
              sub_eq_add_neg, CoordCompatibleLie.add_val, CoordCompatibleLie.neg_val,
              CoordCompatibleLie.smul_val, p₀, p₂]
            fin_cases i <;> simp [e₀, e₁, e₂]
          · dsimp only [p₀, p₂]
            change ω.val₂ (e₀ - (b₂ / a₂) • e₁ + u • e₂) e₂ = (0 : K) * a₂
            rw [ω.val₂_add_left, sub_eq_add_neg, ω.val₂_add_left, ω.val₂_neg_left,
              ω.val₂_smul_left, ω.val₂_smul_left, ω.val₂_self, smul_zero, add_zero, smul_eq_mul,
              zero_mul]
            change b₂ + -((b₂ / a₂) * a₂) = 0
            rw [div_mul_cancel₀ _ ha2', add_neg_cancel])
    · push Not at ha2
      have hb2 : ω.val₂ e₀ e₂ ≠ 0 := h2.resolve_left (not_not.mpr ha2)
      let b₂ := ω.val₂ e₀ e₂
      have hb2' : b₂ ≠ 0 := hb2
      let u := -(c₂ - α * c₁) / b₂
      let p₀ : CompatibleCentralExtension K (Coord31 K α) K ω := ⟨e₁ + u • e₂, 0⟩
      let p₁ : CompatibleCentralExtension K (Coord31 K α) K ω := ⟨-e₀, 0⟩
      let p₂ : CompatibleCentralExtension K (Coord31 K α) K ω := ⟨e₂, c₁⟩
      have h01_1' : (⁅p₀, p₁⁆₁ : CompatibleCentralExtension K (Coord31 K α) K ω) = p₂ := by
        refine CompatibleCentralExtension.ext ?_ ?_
        · ext i
          simp only [CompatibleCentralExtension.bracket₁_apply, bracket₁_coord3Param_val,
            mkBilin3Param_apply, CoordCompatibleLie.add_val, CoordCompatibleLie.neg_val,
            CoordCompatibleLie.smul_val, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
            p₀, p₁, p₂]
          fin_cases i <;> simp [e₀, e₁, e₂]
        · dsimp only [p₀, p₁, p₂]
          change ω.val₁ (e₁ + u • e₂) (-e₀) = c₁
          rw [ω.val₁_add_left, ω.val₁_neg_right, ω.val₁_neg_right, ω.val₁_smul_left,
            ω.val₁_skew e₁ e₀, ω.val₁_skew e₂ e₀, hb1, neg_zero, smul_zero, neg_zero, add_zero,
            neg_neg]
      have h01_2' : (⁅p₀, p₁⁆₂ : CompatibleCentralExtension K (Coord31 K α) K ω) =
          α • p₂ + (0 : K) • ⟨0, -b₂⟩ := by
        refine CompatibleCentralExtension.ext ?_ ?_
        · ext i
          simp only [CompatibleCentralExtension.bracket₂_apply, bracket₂_coord3Param_val,
            mkBilin3Param_apply, CompatibleCentralExtension.add_base,
            CompatibleCentralExtension.smul_base,
            CoordCompatibleLie.add_val, CoordCompatibleLie.neg_val, CoordCompatibleLie.smul_val,
            Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, p₀, p₁, p₂]
          fin_cases i <;> simp [e₀, e₁, e₂]
        · dsimp only [p₀, p₁, p₂]
          change ω.val₂ (e₁ + u • e₂) (-e₀) = α * c₁ + (0 : K) * (-b₂)
          rw [ω.val₂_add_left, ω.val₂_neg_right, ω.val₂_neg_right, ω.val₂_smul_left,
            ω.val₂_skew e₁ e₀, ω.val₂_skew e₂ e₀, smul_eq_mul]
          change -(-c₂) + -(u * -b₂) = α * c₁ + (0 : K) * -b₂
          rw [neg_neg, mul_neg, neg_neg]
          dsimp only [u]
          rw [div_mul_cancel₀ _ hb2']
          ring
      exact mkCoord31ExtIso p₀ p₁ p₂ (-b₂) (neg_ne_zero.mpr hb2) he₂_2 0 α 1 0 0 h01_1'
        (by
          refine CompatibleCentralExtension.ext ?_ ?_
          · simp [p₁, p₂, hz₀₂]
          · simp [p₁, p₂, hb1])
        (by
          refine CompatibleCentralExtension.ext ?_ ?_
          · ext i
            simp only [CompatibleCentralExtension.bracket₁_apply, bracket₁_coord3Param_val,
              CoordCompatibleLie.add_val, CoordCompatibleLie.smul_val,
              CompatibleCentralExtension.zero_base, CoordCompatibleLie.zero_val,
              Pi.zero_apply, p₀, p₂]
            fin_cases i <;> simp [e₁, e₂]
          · dsimp only [p₀, p₂]
            change ω.val₁ (e₁ + u • e₂) e₂ = 0
            rw [ω.val₁_add_left, ω.val₁_smul_left, ω.val₁_self, smul_zero, add_zero, ha1])
        h01_2'
        (by
          refine CompatibleCentralExtension.ext ?_ ?_
          · simp [p₁, p₂, hz₀₂_2]
          · simp [p₁, p₂, b₂])
        (by
          refine CompatibleCentralExtension.ext ?_ ?_
          · ext i
            simp only [CompatibleCentralExtension.bracket₂_apply, bracket₂_coord3Param_val,
              CoordCompatibleLie.add_val, CoordCompatibleLie.smul_val, p₀, p₂]
            fin_cases i <;> simp [e₁, e₂]
          · dsimp only [p₀, p₂]
            change ω.val₂ (e₁ + u • e₂) e₂ = (0 : K) * (-b₂)
            rw [ω.val₂_add_left, ω.val₂_smul_left, ω.val₂_self, smul_zero, add_zero, ha2,
              zero_mul])

end Coord31AlphaReduction

section Ncl32And33Extensions

universe u

/-- **Section 4.4 (extensions of `NCL₃,₂`)**: every admissible `1`-dimensional central extension of
`NCL₃,₂` over any field `K` is isomorphic to `ncl4_6 K`, `ncl4_7 K`, `ncl4_8 K β` (`β ≠ 0`),
`ncl4_9 K 1`, or `ncl4_10 K`. -/
theorem ncl3_2_admissible_ext_classification {K : Type u} [Field K]
    (ω : CompatibleTwoCocycle K (ncl3_2 K) K) (hω : ω.IsAdmissible) :
    Nonempty (CompatibleLieEquiv K
      (CompatibleCentralExtension K (ncl3_2 K) K ω) (ncl4_6 K)) ∨
    Nonempty (CompatibleLieEquiv K
      (CompatibleCentralExtension K (ncl3_2 K) K ω) (ncl4_7 K)) ∨
    (∃ β : K, β ≠ 0 ∧ Nonempty (CompatibleLieEquiv K
      (CompatibleCentralExtension K (ncl3_2 K) K ω) (ncl4_8 K β))) ∨
    Nonempty (CompatibleLieEquiv K
      (CompatibleCentralExtension K (ncl3_2 K) K ω) (ncl4_9 K 1)) ∨
    Nonempty (CompatibleLieEquiv K
      (CompatibleCentralExtension K (ncl3_2 K) K ω) (ncl4_10 K)) :=
  coord3_1_α_admissible_ext_classification (0 : K) ω hω

private theorem iso_of_skewEquiv_left_right {K : Type u}
    {A B C D : Type u} [Field K]
    [AddCommGroup A] [Module K A] [CompatibleLieRing A]
    [AddCommGroup B] [Module K B] [CompatibleLieRing B]
    [AddCommGroup C] [Module K C] [CompatibleLieRing C]
    [AddCommGroup D] [Module K D] [CompatibleLieRing D]
    (f : CompatibleLieSkewEquiv K A B) (g : CompatibleLieEquiv K B C)
    (h : CompatibleLieSkewEquiv K C D) :
    Nonempty (CompatibleLieEquiv K A D) :=
  ⟨{ toLinearEquiv := f.toLinearEquiv.trans (g.toLinearEquiv.trans h.toLinearEquiv)
     map_bracket₁' := fun x y ↦ by
       change h (g (f ⁅x, y⁆₁)) = ⁅h (g (f x)), h (g (f y))⁆₁
       rw [f.map_bracket₁₂, g.map_bracket₂, h.map_bracket₂₁]
     map_bracket₂' := fun x y ↦ by
       change h (g (f ⁅x, y⁆₂)) = ⁅h (g (f x)), h (g (f y))⁆₂
       rw [f.map_bracket₂₁, g.map_bracket₁, h.map_bracket₁₂] }⟩

/-- **Section 4.4 (extensions of `NCL₃,₃`)**: via the Section 4.1 bracket-switching transport from
`NCL₃,₂`, every admissible `1`-dimensional central extension of `NCL₃,₃` over any field `K` is
isomorphic to `ncl4_11 K`, `ncl4_12 K`, `ncl4_13 K β` (`β ≠ 0`), `ncl4_14 K 1`, or `ncl4_15 K`. -/
theorem ncl3_3_admissible_ext_classification {K : Type u} [Field K]
    (ω : CompatibleTwoCocycle K (ncl3_3 K) K) (hω : ω.IsAdmissible) :
    Nonempty (CompatibleLieEquiv K
      (CompatibleCentralExtension K (ncl3_3 K) K ω) (ncl4_11 K)) ∨
    Nonempty (CompatibleLieEquiv K
      (CompatibleCentralExtension K (ncl3_3 K) K ω) (ncl4_12 K)) ∨
    (∃ β : K, β ≠ 0 ∧ Nonempty (CompatibleLieEquiv K
      (CompatibleCentralExtension K (ncl3_3 K) K ω) (ncl4_13 K β))) ∨
    Nonempty (CompatibleLieEquiv K
      (CompatibleCentralExtension K (ncl3_3 K) K ω) (ncl4_14 K 1)) ∨
    Nonempty (CompatibleLieEquiv K
      (CompatibleCentralExtension K (ncl3_3 K) K ω) (ncl4_15 K)) := by
  let φ : CompatibleLieSkewEquiv K (ncl3_2 K) (ncl3_3 K) :=
    { toFun := fun x ↦ ⟨x.val⟩
      invFun := fun y ↦ ⟨y.val⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r x ↦ by ext i; simp
      map_bracket₁₂' := fun _ _ ↦ by ext i; dsimp
      map_bracket₂₁' := fun _ _ ↦ by ext i; dsimp }
  let ωs : CompatibleTwoCocycle K (ncl3_2 K) K := switchcohomSkewEquiv φ ω
  have hωs : ωs.IsAdmissible := by
    rw [isAdmissible_iff_center_inf_annihilator_eq_bot] at hω ⊢
    rw [eq_bot_iff]
    rintro x ⟨hxZ, hxann⟩
    have hφxZ : φ x ∈ (center K (ncl3_3 K)).toSubmodule :=
      φ.map_center ▸ Submodule.mem_map_of_mem hxZ
    have hφxann : φ x ∈ ω.annihilator := by
      change x ∈ ωs.annihilator at hxann
      rw [CompatibleTwoCocycle.mem_annihilator_iff] at hxann ⊢
      refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
      · rw [← φ.apply_symm_apply y]
        simpa [ωs, switchcohomSkewEquiv_val₂] using hxann.2 (φ.symm y)
      · rw [← φ.apply_symm_apply y]
        simpa [ωs, switchcohomSkewEquiv_val₁] using hxann.1 (φ.symm y)
    have hbot : φ x ∈ (center K (ncl3_3 K)).toSubmodule ⊓ ω.annihilator := ⟨hφxZ, hφxann⟩
    rw [hω, Submodule.mem_bot] at hbot
    rw [Submodule.mem_bot]
    exact φ.toLinearEquiv.injective (hbot.trans (map_zero φ).symm)
  let extSkew : CompatibleLieSkewEquiv K
      (CompatibleCentralExtension K (ncl3_3 K) K ω)
      (CompatibleCentralExtension K (ncl3_2 K) K ωs) :=
    { toFun := fun p ↦ ⟨φ.symm p.base, p.fiber⟩
      invFun := fun q ↦ ⟨φ q.base, q.fiber⟩
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun q ↦ by ext <;> simp
      map_add' := fun p q ↦ by ext <;> simp
      map_smul' := fun r p ↦ by ext <;> simp
      map_bracket₁₂' := fun p q ↦ by
        refine CompatibleCentralExtension.ext ?_ ?_
        · dsimp; exact φ.symm.map_bracket₁₂ p.base q.base
        · simp [ωs]
      map_bracket₂₁' := fun p q ↦ by
        refine CompatibleCentralExtension.ext ?_ ?_
        · dsimp; exact φ.symm.map_bracket₂₁ p.base q.base
        · simp [ωs] }
  rcases ncl3_2_admissible_ext_classification ωs hωs with
      hg | hg | ⟨β, hβ, hg⟩ | hg | hg
  · obtain ⟨g⟩ := hg
    obtain ⟨h⟩ := ncl4_6_isSkewIsomorphic_ncl4_11 K
    exact Or.inl (iso_of_skewEquiv_left_right extSkew g h)
  · obtain ⟨g⟩ := hg
    obtain ⟨h⟩ := ncl4_7_isSkewIsomorphic_ncl4_12 K
    exact Or.inr (Or.inl (iso_of_skewEquiv_left_right extSkew g h))
  · obtain ⟨g⟩ := hg
    obtain ⟨h⟩ := ncl4_8_isSkewIsomorphic_ncl4_13 K β
    exact Or.inr (Or.inr (Or.inl ⟨β, hβ, iso_of_skewEquiv_left_right extSkew g h⟩))
  · obtain ⟨g⟩ := hg
    obtain ⟨h⟩ := ncl4_9_isSkewIsomorphic_ncl4_14 K 1
    exact Or.inr (Or.inr (Or.inr (Or.inl (iso_of_skewEquiv_left_right extSkew g h))))
  · obtain ⟨g⟩ := hg
    obtain ⟨h⟩ := ncl4_10_isSkewIsomorphic_ncl4_15 K
    exact Or.inr (Or.inr (Or.inr (Or.inr (iso_of_skewEquiv_left_right extSkew g h))))

end Ncl32And33Extensions

end Papers.arxiv_2406_04036
