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
public import Papers.arxiv_2406_04036.CohomologyOrbits
public import Papers.arxiv_2406_04036.Dim4CenterDimGe2
public import Papers.arxiv_2406_04036.Dim4OrbitsNcl31
public import Papers.arxiv_2406_04036.Dim4OrbitsNcl32And33
public import Papers.arxiv_2406_04036.Dim4OrbitsNcl34
public import Papers.arxiv_2406_04036.LowDimModels

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Complete Classification of 4-Dimensional Nilpotent Compatible Lie Algebras

This module completes the classification of nilpotent compatible Lie algebras of dimension `4` in
Sections 4.4–4.6 of Manuel Ladra, Bernardo Leite da Cunha, and Samuel A. Lopes, *A classification
of nilpotent compatible Lie algebras* (`arXiv:2406.04036v2`), under standard Lean axioms (over any
field `K`, specializing in particular to `char(K) ≠ 2`):

* **Exhaustive classification (`dim4_nilpotent_classification`)**: every `4`-dimensional nilpotent
  compatible Lie algebra `L` over `K` is isomorphic to one of the `21` repaired families `ncl4_1 K`,
  `ncl4_2 K`, `ncl4_3 K`, `ncl4_4 K α` (`α ≠ 0`), `ncl4_5 K`, `ncl4_6 K`, `ncl4_7 K`,
  `ncl4_8 K β` (`β ≠ 0`), `ncl4_9 K 1`, `ncl4_10 K`, `ncl4_11 K`, `ncl4_12 K`,
  `ncl4_13 K β` (`β ≠ 0`), `ncl4_14 K 1`, `ncl4_15 K`, `ncl4_16 K α` (`α ≠ 0`),
  `ncl4_17 K α` (`α ≠ 0`), `ncl4_18 K α β` (`α, β ≠ 0`), `ncl4_19 K α 1` (`α ≠ 0`),
  `ncl4_20 K` (omitted `2`-dimensional central extension of `NCL₂`), or `ncl4_21 K α` (`α ≠ 0`,
  omitted `1`-dimensional central extension of `NCL₃,₄^α`).
* **Pairwise family distinctness and parameter criteria (`dim4_families_distinct`,
  `ncl4_4_iso_iff`, `ncl4_9_iso`, `ncl4_14_iso`)**: all `21` families are pairwise non-isomorphic,
  together with exact parameter isomorphism criteria (including the collapse of `ncl4_9 K β`,
  `ncl4_14 K β`, and `ncl4_19 K α β` in `β ∈ K^\times` over every field `K`).
-/

public section

namespace Papers.arxiv_2406_04036

open CompatibleLie CompatibleLieAlgebra
open scoped CompatibleLie

section Dim4ClassificationAndDistinctness

universe u v w

/-- Exact isomorphism criterion for `ncl4_4`: `ncl4_4 K α ≃ ncl4_4 K α'` iff `α = α'`. -/
theorem ncl4_4_iso_iff {K : Type u} [Field K] (α α' : K) :
    Nonempty (CompatibleLieEquiv K (ncl4_4 K α) (ncl4_4 K α')) ↔ α = α' := by
  refine ⟨fun ⟨φ⟩ ↦ ?_, fun h ↦ h ▸ ⟨CompatibleLieEquiv.refl⟩⟩
  let e₀ : ncl4_4 K α := ⟨vec4 1 0 0 0⟩
  let e₁ : ncl4_4 K α := ⟨vec4 0 1 0 0⟩
  let e₂ : ncl4_4 K α := ⟨vec4 0 0 1 0⟩
  have h1 : (⁅e₀, e₁⁆₁ : ncl4_4 K α) = e₂ := by
    ext i; simp only [bracket₁_coord4Param_val]; fin_cases i <;> simp [e₀, e₁, e₂]
  have h2 : (⁅e₀, e₁⁆₂ : ncl4_4 K α) = α • e₂ := by
    ext i; simp only [bracket₂_coord4Param_val, CoordCompatibleLie.smul_val, Pi.smul_apply]
    fin_cases i <;> simp [e₀, e₁, e₂]
  have hφ2 : φ ⁅e₀, e₁⁆₂ = α • φ e₂ := by rw [h2, map_smul]
  have hφ1 : φ e₂ = ⁅φ e₀, φ e₁⁆₁ := by rw [← h1, φ.map_bracket₁]
  have hbr2 : (⁅φ e₀, φ e₁⁆₂ : ncl4_4 K α') = α' • ⁅φ e₀, φ e₁⁆₁ := by
    ext i
    simp only [bracket₂_coord4Param_val, bracket₁_coord4Param_val, CoordCompatibleLie.smul_val,
      Pi.smul_apply, smul_eq_mul, mkBilin4Param_apply]
    fin_cases i <;> simp
  have heq : α' • φ e₂ = α • φ e₂ := by
    rw [hφ1, ← hbr2, ← φ.map_bracket₂, hφ2, ← hφ1]
  have hcoord : α' * (φ e₂).val 2 = α * (φ e₂).val 2 := by
    simpa using congr_arg (fun z ↦ z.val 2) heq
  have hv0 : (φ e₂).val 0 = 0 := by
    have h := congr_arg (fun z ↦ z.val 0) hφ1
    simpa using h
  have hv1 : (φ e₂).val 1 = 0 := by
    have h := congr_arg (fun z ↦ z.val 1) hφ1
    simpa using h
  have hv3 : (φ e₂).val 3 = 0 := by
    have h := congr_arg (fun z ↦ z.val 3) hφ1
    simpa using h
  have hv2_ne : (φ e₂).val 2 ≠ 0 := by
    intro hz
    have hzero : φ e₂ = 0 := by
      ext i; fin_cases i
      · exact hv0
      · exact hv1
      · exact hz
      · exact hv3
    exact one_ne_zero (congr_arg (fun z ↦ z.val 2)
      (φ.toLinearEquiv.injective (hzero.trans (map_zero φ).symm)))
  exact (mul_right_cancel₀ hv2_ne hcoord).symm

/-- Every two nonzero parameters `β, β' : K` yield isomorphic `ncl4_9` algebras. -/
theorem ncl4_9_iso {K : Type u} [Field K] {β β' : K} (hβ : β ≠ 0) (hβ' : β' ≠ 0) :
    Nonempty (CompatibleLieEquiv K (ncl4_9 K β) (ncl4_9 K β')) :=
  ⟨ncl4_9_equiv hβ hβ'⟩

/-- Every two nonzero parameters `β, β' : K` yield isomorphic `ncl4_14` algebras. -/
theorem ncl4_14_iso {K : Type u} [Field K] {β β' : K} (hβ : β ≠ 0) (hβ' : β' ≠ 0) :
    Nonempty (CompatibleLieEquiv K (ncl4_14 K β) (ncl4_14 K β')) :=
  ⟨ncl4_14_equiv hβ hβ'⟩

/-- **Section 4.4–4.5 (repaired dimension 4 classification)**: every `4`-dimensional nilpotent
compatible Lie algebra over any field `K` (and in particular whenever `char(K) ≠ 2`) is
isomorphic to one of the `21` repaired families `ncl4_1`–`ncl4_21`. -/
theorem dim4_nilpotent_classification {K : Type u} {L : Type v} [Field K]
    [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L]
    (hdim : Module.finrank K L = 4) (hnilp : IsNilpotent K L) :
    Nonempty (CompatibleLieEquiv K L (ncl4_1 K)) ∨
    Nonempty (CompatibleLieEquiv K L (ncl4_2 K)) ∨
    Nonempty (CompatibleLieEquiv K L (ncl4_3 K)) ∨
    (∃ α : K, α ≠ 0 ∧ Nonempty (CompatibleLieEquiv K L (ncl4_4 K α))) ∨
    Nonempty (CompatibleLieEquiv K L (ncl4_5 K)) ∨
    Nonempty (CompatibleLieEquiv K L (ncl4_6 K)) ∨
    Nonempty (CompatibleLieEquiv K L (ncl4_7 K)) ∨
    (∃ β : K, β ≠ 0 ∧ Nonempty (CompatibleLieEquiv K L (ncl4_8 K β))) ∨
    Nonempty (CompatibleLieEquiv K L (ncl4_9 K 1)) ∨
    Nonempty (CompatibleLieEquiv K L (ncl4_10 K)) ∨
    Nonempty (CompatibleLieEquiv K L (ncl4_11 K)) ∨
    Nonempty (CompatibleLieEquiv K L (ncl4_12 K)) ∨
    (∃ β : K, β ≠ 0 ∧ Nonempty (CompatibleLieEquiv K L (ncl4_13 K β))) ∨
    Nonempty (CompatibleLieEquiv K L (ncl4_14 K 1)) ∨
    Nonempty (CompatibleLieEquiv K L (ncl4_15 K)) ∨
    (∃ α : K, α ≠ 0 ∧ Nonempty (CompatibleLieEquiv K L (ncl4_16 K α))) ∨
    (∃ α : K, α ≠ 0 ∧ Nonempty (CompatibleLieEquiv K L (ncl4_17 K α))) ∨
    (∃ α β : K, α ≠ 0 ∧ β ≠ 0 ∧ Nonempty (CompatibleLieEquiv K L (ncl4_18 K α β))) ∨
    (∃ α : K, α ≠ 0 ∧ Nonempty (CompatibleLieEquiv K L (ncl4_19 K α 1))) ∨
    Nonempty (CompatibleLieEquiv K L (ncl4_20 K)) ∨
    (∃ α : K, α ≠ 0 ∧ Nonempty (CompatibleLieEquiv K L (ncl4_21 K α))) := by
  have : FiniteDimensional K L := FiniteDimensional.of_finrank_eq_succ hdim
  have : Nontrivial L := Module.nontrivial_of_finrank_eq_succ hdim
  have hZne : (center K L).toSubmodule ≠ ⊥ := center_ne_bot_of_isNilpotent hnilp
  have hZpos : 0 < Module.finrank K (center K L).toSubmodule :=
    Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hZne)
  by_cases hZge2 : 2 ≤ Module.finrank K (center K L).toSubmodule
  · rcases dim4_finrank_center_ge_two_classification hdim hnilp hZge2 with
        h1 | h2 | h3 | h4 | h20
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact by
        iterate 19 apply Or.inr
        exact Or.inl h20
  · have hZ1 : Module.finrank K (center K L).toSubmodule = 1 := by omega
    rcases dim4_finrank_center_one_cases hdim hnilp hZ1 with
        ⟨ω, hω, ⟨Φ⟩⟩ | ⟨ω, hω, ⟨Φ⟩⟩ | ⟨ω, hω, ⟨Φ⟩⟩ | ⟨α, hα, ω, hω, ⟨Φ⟩⟩
    · obtain ⟨ψ⟩ := ncl3_1_admissible_ext_iso_ncl4_5 ω hω
      iterate 4 apply Or.inr
      exact Or.inl ⟨Φ.trans ψ⟩
    · rcases ncl3_2_admissible_ext_classification ω hω with
          ⟨⟨ψ⟩⟩ | ⟨⟨ψ⟩⟩ | ⟨β, hβ, ⟨ψ⟩⟩ | ⟨⟨ψ⟩⟩ | ⟨⟨ψ⟩⟩
      · iterate 5 apply Or.inr
        exact Or.inl ⟨Φ.trans ψ⟩
      · iterate 6 apply Or.inr
        exact Or.inl ⟨Φ.trans ψ⟩
      · iterate 7 apply Or.inr
        exact Or.inl ⟨β, hβ, ⟨Φ.trans ψ⟩⟩
      · iterate 8 apply Or.inr
        exact Or.inl ⟨Φ.trans ψ⟩
      · iterate 9 apply Or.inr
        exact Or.inl ⟨Φ.trans ψ⟩
    · rcases ncl3_3_admissible_ext_classification ω hω with
          ⟨⟨ψ⟩⟩ | ⟨⟨ψ⟩⟩ | ⟨β, hβ, ⟨ψ⟩⟩ | ⟨⟨ψ⟩⟩ | ⟨⟨ψ⟩⟩
      · iterate 10 apply Or.inr
        exact Or.inl ⟨Φ.trans ψ⟩
      · iterate 11 apply Or.inr
        exact Or.inl ⟨Φ.trans ψ⟩
      · iterate 12 apply Or.inr
        exact Or.inl ⟨β, hβ, ⟨Φ.trans ψ⟩⟩
      · iterate 13 apply Or.inr
        exact Or.inl ⟨Φ.trans ψ⟩
      · iterate 14 apply Or.inr
        exact Or.inl ⟨Φ.trans ψ⟩
    · rcases ncl3_4_admissible_ext_classification ω hω with
          ⟨⟨ψ⟩⟩ | ⟨⟨ψ⟩⟩ | ⟨β, hβ, ⟨ψ⟩⟩ | ⟨⟨ψ⟩⟩ | ⟨⟨ψ⟩⟩
      · iterate 15 apply Or.inr
        exact Or.inl ⟨α, hα, ⟨Φ.trans ψ⟩⟩
      · iterate 16 apply Or.inr
        exact Or.inl ⟨α, hα, ⟨Φ.trans ψ⟩⟩
      · iterate 17 apply Or.inr
        exact Or.inl ⟨α, β, hα, hβ, ⟨Φ.trans ψ⟩⟩
      · iterate 18 apply Or.inr
        exact Or.inl ⟨α, hα, ⟨Φ.trans ψ⟩⟩
      · iterate 20 apply Or.inr
        exact ⟨α, hα, ⟨Φ.trans ψ⟩⟩

private theorem isEmpty_symm {K : Type u} {L : Type v} {L' : Type w} [CommRing K]
    [AddCommGroup L] [Module K L] [CompatibleLieRing L]
    [AddCommGroup L'] [Module K L'] [CompatibleLieRing L']
    (h : IsEmpty (CompatibleLieEquiv K L' L)) :
    IsEmpty (CompatibleLieEquiv K L L') :=
  ⟨fun φ ↦ h.false φ.symm⟩

private theorem isEmpty_of_center_ne {K : Type u} {L : Type v} {L' : Type w} [Field K]
    [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L]
    [AddCommGroup L'] [Module K L'] [CompatibleLieRing L'] [CompatibleLieAlgebra K L']
    (h : Module.finrank K (center K L).toSubmodule ≠
      Module.finrank K (center K L').toSubmodule) :
    IsEmpty (CompatibleLieEquiv K L L') :=
  ⟨fun φ ↦ h ((Submodule.equivMapOfInjective φ.toLinearEquiv.toLinearMap
    φ.toLinearEquiv.injective (center K L).toSubmodule).finrank_eq.trans
    (LinearEquiv.ofEq _ _ φ.map_center).finrank_eq)⟩

private theorem isEmpty_of_bracket1_zero_ne {K : Type u} {L : Type v} {L' : Type w} [Field K]
    [AddCommGroup L] [Module K L] [CompatibleLieRing L]
    [AddCommGroup L'] [Module K L'] [CompatibleLieRing L']
    (h0 : ∀ x y : L, (⁅x, y⁆₁ : L) = 0) (hne : ∃ x y : L', (⁅x, y⁆₁ : L') ≠ 0) :
    IsEmpty (CompatibleLieEquiv K L L') :=
  ⟨fun φ ↦ by
    rcases hne with ⟨x', y', hx'⟩
    apply hx'
    calc (⁅x', y'⁆₁ : L') = ⁅φ (φ.symm x'), φ (φ.symm y')⁆₁ := by
          rw [φ.apply_symm_apply, φ.apply_symm_apply]
      _ = φ ⁅φ.symm x', φ.symm y'⁆₁ := (φ.map_bracket₁ _ _).symm
      _ = 0 := by rw [h0, map_zero]⟩

private theorem isEmpty_of_bracket2_zero_ne {K : Type u} {L : Type v} {L' : Type w} [Field K]
    [AddCommGroup L] [Module K L] [CompatibleLieRing L]
    [AddCommGroup L'] [Module K L'] [CompatibleLieRing L']
    (h0 : ∀ x y : L, (⁅x, y⁆₂ : L) = 0) (hne : ∃ x y : L', (⁅x, y⁆₂ : L') ≠ 0) :
    IsEmpty (CompatibleLieEquiv K L L') :=
  ⟨fun φ ↦ by
    rcases hne with ⟨x', y', hx'⟩
    apply hx'
    calc (⁅x', y'⁆₂ : L') = ⁅φ (φ.symm x'), φ (φ.symm y')⁆₂ := by
          rw [φ.apply_symm_apply, φ.apply_symm_apply]
      _ = φ ⁅φ.symm x', φ.symm y'⁆₂ := (φ.map_bracket₂ _ _).symm
      _ = 0 := by rw [h0, map_zero]⟩

private theorem not_hasNoncentralBracket1_coord4_c0 {K : Type u} [Field K]
    (d₁ d₂ d₃ c' d'₁ d'₂ d'₃ : K) :
    ¬ HasNoncentralBracket1 K
      (CoordCompatibleLie K 4 (mkBilin4Param K 0 d₁ d₂ d₃) (mkBilin4Param K c' d'₁ d'₂ d'₃)) := by
  rintro ⟨x, y, hnot⟩
  apply hnot
  rw [mem_center_iff]
  refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩ <;> ext i <;>
    simp only [bracket₁_coord4Param_val, bracket₂_coord4Param_val,
      mkBilin4Param_apply, CoordCompatibleLie.zero_val, Pi.zero_apply,
      vec4_zero, vec4_one, vec4_two] <;>
    fin_cases i <;> simp

private theorem not_hasNoncentralBracket2_coord4_c0 {K : Type u} [Field K]
    (c d₁ d₂ d₃ d'₁ d'₂ d'₃ : K) :
    ¬ HasNoncentralBracket2 K
      (CoordCompatibleLie K 4 (mkBilin4Param K c d₁ d₂ d₃) (mkBilin4Param K 0 d'₁ d'₂ d'₃)) := by
  rintro ⟨x, y, hnot⟩
  apply hnot
  rw [mem_center_iff]
  refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩ <;> ext i <;>
    simp only [bracket₁_coord4Param_val, bracket₂_coord4Param_val,
      mkBilin4Param_apply, CoordCompatibleLie.zero_val, Pi.zero_apply,
      vec4_zero, vec4_one, vec4_two] <;>
    fin_cases i <;> simp

private theorem hasNoncentralBracket1_coord4 {K : Type u} [Field K]
    {c d₁ d₂ d₃ c' d'₁ d'₂ d'₃ : K} (hc : c ≠ 0) (hd : d₁ ≠ 0 ∨ d'₁ ≠ 0) :
    HasNoncentralBracket1 K
      (CoordCompatibleLie K 4 (mkBilin4Param K c d₁ d₂ d₃) (mkBilin4Param K c' d'₁ d'₂ d'₃)) := by
  refine ⟨⟨vec4 1 0 0 0⟩, ⟨vec4 0 1 0 0⟩, fun hmem ↦ ?_⟩
  rw [mem_center_iff] at hmem
  rcases hd with hd1 | hd1'
  · have h3 := congr_arg (fun z ↦ z.val 3) (hmem.1 ⟨vec4 0 1 0 0⟩)
    simp only [bracket₁_coord4Param_val, mkBilin4Param_apply, CoordCompatibleLie.zero_val,
      Pi.zero_apply, vec4_zero, vec4_one, vec4_two, vec4_three] at h3
    have hm : d₁ * c = 0 := by linear_combination -h3
    exact hd1 ((mul_eq_zero.mp hm).resolve_right hc)
  · have h3 := congr_arg (fun z ↦ z.val 3) (hmem.2 ⟨vec4 0 1 0 0⟩)
    simp only [bracket₁_coord4Param_val, bracket₂_coord4Param_val, mkBilin4Param_apply,
      CoordCompatibleLie.zero_val, Pi.zero_apply, vec4_zero, vec4_one, vec4_two,
      vec4_three] at h3
    have hm : d'₁ * c = 0 := by linear_combination -h3
    exact hd1' ((mul_eq_zero.mp hm).resolve_right hc)

private theorem hasNoncentralBracket2_coord4 {K : Type u} [Field K]
    {c d₁ d₂ d₃ c' d'₁ d'₂ d'₃ : K} (hc' : c' ≠ 0) (hd : d₁ ≠ 0 ∨ d'₁ ≠ 0) :
    HasNoncentralBracket2 K
      (CoordCompatibleLie K 4 (mkBilin4Param K c d₁ d₂ d₃) (mkBilin4Param K c' d'₁ d'₂ d'₃)) := by
  refine ⟨⟨vec4 1 0 0 0⟩, ⟨vec4 0 1 0 0⟩, fun hmem ↦ ?_⟩
  rw [mem_center_iff] at hmem
  rcases hd with hd1 | hd1'
  · have h3 := congr_arg (fun z ↦ z.val 3) (hmem.1 ⟨vec4 0 1 0 0⟩)
    simp only [bracket₁_coord4Param_val, bracket₂_coord4Param_val, mkBilin4Param_apply,
      CoordCompatibleLie.zero_val, Pi.zero_apply, vec4_zero, vec4_one, vec4_two,
      vec4_three] at h3
    have hm : d₁ * c' = 0 := by linear_combination -h3
    exact hd1 ((mul_eq_zero.mp hm).resolve_right hc')
  · have h3 := congr_arg (fun z ↦ z.val 3) (hmem.2 ⟨vec4 0 1 0 0⟩)
    simp only [bracket₂_coord4Param_val, mkBilin4Param_apply, CoordCompatibleLie.zero_val,
      Pi.zero_apply, vec4_zero, vec4_one, vec4_two, vec4_three] at h3
    have hm : d'₁ * c' = 0 := by linear_combination -h3
    exact hd1' ((mul_eq_zero.mp hm).resolve_right hc')

private theorem isEmpty_of_b1 {K : Type u} {L : Type v} {L' : Type w} [Field K]
    [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L]
    [AddCommGroup L'] [Module K L'] [CompatibleLieRing L'] [CompatibleLieAlgebra K L']
    (h1 : HasNoncentralBracket1 K L) (h2 : ¬ HasNoncentralBracket1 K L') :
    IsEmpty (CompatibleLieEquiv K L L') :=
  ⟨fun φ ↦ h2 ((hasNoncentralBracket1_iff_of_equiv φ).mp h1)⟩

private theorem isEmpty_of_b1' {K : Type u} {L : Type v} {L' : Type w} [Field K]
    [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L]
    [AddCommGroup L'] [Module K L'] [CompatibleLieRing L'] [CompatibleLieAlgebra K L']
    (h1 : ¬ HasNoncentralBracket1 K L) (h2 : HasNoncentralBracket1 K L') :
    IsEmpty (CompatibleLieEquiv K L L') :=
  ⟨fun φ ↦ h1 ((hasNoncentralBracket1_iff_of_equiv φ).mpr h2)⟩

private theorem isEmpty_of_b2 {K : Type u} {L : Type v} {L' : Type w} [Field K]
    [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L]
    [AddCommGroup L'] [Module K L'] [CompatibleLieRing L'] [CompatibleLieAlgebra K L']
    (h1 : HasNoncentralBracket2 K L) (h2 : ¬ HasNoncentralBracket2 K L') :
    IsEmpty (CompatibleLieEquiv K L L') :=
  ⟨fun φ ↦ h2 ((hasNoncentralBracket2_iff_of_equiv φ).mp h1)⟩

private theorem isEmpty_of_b2' {K : Type u} {L : Type v} {L' : Type w} [Field K]
    [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L]
    [AddCommGroup L'] [Module K L'] [CompatibleLieRing L'] [CompatibleLieAlgebra K L']
    (h1 : ¬ HasNoncentralBracket2 K L) (h2 : HasNoncentralBracket2 K L') :
    IsEmpty (CompatibleLieEquiv K L L') :=
  ⟨fun φ ↦ h1 ((hasNoncentralBracket2_iff_of_equiv φ).mpr h2)⟩

private theorem isEmpty_of_n1 {K : Type u} {L : Type v} {L' : Type w} [Field K]
    [AddCommGroup L] [Module K L] [CompatibleLieRing L]
    [AddCommGroup L'] [Module K L'] [CompatibleLieRing L']
    (h1 : HasNonzeroNested1 L) (h2 : ¬ HasNonzeroNested1 L') :
    IsEmpty (CompatibleLieEquiv K L L') :=
  ⟨fun φ ↦ h2 ((hasNonzeroNested1_iff_of_equiv φ).mp h1)⟩

private theorem isEmpty_of_n1' {K : Type u} {L : Type v} {L' : Type w} [Field K]
    [AddCommGroup L] [Module K L] [CompatibleLieRing L]
    [AddCommGroup L'] [Module K L'] [CompatibleLieRing L']
    (h1 : ¬ HasNonzeroNested1 L) (h2 : HasNonzeroNested1 L') :
    IsEmpty (CompatibleLieEquiv K L L') :=
  ⟨fun φ ↦ h1 ((hasNonzeroNested1_iff_of_equiv φ).mpr h2)⟩

private theorem isEmpty_of_skewEquiv_both {K : Type u} {A B C D : Type u} [CommRing K]
    [AddCommGroup A] [Module K A] [CompatibleLieRing A]
    [AddCommGroup B] [Module K B] [CompatibleLieRing B]
    [AddCommGroup C] [Module K C] [CompatibleLieRing C]
    [AddCommGroup D] [Module K D] [CompatibleLieRing D]
    (s₁ : IsSkewIsomorphic K A B) (s₂ : IsSkewIsomorphic K C D)
    (h : IsEmpty (CompatibleLieEquiv K A C)) :
    IsEmpty (CompatibleLieEquiv K B D) := by
  obtain ⟨e₁⟩ := s₁
  obtain ⟨e₂⟩ := s₂
  refine ⟨fun g ↦ h.false {
    toLinearEquiv := e₁.toLinearEquiv.trans (g.toLinearEquiv.trans e₂.symm.toLinearEquiv)
    map_bracket₁' := fun x y ↦ by
      change e₂.symm (g (e₁ ⁅x, y⁆₁)) = ⁅e₂.symm (g (e₁ x)), e₂.symm (g (e₁ y))⁆₁
      rw [e₁.map_bracket₁₂, g.map_bracket₂, e₂.symm.map_bracket₂₁]
    map_bracket₂' := fun x y ↦ by
      change e₂.symm (g (e₁ ⁅x, y⁆₂)) = ⁅e₂.symm (g (e₁ x)), e₂.symm (g (e₁ y))⁆₂
      rw [e₁.map_bracket₂₁, g.map_bracket₁, e₂.symm.map_bracket₁₂] }⟩

private theorem coord4_bracket1_zero {K : Type u} [Field K]
    {d₁ d₂ d₃ c' d'₁ d'₂ d'₃ : K}
    (h1 : d₁ = 0) (h2 : d₂ = 0) (h3 : d₃ = 0) (x y :
      CoordCompatibleLie K 4 (mkBilin4Param K 0 d₁ d₂ d₃) (mkBilin4Param K c' d'₁ d'₂ d'₃)) :
    ⁅x, y⁆₁ = 0 := by
  ext i
  simp only [bracket₁_coord4Param_val, mkBilin4Param_apply, CoordCompatibleLie.zero_val,
    Pi.zero_apply, h1, h2, h3]
  fin_cases i <;> simp

private theorem coord4_bracket2_zero {K : Type u} [Field K]
    {c d₁ d₂ d₃ d'₁ d'₂ d'₃ : K}
    (h1 : d'₁ = 0) (h2 : d'₂ = 0) (h3 : d'₃ = 0) (x y :
      CoordCompatibleLie K 4 (mkBilin4Param K c d₁ d₂ d₃) (mkBilin4Param K 0 d'₁ d'₂ d'₃)) :
    ⁅x, y⁆₂ = 0 := by
  ext i
  simp only [bracket₂_coord4Param_val, mkBilin4Param_apply, CoordCompatibleLie.zero_val,
    Pi.zero_apply, h1, h2, h3]
  fin_cases i <;> simp

private theorem coord4_bracket1_ne_zero {K : Type u} [Field K]
    {c d₁ d₂ d₃ c' d'₁ d'₂ d'₃ : K} (hc : c ≠ 0) :
    ∃ x y : CoordCompatibleLie K 4 (mkBilin4Param K c d₁ d₂ d₃)
      (mkBilin4Param K c' d'₁ d'₂ d'₃), ⁅x, y⁆₁ ≠ 0 := by
  refine ⟨⟨vec4 1 0 0 0⟩, ⟨vec4 0 1 0 0⟩, fun h0 ↦ hc ?_⟩
  have h2 := congr_arg (fun z ↦ z.val 2) h0
  simpa [bracket₁_coord4Param_val, mkBilin4Param_apply] using h2

private theorem coord4_bracket2_ne_zero {K : Type u} [Field K]
    {c d₁ d₂ d₃ c' d'₁ d'₂ d'₃ : K} (hc' : c' ≠ 0) :
    ∃ x y : CoordCompatibleLie K 4 (mkBilin4Param K c d₁ d₂ d₃)
      (mkBilin4Param K c' d'₁ d'₂ d'₃), ⁅x, y⁆₂ ≠ 0 := by
  refine ⟨⟨vec4 1 0 0 0⟩, ⟨vec4 0 1 0 0⟩, fun h0 ↦ hc' ?_⟩
  have h2 := congr_arg (fun z ↦ z.val 2) h0
  simpa [bracket₂_coord4Param_val, mkBilin4Param_apply] using h2

/-- **Sections 4.4–4.5 (pairwise distinctness of all `21` dimension-4 families)**: over any field
`K` and any parameters `α : K` and nonzero `α', β, β' : K`, all `21` families `ncl4_1`–`ncl4_21`
are pairwise non-isomorphic, with exact parameter isomorphism criteria at the end (no `α ≠ 0`
assumption is needed on the left since `α = 0` in families `4, 16, 17, 18, 19` recovers earlier
families `2, 6, 7, 8, 9`). -/
theorem dim4_families_distinct {K : Type u} [Field K] {α α' β β' : K}
    (hα' : α' ≠ 0) (hβ : β ≠ 0) (hβ' : β' ≠ 0) :
    (IsEmpty (CompatibleLieEquiv K (ncl4_1 K) (ncl4_2 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_1 K) (ncl4_3 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_1 K) (ncl4_4 K α')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_1 K) (ncl4_5 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_1 K) (ncl4_6 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_1 K) (ncl4_7 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_1 K) (ncl4_8 K β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_1 K) (ncl4_9 K β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_1 K) (ncl4_10 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_1 K) (ncl4_11 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_1 K) (ncl4_12 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_1 K) (ncl4_13 K β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_1 K) (ncl4_14 K β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_1 K) (ncl4_15 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_1 K) (ncl4_16 K α')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_1 K) (ncl4_17 K α')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_1 K) (ncl4_18 K α' β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_1 K) (ncl4_19 K α' β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_1 K) (ncl4_20 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_1 K) (ncl4_21 K α'))) ∧
    (IsEmpty (CompatibleLieEquiv K (ncl4_2 K) (ncl4_3 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_2 K) (ncl4_4 K α')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_2 K) (ncl4_5 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_2 K) (ncl4_6 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_2 K) (ncl4_7 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_2 K) (ncl4_8 K β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_2 K) (ncl4_9 K β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_2 K) (ncl4_10 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_2 K) (ncl4_11 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_2 K) (ncl4_12 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_2 K) (ncl4_13 K β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_2 K) (ncl4_14 K β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_2 K) (ncl4_15 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_2 K) (ncl4_16 K α')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_2 K) (ncl4_17 K α')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_2 K) (ncl4_18 K α' β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_2 K) (ncl4_19 K α' β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_2 K) (ncl4_20 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_2 K) (ncl4_21 K α'))) ∧
    (IsEmpty (CompatibleLieEquiv K (ncl4_3 K) (ncl4_4 K α')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_3 K) (ncl4_5 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_3 K) (ncl4_6 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_3 K) (ncl4_7 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_3 K) (ncl4_8 K β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_3 K) (ncl4_9 K β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_3 K) (ncl4_10 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_3 K) (ncl4_11 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_3 K) (ncl4_12 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_3 K) (ncl4_13 K β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_3 K) (ncl4_14 K β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_3 K) (ncl4_15 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_3 K) (ncl4_16 K α')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_3 K) (ncl4_17 K α')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_3 K) (ncl4_18 K α' β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_3 K) (ncl4_19 K α' β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_3 K) (ncl4_20 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_3 K) (ncl4_21 K α'))) ∧
    (IsEmpty (CompatibleLieEquiv K (ncl4_4 K α) (ncl4_5 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_4 K α) (ncl4_6 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_4 K α) (ncl4_7 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_4 K α) (ncl4_8 K β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_4 K α) (ncl4_9 K β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_4 K α) (ncl4_10 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_4 K α) (ncl4_11 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_4 K α) (ncl4_12 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_4 K α) (ncl4_13 K β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_4 K α) (ncl4_14 K β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_4 K α) (ncl4_15 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_4 K α) (ncl4_16 K α')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_4 K α) (ncl4_17 K α')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_4 K α) (ncl4_18 K α' β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_4 K α) (ncl4_19 K α' β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_4 K α) (ncl4_20 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_4 K α) (ncl4_21 K α'))) ∧
    (IsEmpty (CompatibleLieEquiv K (ncl4_5 K) (ncl4_6 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_5 K) (ncl4_7 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_5 K) (ncl4_8 K β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_5 K) (ncl4_9 K β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_5 K) (ncl4_10 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_5 K) (ncl4_11 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_5 K) (ncl4_12 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_5 K) (ncl4_13 K β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_5 K) (ncl4_14 K β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_5 K) (ncl4_15 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_5 K) (ncl4_16 K α')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_5 K) (ncl4_17 K α')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_5 K) (ncl4_18 K α' β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_5 K) (ncl4_19 K α' β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_5 K) (ncl4_20 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_5 K) (ncl4_21 K α'))) ∧
    (IsEmpty (CompatibleLieEquiv K (ncl4_6 K) (ncl4_7 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_6 K) (ncl4_8 K β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_6 K) (ncl4_9 K β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_6 K) (ncl4_10 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_6 K) (ncl4_11 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_6 K) (ncl4_12 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_6 K) (ncl4_13 K β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_6 K) (ncl4_14 K β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_6 K) (ncl4_15 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_6 K) (ncl4_16 K α')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_6 K) (ncl4_17 K α')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_6 K) (ncl4_18 K α' β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_6 K) (ncl4_19 K α' β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_6 K) (ncl4_20 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_6 K) (ncl4_21 K α'))) ∧
    (IsEmpty (CompatibleLieEquiv K (ncl4_7 K) (ncl4_8 K β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_7 K) (ncl4_9 K β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_7 K) (ncl4_10 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_7 K) (ncl4_11 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_7 K) (ncl4_12 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_7 K) (ncl4_13 K β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_7 K) (ncl4_14 K β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_7 K) (ncl4_15 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_7 K) (ncl4_16 K α')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_7 K) (ncl4_17 K α')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_7 K) (ncl4_18 K α' β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_7 K) (ncl4_19 K α' β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_7 K) (ncl4_20 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_7 K) (ncl4_21 K α'))) ∧
    (IsEmpty (CompatibleLieEquiv K (ncl4_8 K β) (ncl4_9 K β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_8 K β) (ncl4_10 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_8 K β) (ncl4_11 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_8 K β) (ncl4_12 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_8 K β) (ncl4_13 K β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_8 K β) (ncl4_14 K β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_8 K β) (ncl4_15 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_8 K β) (ncl4_16 K α')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_8 K β) (ncl4_17 K α')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_8 K β) (ncl4_18 K α' β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_8 K β) (ncl4_19 K α' β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_8 K β) (ncl4_20 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_8 K β) (ncl4_21 K α'))) ∧
    (IsEmpty (CompatibleLieEquiv K (ncl4_9 K β) (ncl4_10 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_9 K β) (ncl4_11 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_9 K β) (ncl4_12 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_9 K β) (ncl4_13 K β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_9 K β) (ncl4_14 K β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_9 K β) (ncl4_15 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_9 K β) (ncl4_16 K α')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_9 K β) (ncl4_17 K α')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_9 K β) (ncl4_18 K α' β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_9 K β) (ncl4_19 K α' β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_9 K β) (ncl4_20 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_9 K β) (ncl4_21 K α'))) ∧
    (IsEmpty (CompatibleLieEquiv K (ncl4_10 K) (ncl4_11 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_10 K) (ncl4_12 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_10 K) (ncl4_13 K β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_10 K) (ncl4_14 K β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_10 K) (ncl4_15 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_10 K) (ncl4_16 K α')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_10 K) (ncl4_17 K α')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_10 K) (ncl4_18 K α' β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_10 K) (ncl4_19 K α' β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_10 K) (ncl4_20 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_10 K) (ncl4_21 K α'))) ∧
    (IsEmpty (CompatibleLieEquiv K (ncl4_11 K) (ncl4_12 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_11 K) (ncl4_13 K β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_11 K) (ncl4_14 K β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_11 K) (ncl4_15 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_11 K) (ncl4_16 K α')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_11 K) (ncl4_17 K α')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_11 K) (ncl4_18 K α' β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_11 K) (ncl4_19 K α' β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_11 K) (ncl4_20 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_11 K) (ncl4_21 K α'))) ∧
    (IsEmpty (CompatibleLieEquiv K (ncl4_12 K) (ncl4_13 K β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_12 K) (ncl4_14 K β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_12 K) (ncl4_15 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_12 K) (ncl4_16 K α')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_12 K) (ncl4_17 K α')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_12 K) (ncl4_18 K α' β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_12 K) (ncl4_19 K α' β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_12 K) (ncl4_20 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_12 K) (ncl4_21 K α'))) ∧
    (IsEmpty (CompatibleLieEquiv K (ncl4_13 K β) (ncl4_14 K β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_13 K β) (ncl4_15 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_13 K β) (ncl4_16 K α')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_13 K β) (ncl4_17 K α')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_13 K β) (ncl4_18 K α' β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_13 K β) (ncl4_19 K α' β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_13 K β) (ncl4_20 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_13 K β) (ncl4_21 K α'))) ∧
    (IsEmpty (CompatibleLieEquiv K (ncl4_14 K β) (ncl4_15 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_14 K β) (ncl4_16 K α')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_14 K β) (ncl4_17 K α')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_14 K β) (ncl4_18 K α' β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_14 K β) (ncl4_19 K α' β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_14 K β) (ncl4_20 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_14 K β) (ncl4_21 K α'))) ∧
    (IsEmpty (CompatibleLieEquiv K (ncl4_15 K) (ncl4_16 K α')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_15 K) (ncl4_17 K α')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_15 K) (ncl4_18 K α' β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_15 K) (ncl4_19 K α' β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_15 K) (ncl4_20 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_15 K) (ncl4_21 K α'))) ∧
    (IsEmpty (CompatibleLieEquiv K (ncl4_16 K α) (ncl4_17 K α')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_16 K α) (ncl4_18 K α' β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_16 K α) (ncl4_19 K α' β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_16 K α) (ncl4_20 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_16 K α) (ncl4_21 K α'))) ∧
    (IsEmpty (CompatibleLieEquiv K (ncl4_17 K α) (ncl4_18 K α' β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_17 K α) (ncl4_19 K α' β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_17 K α) (ncl4_20 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_17 K α) (ncl4_21 K α'))) ∧
    (IsEmpty (CompatibleLieEquiv K (ncl4_18 K α β) (ncl4_19 K α' β')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_18 K α β) (ncl4_20 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_18 K α β) (ncl4_21 K α'))) ∧
    (IsEmpty (CompatibleLieEquiv K (ncl4_19 K α β) (ncl4_20 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_19 K α β) (ncl4_21 K α'))) ∧
    IsEmpty (CompatibleLieEquiv K (ncl4_20 K) (ncl4_21 K α')) ∧
    ((Nonempty (CompatibleLieEquiv K (ncl4_4 K α) (ncl4_4 K α')) ↔ α = α') ∧
      (Nonempty (CompatibleLieEquiv K (ncl4_8 K β) (ncl4_8 K β')) ↔ β = β') ∧
      Nonempty (CompatibleLieEquiv K (ncl4_9 K β) (ncl4_9 K β')) ∧
      (Nonempty (CompatibleLieEquiv K (ncl4_13 K β) (ncl4_13 K β')) ↔ β = β') ∧
      Nonempty (CompatibleLieEquiv K (ncl4_14 K β) (ncl4_14 K β')) ∧
      (Nonempty (CompatibleLieEquiv K (ncl4_16 K α) (ncl4_16 K α')) ↔ α = α') ∧
      (Nonempty (CompatibleLieEquiv K (ncl4_17 K α) (ncl4_17 K α')) ↔ α = α') ∧
      (Nonempty (CompatibleLieEquiv K (ncl4_18 K α β) (ncl4_18 K α' β')) ↔ α = α' ∧ β = β') ∧
      (Nonempty (CompatibleLieEquiv K (ncl4_19 K α β) (ncl4_19 K α' β')) ↔ α = α') ∧
      (Nonempty (CompatibleLieEquiv K (ncl4_21 K α) (ncl4_21 K α')) ↔ α = α')) := by
  have h20a := ncl4_20_omitted_extension_of_ncl2 K α β
  have h20b := ncl4_20_omitted_extension_of_ncl2 K α' β'
  have h21b := ncl4_21_omitted_extension_of_ncl3_4 hα' α β
  have h6_7 : IsEmpty (CompatibleLieEquiv K (ncl4_6 K) (ncl4_7 K)) :=
    isEmpty_of_n1 (model4_hasNonzeroNested1 0 0 0 0) (not_hasNonzeroNested1_coord4_of_d0 1 0 1 0 0)
  have h6_8 : IsEmpty (CompatibleLieEquiv K (ncl4_6 K) (ncl4_8 K β')) :=
    ⟨fun φ ↦ hβ' ((model4_equiv_invariants φ).2.2.1 rfl).symm⟩
  have h6_9 : IsEmpty (CompatibleLieEquiv K (ncl4_6 K) (ncl4_9 K β')) :=
    ⟨fun φ ↦ hβ' ((model4_equiv_invariants φ).2.1.mp rfl)⟩
  have h6_10 : IsEmpty (CompatibleLieEquiv K (ncl4_6 K) (ncl4_10 K)) :=
    isEmpty_symm ⟨fun φ ↦ one_ne_zero ((model4_equiv_invariants φ).2.2.2 rfl rfl rfl)⟩
  have h7_8 : IsEmpty (CompatibleLieEquiv K (ncl4_7 K) (ncl4_8 K β')) :=
    isEmpty_of_n1' (not_hasNonzeroNested1_coord4_of_d0 1 0 1 0 0)
      (model4_hasNonzeroNested1 0 β' 0 0)
  have h7_9 : IsEmpty (CompatibleLieEquiv K (ncl4_7 K) (ncl4_9 K β')) :=
    isEmpty_of_n1' (not_hasNonzeroNested1_coord4_of_d0 1 0 1 0 0)
      (model4_hasNonzeroNested1 0 0 β' 0)
  have h7_10 : IsEmpty (CompatibleLieEquiv K (ncl4_7 K) (ncl4_10 K)) :=
    isEmpty_of_n1' (not_hasNonzeroNested1_coord4_of_d0 1 0 1 0 0) (model4_hasNonzeroNested1 0 0 0 1)
  have h8_9 : IsEmpty (CompatibleLieEquiv K (ncl4_8 K β) (ncl4_9 K β')) :=
    ⟨fun φ ↦ hβ' ((model4_equiv_invariants φ).2.1.mp rfl)⟩
  have h8_10 : IsEmpty (CompatibleLieEquiv K (ncl4_8 K β) (ncl4_10 K)) :=
    ⟨fun φ ↦ hβ ((model4_equiv_invariants φ).2.2.1 rfl)⟩
  have h9_10 : IsEmpty (CompatibleLieEquiv K (ncl4_9 K β) (ncl4_10 K)) :=
    isEmpty_symm ⟨fun φ ↦ hβ ((model4_equiv_invariants φ).2.1.mp rfl)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- ncl4_1 vs 2..21
    exact ⟨isEmpty_of_center_ne (by rw [finrank_center_ncl4_1, finrank_center_ncl4_2]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_1, finrank_center_ncl4_3]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_1, finrank_center_ncl4_4]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_1, finrank_center_ncl4_5]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_1, finrank_center_ncl4_6]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_1, finrank_center_ncl4_7]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_1, finrank_center_ncl4_8]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_1, finrank_center_ncl4_9]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_1, finrank_center_ncl4_10]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_1, finrank_center_ncl4_11]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_1, finrank_center_ncl4_12]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_1, finrank_center_ncl4_13]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_1, finrank_center_ncl4_14]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_1, finrank_center_ncl4_15]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_1, finrank_center_ncl4_16]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_1, finrank_center_ncl4_17]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_1, finrank_center_ncl4_18]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_1, finrank_center_ncl4_19]; omega),
      isEmpty_symm h20a.2.2.2.1, isEmpty_symm h21b.2.2.2.2.1⟩
  · -- ncl4_2 vs 3..21
    exact ⟨isEmpty_of_bracket2_zero_ne (coord4_bracket2_zero rfl rfl rfl)
        (coord4_bracket2_ne_zero one_ne_zero),
      isEmpty_of_bracket2_zero_ne (coord4_bracket2_zero rfl rfl rfl)
        (coord4_bracket2_ne_zero hα'),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_2, finrank_center_ncl4_5]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_2, finrank_center_ncl4_6]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_2, finrank_center_ncl4_7]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_2, finrank_center_ncl4_8]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_2, finrank_center_ncl4_9]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_2, finrank_center_ncl4_10]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_2, finrank_center_ncl4_11]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_2, finrank_center_ncl4_12]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_2, finrank_center_ncl4_13]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_2, finrank_center_ncl4_14]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_2, finrank_center_ncl4_15]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_2, finrank_center_ncl4_16]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_2, finrank_center_ncl4_17]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_2, finrank_center_ncl4_18]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_2, finrank_center_ncl4_19]; omega),
      isEmpty_symm h20a.2.2.2.2.1, isEmpty_symm h21b.2.2.2.2.2.1⟩
  · -- ncl4_3 vs 4..21
    exact ⟨isEmpty_of_bracket1_zero_ne (coord4_bracket1_zero rfl rfl rfl)
        (coord4_bracket1_ne_zero one_ne_zero),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_3, finrank_center_ncl4_5]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_3, finrank_center_ncl4_6]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_3, finrank_center_ncl4_7]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_3, finrank_center_ncl4_8]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_3, finrank_center_ncl4_9]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_3, finrank_center_ncl4_10]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_3, finrank_center_ncl4_11]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_3, finrank_center_ncl4_12]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_3, finrank_center_ncl4_13]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_3, finrank_center_ncl4_14]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_3, finrank_center_ncl4_15]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_3, finrank_center_ncl4_16]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_3, finrank_center_ncl4_17]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_3, finrank_center_ncl4_18]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_3, finrank_center_ncl4_19]; omega),
      isEmpty_symm h20a.2.2.2.2.2.1, isEmpty_symm h21b.2.2.2.2.2.2.1⟩
  · -- ncl4_4 vs 5..21
    exact ⟨isEmpty_of_center_ne (by rw [finrank_center_ncl4_4, finrank_center_ncl4_5]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_4, finrank_center_ncl4_6]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_4, finrank_center_ncl4_7]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_4, finrank_center_ncl4_8]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_4, finrank_center_ncl4_9]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_4, finrank_center_ncl4_10]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_4, finrank_center_ncl4_11]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_4, finrank_center_ncl4_12]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_4, finrank_center_ncl4_13]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_4, finrank_center_ncl4_14]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_4, finrank_center_ncl4_15]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_4, finrank_center_ncl4_16]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_4, finrank_center_ncl4_17]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_4, finrank_center_ncl4_18]; omega),
      isEmpty_of_center_ne (by rw [finrank_center_ncl4_4, finrank_center_ncl4_19]; omega),
      isEmpty_symm h20a.2.2.2.2.2.2.1, isEmpty_symm h21b.2.2.2.2.2.2.2.1⟩
  · -- ncl4_5 vs 6..21
    exact ⟨isEmpty_of_b1' (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket1_coord4 one_ne_zero (Or.inl one_ne_zero)),
      isEmpty_of_b1' (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket1_coord4 one_ne_zero (Or.inr one_ne_zero)),
      isEmpty_of_b1' (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket1_coord4 one_ne_zero (Or.inl one_ne_zero)),
      isEmpty_of_b1' (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket1_coord4 one_ne_zero (Or.inl one_ne_zero)),
      isEmpty_of_b1' (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket1_coord4 one_ne_zero (Or.inl one_ne_zero)),
      isEmpty_of_b2' (not_hasNoncentralBracket2_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket2_coord4 one_ne_zero (Or.inr one_ne_zero)),
      isEmpty_of_b2' (not_hasNoncentralBracket2_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket2_coord4 one_ne_zero (Or.inl one_ne_zero)),
      isEmpty_of_b2' (not_hasNoncentralBracket2_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket2_coord4 one_ne_zero (Or.inr one_ne_zero)),
      isEmpty_of_b2' (not_hasNoncentralBracket2_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket2_coord4 one_ne_zero (Or.inr one_ne_zero)),
      isEmpty_of_b2' (not_hasNoncentralBracket2_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket2_coord4 one_ne_zero (Or.inr one_ne_zero)),
      isEmpty_of_b1' (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket1_coord4 one_ne_zero (Or.inl one_ne_zero)),
      isEmpty_of_b1' (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket1_coord4 one_ne_zero (Or.inr one_ne_zero)),
      isEmpty_of_b1' (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket1_coord4 one_ne_zero (Or.inl one_ne_zero)),
      isEmpty_of_b1' (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket1_coord4 one_ne_zero (Or.inl one_ne_zero)),
      isEmpty_symm h20a.2.2.2.2.2.2.2.1, isEmpty_symm h21b.2.2.2.2.2.2.2.2.1⟩
  · -- ncl4_6 vs 7..21
    exact ⟨h6_7, h6_8, h6_9, h6_10,
      isEmpty_of_b1 (hasNoncentralBracket1_coord4 one_ne_zero (Or.inl one_ne_zero))
        (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _),
      isEmpty_of_b1 (hasNoncentralBracket1_coord4 one_ne_zero (Or.inl one_ne_zero))
        (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _),
      isEmpty_of_b1 (hasNoncentralBracket1_coord4 one_ne_zero (Or.inl one_ne_zero))
        (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _),
      isEmpty_of_b1 (hasNoncentralBracket1_coord4 one_ne_zero (Or.inl one_ne_zero))
        (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _),
      isEmpty_of_b1 (hasNoncentralBracket1_coord4 one_ne_zero (Or.inl one_ne_zero))
        (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _),
      isEmpty_of_b2' (not_hasNoncentralBracket2_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket2_coord4 hα' (Or.inl one_ne_zero)),
      isEmpty_of_b2' (not_hasNoncentralBracket2_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket2_coord4 hα' (Or.inr one_ne_zero)),
      isEmpty_of_b2' (not_hasNoncentralBracket2_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket2_coord4 hα' (Or.inl one_ne_zero)),
      isEmpty_of_b2' (not_hasNoncentralBracket2_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket2_coord4 hα' (Or.inl one_ne_zero)),
      isEmpty_symm h20b.2.2.2.2.2.2.2.2.1, isEmpty_symm h21b.2.2.2.2.2.2.2.2.2.1⟩
  · -- ncl4_7 vs 8..21
    exact ⟨h7_8, h7_9, h7_10,
      isEmpty_of_b1 (hasNoncentralBracket1_coord4 one_ne_zero (Or.inr one_ne_zero))
        (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _),
      isEmpty_of_b1 (hasNoncentralBracket1_coord4 one_ne_zero (Or.inr one_ne_zero))
        (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _),
      isEmpty_of_b1 (hasNoncentralBracket1_coord4 one_ne_zero (Or.inr one_ne_zero))
        (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _),
      isEmpty_of_b1 (hasNoncentralBracket1_coord4 one_ne_zero (Or.inr one_ne_zero))
        (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _),
      isEmpty_of_b1 (hasNoncentralBracket1_coord4 one_ne_zero (Or.inr one_ne_zero))
        (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _),
      isEmpty_of_b2' (not_hasNoncentralBracket2_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket2_coord4 hα' (Or.inl one_ne_zero)),
      isEmpty_of_b2' (not_hasNoncentralBracket2_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket2_coord4 hα' (Or.inr one_ne_zero)),
      isEmpty_of_b2' (not_hasNoncentralBracket2_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket2_coord4 hα' (Or.inl one_ne_zero)),
      isEmpty_of_b2' (not_hasNoncentralBracket2_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket2_coord4 hα' (Or.inl one_ne_zero)),
      isEmpty_symm h20b.2.2.2.2.2.2.2.2.2.1, isEmpty_symm h21b.2.2.2.2.2.2.2.2.2.2.1⟩
  · -- ncl4_8 vs 9..21
    exact ⟨h8_9, h8_10,
      isEmpty_of_b1 (hasNoncentralBracket1_coord4 one_ne_zero (Or.inl one_ne_zero))
        (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _),
      isEmpty_of_b1 (hasNoncentralBracket1_coord4 one_ne_zero (Or.inl one_ne_zero))
        (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _),
      isEmpty_of_b1 (hasNoncentralBracket1_coord4 one_ne_zero (Or.inl one_ne_zero))
        (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _),
      isEmpty_of_b1 (hasNoncentralBracket1_coord4 one_ne_zero (Or.inl one_ne_zero))
        (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _),
      isEmpty_of_b1 (hasNoncentralBracket1_coord4 one_ne_zero (Or.inl one_ne_zero))
        (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _),
      isEmpty_of_b2' (not_hasNoncentralBracket2_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket2_coord4 hα' (Or.inl one_ne_zero)),
      isEmpty_of_b2' (not_hasNoncentralBracket2_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket2_coord4 hα' (Or.inr one_ne_zero)),
      isEmpty_of_b2' (not_hasNoncentralBracket2_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket2_coord4 hα' (Or.inl one_ne_zero)),
      isEmpty_of_b2' (not_hasNoncentralBracket2_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket2_coord4 hα' (Or.inl one_ne_zero)),
      isEmpty_symm h20a.2.2.2.2.2.2.2.2.2.2.1, isEmpty_symm h21b.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · -- ncl4_9 vs 10..21
    exact ⟨h9_10,
      isEmpty_of_b1 (hasNoncentralBracket1_coord4 one_ne_zero (Or.inl one_ne_zero))
        (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _),
      isEmpty_of_b1 (hasNoncentralBracket1_coord4 one_ne_zero (Or.inl one_ne_zero))
        (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _),
      isEmpty_of_b1 (hasNoncentralBracket1_coord4 one_ne_zero (Or.inl one_ne_zero))
        (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _),
      isEmpty_of_b1 (hasNoncentralBracket1_coord4 one_ne_zero (Or.inl one_ne_zero))
        (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _),
      isEmpty_of_b1 (hasNoncentralBracket1_coord4 one_ne_zero (Or.inl one_ne_zero))
        (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _),
      isEmpty_of_b2' (not_hasNoncentralBracket2_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket2_coord4 hα' (Or.inl one_ne_zero)),
      isEmpty_of_b2' (not_hasNoncentralBracket2_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket2_coord4 hα' (Or.inr one_ne_zero)),
      isEmpty_of_b2' (not_hasNoncentralBracket2_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket2_coord4 hα' (Or.inl one_ne_zero)),
      isEmpty_of_b2' (not_hasNoncentralBracket2_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket2_coord4 hα' (Or.inl one_ne_zero)),
      isEmpty_symm h20a.2.2.2.2.2.2.2.2.2.2.2.1, isEmpty_symm h21b.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · -- ncl4_10 vs 11..21
    exact ⟨isEmpty_of_b1 (hasNoncentralBracket1_coord4 one_ne_zero (Or.inl one_ne_zero))
        (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _),
      isEmpty_of_b1 (hasNoncentralBracket1_coord4 one_ne_zero (Or.inl one_ne_zero))
        (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _),
      isEmpty_of_b1 (hasNoncentralBracket1_coord4 one_ne_zero (Or.inl one_ne_zero))
        (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _),
      isEmpty_of_b1 (hasNoncentralBracket1_coord4 one_ne_zero (Or.inl one_ne_zero))
        (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _),
      isEmpty_of_b1 (hasNoncentralBracket1_coord4 one_ne_zero (Or.inl one_ne_zero))
        (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _),
      isEmpty_of_b2' (not_hasNoncentralBracket2_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket2_coord4 hα' (Or.inl one_ne_zero)),
      isEmpty_of_b2' (not_hasNoncentralBracket2_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket2_coord4 hα' (Or.inr one_ne_zero)),
      isEmpty_of_b2' (not_hasNoncentralBracket2_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket2_coord4 hα' (Or.inl one_ne_zero)),
      isEmpty_of_b2' (not_hasNoncentralBracket2_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket2_coord4 hα' (Or.inl one_ne_zero)),
      isEmpty_symm h20b.2.2.2.2.2.2.2.2.2.2.2.2.1,
      isEmpty_symm h21b.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · -- ncl4_11 vs 12..21
    exact ⟨isEmpty_of_skewEquiv_both
        (ncl4_6_isSkewIsomorphic_ncl4_11 K) (ncl4_7_isSkewIsomorphic_ncl4_12 K) h6_7,
      isEmpty_of_skewEquiv_both
        (ncl4_6_isSkewIsomorphic_ncl4_11 K) (ncl4_8_isSkewIsomorphic_ncl4_13 K β') h6_8,
      isEmpty_of_skewEquiv_both
        (ncl4_6_isSkewIsomorphic_ncl4_11 K) (ncl4_9_isSkewIsomorphic_ncl4_14 K β') h6_9,
      isEmpty_of_skewEquiv_both
        (ncl4_6_isSkewIsomorphic_ncl4_11 K) (ncl4_10_isSkewIsomorphic_ncl4_15 K) h6_10,
      isEmpty_of_b1' (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket1_coord4 one_ne_zero (Or.inl one_ne_zero)),
      isEmpty_of_b1' (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket1_coord4 one_ne_zero (Or.inr one_ne_zero)),
      isEmpty_of_b1' (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket1_coord4 one_ne_zero (Or.inl one_ne_zero)),
      isEmpty_of_b1' (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket1_coord4 one_ne_zero (Or.inl one_ne_zero)),
      isEmpty_symm h20b.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      isEmpty_symm h21b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · -- ncl4_12 vs 13..21
    exact ⟨isEmpty_of_skewEquiv_both
        (ncl4_7_isSkewIsomorphic_ncl4_12 K) (ncl4_8_isSkewIsomorphic_ncl4_13 K β') h7_8,
      isEmpty_of_skewEquiv_both
        (ncl4_7_isSkewIsomorphic_ncl4_12 K) (ncl4_9_isSkewIsomorphic_ncl4_14 K β') h7_9,
      isEmpty_of_skewEquiv_both
        (ncl4_7_isSkewIsomorphic_ncl4_12 K) (ncl4_10_isSkewIsomorphic_ncl4_15 K) h7_10,
      isEmpty_of_b1' (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket1_coord4 one_ne_zero (Or.inl one_ne_zero)),
      isEmpty_of_b1' (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket1_coord4 one_ne_zero (Or.inr one_ne_zero)),
      isEmpty_of_b1' (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket1_coord4 one_ne_zero (Or.inl one_ne_zero)),
      isEmpty_of_b1' (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket1_coord4 one_ne_zero (Or.inl one_ne_zero)),
      isEmpty_symm h20b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      isEmpty_symm h21b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · -- ncl4_13 vs 14..21
    exact ⟨isEmpty_of_skewEquiv_both
        (ncl4_8_isSkewIsomorphic_ncl4_13 K β) (ncl4_9_isSkewIsomorphic_ncl4_14 K β') h8_9,
      isEmpty_of_skewEquiv_both
        (ncl4_8_isSkewIsomorphic_ncl4_13 K β) (ncl4_10_isSkewIsomorphic_ncl4_15 K) h8_10,
      isEmpty_of_b1' (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket1_coord4 one_ne_zero (Or.inl one_ne_zero)),
      isEmpty_of_b1' (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket1_coord4 one_ne_zero (Or.inr one_ne_zero)),
      isEmpty_of_b1' (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket1_coord4 one_ne_zero (Or.inl one_ne_zero)),
      isEmpty_of_b1' (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket1_coord4 one_ne_zero (Or.inl one_ne_zero)),
      isEmpty_symm h20a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      isEmpty_symm h21b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · -- ncl4_14 vs 15..21
    exact ⟨isEmpty_of_skewEquiv_both
        (ncl4_9_isSkewIsomorphic_ncl4_14 K β) (ncl4_10_isSkewIsomorphic_ncl4_15 K) h9_10,
      isEmpty_of_b1' (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket1_coord4 one_ne_zero (Or.inl one_ne_zero)),
      isEmpty_of_b1' (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket1_coord4 one_ne_zero (Or.inr one_ne_zero)),
      isEmpty_of_b1' (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket1_coord4 one_ne_zero (Or.inl one_ne_zero)),
      isEmpty_of_b1' (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket1_coord4 one_ne_zero (Or.inl one_ne_zero)),
      isEmpty_symm h20a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      isEmpty_symm h21b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · -- ncl4_15 vs 16..21
    exact ⟨isEmpty_of_b1' (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket1_coord4 one_ne_zero (Or.inl one_ne_zero)),
      isEmpty_of_b1' (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket1_coord4 one_ne_zero (Or.inr one_ne_zero)),
      isEmpty_of_b1' (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket1_coord4 one_ne_zero (Or.inl one_ne_zero)),
      isEmpty_of_b1' (not_hasNoncentralBracket1_coord4_c0 _ _ _ _ _ _ _)
        (hasNoncentralBracket1_coord4 one_ne_zero (Or.inl one_ne_zero)),
      isEmpty_symm h20b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      isEmpty_symm h21b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · -- ncl4_16 vs 17..21
    exact ⟨isEmpty_of_n1 (model4_hasNonzeroNested1 α 0 0 0)
        (not_hasNonzeroNested1_coord4_of_d0 1 α' 1 0 0),
      ⟨fun φ ↦ hβ' ((model4_equiv_invariants φ).2.2.1 rfl).symm⟩,
      ⟨fun φ ↦ hβ' ((model4_equiv_invariants φ).2.1.mp rfl)⟩,
      isEmpty_symm h20a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      isEmpty_symm h21b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · -- ncl4_17 vs 18..21
    exact ⟨isEmpty_of_n1' (not_hasNonzeroNested1_coord4_of_d0 1 α 1 0 0)
        (model4_hasNonzeroNested1 α' β' 0 0),
      isEmpty_of_n1' (not_hasNonzeroNested1_coord4_of_d0 1 α 1 0 0)
        (model4_hasNonzeroNested1 α' 0 β' 0),
      isEmpty_symm h20a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      isEmpty_symm h21b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · -- ncl4_18 vs 19..21
    exact ⟨⟨fun φ ↦ hβ' ((model4_equiv_invariants φ).2.1.mp rfl)⟩,
      isEmpty_symm h20a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      isEmpty_symm h21b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · -- ncl4_19 vs 20..21
    exact ⟨isEmpty_symm h20a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      isEmpty_symm h21b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · -- ncl4_20 vs 21
    exact isEmpty_symm h21b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · -- Parameter criteria
    exact ⟨ncl4_4_iso_iff α α', ncl4_8_iso_iff β β', ncl4_9_iso hβ hβ', ncl4_13_iso_iff β β',
      ncl4_14_iso hβ hβ', ncl4_16_iso_iff α α', ncl4_17_iso_iff α α', ncl4_18_iso_iff α β α' β',
      ncl4_19_iso_iff hβ hβ', ncl4_21_iso_iff α α'⟩

end Dim4ClassificationAndDistinctness

end Papers.arxiv_2406_04036
