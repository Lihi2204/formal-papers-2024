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
public import Papers.arxiv_2406_04036.CohomologyOrbits
public import Papers.arxiv_2406_04036.Dim4OrbitsNcl32And33
public import Papers.arxiv_2406_04036.LowDimModels
public import Papers.arxiv_2406_04036.SwitchCopy

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Extensions of `NCL₃,₄^α`, Model Isomorphism Invariants, and Omitted Family `NCL₄,₂₁^α`

This module formalizes the `1`-dimensional central extensions of `NCL₃,₄^α` (`α ≠ 0`) and the
exact isomorphism / non-isomorphism invariants for all 4-dimensional central-extension families in
Section 4.4 of Manuel Ladra, Bernardo Leite da Cunha, and Samuel A. Lopes, *A classification of
nilpotent compatible Lie algebras* (`arXiv:2406.04036v2`), over standard Lean axioms (and any
field `K`):

* **Extensions of `NCL₃,₄^α` (`ncl3_4_admissible_ext_classification`)**: every admissible
  `1`-dimensional central extension of `ncl3_4 K α` is isomorphic to `ncl4_16 K α`,
  `ncl4_17 K α`, `ncl4_18 K α β` (`β ≠ 0`), `ncl4_19 K α 1`, or the omitted family `ncl4_21 K α`.
* **Unified `Model4` isomorphism invariants (`model4_equiv_invariants`)**: structural invariant
  analysis for `CoordCompatibleLie K 4 (mkBilin4Param K 1 1 0 0) (mkBilin4Param K c d₁ d₂ d₃)`,
  yielding exact parameter iff criteria (`ncl4_8_iso_iff`, `ncl4_13_iso_iff`, `ncl4_16_iso_iff`,
  `ncl4_17_iso_iff`, `ncl4_18_iso_iff`, `ncl4_21_iso_iff`) and pairwise separations within both
  the `Model4` and switched `Model4` groups.
* **Omitted `NCL₃,₄^α` extension (`ncl4_21_omitted_extension_of_ncl3_4`)**: `ncl4_21 K α` is a
  `4`-dimensional nilpotent compatible Lie algebra with `1`-dimensional center, realized as an
  admissible `1`-dimensional central extension of `ncl3_4 K α` (`[Δ₁₂, α • Δ₁₂ + Δ₀₁]`), and is
  non-isomorphic to all `20` prior families `ncl4_1`–`ncl4_20` for any parameters `α', β`.
-/

public section

namespace Papers.arxiv_2406_04036

open CompatibleLie CompatibleLieAlgebra
open scoped CompatibleLie

section Ncl34AndModel4Invariants

universe u v

/-- **Section 4.4 (extensions of `NCL₃,₄^α`)**: every admissible `1`-dimensional central extension
of `ncl3_4 K α` over any field `K` is isomorphic to `ncl4_16 K α`, `ncl4_17 K α`,
`ncl4_18 K α β` (`β ≠ 0`), `ncl4_19 K α 1`, or `ncl4_21 K α`. -/
theorem ncl3_4_admissible_ext_classification {K : Type u} [Field K] {α : K}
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
      (CompatibleCentralExtension K (ncl3_4 K α) K ω) (ncl4_21 K α)) :=
  coord3_1_α_admissible_ext_classification α ω hω

/-- Unified 4-dimensional coordinate carrier `[e₀, e₁]₁ = e₂`, `[e₁, e₂]₁ = e₃`,
`[e₀, e₁]₂ = c • e₂ + d₃ • e₃`, `[e₁, e₂]₂ = d₁ • e₃`, `[e₀, e₂]₂ = d₂ • e₃`. -/
abbrev Model4 (K : Type u) [CommRing K] (c d₁ d₂ d₃ : K) : Type u :=
  CoordCompatibleLie K 4 (mkBilin4Param K 1 1 0 0) (mkBilin4Param K c d₁ d₂ d₃)

/-- Structural invariants extracted from any compatible isomorphism `Model4 K c d₁ d₂ d₃ ≃
Model4 K c' d'₁ d'₂ d'₃`. -/
theorem model4_equiv_invariants {K : Type u} [Field K] {c d₁ d₂ d₃ c' d'₁ d'₂ d'₃ : K}
    (φ : CompatibleLieEquiv K (Model4 K c d₁ d₂ d₃) (Model4 K c' d'₁ d'₂ d'₃)) :
    c = c' ∧
    (d₂ = 0 ↔ d'₂ = 0) ∧
    (d'₂ = 0 → d₁ = d'₁) ∧
    (d'₂ = 0 → d'₃ = 0 → d'₁ = c → d₃ = 0) := by
  let e₀ : Model4 K c d₁ d₂ d₃ := ⟨vec4 1 0 0 0⟩
  let e₁ : Model4 K c d₁ d₂ d₃ := ⟨vec4 0 1 0 0⟩
  let e₂ : Model4 K c d₁ d₂ d₃ := ⟨vec4 0 0 1 0⟩
  let e₃ : Model4 K c d₁ d₂ d₃ := ⟨vec4 0 0 0 1⟩
  have h01_1 : (⁅e₀, e₁⁆₁ : Model4 K c d₁ d₂ d₃) = e₂ := by
    ext i; simp only [bracket₁_coord4Param_val, mkBilin4Param_apply]
    fin_cases i <;> simp [e₀, e₁, e₂]
  have h12_1 : (⁅e₁, e₂⁆₁ : Model4 K c d₁ d₂ d₃) = e₃ := by
    ext i; simp only [bracket₁_coord4Param_val, mkBilin4Param_apply]
    fin_cases i <;> simp [e₁, e₂, e₃]
  have h02_1 : (⁅e₀, e₂⁆₁ : Model4 K c d₁ d₂ d₃) = 0 := by
    ext i; simp only [bracket₁_coord4Param_val, mkBilin4Param_apply, CoordCompatibleLie.zero_val,
      Pi.zero_apply]
    fin_cases i <;> simp [e₀, e₂]
  have h01_2 : (⁅e₀, e₁⁆₂ : Model4 K c d₁ d₂ d₃) = c • e₂ + d₃ • e₃ := by
    ext i; simp only [bracket₂_coord4Param_val, mkBilin4Param_apply, CoordCompatibleLie.add_val,
      CoordCompatibleLie.smul_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> simp [e₀, e₁, e₂, e₃]
  have h12_2 : (⁅e₁, e₂⁆₂ : Model4 K c d₁ d₂ d₃) = d₁ • e₃ := by
    ext i; simp only [bracket₂_coord4Param_val, mkBilin4Param_apply, CoordCompatibleLie.smul_val,
      Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> simp [e₁, e₂, e₃]
  have h02_2 : (⁅e₀, e₂⁆₂ : Model4 K c d₁ d₂ d₃) = d₂ • e₃ := by
    ext i; simp only [bracket₂_coord4Param_val, mkBilin4Param_apply, CoordCompatibleLie.smul_val,
      Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> simp [e₀, e₂, e₃]
  have hφe₂ : φ e₂ = ⁅φ e₀, φ e₁⁆₁ := by rw [← h01_1, φ.map_bracket₁]
  have hφe₃ : φ e₃ = ⁅φ e₁, φ e₂⁆₁ := by rw [← h12_1, φ.map_bracket₁]
  have hx20 : (φ e₂).val 0 = 0 := by
    have h := congr_arg (fun z ↦ z.val 0) hφe₂
    simp only [bracket₁_coord4Param_val, mkBilin4Param_apply, vec4_zero] at h; exact h
  have hx21 : (φ e₂).val 1 = 0 := by
    have h := congr_arg (fun z ↦ z.val 1) hφe₂
    simp only [bracket₁_coord4Param_val, mkBilin4Param_apply, vec4_one] at h; exact h
  have hx22_det :
      (φ e₂).val 2 = (φ e₀).val 0 * (φ e₁).val 1 - (φ e₀).val 1 * (φ e₁).val 0 := by
    have h := congr_arg (fun z ↦ z.val 2) hφe₂
    simp only [bracket₁_coord4Param_val, mkBilin4Param_apply, vec4_two, one_mul] at h; exact h
  have hx23 :
      (φ e₂).val 3 = (φ e₀).val 1 * (φ e₁).val 2 - (φ e₀).val 2 * (φ e₁).val 1 := by
    have h := congr_arg (fun z ↦ z.val 3) hφe₂
    simp only [bracket₁_coord4Param_val, mkBilin4Param_apply, vec4_three, one_mul, zero_mul,
      add_zero] at h
    exact h
  have hx30 : (φ e₃).val 0 = 0 := by
    have h := congr_arg (fun z ↦ z.val 0) hφe₃
    simp only [bracket₁_coord4Param_val, mkBilin4Param_apply, vec4_zero] at h; exact h
  have hx31 : (φ e₃).val 1 = 0 := by
    have h := congr_arg (fun z ↦ z.val 1) hφe₃
    simp only [bracket₁_coord4Param_val, mkBilin4Param_apply, vec4_one] at h; exact h
  have hx32 : (φ e₃).val 2 = 0 := by
    have h := congr_arg (fun z ↦ z.val 2) hφe₃
    simp only [bracket₁_coord4Param_val, mkBilin4Param_apply, vec4_two, hx20, hx21, mul_zero,
      sub_zero] at h
    exact h
  have hx33 : (φ e₃).val 3 = (φ e₁).val 1 * (φ e₂).val 2 := by
    have h := congr_arg (fun z ↦ z.val 3) hφe₃
    simp only [bracket₁_coord4Param_val, mkBilin4Param_apply, vec4_three, hx20, hx21, mul_zero,
      sub_zero, one_mul, zero_mul, add_zero] at h
    exact h
  have hx33_ne : (φ e₃).val 3 ≠ 0 := by
    intro hz
    have hzero : φ e₃ = 0 := by
      ext i; fin_cases i <;> simp [hx30, hx31, hx32, hz]
    exact one_ne_zero (congr_arg (fun z ↦ z.val 3)
      (φ.toLinearEquiv.injective (hzero.trans (map_zero φ).symm)))
  have hx11_ne : (φ e₁).val 1 ≠ 0 := by
    intro hz; apply hx33_ne; rw [hx33, hz, zero_mul]
  have hx22_ne : (φ e₂).val 2 ≠ 0 := by
    intro hz; apply hx33_ne; rw [hx33, hz, mul_zero]
  have hx01 : (φ e₀).val 1 = 0 := by
    have hφ02 : (⁅φ e₀, φ e₂⁆₁ : Model4 K c' d'₁ d'₂ d'₃) = 0 := by
      rw [← φ.map_bracket₁, h02_1, map_zero]
    have hp := congr_arg (fun z ↦ z.val 3) hφ02
    simp only [bracket₁_coord4Param_val, mkBilin4Param_apply, vec4_three, hx20, hx21, mul_zero,
      sub_zero, one_mul, zero_mul, add_zero, CoordCompatibleLie.zero_val, Pi.zero_apply] at hp
    exact (mul_eq_zero.mp hp).resolve_right hx22_ne
  have hx22_eq : (φ e₂).val 2 = (φ e₀).val 0 * (φ e₁).val 1 := by
    rw [hx22_det, hx01]; ring
  have hx00_ne : (φ e₀).val 0 ≠ 0 := by
    intro hz; apply hx22_ne; rw [hx22_eq, hz, zero_mul]
  have hφ01_2 : (⁅φ e₀, φ e₁⁆₂ : Model4 K c' d'₁ d'₂ d'₃) = c • φ e₂ + d₃ • φ e₃ := by
    rw [← φ.map_bracket₂, h01_2, map_add, map_smul, map_smul]
  have hc_eq : c = c' := by
    have hv := congr_arg (fun z ↦ z.val 2) hφ01_2
    simp only [bracket₂_coord4Param_val, mkBilin4Param_apply, vec4_two,
      CoordCompatibleLie.add_val, CoordCompatibleLie.smul_val, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hx32, mul_zero, add_zero, ← hx22_det] at hv
    exact (mul_right_cancel₀ hx22_ne hv).symm
  have hd2_rel : d₂ * (φ e₁).val 1 = d'₂ * (φ e₀).val 0 := by
    have hφ02_2 : (⁅φ e₀, φ e₂⁆₂ : Model4 K c' d'₁ d'₂ d'₃) = d₂ • φ e₃ := by
      rw [← φ.map_bracket₂, h02_2, map_smul]
    have hv := congr_arg (fun z ↦ z.val 3) hφ02_2
    simp only [bracket₂_coord4Param_val, mkBilin4Param_apply, vec4_three,
      CoordCompatibleLie.smul_val, Pi.smul_apply, smul_eq_mul, hx01, hx20, hx21, mul_zero,
      zero_mul, sub_zero, add_zero, zero_add, hx33] at hv
    have hm : d'₂ * (φ e₀).val 0 * (φ e₂).val 2 = d₂ * (φ e₁).val 1 * (φ e₂).val 2 := by
      linear_combination hv
    exact (mul_right_cancel₀ hx22_ne hm).symm
  have hd2_iff : d₂ = 0 ↔ d'₂ = 0 := by
    constructor
    · intro h0
      have hr : d'₂ * (φ e₀).val 0 = 0 :=
        hd2_rel.symm.trans ((congr_arg (· * (φ e₁).val 1) h0).trans (zero_mul _))
      exact (mul_eq_zero.mp hr).resolve_right hx00_ne
    · intro h0
      have hl : d₂ * (φ e₁).val 1 = 0 :=
        hd2_rel.trans ((congr_arg (· * (φ e₀).val 0) h0).trans (zero_mul _))
      exact (mul_eq_zero.mp hl).resolve_right hx11_ne
  have hφ12_2 : (⁅φ e₁, φ e₂⁆₂ : Model4 K c' d'₁ d'₂ d'₃) = d₁ • φ e₃ := by
    rw [← φ.map_bracket₂, h12_2, map_smul]
  have hd1_eq : d'₂ = 0 → d₁ = d'₁ := by
    intro hd'2
    have hv := congr_arg (fun z ↦ z.val 3) hφ12_2
    simp only [bracket₂_coord4Param_val, mkBilin4Param_apply, vec4_three,
      CoordCompatibleLie.smul_val, Pi.smul_apply, smul_eq_mul, hx20, hx21, hd'2, mul_zero,
      zero_mul, sub_zero, add_zero, hx33] at hv
    have hm : d'₁ * (φ e₃).val 3 = d₁ * (φ e₃).val 3 := by
      rw [hx33]; linear_combination hv
    exact (mul_right_cancel₀ hx33_ne hm).symm
  have hd3_eq : d'₂ = 0 → d'₃ = 0 → d'₁ = c → d₃ = 0 := by
    intro hd'2 hd'3 hd'1c
    have hv := congr_arg (fun z ↦ z.val 3) hφ01_2
    simp only [bracket₂_coord4Param_val, mkBilin4Param_apply, vec4_three,
      CoordCompatibleLie.add_val, CoordCompatibleLie.smul_val, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hx01, hd'2, hd'3, zero_mul, sub_zero, add_zero, hx23, hx33, hd'1c] at hv
    have hm : d₃ * ((φ e₁).val 1 * (φ e₂).val 2) = 0 := by linear_combination -hv
    exact (mul_eq_zero.mp hm).resolve_right (hx33 ▸ hx33_ne)
  exact ⟨hc_eq, hd2_iff, hd1_eq, hd3_eq⟩

private theorem iso_of_skewEquiv_both {K : Type u} {A B C D : Type u} [Field K]
    [AddCommGroup A] [Module K A] [CompatibleLieRing A]
    [AddCommGroup B] [Module K B] [CompatibleLieRing B]
    [AddCommGroup C] [Module K C] [CompatibleLieRing C]
    [AddCommGroup D] [Module K D] [CompatibleLieRing D]
    (s₁ : CompatibleLieSkewEquiv K A B) (s₂ : CompatibleLieSkewEquiv K C D) :
    Nonempty (CompatibleLieEquiv K A C) ↔ Nonempty (CompatibleLieEquiv K B D) := by
  constructor
  · rintro ⟨f⟩
    exact ⟨{
      toLinearEquiv := s₁.symm.toLinearEquiv.trans (f.toLinearEquiv.trans s₂.toLinearEquiv)
      map_bracket₁' := fun x y ↦ by
        change s₂ (f (s₁.symm ⁅x, y⁆₁)) = ⁅s₂ (f (s₁.symm x)), s₂ (f (s₁.symm y))⁆₁
        rw [s₁.symm.map_bracket₁₂, f.map_bracket₂, s₂.map_bracket₂₁]
      map_bracket₂' := fun x y ↦ by
        change s₂ (f (s₁.symm ⁅x, y⁆₂)) = ⁅s₂ (f (s₁.symm x)), s₂ (f (s₁.symm y))⁆₂
        rw [s₁.symm.map_bracket₂₁, f.map_bracket₁, s₂.map_bracket₁₂] }⟩
  · rintro ⟨g⟩
    exact ⟨{
      toLinearEquiv := s₁.toLinearEquiv.trans (g.toLinearEquiv.trans s₂.symm.toLinearEquiv)
      map_bracket₁' := fun x y ↦ by
        change s₂.symm (g (s₁ ⁅x, y⁆₁)) = ⁅s₂.symm (g (s₁ x)), s₂.symm (g (s₁ y))⁆₁
        rw [s₁.map_bracket₁₂, g.map_bracket₂, s₂.symm.map_bracket₂₁]
      map_bracket₂' := fun x y ↦ by
        change s₂.symm (g (s₁ ⁅x, y⁆₂)) = ⁅s₂.symm (g (s₁ x)), s₂.symm (g (s₁ y))⁆₂
        rw [s₁.map_bracket₂₁, g.map_bracket₁, s₂.symm.map_bracket₁₂] }⟩

/-- Exact isomorphism criterion for `ncl4_8`: `ncl4_8 K β ≃ ncl4_8 K β'` iff `β = β'`. -/
theorem ncl4_8_iso_iff {K : Type u} [Field K] (β β' : K) :
    Nonempty (CompatibleLieEquiv K (ncl4_8 K β) (ncl4_8 K β')) ↔ β = β' :=
  ⟨fun ⟨φ⟩ ↦ (model4_equiv_invariants φ).2.2.1 rfl, fun h ↦ h ▸ ⟨CompatibleLieEquiv.refl⟩⟩

/-- Exact isomorphism criterion for `ncl4_13`: `ncl4_13 K β ≃ ncl4_13 K β'` iff `β = β'`. -/
theorem ncl4_13_iso_iff {K : Type u} [Field K] (β β' : K) :
    Nonempty (CompatibleLieEquiv K (ncl4_13 K β) (ncl4_13 K β')) ↔ β = β' := by
  obtain ⟨s₁⟩ := ncl4_8_isSkewIsomorphic_ncl4_13 K β
  obtain ⟨s₂⟩ := ncl4_8_isSkewIsomorphic_ncl4_13 K β'
  rw [← iso_of_skewEquiv_both s₁ s₂]
  exact ncl4_8_iso_iff β β'

/-- Exact isomorphism criterion for `ncl4_16`: `ncl4_16 K α ≃ ncl4_16 K α'` iff `α = α'`. -/
theorem ncl4_16_iso_iff {K : Type u} [Field K] (α α' : K) :
    Nonempty (CompatibleLieEquiv K (ncl4_16 K α) (ncl4_16 K α')) ↔ α = α' :=
  ⟨fun ⟨φ⟩ ↦ (model4_equiv_invariants φ).1, fun h ↦ h ▸ ⟨CompatibleLieEquiv.refl⟩⟩

/-- Exact isomorphism criterion for `ncl4_17` (including `α = 0`, where `ncl4_17 K 0 = ncl4_7 K`):
`ncl4_17 K α ≃ ncl4_17 K α'` iff `α = α'`. -/
theorem ncl4_17_iso_iff {K : Type u} [Field K] (α α' : K) :
    Nonempty (CompatibleLieEquiv K (ncl4_17 K α) (ncl4_17 K α')) ↔ α = α' := by
  refine ⟨fun ⟨φ⟩ ↦ ?_, fun h ↦ h ▸ ⟨CompatibleLieEquiv.refl⟩⟩
  let e₀ : ncl4_17 K α := ⟨vec4 1 0 0 0⟩
  let e₁ : ncl4_17 K α := ⟨vec4 0 1 0 0⟩
  let e₂ : ncl4_17 K α := ⟨vec4 0 0 1 0⟩
  let e₃ : ncl4_17 K α := ⟨vec4 0 0 0 1⟩
  have h01_1 : (⁅e₀, e₁⁆₁ : ncl4_17 K α) = e₂ := by
    ext i; simp only [bracket₁_coord4Param_val, mkBilin4Param_apply]
    fin_cases i <;> simp [e₀, e₁, e₂]
  have h12_2 : (⁅e₁, e₂⁆₂ : ncl4_17 K α) = e₃ := by
    ext i; simp only [bracket₂_coord4Param_val, mkBilin4Param_apply]
    fin_cases i <;> simp [e₁, e₂, e₃]
  have h01_2 : (⁅e₀, e₁⁆₂ : ncl4_17 K α) = α • e₂ := by
    ext i; simp only [bracket₂_coord4Param_val, mkBilin4Param_apply, CoordCompatibleLie.smul_val,
      Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> simp [e₀, e₁, e₂]
  have hφe₂ : φ e₂ = ⁅φ e₀, φ e₁⁆₁ := by rw [← h01_1, φ.map_bracket₁]
  have hx20 : (φ e₂).val 0 = 0 := by
    have h := congr_arg (fun z ↦ z.val 0) hφe₂
    simp only [bracket₁_coord4Param_val, mkBilin4Param_apply, vec4_zero] at h; exact h
  have hx21 : (φ e₂).val 1 = 0 := by
    have h := congr_arg (fun z ↦ z.val 1) hφe₂
    simp only [bracket₁_coord4Param_val, mkBilin4Param_apply, vec4_one] at h; exact h
  have hx22_det :
      (φ e₂).val 2 = (φ e₀).val 0 * (φ e₁).val 1 - (φ e₀).val 1 * (φ e₁).val 0 := by
    have h := congr_arg (fun z ↦ z.val 2) hφe₂
    simp only [bracket₁_coord4Param_val, mkBilin4Param_apply, vec4_two, one_mul] at h; exact h
  have hφe₃ : φ e₃ = ⁅φ e₁, φ e₂⁆₂ := by rw [← h12_2, φ.map_bracket₂]
  have hx22_ne : (φ e₂).val 2 ≠ 0 := by
    intro hz
    have hzero : φ e₃ = 0 := by
      ext i; fin_cases i
      · have h := congr_arg (fun z ↦ z.val 0) hφe₃
        simp only [bracket₂_coord4Param_val, mkBilin4Param_apply, vec4_zero] at h; exact h
      · have h := congr_arg (fun z ↦ z.val 1) hφe₃
        simp only [bracket₂_coord4Param_val, mkBilin4Param_apply, vec4_one] at h; exact h
      · have h := congr_arg (fun z ↦ z.val 2) hφe₃
        simp only [bracket₂_coord4Param_val, mkBilin4Param_apply, vec4_two, hx20, hx21, mul_zero,
          sub_zero] at h
        exact h
      · have h := congr_arg (fun z ↦ z.val 3) hφe₃
        simp only [bracket₂_coord4Param_val, mkBilin4Param_apply, vec4_three, hx20, hx21, hz,
          mul_zero, sub_zero, add_zero] at h
        exact h
    exact one_ne_zero (congr_arg (fun z ↦ z.val 3)
      (φ.toLinearEquiv.injective (hzero.trans (map_zero φ).symm)))
  have hφ01_2 : (⁅φ e₀, φ e₁⁆₂ : ncl4_17 K α') = α • φ e₂ := by
    rw [← φ.map_bracket₂, h01_2, map_smul]
  have hv := congr_arg (fun z ↦ z.val 2) hφ01_2
  simp only [bracket₂_coord4Param_val, mkBilin4Param_apply, vec4_two, CoordCompatibleLie.smul_val,
    Pi.smul_apply, smul_eq_mul, ← hx22_det] at hv
  exact (mul_right_cancel₀ hx22_ne hv).symm

/-- Exact isomorphism criterion for `ncl4_18`:
`ncl4_18 K α β ≃ ncl4_18 K α' β'` iff `α = α' ∧ β = β'`. -/
theorem ncl4_18_iso_iff {K : Type u} [Field K] (α β α' β' : K) :
    Nonempty (CompatibleLieEquiv K (ncl4_18 K α β) (ncl4_18 K α' β')) ↔ α = α' ∧ β = β' :=
  ⟨fun ⟨φ⟩ ↦
    let h := model4_equiv_invariants φ
    ⟨h.1, h.2.2.1 rfl⟩,
   fun ⟨hα, hβ⟩ ↦ hα ▸ hβ ▸ ⟨CompatibleLieEquiv.refl⟩⟩

/-- Exact isomorphism criterion for `ncl4_21`: `ncl4_21 K α ≃ ncl4_21 K α'` iff `α = α'`. -/
theorem ncl4_21_iso_iff {K : Type u} [Field K] (α α' : K) :
    Nonempty (CompatibleLieEquiv K (ncl4_21 K α) (ncl4_21 K α')) ↔ α = α' :=
  ⟨fun ⟨φ⟩ ↦ (model4_equiv_invariants φ).1, fun h ↦ h ▸ ⟨CompatibleLieEquiv.refl⟩⟩

end Ncl34AndModel4Invariants

section OmittedNcl421AndSeparations

universe u v w

private def cocycleNcl34Of4_21 (K : Type u) [Field K] (α : K) :
    CompatibleTwoCocycle K (ncl3_4 K α) K :=
  CompatibleTwoCocycle.ofBilin
    { toFun := fun x ↦
        { toFun := fun y ↦ x.val 1 * y.val 2 - x.val 2 * y.val 1
          map_add' := fun _ _ ↦ by simp; ring
          map_smul' := fun _ _ ↦ by simp; ring }
      map_add' := fun _ _ ↦ by ext y; simp; ring
      map_smul' := fun _ _ ↦ by ext y; simp; ring }
    { toFun := fun x ↦
        { toFun := fun y ↦
            α * (x.val 1 * y.val 2 - x.val 2 * y.val 1) + (x.val 0 * y.val 1 - x.val 1 * y.val 0)
          map_add' := fun _ _ ↦ by simp; ring
          map_smul' := fun _ _ ↦ by simp; ring }
      map_add' := fun _ _ ↦ by ext y; simp; ring
      map_smul' := fun _ _ ↦ by ext y; simp; ring }
    (fun x ↦ by simp; ring)
    (fun x ↦ by simp; ring)
    (fun x y z ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, bracket₁_coord3Param_val, mkBilin3Param_apply,
        vec3_one, vec3_two]
      ring)
    (fun x y z ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, bracket₂_coord3Param_val, mkBilin3Param_apply,
        vec3_zero, vec3_one, vec3_two]
      ring)
    (fun x y z ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, bracket₁_coord3Param_val,
        bracket₂_coord3Param_val, mkBilin3Param_apply, vec3_zero, vec3_one, vec3_two]
      ring)

private theorem cocycleNcl34Of4_21_isAdmissible (K : Type u) [Field K] (α : K) :
    (cocycleNcl34Of4_21 K α).IsAdmissible := by
  rw [coord3_1_α_admissible_iff]
  left
  simp [cocycleNcl34Of4_21]

private def extNcl34Of4_21Equiv (K : Type u) [Field K] (α : K) :
    CompatibleLieEquiv K
      (CompatibleCentralExtension K (ncl3_4 K α) K (cocycleNcl34Of4_21 K α))
      (ncl4_21 K α) where
  toFun p := ⟨vec4 (p.base.val 0) (p.base.val 1) (p.base.val 2) p.fiber⟩
  invFun q := ⟨⟨vec3 (q.val 0) (q.val 1) (q.val 2)⟩, q.val 3⟩
  left_inv p := by
    refine CompatibleCentralExtension.ext ?_ rfl
    ext i; fin_cases i <;> rfl
  right_inv q := by ext i; fin_cases i <;> rfl
  map_add' p q := by ext i; fin_cases i <;> rfl
  map_smul' r p := by ext i; fin_cases i <;> rfl
  map_bracket₁' p q := by
    ext i
    change (vec4 (⁅p.base, q.base⁆₁.val 0) (⁅p.base, q.base⁆₁.val 1) (⁅p.base, q.base⁆₁.val 2)
        ((cocycleNcl34Of4_21 K α).val₁ p.base q.base)) i =
      (mkBilin4Param K 1 1 0 0 (vec4 (p.base.val 0) (p.base.val 1) (p.base.val 2) p.fiber)
        (vec4 (q.base.val 0) (q.base.val 1) (q.base.val 2) q.fiber)) i
    simp only [bracket₁_coord3Param_val, mkBilin3Param_apply, cocycleNcl34Of4_21,
      CompatibleTwoCocycle.ofBilin_val₁, LinearMap.coe_mk, AddHom.coe_mk]
    fin_cases i <;> simp
  map_bracket₂' p q := by
    ext i
    change (vec4 (⁅p.base, q.base⁆₂.val 0) (⁅p.base, q.base⁆₂.val 1) (⁅p.base, q.base⁆₂.val 2)
        ((cocycleNcl34Of4_21 K α).val₂ p.base q.base)) i =
      (mkBilin4Param K α α 0 1 (vec4 (p.base.val 0) (p.base.val 1) (p.base.val 2) p.fiber)
        (vec4 (q.base.val 0) (q.base.val 1) (q.base.val 2) q.fiber)) i
    simp only [bracket₂_coord3Param_val, mkBilin3Param_apply, cocycleNcl34Of4_21,
      CompatibleTwoCocycle.ofBilin_val₂, LinearMap.coe_mk, AddHom.coe_mk]
    fin_cases i <;> simp

private theorem finrank_center_eq_of_equiv_ncl34 {K : Type u} {L : Type v} {L' : Type w} [Field K]
    [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L]
    [AddCommGroup L'] [Module K L'] [CompatibleLieRing L'] [CompatibleLieAlgebra K L']
    (φ : CompatibleLieEquiv K L L') :
    Module.finrank K (center K L).toSubmodule = Module.finrank K (center K L').toSubmodule :=
  (Submodule.equivMapOfInjective φ.toLinearEquiv.toLinearMap φ.toLinearEquiv.injective
    (center K L).toSubmodule).finrank_eq.trans (LinearEquiv.ofEq _ _ φ.map_center).finrank_eq

private theorem isEmpty_of_finrank_center_ne {K : Type u} {L : Type v} {L' : Type w} [Field K]
    [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L]
    [AddCommGroup L'] [Module K L'] [CompatibleLieRing L'] [CompatibleLieAlgebra K L']
    (h : Module.finrank K (center K L).toSubmodule ≠ Module.finrank K (center K L').toSubmodule) :
    IsEmpty (CompatibleLieEquiv K L L') :=
  ⟨fun φ ↦ h (finrank_center_eq_of_equiv_ncl34 φ)⟩

/-- Predicate `∃ x y z : L, ⁅x, ⁅y, z⁆₁⁆₁ ≠ 0`, invariant under compatible Lie algebra
isomorphisms and separating the `Model4` group from all remaining `dim Z = 1` families. -/
@[expose] def HasNonzeroNested1 (L : Type v) [AddCommGroup L] [CompatibleLieRing L] : Prop :=
  ∃ x y z : L, (⁅x, ⁅y, z⁆₁⁆₁ : L) ≠ 0

/-- Predicate `∃ x y z : L, ⁅x, ⁅y, z⁆₂⁆₂ ≠ 0`, invariant under compatible Lie algebra
isomorphisms. -/
@[expose] def HasNonzeroNested2 (L : Type v) [AddCommGroup L] [CompatibleLieRing L] : Prop :=
  ∃ x y z : L, (⁅x, ⁅y, z⁆₂⁆₂ : L) ≠ 0

/-- Predicate `∃ x y : L, ⁅x, y⁆₁ ∉ center K L`, invariant under compatible Lie algebra
isomorphisms. -/
@[expose] def HasNoncentralBracket1 (K : Type u) (L : Type v) [CommRing K]
    [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L] : Prop :=
  ∃ x y : L, (⁅x, y⁆₁ : L) ∉ (center K L).toSubmodule

/-- Predicate `∃ x y : L, ⁅x, y⁆₂ ∉ center K L`, invariant under compatible Lie algebra
isomorphisms. -/
@[expose] def HasNoncentralBracket2 (K : Type u) (L : Type v) [CommRing K]
    [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L] : Prop :=
  ∃ x y : L, (⁅x, y⁆₂ : L) ∉ (center K L).toSubmodule

theorem hasNonzeroNested1_iff_of_equiv {K : Type u} {L : Type v} {L' : Type w} [Field K]
    [AddCommGroup L] [Module K L] [CompatibleLieRing L]
    [AddCommGroup L'] [Module K L'] [CompatibleLieRing L']
    (φ : CompatibleLieEquiv K L L') :
    HasNonzeroNested1 L ↔ HasNonzeroNested1 L' := by
  constructor
  · rintro ⟨x, y, z, h⟩
    refine ⟨φ x, φ y, φ z, fun h0 ↦ h (φ.toLinearEquiv.injective ?_)⟩
    change φ ⁅x, ⁅y, z⁆₁⁆₁ = φ 0
    rw [φ.map_bracket₁, φ.map_bracket₁, h0, map_zero]
  · rintro ⟨x', y', z', h⟩
    refine ⟨φ.symm x', φ.symm y', φ.symm z', fun h0 ↦ h (φ.symm.toLinearEquiv.injective ?_)⟩
    change φ.symm ⁅x', ⁅y', z'⁆₁⁆₁ = φ.symm 0
    rw [φ.symm.map_bracket₁, φ.symm.map_bracket₁, h0, map_zero]

theorem hasNonzeroNested2_iff_of_equiv {K : Type u} {L : Type v} {L' : Type w} [Field K]
    [AddCommGroup L] [Module K L] [CompatibleLieRing L]
    [AddCommGroup L'] [Module K L'] [CompatibleLieRing L']
    (φ : CompatibleLieEquiv K L L') :
    HasNonzeroNested2 L ↔ HasNonzeroNested2 L' := by
  constructor
  · rintro ⟨x, y, z, h⟩
    refine ⟨φ x, φ y, φ z, fun h0 ↦ h (φ.toLinearEquiv.injective ?_)⟩
    change φ ⁅x, ⁅y, z⁆₂⁆₂ = φ 0
    rw [φ.map_bracket₂, φ.map_bracket₂, h0, map_zero]
  · rintro ⟨x', y', z', h⟩
    refine ⟨φ.symm x', φ.symm y', φ.symm z', fun h0 ↦ h (φ.symm.toLinearEquiv.injective ?_)⟩
    change φ.symm ⁅x', ⁅y', z'⁆₂⁆₂ = φ.symm 0
    rw [φ.symm.map_bracket₂, φ.symm.map_bracket₂, h0, map_zero]

theorem hasNoncentralBracket1_iff_of_equiv {K : Type u} {L : Type v} {L' : Type w} [Field K]
    [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L]
    [AddCommGroup L'] [Module K L'] [CompatibleLieRing L'] [CompatibleLieAlgebra K L']
    (φ : CompatibleLieEquiv K L L') :
    HasNoncentralBracket1 K L ↔ HasNoncentralBracket1 K L' := by
  constructor
  · rintro ⟨x, y, h⟩
    refine ⟨φ x, φ y, fun hmem ↦ h ?_⟩
    rw [← φ.map_bracket₁] at hmem
    rw [← φ.map_center] at hmem
    obtain ⟨w, hw, hweq⟩ := Submodule.mem_map.mp hmem
    exact (φ.toLinearEquiv.injective hweq) ▸ hw
  · rintro ⟨x', y', h⟩
    refine ⟨φ.symm x', φ.symm y', fun hmem ↦ h ?_⟩
    rw [← φ.symm.map_bracket₁] at hmem
    rw [← φ.symm.map_center] at hmem
    obtain ⟨w, hw, hweq⟩ := Submodule.mem_map.mp hmem
    exact (φ.symm.toLinearEquiv.injective hweq) ▸ hw

theorem hasNoncentralBracket2_iff_of_equiv {K : Type u} {L : Type v} {L' : Type w} [Field K]
    [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L]
    [AddCommGroup L'] [Module K L'] [CompatibleLieRing L'] [CompatibleLieAlgebra K L']
    (φ : CompatibleLieEquiv K L L') :
    HasNoncentralBracket2 K L ↔ HasNoncentralBracket2 K L' := by
  constructor
  · rintro ⟨x, y, h⟩
    refine ⟨φ x, φ y, fun hmem ↦ h ?_⟩
    rw [← φ.map_bracket₂] at hmem
    rw [← φ.map_center] at hmem
    obtain ⟨w, hw, hweq⟩ := Submodule.mem_map.mp hmem
    exact (φ.toLinearEquiv.injective hweq) ▸ hw
  · rintro ⟨x', y', h⟩
    refine ⟨φ.symm x', φ.symm y', fun hmem ↦ h ?_⟩
    rw [← φ.symm.map_bracket₂] at hmem
    rw [← φ.symm.map_center] at hmem
    obtain ⟨w, hw, hweq⟩ := Submodule.mem_map.mp hmem
    exact (φ.symm.toLinearEquiv.injective hweq) ▸ hw

theorem model4_hasNonzeroNested1 {K : Type u} [Field K] (c d₁ d₂ d₃ : K) :
    HasNonzeroNested1 (Model4 K c d₁ d₂ d₃) := by
  refine ⟨⟨vec4 0 1 0 0⟩, ⟨vec4 1 0 0 0⟩, ⟨vec4 0 1 0 0⟩, fun h0 ↦ ?_⟩
  have hv := congr_arg (fun z ↦ z.val 3) h0
  simp only [bracket₁_coord4Param_val, mkBilin4Param_apply, CoordCompatibleLie.zero_val,
    Pi.zero_apply, vec4_zero, vec4_one, vec4_two, vec4_three] at hv
  norm_num at hv

theorem not_hasNonzeroNested1_coord4_of_c0 {K : Type u} [Field K]
    (d₁ d₂ d₃ c' d'₁ d'₂ d'₃ : K) :
    ¬ HasNonzeroNested1
      (CoordCompatibleLie K 4 (mkBilin4Param K 0 d₁ d₂ d₃) (mkBilin4Param K c' d'₁ d'₂ d'₃)) := by
  rintro ⟨x, y, z, h0⟩
  apply h0
  ext i
  simp only [bracket₁_coord4Param_val, mkBilin4Param_apply, CoordCompatibleLie.zero_val,
    Pi.zero_apply]
  fin_cases i <;> simp

theorem not_hasNonzeroNested1_coord4_of_d0 {K : Type u} [Field K]
    (c c' d'₁ d'₂ d'₃ : K) :
    ¬ HasNonzeroNested1
      (CoordCompatibleLie K 4 (mkBilin4Param K c 0 0 0) (mkBilin4Param K c' d'₁ d'₂ d'₃)) := by
  rintro ⟨x, y, z, h0⟩
  apply h0
  ext i
  simp only [bracket₁_coord4Param_val, mkBilin4Param_apply, CoordCompatibleLie.zero_val,
    Pi.zero_apply]
  fin_cases i <;> simp

/-- **Erratum #4 (`NCL₄,₂₁^α`, omitted extension of `NCL₃,₄^α`)**: over any field `K` and for any
nonzero `α : K`, `ncl4_21 K α` is a `4`-dimensional nilpotent compatible Lie algebra with
`1`-dimensional center, realized as an admissible `1`-dimensional central extension of `ncl3_4 K α`
(missed in Section 4.4 of `arXiv:2406.04036v2`, `ncla-article-v2.tex:1562–1573`, because the
orbit-reducing automorphism formula divides by `α - α'` which vanishes at `α' = α`), and is
pairwise non-isomorphic to all `20` prior families `ncl4_1`–`ncl4_20` for any parameters
`α', β : K`. -/
theorem ncl4_21_omitted_extension_of_ncl3_4 {K : Type u} [Field K] {α : K} (hα : α ≠ 0)
    (α' β : K) :
    Module.finrank K (ncl4_21 K α) = 4 ∧
      IsNilpotent K (ncl4_21 K α) ∧
      Module.finrank K (center K (ncl4_21 K α)).toSubmodule = 1 ∧
      (∃ ω : CompatibleTwoCocycle K (ncl3_4 K α) K, ω.IsAdmissible ∧
        Nonempty (CompatibleLieEquiv K
          (CompatibleCentralExtension K (ncl3_4 K α) K ω) (ncl4_21 K α))) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_21 K α) (ncl4_1 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_21 K α) (ncl4_2 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_21 K α) (ncl4_3 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_21 K α) (ncl4_4 K α')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_21 K α) (ncl4_5 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_21 K α) (ncl4_6 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_21 K α) (ncl4_7 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_21 K α) (ncl4_8 K β)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_21 K α) (ncl4_9 K β)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_21 K α) (ncl4_10 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_21 K α) (ncl4_11 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_21 K α) (ncl4_12 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_21 K α) (ncl4_13 K β)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_21 K α) (ncl4_14 K β)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_21 K α) (ncl4_15 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_21 K α) (ncl4_16 K α')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_21 K α) (ncl4_17 K α')) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_21 K α) (ncl4_18 K α' β)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_21 K α) (ncl4_19 K α' β)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_21 K α) (ncl4_20 K)) := by
  have hz21 : Module.finrank K (center K (ncl4_21 K α)).toSubmodule = 1 :=
    finrank_center_ncl4_21 K α
  have hnest21 : HasNonzeroNested1 (ncl4_21 K α) := model4_hasNonzeroNested1 α α 0 1
  refine ⟨CoordCompatibleLie.finrank_eq _ _ _, ncl4_21_isNilpotent K α, hz21,
    ⟨cocycleNcl34Of4_21 K α, cocycleNcl34Of4_21_isAdmissible K α, ⟨extNcl34Of4_21Equiv K α⟩⟩,
    isEmpty_of_finrank_center_ne (by rw [hz21, finrank_center_ncl4_1]; omega),
    isEmpty_of_finrank_center_ne (by rw [hz21, finrank_center_ncl4_2]; omega),
    isEmpty_of_finrank_center_ne (by rw [hz21, finrank_center_ncl4_3]; omega),
    isEmpty_of_finrank_center_ne (by rw [hz21, finrank_center_ncl4_4]; omega),
    ⟨fun φ ↦ not_hasNonzeroNested1_coord4_of_c0 1 0 0 0 0 1 0
      ((hasNonzeroNested1_iff_of_equiv φ).mp hnest21)⟩,
    ⟨fun φ ↦ hα (model4_equiv_invariants φ).1⟩,
    ⟨fun φ ↦ not_hasNonzeroNested1_coord4_of_d0 1 0 1 0 0
      ((hasNonzeroNested1_iff_of_equiv φ).mp hnest21)⟩,
    ⟨fun φ ↦ hα (model4_equiv_invariants φ).1⟩,
    ⟨fun φ ↦ hα (model4_equiv_invariants φ).1⟩,
    ⟨fun φ ↦ hα (model4_equiv_invariants φ).1⟩,
    ⟨fun φ ↦ not_hasNonzeroNested1_coord4_of_c0 0 0 0 1 1 0 0
      ((hasNonzeroNested1_iff_of_equiv φ).mp hnest21)⟩,
    ⟨fun φ ↦ not_hasNonzeroNested1_coord4_of_c0 1 0 0 1 0 0 0
      ((hasNonzeroNested1_iff_of_equiv φ).mp hnest21)⟩,
    ⟨fun φ ↦ not_hasNonzeroNested1_coord4_of_c0 β 0 0 1 1 0 0
      ((hasNonzeroNested1_iff_of_equiv φ).mp hnest21)⟩,
    ⟨fun φ ↦ not_hasNonzeroNested1_coord4_of_c0 0 β 0 1 1 0 0
      ((hasNonzeroNested1_iff_of_equiv φ).mp hnest21)⟩,
    ⟨fun φ ↦ not_hasNonzeroNested1_coord4_of_c0 0 0 1 1 1 0 0
      ((hasNonzeroNested1_iff_of_equiv φ).mp hnest21)⟩,
    ⟨fun φ ↦ hα ((model4_equiv_invariants φ).2.2.1 rfl)⟩,
    ⟨fun φ ↦ not_hasNonzeroNested1_coord4_of_d0 1 α' 1 0 0
      ((hasNonzeroNested1_iff_of_equiv φ).mp hnest21)⟩,
    ⟨fun φ ↦
      let h := model4_equiv_invariants φ
      one_ne_zero (h.2.2.2 rfl rfl (h.1 ▸ (h.2.2.1 rfl).symm))⟩,
    ⟨fun φ ↦
      let h := model4_equiv_invariants φ
      hα (h.2.2.1 ((h.2.1).mp rfl))⟩,
    isEmpty_of_finrank_center_ne (by rw [hz21, finrank_center_ncl4_20]; omega)⟩

end OmittedNcl421AndSeparations

end Papers.arxiv_2406_04036
