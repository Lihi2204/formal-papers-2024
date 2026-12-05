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
public import Papers.arxiv_2406_04036.LowDimModels
public import Papers.arxiv_2406_04036.SkjelbredSund

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Classification of 3-Dimensional Nilpotent Compatible Lie Algebras

This module formalizes Section 4.3 of Manuel Ladra, Bernardo Leite da Cunha, and Samuel A. Lopes,
*A classification of nilpotent compatible Lie algebras* (`arXiv:2406.04036v2`), over standard Lean
axioms (for any field `K`, without needing characteristic `≠ 2`):

* **Codimension-1 center criterion (`isAbelian_of_finrank_quotient_center_le_one`)**: any compatible
  Lie algebra `L` with `finrank K (L ⧸ Z(L)) ≤ 1` is abelian.
* **Central extension transport (`cocycleTransport`, `centralExtensionTransportEquiv`)**:
  functorial transport of `CompatibleTwoCocycle` and `CompatibleCentralExtension` along base
  isomorphisms `φ : L ≃ L'` and fiber linear equivalences `f : V ≃ₗ[K] V'`.
* **Action of `Aut(NCL₂)` on `H²(NCL₂, K)` and `T₁(NCL₂)` (`ncl2_aut_actAut_cocycle`,
  `ncl2_admissibleGrassmannian_one_orbits`)**: explicit determinant action `ω · φ = det(φ) • ω`
  and complete classification of `Aut(NCL₂)`-orbits in `T₁(NCL₂)` as `[γ₁]`, `[γ₂]`, and
  `[γ₁ + α γ₂]` (`α ≠ 0`).
* **3-dimensional classification (`dim3_nilpotent_classification`, `ncl3_4_iso_iff`,
  `dim3_families_distinct`)**: every 3-dimensional nilpotent compatible Lie algebra over `K` is
  isomorphic to exactly one of `ncl3_1 K`, `ncl3_2 K`, `ncl3_3 K`, or `ncl3_4 K α` (`α ≠ 0`).
-/

public section

namespace Papers.arxiv_2406_04036

open CompatibleLie CompatibleLieAlgebra
open scoped CompatibleLie

section GeneralExtensionHelpers

universe u v w v' w'

/-- Any compatible Lie algebra over a field `K` whose quotient by its center has dimension at most
`1` is abelian. -/
theorem isAbelian_of_finrank_quotient_center_le_one {K : Type u} {L : Type v} [Field K]
    [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L]
    [FiniteDimensional K L]
    (hq : Module.finrank K (L ⧸ (center K L).toSubmodule) ≤ 1) :
    IsAbelian L := by
  let Z := (center K L).toSubmodule
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq with h0 | h1
  · have hadd : Module.finrank K (L ⧸ Z) + Module.finrank K Z = Module.finrank K L :=
      Submodule.finrank_quotient_add_finrank Z
    rw [h0, zero_add] at hadd
    have hZtop : Z = ⊤ := Submodule.eq_top_of_finrank_eq hadd
    exact (isAbelian_iff_center_eq_top K L).mpr hZtop
  · obtain ⟨q₀, -, hq₀⟩ := finrank_eq_one_iff'.mp h1
    obtain ⟨e₀, rfl⟩ := Submodule.Quotient.mk_surjective Z q₀
    have hdecomp : ∀ x : L, ∃ (a : K) (z : L), z ∈ Z ∧ x = a • e₀ + z := by
      intro x
      obtain ⟨a, ha⟩ := hq₀ (Submodule.Quotient.mk x)
      refine ⟨a, x - a • e₀, ?_, (add_sub_cancel _ _).symm⟩
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub,
        Submodule.Quotient.mk_smul, ha, sub_self]
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
    · obtain ⟨a, z₁, hz₁, rfl⟩ := hdecomp x
      obtain ⟨b, z₂, hz₂, rfl⟩ := hdecomp y
      have hz₁' := ((mem_center_iff K L z₁).mp hz₁).1
      have hz₂' := ((mem_center_iff K L z₂).mp hz₂).1
      have hz₂r : ∀ w : L, (⁅w, z₂⁆₁ : L) = 0 := fun w ↦ by
        rw [bracket₁_skew, hz₂' w, neg_zero]
      simp only [map_add, AddMonoidHom.add_apply, smul_bracket₁, bracket₁_smul,
        bracket₁_self_apply, hz₁', hz₂r, smul_zero, add_zero]
    · obtain ⟨a, z₁, hz₁, rfl⟩ := hdecomp x
      obtain ⟨b, z₂, hz₂, rfl⟩ := hdecomp y
      have hz₁' := ((mem_center_iff K L z₁).mp hz₁).2
      have hz₂' := ((mem_center_iff K L z₂).mp hz₂).2
      have hz₂r : ∀ w : L, (⁅w, z₂⁆₂ : L) = 0 := fun w ↦ by
        rw [bracket₂_skew, hz₂' w, neg_zero]
      simp only [map_add, AddMonoidHom.add_apply, smul_bracket₂, bracket₂_smul,
        bracket₂_self_apply, hz₁', hz₂r, smul_zero, add_zero]

/-- Transport a `CompatibleTwoCocycle` along a base compatible isomorphism `φ : L ≃ L'` and a
fiber linear equivalence `f : V ≃ₗ[K] V'`. -/
def cocycleTransport {K : Type u} {L : Type v} {V : Type w} {L' : Type v'} {V' : Type w'}
    [Field K]
    [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L]
    [AddCommGroup V] [Module K V]
    [AddCommGroup L'] [Module K L'] [CompatibleLieRing L'] [CompatibleLieAlgebra K L']
    [AddCommGroup V'] [Module K V']
    (φ : CompatibleLieEquiv K L L') (f : V ≃ₗ[K] V') (ω : CompatibleTwoCocycle K L V) :
    CompatibleTwoCocycle K L' V' :=
  CompatibleTwoCocycle.ofBilin
    { toFun := fun x ↦
        { toFun := fun y ↦ f (ω.val₁ (φ.symm x) (φ.symm y))
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp }
      map_add' := fun _ _ ↦ by ext y; simp
      map_smul' := fun _ _ ↦ by ext y; simp }
    { toFun := fun x ↦
        { toFun := fun y ↦ f (ω.val₂ (φ.symm x) (φ.symm y))
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp }
      map_add' := fun _ _ ↦ by ext y; simp
      map_smul' := fun _ _ ↦ by ext y; simp }
    (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun x y z ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, φ.symm.map_bracket₁, ← map_add]
      rw [ω.cocycle₁_id, map_zero])
    (fun x y z ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, φ.symm.map_bracket₂, ← map_add]
      rw [ω.cocycle₂_id, map_zero])
    (fun x y z ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, φ.symm.map_bracket₁, φ.symm.map_bracket₂,
        ← map_add]
      rw [ω.mixed_cocycle, map_zero])

@[simp]
theorem cocycleTransport_val₁ {K : Type u} {L : Type v} {V : Type w} {L' : Type v'} {V' : Type w'}
    [Field K]
    [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L]
    [AddCommGroup V] [Module K V]
    [AddCommGroup L'] [Module K L'] [CompatibleLieRing L'] [CompatibleLieAlgebra K L']
    [AddCommGroup V'] [Module K V']
    (φ : CompatibleLieEquiv K L L') (f : V ≃ₗ[K] V')
    (ω : CompatibleTwoCocycle K L V) (x y : L') :
    (cocycleTransport φ f ω).val₁ x y = f (ω.val₁ (φ.symm x) (φ.symm y)) := by
  simp [cocycleTransport]

@[simp]
theorem cocycleTransport_val₂ {K : Type u} {L : Type v} {V : Type w} {L' : Type v'} {V' : Type w'}
    [Field K]
    [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L]
    [AddCommGroup V] [Module K V]
    [AddCommGroup L'] [Module K L'] [CompatibleLieRing L'] [CompatibleLieAlgebra K L']
    [AddCommGroup V'] [Module K V']
    (φ : CompatibleLieEquiv K L L') (f : V ≃ₗ[K] V')
    (ω : CompatibleTwoCocycle K L V) (x y : L') :
    (cocycleTransport φ f ω).val₂ x y = f (ω.val₂ (φ.symm x) (φ.symm y)) := by
  simp [cocycleTransport]

theorem cocycleTransport_isAdmissible {K : Type u} {L : Type v} {V : Type w}
    {L' : Type v'} {V' : Type w'} [Field K]
    [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L]
    [AddCommGroup V] [Module K V]
    [AddCommGroup L'] [Module K L'] [CompatibleLieRing L'] [CompatibleLieAlgebra K L']
    [AddCommGroup V'] [Module K V']
    (φ : CompatibleLieEquiv K L L') (f : V ≃ₗ[K] V')
    {ω : CompatibleTwoCocycle K L V} (hω : ω.IsAdmissible) :
    (cocycleTransport φ f ω).IsAdmissible := by
  rw [isAdmissible_iff_center_inf_annihilator_eq_bot] at hω ⊢
  rw [eq_bot_iff]
  intro x' hx'
  rw [Submodule.mem_inf] at hx'
  rcases hx' with ⟨hxZ', hxann'⟩
  have hxZ : φ.symm x' ∈ (center K L).toSubmodule :=
    φ.symm.map_center ▸ Submodule.mem_map_of_mem hxZ'
  have hxann : φ.symm x' ∈ ω.annihilator := by
    rw [CompatibleTwoCocycle.mem_annihilator_iff] at hxann' ⊢
    refine ⟨fun y ↦ f.injective ?_, fun y ↦ f.injective ?_⟩
    · simpa [map_zero] using hxann'.1 (φ y)
    · simpa [map_zero] using hxann'.2 (φ y)
  have hx0 : φ.symm x' ∈ (center K L).toSubmodule ⊓ ω.annihilator := ⟨hxZ, hxann⟩
  rw [hω, Submodule.mem_bot] at hx0
  rw [Submodule.mem_bot]
  exact φ.symm.toLinearEquiv.injective (hx0.trans (map_zero φ.symm).symm)

/-- Transporting `ω` along `φ : L ≃ L'` and `f : V ≃ₗ[K] V'` induces an isomorphism of central
extensions `L_ω ≃ L'_{cocycleTransport φ f ω}`. -/
def centralExtensionTransportEquiv {K : Type u} {L : Type v} {V : Type w}
    {L' : Type v'} {V' : Type w'} [Field K]
    [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L]
    [AddCommGroup V] [Module K V]
    [AddCommGroup L'] [Module K L'] [CompatibleLieRing L'] [CompatibleLieAlgebra K L']
    [AddCommGroup V'] [Module K V']
    (φ : CompatibleLieEquiv K L L') (f : V ≃ₗ[K] V') (ω : CompatibleTwoCocycle K L V) :
    CompatibleLieEquiv K (CompatibleCentralExtension K L V ω)
      (CompatibleCentralExtension K L' V' (cocycleTransport φ f ω)) where
  toFun p := ⟨φ p.base, f p.fiber⟩
  invFun q := ⟨φ.symm q.base, f.symm q.fiber⟩
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp
  map_add' p q := by ext <;> simp
  map_smul' r p := by ext <;> simp
  map_bracket₁' p q := by
    ext
    · exact φ.map_bracket₁ p.base q.base
    · simp
  map_bracket₂' p q := by
    ext
    · exact φ.map_bracket₂ p.base q.base
    · simp

end GeneralExtensionHelpers

section Ncl2AutOrbits

universe u

private theorem ncl2_aut_det_ne_zero {K : Type u} [Field K]
    (φ : CompatibleLieEquiv K (ncl2 K) (ncl2 K)) :
    (φ ⟨vec2 1 0⟩).val 0 * (φ ⟨vec2 0 1⟩).val 1 -
      (φ ⟨vec2 1 0⟩).val 1 * (φ ⟨vec2 0 1⟩).val 0 ≠ 0 := by
  intro hdet
  let e₀ : ncl2 K := ⟨vec2 1 0⟩
  let e₁ : ncl2 K := ⟨vec2 0 1⟩
  have ha : (φ e₀).val 1 • φ e₁ - (φ e₁).val 1 • φ e₀ = 0 := by
    ext i
    rw [sub_eq_add_neg]
    fin_cases i
    · change (φ e₀).val 1 * (φ e₁).val 0 + -((φ e₁).val 1 * (φ e₀).val 0) = 0
      linear_combination -hdet
    · change (φ e₀).val 1 * (φ e₁).val 1 + -((φ e₁).val 1 * (φ e₀).val 1) = 0
      ring
  have hb : (φ e₁).val 1 • e₀ - (φ e₀).val 1 • e₁ = 0 := by
    apply φ.toLinearEquiv.injective
    rw [map_sub, map_smul, map_smul, map_zero, ← neg_eq_zero, neg_sub]
    exact ha
  have hb0 : (φ e₁).val 1 = 0 := by
    have h : ((φ e₁).val 1 • e₀ - (φ e₀).val 1 • e₁).val 0 = 0 :=
      congr_arg (fun z ↦ z.val 0) hb
    rw [sub_eq_add_neg] at h
    change (φ e₁).val 1 * 1 + -((φ e₀).val 1 * 0) = 0 at h
    simpa using h
  have hb1 : (φ e₀).val 1 = 0 := by
    have h : ((φ e₁).val 1 • e₀ - (φ e₀).val 1 • e₁).val 1 = 0 :=
      congr_arg (fun z ↦ z.val 1) hb
    rw [sub_eq_add_neg] at h
    change (φ e₁).val 1 * 0 + -((φ e₀).val 1 * 1) = 0 at h
    simpa using h
  have hc : (φ e₀).val 0 • φ e₁ - (φ e₁).val 0 • φ e₀ = 0 := by
    ext i
    rw [sub_eq_add_neg]
    fin_cases i
    · change (φ e₀).val 0 * (φ e₁).val 0 + -((φ e₁).val 0 * (φ e₀).val 0) = 0
      ring
    · change (φ e₀).val 0 * (φ e₁).val 1 + -((φ e₁).val 0 * (φ e₀).val 1) = 0
      simp [hb0, hb1]
  have hd : (φ e₀).val 0 • e₁ - (φ e₁).val 0 • e₀ = 0 := by
    apply φ.toLinearEquiv.injective
    rwa [map_sub, map_smul, map_smul, map_zero]
  have ha0 : (φ e₀).val 0 = 0 := by
    have h : ((φ e₀).val 0 • e₁ - (φ e₁).val 0 • e₀).val 1 = 0 :=
      congr_arg (fun z ↦ z.val 1) hd
    rw [sub_eq_add_neg] at h
    change (φ e₀).val 0 * 1 + -((φ e₁).val 0 * 0) = 0 at h
    simpa using h
  have hφ0 : φ e₀ = 0 := by
    ext i; fin_cases i
    · exact ha0
    · exact hb1
  exact one_ne_zero (congr_arg (fun z ↦ z.val 0)
    (φ.toLinearEquiv.injective (hφ0.trans (map_zero φ).symm)))

/-- **Section 4.3 (`Aut(NCL₂)` action on `Z²(NCL₂, K)`)**: for any `φ ∈ Aut(NCL₂)`, the action
on a `2`-cocycle `cocycleNcl2OfPair K p` is scalar multiplication by `det(φ)`. -/
theorem ncl2_aut_actAut_cocycle {K : Type u} [Field K]
    (φ : CompatibleLieEquiv K (ncl2 K) (ncl2 K)) (p : K × K) :
    (cocycleNcl2OfPair K p).actAut φ =
      ((φ ⟨vec2 1 0⟩).val 0 * (φ ⟨vec2 0 1⟩).val 1 -
        (φ ⟨vec2 1 0⟩).val 1 * (φ ⟨vec2 0 1⟩).val 0) •
        cocycleNcl2OfPair K p := by
  let e₀ : ncl2 K := ⟨vec2 1 0⟩
  let e₁ : ncl2 K := ⟨vec2 0 1⟩
  have hcoord : ∀ x : ncl2 K, x = x.val 0 • e₀ + x.val 1 • e₁ := fun x ↦ by
    ext i; fin_cases i <;> simp [e₀, e₁]
  have hφval : ∀ x : ncl2 K, φ x = x.val 0 • φ e₀ + x.val 1 • φ e₁ := fun x ↦ by
    conv_lhs => rw [hcoord x, map_add, map_smul, map_smul]
  ext x y
  · rw [CompatibleTwoCocycle.actAut_val₁, CompatibleTwoCocycle.val₁_smul,
      cocycleNcl2OfPair_val₁, cocycleNcl2OfPair_val₁]
    simp only [hφval x, hφval y, CoordCompatibleLie.add_val, CoordCompatibleLie.smul_val,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · rw [CompatibleTwoCocycle.actAut_val₂, CompatibleTwoCocycle.val₂_smul,
      cocycleNcl2OfPair_val₂, cocycleNcl2OfPair_val₂]
    simp only [hφval x, hφval y, CoordCompatibleLie.add_val, CoordCompatibleLie.smul_val,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- **Section 4.3 (`Aut(NCL₂)` action on `H²(NCL₂, K)`)**: every automorphism `φ ∈ Aut(NCL₂)` acts
on `H²(NCL₂, K)` by scalar multiplication by `det(φ) ≠ 0`, and therefore fixes every
`1`-dimensional subspace `W ∈ Gr_K(1, H²(NCL₂, K))`. -/
theorem ncl2_aut_actAut_secondCohomology {K : Type u} [Field K]
    (φ : CompatibleLieEquiv K (ncl2 K) (ncl2 K))
    (c : CompatibleSecondCohomology K (ncl2 K) K) :
    CompatibleSecondCohomology.actAut φ c =
      ((φ ⟨vec2 1 0⟩).val 0 * (φ ⟨vec2 0 1⟩).val 1 -
        (φ ⟨vec2 1 0⟩).val 1 * (φ ⟨vec2 0 1⟩).val 0) • c := by
  obtain ⟨p, hp⟩ := (secondCohomologyNcl2Equiv K).symm.surjective c
  rw [← hp, secondCohomologyNcl2Equiv_symm_apply, CompatibleSecondCohomology.actAut_mk,
    ncl2_aut_actAut_cocycle, map_smul]

/-- **Section 4.3 (`T₁(NCL₂)` orbits)**: every `1`-dimensional admissible Grassmannian point
`W ∈ T₁(NCL₂)` is fixed by all `φ ∈ Aut(NCL₂)` and equals `K • [γ₁]`, `K • [γ₂]`, or
`K • [γ₁ + α γ₂]` for a unique `α ≠ 0`. -/
theorem ncl2_admissibleGrassmannian_one_orbits {K : Type u} [Field K]
    (W : admissibleGrassmannian K (ncl2 K) 1) :
    (∀ φ : CompatibleLieEquiv K (ncl2 K) (ncl2 K), grassmannianActAut φ W.1 = W.1) ∧
    (W.1.submodule = Submodule.span K
        {secondCohomologyMk K (ncl2 K) K (cocycleNcl2OfPair K (1, 0))} ∨
     W.1.submodule = Submodule.span K
        {secondCohomologyMk K (ncl2 K) K (cocycleNcl2OfPair K (0, 1))} ∨
     ∃! α : K, α ≠ 0 ∧ W.1.submodule = Submodule.span K
        {secondCohomologyMk K (ncl2 K) K (cocycleNcl2OfPair K (1, α))}) := by
  refine ⟨fun φ ↦ ?_, ?_⟩
  · apply Grassmannian.ext
    rw [grassmannianActAut_submodule]
    ext c
    simp only [Submodule.mem_map]
    have hdet : (φ ⟨vec2 1 0⟩).val 0 * (φ ⟨vec2 0 1⟩).val 1 -
        (φ ⟨vec2 1 0⟩).val 1 * (φ ⟨vec2 0 1⟩).val 0 ≠ 0 := ncl2_aut_det_ne_zero φ
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [ncl2_aut_actAut_secondCohomology]
      exact Submodule.smul_mem _ _ hx
    · intro hc
      refine ⟨((φ ⟨vec2 1 0⟩).val 0 * (φ ⟨vec2 0 1⟩).val 1 -
        (φ ⟨vec2 1 0⟩).val 1 * (φ ⟨vec2 0 1⟩).val 0)⁻¹ • c,
        Submodule.smul_mem _ _ hc, ?_⟩
      rw [ncl2_aut_actAut_secondCohomology, smul_smul, mul_inv_cancel₀ hdet, one_smul]
  · obtain ⟨w, hwn, hwspan⟩ := finrank_eq_one_iff'.mp W.1.finrank_submodule
    have hw_ne : w.1 ≠ 0 := fun h0 ↦ hwn (Subtype.ext h0)
    have hWspan : W.1.submodule = Submodule.span K {w.1} := by
      apply le_antisymm
      · intro x hx
        obtain ⟨r, hr⟩ := hwspan ⟨x, hx⟩
        exact Submodule.mem_span_singleton.mpr ⟨r, congr_arg Subtype.val hr⟩
      · rw [Submodule.span_singleton_le_iff_mem]
        exact w.2
    obtain ⟨p, hp⟩ := (secondCohomologyNcl2Equiv K).symm.surjective w.1
    have hp0 : p ≠ (0, 0) := by
      intro h0
      rw [h0] at hp
      have hz : (0, 0) = (0 : K × K) := rfl
      rw [hz, map_zero] at hp
      exact hw_ne hp.symm
    have hw_eq : w.1 = secondCohomologyMk K (ncl2 K) K (cocycleNcl2OfPair K p) := by
      rw [← hp, secondCohomologyNcl2Equiv_symm_apply]
    rw [hWspan, hw_eq]
    by_cases hp1 : p.1 = 0
    · have hp2 : p.2 ≠ 0 := fun h2 ↦ hp0 (Prod.ext hp1 h2)
      right; left
      have hcoc : cocycleNcl2OfPair K p = p.2 • cocycleNcl2OfPair K (0, 1) := by
        ext x y <;> simp [hp1, smul_eq_mul]; ring
      rw [hcoc, map_smul]
      exact Submodule.span_singleton_smul_eq (IsUnit.mk0 p.2 hp2) _
    · by_cases hp2 : p.2 = 0
      · left
        have hcoc : cocycleNcl2OfPair K p = p.1 • cocycleNcl2OfPair K (1, 0) := by
          ext x y <;> simp [hp2, smul_eq_mul]; ring
        rw [hcoc, map_smul]
        exact Submodule.span_singleton_smul_eq (IsUnit.mk0 p.1 hp1) _
      · right; right
        refine ⟨p.2 / p.1, ⟨div_ne_zero hp2 hp1, ?_⟩, ?_⟩
        · have hcoc : cocycleNcl2OfPair K p =
              p.1 • cocycleNcl2OfPair K (1, p.2 / p.1) := by
            ext x y
            · simp [smul_eq_mul]; ring
            · simp [smul_eq_mul]; field_simp [hp1]
          rw [hcoc, map_smul]
          exact Submodule.span_singleton_smul_eq (IsUnit.mk0 p.1 hp1) _
        · rintro α' ⟨hα', hspan'⟩
          have hmem : secondCohomologyMk K (ncl2 K) K (cocycleNcl2OfPair K (1, α')) ∈
              Submodule.span K
                {secondCohomologyMk K (ncl2 K) K (cocycleNcl2OfPair K p)} := by
            rw [hspan']
            exact Submodule.subset_span (Set.mem_singleton _)
          obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
          have hpair := congr_arg (secondCohomologyNcl2Equiv K) hr
          rw [map_smul, secondCohomologyNcl2Equiv_mk, secondCohomologyNcl2Equiv_mk] at hpair
          have h1 : r * p.1 = 1 := by
            simpa [smul_eq_mul] using congr_arg Prod.fst hpair
          have h2 : r * p.2 = α' := by
            simpa [smul_eq_mul] using congr_arg Prod.snd hpair
          have hr_eq : r = p.1⁻¹ := eq_inv_of_mul_eq_one_left h1
          rw [← h2, hr_eq, inv_mul_eq_div]

end Ncl2AutOrbits

section Dim3Classification

universe u v

private def ncl2ExtToCoord3 (K : Type u) [Field K] (a b : K) :
    CompatibleLieEquiv K
      (CompatibleCentralExtension K (ncl2 K) K (cocycleNcl2OfPair K (a, b)))
      (CoordCompatibleLie K 3 (mkBilin3Param K a) (mkBilin3Param K b)) where
  toFun p := ⟨vec3 (p.base.val 0) (p.base.val 1) p.fiber⟩
  invFun q := ⟨⟨vec2 (q.val 0) (q.val 1)⟩, q.val 2⟩
  left_inv p := by
    refine CompatibleCentralExtension.ext ?_ rfl
    ext i; fin_cases i <;> rfl
  right_inv q := by ext i; fin_cases i <;> rfl
  map_add' p q := by ext i; fin_cases i <;> rfl
  map_smul' r p := by ext i; fin_cases i <;> rfl
  map_bracket₁' p q := by
    ext i
    simp only [CompatibleCentralExtension.bracket₁_apply, bracket₁_ncl2,
      cocycleNcl2OfPair_val₁, bracket₁_coord3Param_val, mkBilin3Param_apply]
    fin_cases i <;> simp; ring
  map_bracket₂' p q := by
    ext i
    simp only [CompatibleCentralExtension.bracket₂_apply, bracket₂_ncl2,
      cocycleNcl2OfPair_val₂, bracket₂_coord3Param_val, mkBilin3Param_apply]
    fin_cases i <;> simp; ring

private def scaleCoord3Last (K : Type u) [Field K] {a b a' b' : K} (c : K) (hc : c ≠ 0)
    (ha : a' = c * a) (hb : b' = c * b) :
    CompatibleLieEquiv K
      (CoordCompatibleLie K 3 (mkBilin3Param K a) (mkBilin3Param K b))
      (CoordCompatibleLie K 3 (mkBilin3Param K a') (mkBilin3Param K b')) where
  toFun x := ⟨vec3 (x.val 0) (x.val 1) (c * x.val 2)⟩
  invFun y := ⟨vec3 (y.val 0) (y.val 1) (c⁻¹ * y.val 2)⟩
  left_inv x := by ext i; fin_cases i <;> simp [inv_mul_cancel_left₀ hc]
  right_inv y := by ext i; fin_cases i <;> simp [mul_inv_cancel_left₀ hc]
  map_add' x y := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' r x := by ext i; fin_cases i <;> simp; ring
  map_bracket₁' x y := by
    ext i
    simp only [bracket₁_coord3Param_val, mkBilin3Param_apply]
    fin_cases i <;> simp [ha]; ring
  map_bracket₂' x y := by
    ext i
    simp only [bracket₂_coord3Param_val, mkBilin3Param_apply]
    fin_cases i <;> simp [hb]; ring

private def centralExtIsoOfEq {R : Type u} {L : Type*} {V : Type*} [CommRing R]
    [AddCommGroup L] [Module R L] [CompatibleLieRing L] [CompatibleLieAlgebra R L]
    [AddCommGroup V] [Module R V] {ω θ : CompatibleTwoCocycle R L V} (h : ω = θ) :
    CompatibleLieEquiv R (CompatibleCentralExtension R L V ω)
      (CompatibleCentralExtension R L V θ) := by
  subst h
  exact CompatibleLieEquiv.refl

/-- **Section 4.3 (dimension 3 classification)**: every `3`-dimensional nilpotent compatible Lie
algebra over any field `K` is isomorphic to `ncl3_1 K`, `ncl3_2 K`, `ncl3_3 K`, or `ncl3_4 K α`
for some `α ≠ 0`. -/
theorem dim3_nilpotent_classification {K : Type u} {L : Type v} [Field K]
    [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L]
    (hdim : Module.finrank K L = 3) (hnilp : IsNilpotent K L) :
    Nonempty (CompatibleLieEquiv K L (ncl3_1 K)) ∨
    Nonempty (CompatibleLieEquiv K L (ncl3_2 K)) ∨
    Nonempty (CompatibleLieEquiv K L (ncl3_3 K)) ∨
    ∃ α : K, α ≠ 0 ∧ Nonempty (CompatibleLieEquiv K L (ncl3_4 K α)) := by
  have : FiniteDimensional K L := FiniteDimensional.of_finrank_eq_succ hdim
  have : Nontrivial L := Module.nontrivial_of_finrank_eq_succ hdim
  let Z := (center K L).toSubmodule
  have hZne : Z ≠ ⊥ := center_ne_bot_of_isNilpotent hnilp
  have hZpos : 0 < Module.finrank K Z :=
    Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hZne)
  have hadd : Module.finrank K (L ⧸ Z) + Module.finrank K Z = 3 := by
    rw [Submodule.finrank_quotient_add_finrank Z, hdim]
  have hZle : Module.finrank K Z ≤ 3 := by omega
  by_cases hZge2 : 2 ≤ Module.finrank K Z
  · have hqle : Module.finrank K (L ⧸ Z) ≤ 1 := by omega
    have hab := isAbelian_of_finrank_quotient_center_le_one hqle
    left
    let e : L ≃ₗ[K] ncl3_1 K :=
      LinearEquiv.ofFinrankEq L (ncl3_1 K) (by rw [hdim, CoordCompatibleLie.finrank_eq])
    exact ⟨{
      toLinearEquiv := e
      map_bracket₁' := fun x y ↦ by
        rw [hab.1 x y, map_zero]
        ext i; simp only [bracket₁_coord3Param_val, CoordCompatibleLie.zero_val, Pi.zero_apply]
        fin_cases i <;> simp
      map_bracket₂' := fun x y ↦ by
        rw [hab.2 x y, map_zero]
        ext i; simp only [bracket₂_coord3Param_val, CoordCompatibleLie.zero_val, Pi.zero_apply]
        fin_cases i <;> simp }⟩
  · have hZ1 : Module.finrank K Z = 1 := by omega
    have hq2 : Module.finrank K (L ⧸ Z) = 2 := by omega
    have hnilpQ : IsNilpotent K (L ⧸ Z) := isNilpotent_iff_quotient_center.mp hnilp
    obtain ⟨φ⟩ := dim2_iso_ncl2_of_isNilpotent hq2 hnilpQ
    obtain ⟨ω, hω, ⟨Φ⟩⟩ := exists_centralExtension_of_quotientCenter (K := K) (L := L)
    let fZ : Z ≃ₗ[K] K := LinearEquiv.ofFinrankEq Z K (by rw [hZ1, Module.finrank_self])
    let θ := cocycleTransport φ fZ ω
    have hθ : θ.IsAdmissible := cocycleTransport_isAdmissible φ fZ hω
    let Ψ : CompatibleLieEquiv K L (CompatibleCentralExtension K (ncl2 K) K θ) :=
      Φ.symm.trans (centralExtensionTransportEquiv φ fZ ω)
    let a := θ.val₁ ⟨vec2 1 0⟩ ⟨vec2 0 1⟩
    let b := θ.val₂ ⟨vec2 1 0⟩ ⟨vec2 0 1⟩
    have hp0 : (a, b) ≠ (0, 0) := by
      intro h0
      have ha0 : a = 0 := congr_arg Prod.fst h0
      have hb0 : b = 0 := congr_arg Prod.snd h0
      have hcoord : ∀ x : ncl2 K, x = x.val 0 • (⟨vec2 1 0⟩ : ncl2 K) +
          x.val 1 • (⟨vec2 0 1⟩ : ncl2 K) := fun x ↦ by
        ext i; fin_cases i <;> simp
      have hθ0 : θ = 0 := by
        have hskew₁ : θ.val₁ ⟨vec2 0 1⟩ ⟨vec2 1 0⟩ = -a := θ.val₁_skew _ _
        have hskew₂ : θ.val₂ ⟨vec2 0 1⟩ ⟨vec2 1 0⟩ = -b := θ.val₂_skew _ _
        ext x y
        · rw [hcoord x, hcoord y]
          simp [a, ha0, hskew₁, smul_eq_mul]
        · rw [hcoord x, hcoord y]
          simp [b, hb0, hskew₂, smul_eq_mul]
      have hann : θ.annihilator = ⊤ := by
        ext x; rw [CompatibleTwoCocycle.mem_annihilator_iff, hθ0]
        simp
      have hZtop : (center K (ncl2 K)).toSubmodule = ⊤ := by
        ext x; simp [mem_center_iff]
      rw [isAdmissible_iff_center_inf_annihilator_eq_bot, hZtop, hann, top_inf_eq] at hθ
      have he0 : (⟨vec2 1 0⟩ : ncl2 K) ∈ (⊤ : Submodule K (ncl2 K)) := trivial
      rw [hθ, Submodule.mem_bot] at he0
      exact one_ne_zero (congr_arg (fun z ↦ z.val 0) he0)
    have hθpair : θ = cocycleNcl2OfPair K (a, b) := by
      have hcoord : ∀ x : ncl2 K, x = x.val 0 • (⟨vec2 1 0⟩ : ncl2 K) +
          x.val 1 • (⟨vec2 0 1⟩ : ncl2 K) := fun x ↦ by
        ext i; fin_cases i <;> simp
      have hskew₁ : θ.val₁ ⟨vec2 0 1⟩ ⟨vec2 1 0⟩ = -a := θ.val₁_skew _ _
      have hskew₂ : θ.val₂ ⟨vec2 0 1⟩ ⟨vec2 1 0⟩ = -b := θ.val₂_skew _ _
      ext x y
      · rw [hcoord x, hcoord y, cocycleNcl2OfPair_val₁]
        simp only [CompatibleTwoCocycle.val₁_add_left, CompatibleTwoCocycle.val₁_add_right,
          CompatibleTwoCocycle.val₁_smul_left, CompatibleTwoCocycle.val₁_smul_right,
          CompatibleTwoCocycle.val₁_self, hskew₁, CoordCompatibleLie.add_val,
          CoordCompatibleLie.smul_val, Pi.add_apply, Pi.smul_apply, vec2_zero, vec2_one,
          smul_eq_mul]
        dsimp only [a]; ring
      · rw [hcoord x, hcoord y, cocycleNcl2OfPair_val₂]
        simp only [CompatibleTwoCocycle.val₂_add_left, CompatibleTwoCocycle.val₂_add_right,
          CompatibleTwoCocycle.val₂_smul_left, CompatibleTwoCocycle.val₂_smul_right,
          CompatibleTwoCocycle.val₂_self, hskew₂, CoordCompatibleLie.add_val,
          CoordCompatibleLie.smul_val, Pi.add_apply, Pi.smul_apply, vec2_zero, vec2_one,
          smul_eq_mul]
        dsimp only [b]; ring
    let Ψpair : CompatibleLieEquiv K L
        (CompatibleCentralExtension K (ncl2 K) K (cocycleNcl2OfPair K (a, b))) :=
      Ψ.trans (centralExtIsoOfEq hθpair)
    let Ψ3 := Ψpair.trans (ncl2ExtToCoord3 K a b)
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun h0 ↦ hp0 (Prod.ext ha h0)
      right; right; left
      exact ⟨Ψ3.trans (scaleCoord3Last K b⁻¹ (inv_ne_zero hb)
        (by rw [ha, mul_zero]) (by rw [inv_mul_cancel₀ hb]))⟩
    · by_cases hb : b = 0
      · right; left
        exact ⟨Ψ3.trans (scaleCoord3Last K a⁻¹ (inv_ne_zero ha)
          (by rw [inv_mul_cancel₀ ha]) (by rw [hb, mul_zero]))⟩
      · right; right; right
        refine ⟨b / a, div_ne_zero hb ha, ?_⟩
        exact ⟨Ψ3.trans (scaleCoord3Last K a⁻¹ (inv_ne_zero ha)
          (by rw [inv_mul_cancel₀ ha]) (by rw [inv_mul_eq_div]))⟩

/-- Exact isomorphism criterion for `ncl3_4 K α`: `ncl3_4 K α ≃ ncl3_4 K α'` iff `α = α'`. -/
theorem ncl3_4_iso_iff {K : Type u} [Field K] (α α' : K) :
    Nonempty (CompatibleLieEquiv K (ncl3_4 K α) (ncl3_4 K α')) ↔ α = α' := by
  constructor
  · rintro ⟨φ⟩
    let e₀ : ncl3_4 K α := ⟨vec3 1 0 0⟩
    let e₁ : ncl3_4 K α := ⟨vec3 0 1 0⟩
    let e₂ : ncl3_4 K α := ⟨vec3 0 0 1⟩
    have h1 : (⁅e₀, e₁⁆₁ : ncl3_4 K α) = e₂ := by
      ext i; simp only [bracket₁_coord3Param_val]; fin_cases i <;> simp [e₀, e₁, e₂]
    have h2 : (⁅e₀, e₁⁆₂ : ncl3_4 K α) = α • e₂ := by
      ext i; simp only [bracket₂_coord3Param_val, CoordCompatibleLie.smul_val, Pi.smul_apply]
      fin_cases i <;> simp [e₀, e₁, e₂]
    have hφ2 : φ ⁅e₀, e₁⁆₂ = α • φ e₂ := by rw [h2, map_smul]
    have hφ1 : φ e₂ = ⁅φ e₀, φ e₁⁆₁ := by rw [← h1, φ.map_bracket₁]
    have hbr2 : (⁅φ e₀, φ e₁⁆₂ : ncl3_4 K α') = α' • ⁅φ e₀, φ e₁⁆₁ := by
      ext i
      simp only [bracket₂_coord3Param_val, bracket₁_coord3Param_val, CoordCompatibleLie.smul_val,
        Pi.smul_apply, smul_eq_mul, mkBilin3Param_apply]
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
    have hv2_ne : (φ e₂).val 2 ≠ 0 := by
      intro hz
      have hzero : φ e₂ = 0 := by
        ext i; fin_cases i
        · exact hv0
        · exact hv1
        · exact hz
      exact one_ne_zero (congr_arg (fun z ↦ z.val 2)
        (φ.toLinearEquiv.injective (hzero.trans (map_zero φ).symm)))
    exact (mul_right_cancel₀ hv2_ne hcoord).symm
  · rintro rfl; exact ⟨CompatibleLieEquiv.refl⟩

/-- **Section 4.3 (dimension 3 pairwise distinctness)**: all four families `ncl3_1 K`, `ncl3_2 K`,
`ncl3_3 K`, and `ncl3_4 K α` (`α ≠ 0`) are pairwise non-isomorphic, and `ncl3_4 K α ≃ ncl3_4 K α'`
if and only if `α = α'`. -/
theorem dim3_families_distinct {K : Type u} [Field K] {α α' : K}
    (hα : α ≠ 0) :
    IsEmpty (CompatibleLieEquiv K (ncl3_1 K) (ncl3_2 K)) ∧
    IsEmpty (CompatibleLieEquiv K (ncl3_1 K) (ncl3_3 K)) ∧
    IsEmpty (CompatibleLieEquiv K (ncl3_1 K) (ncl3_4 K α)) ∧
    IsEmpty (CompatibleLieEquiv K (ncl3_2 K) (ncl3_3 K)) ∧
    IsEmpty (CompatibleLieEquiv K (ncl3_2 K) (ncl3_4 K α)) ∧
    IsEmpty (CompatibleLieEquiv K (ncl3_3 K) (ncl3_4 K α)) ∧
    (Nonempty (CompatibleLieEquiv K (ncl3_4 K α) (ncl3_4 K α')) ↔ α = α') := by
  have finrank_Z_eq : ∀ {L₁ L₂ : Type u}
      [AddCommGroup L₁] [Module K L₁] [CompatibleLieRing L₁] [CompatibleLieAlgebra K L₁]
      [AddCommGroup L₂] [Module K L₂] [CompatibleLieRing L₂] [CompatibleLieAlgebra K L₂],
      CompatibleLieEquiv K L₁ L₂ →
      Module.finrank K (center K L₁).toSubmodule =
        Module.finrank K (center K L₂).toSubmodule := fun φ ↦
    (Submodule.equivMapOfInjective φ.toLinearEquiv.toLinearMap
      φ.toLinearEquiv.injective (center K _).toSubmodule).finrank_eq.trans
      (LinearEquiv.ofEq _ _ φ.map_center).finrank_eq
  refine ⟨⟨fun φ ↦ ?_⟩, ⟨fun φ ↦ ?_⟩, ⟨fun φ ↦ ?_⟩, ⟨fun φ ↦ ?_⟩, ⟨fun φ ↦ ?_⟩,
    ⟨fun φ ↦ ?_⟩, ncl3_4_iso_iff α α'⟩
  · have h := finrank_Z_eq φ
    rw [finrank_center_ncl3_1, finrank_center_ncl3_2] at h; omega
  · have h := finrank_Z_eq φ
    rw [finrank_center_ncl3_1, finrank_center_ncl3_3] at h; omega
  · have h := finrank_Z_eq φ
    rw [finrank_center_ncl3_1, finrank_center_ncl3_4] at h; omega
  · have h1 : (⁅(⟨vec3 1 0 0⟩ : ncl3_3 K), ⟨vec3 0 1 0⟩⁆₂ : ncl3_3 K) = ⟨vec3 0 0 1⟩ := by
      ext i; simp only [bracket₂_coord3Param_val]; fin_cases i <;> simp
    have he : (⁅φ.symm ⟨vec3 1 0 0⟩, φ.symm ⟨vec3 0 1 0⟩⁆₂ : ncl3_2 K) = 0 := by
      ext i; simp only [bracket₂_coord3Param_val]; fin_cases i <;> simp
    have hzero : (⟨vec3 0 0 1⟩ : ncl3_3 K) = 0 := by
      calc
        (⟨vec3 0 0 1⟩ : ncl3_3 K)
          = ⁅φ (φ.symm ⟨vec3 1 0 0⟩), φ (φ.symm ⟨vec3 0 1 0⟩)⁆₂ := by
              rw [φ.apply_symm_apply, φ.apply_symm_apply, h1]
        _ = φ ⁅φ.symm ⟨vec3 1 0 0⟩, φ.symm ⟨vec3 0 1 0⟩⁆₂ := (φ.map_bracket₂ _ _).symm
        _ = 0 := by rw [he, map_zero]
    exact one_ne_zero (congr_arg (fun z ↦ z.val 2) hzero)
  · have h1 : (⁅(⟨vec3 1 0 0⟩ : ncl3_4 K α), ⟨vec3 0 1 0⟩⁆₂ : ncl3_4 K α) =
        α • ⟨vec3 0 0 1⟩ := by
      ext i; simp only [bracket₂_coord3Param_val, CoordCompatibleLie.smul_val, Pi.smul_apply]
      fin_cases i <;> simp
    have he : (⁅φ.symm ⟨vec3 1 0 0⟩, φ.symm ⟨vec3 0 1 0⟩⁆₂ : ncl3_2 K) = 0 := by
      ext i; simp only [bracket₂_coord3Param_val]; fin_cases i <;> simp
    have hzero : α • (⟨vec3 0 0 1⟩ : ncl3_4 K α) = 0 := by
      calc
        α • (⟨vec3 0 0 1⟩ : ncl3_4 K α)
          = ⁅φ (φ.symm ⟨vec3 1 0 0⟩), φ (φ.symm ⟨vec3 0 1 0⟩)⁆₂ := by
              rw [φ.apply_symm_apply, φ.apply_symm_apply, h1]
        _ = φ ⁅φ.symm ⟨vec3 1 0 0⟩, φ.symm ⟨vec3 0 1 0⟩⁆₂ := (φ.map_bracket₂ _ _).symm
        _ = 0 := by rw [he, map_zero]
    exact hα (by simpa using congr_arg (fun z ↦ z.val 2) hzero)
  · have h1 : (⁅(⟨vec3 1 0 0⟩ : ncl3_4 K α), ⟨vec3 0 1 0⟩⁆₁ : ncl3_4 K α) = ⟨vec3 0 0 1⟩ := by
      ext i; simp only [bracket₁_coord3Param_val]; fin_cases i <;> simp
    have he : (⁅φ.symm ⟨vec3 1 0 0⟩, φ.symm ⟨vec3 0 1 0⟩⁆₁ : ncl3_3 K) = 0 := by
      ext i; simp only [bracket₁_coord3Param_val]; fin_cases i <;> simp
    have hzero : (⟨vec3 0 0 1⟩ : ncl3_4 K α) = 0 := by
      calc
        (⟨vec3 0 0 1⟩ : ncl3_4 K α)
          = ⁅φ (φ.symm ⟨vec3 1 0 0⟩), φ (φ.symm ⟨vec3 0 1 0⟩)⁆₁ := by
              rw [φ.apply_symm_apply, φ.apply_symm_apply, h1]
        _ = φ ⁅φ.symm ⟨vec3 1 0 0⟩, φ.symm ⟨vec3 0 1 0⟩⁆₁ := (φ.map_bracket₁ _ _).symm
        _ = 0 := by rw [he, map_zero]
    exact one_ne_zero (congr_arg (fun z ↦ z.val 2) hzero)

end Dim3Classification

end Papers.arxiv_2406_04036
