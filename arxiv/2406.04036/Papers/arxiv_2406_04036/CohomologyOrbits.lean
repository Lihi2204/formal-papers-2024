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
public import Papers.arxiv_2406_04036.LowDimModels
public import Papers.arxiv_2406_04036.SkjelbredSund
public import Papers.arxiv_2406_04036.SwitchCopy

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Full Central Extension Towers, Low-Dimensional Cohomology Orbits, and Counterexamples

Formalization of Sections 3.1, 4.2, 4.3, and 4.4 of Manuel Ladra, Bernardo Leite da Cunha, and
Samuel A. Lopes, *A classification of nilpotent compatible Lie algebras* (`arXiv:2406.04036v2`),
over standard Lean axioms:

* **Full central extension uniqueness and inductive tower (Theorem 3.16, Corollary 3.17,
  Corollary 3.18)**: isomorphism of full central extensions `L_ω ≃ L'_θ` induces compatible base
  isomorphism `L ≃ L'`, center isomorphism `V ≃ₗ[K] V'`, and `2`-cocycle space isomorphism
  `Z²(L, V) ≃ₗ[K] Z²(L', V')` (`iso_cocycleSpace_of_iso_fullCentralExtension`); every nonzero
  finite-dimensional nilpotent compatible Lie algebra `L` is isomorphic to a full central
  extension of `L / Z(L)` of strictly smaller dimension
  (`exists_fullCentralExtension_smaller_dim`), and hence admits a finite tower of full central
  extensions starting from dimension `0` (`IsIteratedFullCentralExtension`,
  `exists_fullCentralExtension_tower`).
* **Dimensions 1 and 2 (Section 4.2)**: every `1`-dimensional compatible Lie algebra is abelian
  and isomorphic to `NCL₁` (`dim1_isAbelian`, `dim1_iso_ncl1`), and every `2`-dimensional
  nilpotent compatible Lie algebra is abelian and isomorphic to `NCL₂`
  (`dim2_isAbelian_of_isNilpotent`, `dim2_iso_ncl2_of_isNilpotent`).
* **Cohomology of `NCL₁` and `NCL₂`, and omitted `2`-dimensional extension `NCL₄,₂₀`
  (Sections 4.3–4.4)**: `H²(NCL₁, K) = 0` so `T₂(NCL₁) = ∅`
  (`secondCohomology_ncl1_subsingleton`, `finrank_secondCohomology_ncl1_eq_zero`,
  `admissibleGrassmannian_ncl1_two_isEmpty`), whereas `H²(NCL₂, K) ≃ₗ[K] K × K` has dimension `2`
  so `T₂(NCL₂)` is nonempty (`secondCohomologyNcl2Equiv`, `finrank_secondCohomology_ncl2_eq_two`,
  `admissibleGrassmannian_ncl2_two_nonempty`), yielding the `4`-dimensional nilpotent compatible Lie
  algebra `NCL₄,₂₀` with `dim Z(NCL₄,₂₀) = 2` and no central components, pairwise non-isomorphic
  to all 19 families `NCL₄,₁`–`NCL₄,₁₉` (`ncl4_20_omitted_extension_of_ncl2`).
* **Admissibility criterion for `NCL₃,₁` and rational counterexample (Section 4.4)**:
  `ω ∈ Z²(NCL₃,₁, K)` is admissible if and only if its two coordinate vectors in `K³` are
  linearly independent (`ncl3_1_admissible_iff_linearIndependent`), disproving the claim that
  nonzero distinct components suffice (`ncl3_1_admissible_distinct_not_sufficient_of_ne`,
  `ncl3_1_admissible_distinct_not_sufficient`).
-/

public section

namespace Papers.arxiv_2406_04036

open CompatibleLie CompatibleLieAlgebra
open scoped CompatibleLie

section StructureTheory

universe u v w v' w'

private def transportCocycle {K : Type u} {L : Type v} {V : Type w} {L' : Type v'} {V' : Type w'}
    [Field K]
    [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L]
    [AddCommGroup V] [Module K V]
    [AddCommGroup L'] [Module K L'] [CompatibleLieRing L'] [CompatibleLieAlgebra K L']
    [AddCommGroup V'] [Module K V']
    (φ : CompatibleLieEquiv K L L') (f : V ≃ₗ[K] V') (η : CompatibleTwoCocycle K L V) :
    CompatibleTwoCocycle K L' V' :=
  CompatibleTwoCocycle.ofBilin
    { toFun := fun x ↦
        { toFun := fun y ↦ f (η.val₁ (φ.symm x) (φ.symm y))
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp }
      map_add' := fun _ _ ↦ by ext y; simp
      map_smul' := fun _ _ ↦ by ext y; simp }
    { toFun := fun x ↦
        { toFun := fun y ↦ f (η.val₂ (φ.symm x) (φ.symm y))
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp }
      map_add' := fun _ _ ↦ by ext y; simp
      map_smul' := fun _ _ ↦ by ext y; simp }
    (fun _ ↦ by simp)
    (fun _ ↦ by simp)
    (fun x y z ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, φ.symm.map_bracket₁, ← map_add]
      rw [η.cocycle₁_id, map_zero])
    (fun x y z ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, φ.symm.map_bracket₂, ← map_add]
      rw [η.cocycle₂_id, map_zero])
    (fun x y z ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, φ.symm.map_bracket₁, φ.symm.map_bracket₂,
        ← map_add]
      rw [η.mixed_cocycle, map_zero])

@[simp]
private theorem transportCocycle_val₁ {K : Type u} {L : Type v} {V : Type w}
    {L' : Type v'} {V' : Type w'} [Field K]
    [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L]
    [AddCommGroup V] [Module K V]
    [AddCommGroup L'] [Module K L'] [CompatibleLieRing L'] [CompatibleLieAlgebra K L']
    [AddCommGroup V'] [Module K V']
    (φ : CompatibleLieEquiv K L L') (f : V ≃ₗ[K] V')
    (η : CompatibleTwoCocycle K L V) (x y : L') :
    (transportCocycle φ f η).val₁ x y = f (η.val₁ (φ.symm x) (φ.symm y)) := rfl

@[simp]
private theorem transportCocycle_val₂ {K : Type u} {L : Type v} {V : Type w}
    {L' : Type v'} {V' : Type w'} [Field K]
    [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L]
    [AddCommGroup V] [Module K V]
    [AddCommGroup L'] [Module K L'] [CompatibleLieRing L'] [CompatibleLieAlgebra K L']
    [AddCommGroup V'] [Module K V']
    (φ : CompatibleLieEquiv K L L') (f : V ≃ₗ[K] V')
    (η : CompatibleTwoCocycle K L V) (x y : L') :
    (transportCocycle φ f η).val₂ x y = f (η.val₂ (φ.symm x) (φ.symm y)) := rfl

/-- **Theorem 3.16 (`nilpext2`)**: if `L_ω ≃ L'_θ` are isomorphic full central extensions over a
field `K`, then `L ≃ L'`, `V ≃ₗ[K] V'` (induced on the centers `Z(L_ω) ≃ Z(L'_θ)`), and the
`2`-cocycle spaces `Z²(L, V)` and `Z²(L', V')` are `K`-linearly isomorphic. -/
theorem iso_cocycleSpace_of_iso_fullCentralExtension
    {K : Type u} {L : Type v} {V : Type w} {L' : Type v'} {V' : Type w'}
    [Field K]
    [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L]
    [AddCommGroup V] [Module K V]
    [AddCommGroup L'] [Module K L'] [CompatibleLieRing L'] [CompatibleLieAlgebra K L']
    [AddCommGroup V'] [Module K V']
    {ω : CompatibleTwoCocycle K L V} {θ : CompatibleTwoCocycle K L' V'}
    (hω : ω.IsAdmissible) (hθ : θ.IsAdmissible)
    (Φ : CompatibleLieEquiv K
      (CompatibleCentralExtension K L V ω) (CompatibleCentralExtension K L' V' θ)) :
    Nonempty (CompatibleLieEquiv K L L') ∧
      Nonempty (V ≃ₗ[K] V') ∧
      Nonempty (CompatibleTwoCocycle K L V ≃ₗ[K] CompatibleTwoCocycle K L' V') := by
  obtain ⟨φ⟩ := iso_base_of_iso_fullCentralExtension hω hθ Φ
  have hZ : ∀ p : CompatibleCentralExtension K L V ω, (Φ p).base = 0 ↔ p.base = 0 := by
    intro p
    have h1 :
        p ∈ (center K (CompatibleCentralExtension K L V ω)).toSubmodule ↔
        Φ p ∈ (center K (CompatibleCentralExtension K L' V' θ)).toSubmodule := by
      rw [← Φ.map_center, Submodule.mem_map]
      exact ⟨fun h ↦ ⟨p, h, rfl⟩, fun ⟨q, hq, hqeq⟩ ↦ Φ.toLinearEquiv.injective hqeq ▸ hq⟩
    rw [(isAdmissible_iff_center_eq_ker ω).mp hω, (isAdmissible_iff_center_eq_ker θ).mp hθ] at h1
    exact h1.symm
  let f : V ≃ₗ[K] V' :=
    { toFun := fun u ↦ (Φ ⟨0, u⟩).fiber
      invFun := fun v ↦ (Φ.symm ⟨0, v⟩).fiber
      left_inv := fun u ↦ by
        have h0 : (Φ ⟨0, u⟩).base = 0 := (hZ ⟨0, u⟩).mpr rfl
        have heq : Φ ⟨0, u⟩ = ⟨0, (Φ ⟨0, u⟩).fiber⟩ := by
          ext
          · exact h0
          · rfl
        calc
          (Φ.symm ⟨0, (Φ ⟨0, u⟩).fiber⟩).fiber = (Φ.symm (Φ ⟨0, u⟩)).fiber := by rw [← heq]
          _ = u := by simp
      right_inv := fun v ↦ by
        have h0 : (Φ.symm ⟨0, v⟩).base = 0 := by
          have : (Φ (Φ.symm ⟨0, v⟩)).base = 0 := by simp
          exact (hZ (Φ.symm ⟨0, v⟩)).mp this
        have heq : Φ.symm ⟨0, v⟩ = ⟨0, (Φ.symm ⟨0, v⟩).fiber⟩ := by
          ext
          · exact h0
          · rfl
        calc
          (Φ ⟨0, (Φ.symm ⟨0, v⟩).fiber⟩).fiber = (Φ (Φ.symm ⟨0, v⟩)).fiber := by rw [← heq]
          _ = v := by simp
      map_add' := fun u₁ u₂ ↦ by
        have : (⟨0, u₁ + u₂⟩ : CompatibleCentralExtension K L V ω) = ⟨0, u₁⟩ + ⟨0, u₂⟩ := by
          ext <;> simp
        rw [this, map_add]; rfl
      map_smul' := fun r u ↦ by
        have : (⟨0, r • u⟩ : CompatibleCentralExtension K L V ω) = r • ⟨0, u⟩ := by
          ext <;> simp
        rw [this, map_smul]; rfl }
  let Ψ : CompatibleTwoCocycle K L V ≃ₗ[K] CompatibleTwoCocycle K L' V' :=
    { toFun := transportCocycle φ f
      invFun := transportCocycle φ.symm f.symm
      left_inv := fun η ↦ by ext x y <;> simp
      right_inv := fun η ↦ by ext x y <;> simp
      map_add' := fun η₁ η₂ ↦ by ext x y <;> simp
      map_smul' := fun r η ↦ by ext x y <;> simp }
  exact ⟨⟨φ⟩, ⟨f⟩, ⟨Ψ⟩⟩

/-- **Corollary 3.17 (`corsmaller`)**: every nonzero finite-dimensional nilpotent compatible Lie
algebra `L` over a field `K` is isomorphic to a full central extension of the nilpotent quotient
`L / Z(L)` of strictly smaller dimension. -/
theorem exists_fullCentralExtension_smaller_dim
    {K : Type u} {L : Type v} [Field K]
    [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L]
    [FiniteDimensional K L] [Nontrivial L] (hnilp : IsNilpotent K L) :
    ∃ (ω : CompatibleTwoCocycle K
      (L ⧸ (center K L).toSubmodule) (center K L).toSubmodule),
      ω.IsAdmissible ∧
      Nonempty (CompatibleLieEquiv K
        (CompatibleCentralExtension K
          (L ⧸ (center K L).toSubmodule) (center K L).toSubmodule ω) L) ∧
      IsNilpotent K (L ⧸ (center K L).toSubmodule) ∧
      Module.finrank K (L ⧸ (center K L).toSubmodule) < Module.finrank K L := by
  obtain ⟨ω, hω, hΦ⟩ := exists_centralExtension_of_quotientCenter (K := K) (L := L)
  have hnilpQ : IsNilpotent K (L ⧸ (center K L).toSubmodule) :=
    isNilpotent_iff_quotient_center.mp hnilp
  have hZne : (center K L).toSubmodule ≠ ⊥ := center_ne_bot_of_isNilpotent hnilp
  have hZpos : 0 < Module.finrank K (center K L).toSubmodule :=
    Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hZne)
  have hadd : Module.finrank K (L ⧸ (center K L).toSubmodule) +
      Module.finrank K (center K L).toSubmodule = Module.finrank K L :=
    Submodule.finrank_quotient_add_finrank (center K L).toSubmodule
  exact ⟨ω, hω, hΦ, hnilpQ, by omega⟩

/-- **Corollary 3.18 (tower predicate)**: inductive predicate characterizing compatible Lie
algebras obtained from a `0`-dimensional (`Subsingleton`) compatible Lie algebra via a finite
sequence of full central extensions by finite-dimensional `K`-vector spaces. -/
inductive IsIteratedFullCentralExtension (K : Type u) [Field K] :
    ∀ (L : Type v) [AddCommGroup L] [Module K L]
      [CompatibleLieRing L] [CompatibleLieAlgebra K L], Prop
  | zero (L : Type v) [AddCommGroup L] [Module K L]
      [CompatibleLieRing L] [CompatibleLieAlgebra K L] [Subsingleton L] :
      IsIteratedFullCentralExtension K L
  | step (L : Type v) [AddCommGroup L] [Module K L]
      [CompatibleLieRing L] [CompatibleLieAlgebra K L]
      (H : Type v) [AddCommGroup H] [Module K H]
      [CompatibleLieRing H] [CompatibleLieAlgebra K H]
      [FiniteDimensional K H]
      (hH : IsIteratedFullCentralExtension K H)
      (V : Type v) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (ω : CompatibleTwoCocycle K H V) (hω : ω.IsAdmissible)
      (hdim : Module.finrank K H < Module.finrank K L)
      (hiso : Nonempty (CompatibleLieEquiv K L (CompatibleCentralExtension K H V ω))) :
      IsIteratedFullCentralExtension K L

/-- **Corollary 3.18 (`exists_fullCentralExtension_tower`)**: by strong induction on
`Module.finrank K L`, every finite-dimensional nilpotent compatible Lie algebra over a field `K`
arises as an iterated full central extension starting from dimension `0`. -/
theorem exists_fullCentralExtension_tower
    {K : Type u} [Field K] (L : Type v)
    [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L]
    [FiniteDimensional K L] (hnilp : IsNilpotent K L) :
    IsIteratedFullCentralExtension K L := by
  suffices h : ∀ (n : ℕ) (M : Type v) [AddCommGroup M] [Module K M]
      [CompatibleLieRing M] [CompatibleLieAlgebra K M] [FiniteDimensional K M],
      IsNilpotent K M → Module.finrank K M = n → IsIteratedFullCentralExtension K M from
    h (Module.finrank K L) L hnilp rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M _ _ _ _ _ hnilpM hdimM
    by_cases hsub : Subsingleton M
    · exact IsIteratedFullCentralExtension.zero M
    · have : Nontrivial M := not_subsingleton_iff_nontrivial.mp hsub
      obtain ⟨ω, hω, ⟨Φ⟩, hnilpQ, hlt⟩ := exists_fullCentralExtension_smaller_dim hnilpM
      have hH := ih (Module.finrank K (M ⧸ (center K M).toSubmodule))
        (hdimM ▸ hlt) (M ⧸ (center K M).toSubmodule) hnilpQ rfl
      exact IsIteratedFullCentralExtension.step M (M ⧸ (center K M).toSubmodule) hH
        (center K M).toSubmodule ω hω hlt ⟨Φ.symm⟩

end StructureTheory

section LowDimOneTwo

universe u v

/-- **Section 4.2 (dimension 1, abelianness)**: every `1`-dimensional compatible Lie algebra
over a field `K` is abelian. -/
theorem dim1_isAbelian {K : Type u} {L : Type v} [Field K]
    [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L]
    (hdim : Module.finrank K L = 1) :
    IsAbelian L := by
  obtain ⟨v, -, hv⟩ := finrank_eq_one_iff'.mp hdim
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := hv x
    obtain ⟨b, rfl⟩ := hv y
    simp
  · obtain ⟨a, rfl⟩ := hv x
    obtain ⟨b, rfl⟩ := hv y
    simp

/-- **Section 4.2 (dimension 1, classification)**: every `1`-dimensional compatible Lie algebra
over a field `K` is isomorphic to `ncl1 K`. -/
theorem dim1_iso_ncl1 {K : Type u} {L : Type v} [Field K]
    [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L]
    (hdim : Module.finrank K L = 1) :
    Nonempty (CompatibleLieEquiv K L (ncl1 K)) := by
  have hab := dim1_isAbelian hdim
  have : FiniteDimensional K L := FiniteDimensional.of_finrank_eq_succ hdim
  let e : L ≃ₗ[K] ncl1 K :=
    LinearEquiv.ofFinrankEq L (ncl1 K) (by rw [hdim, CoordCompatibleLie.finrank_eq])
  exact ⟨{
    toLinearEquiv := e
    map_bracket₁' := fun x y ↦ by
      have h1 : (⁅x, y⁆₁ : L) = 0 := hab.1 x y
      have h2 : (⁅e x, e y⁆₁ : ncl1 K) = 0 := bracket₁_ncl1 _ _
      rw [h1, map_zero, h2]
    map_bracket₂' := fun x y ↦ by
      have h1 : (⁅x, y⁆₂ : L) = 0 := hab.2 x y
      have h2 : (⁅e x, e y⁆₂ : ncl1 K) = 0 := bracket₂_ncl1 _ _
      rw [h1, map_zero, h2] }⟩

/-- **Section 4.2 (dimension 2, abelianness)**: every `2`-dimensional nilpotent compatible Lie
algebra over a field `K` is abelian. -/
theorem dim2_isAbelian_of_isNilpotent {K : Type u} {L : Type v} [Field K]
    [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L]
    (hdim : Module.finrank K L = 2) (hnilp : IsNilpotent K L) :
    IsAbelian L := by
  have : FiniteDimensional K L := FiniteDimensional.of_finrank_eq_succ hdim
  have : Nontrivial L := Module.nontrivial_of_finrank_eq_succ hdim
  let Z := (center K L).toSubmodule
  have hZne : Z ≠ ⊥ := center_ne_bot_of_isNilpotent hnilp
  have hZpos : 0 < Module.finrank K Z :=
    Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hZne)
  have hadd : Module.finrank K (L ⧸ Z) + Module.finrank K Z = 2 := by
    rw [Submodule.finrank_quotient_add_finrank Z, hdim]
  have hQle : Module.finrank K (L ⧸ Z) ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hQle with hQ0 | hQ1
  · have hZtop : Z = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
    exact (isAbelian_iff_center_eq_top K L).mpr hZtop
  · obtain ⟨q₀, -, hq₀⟩ := finrank_eq_one_iff'.mp hQ1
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

/-- **Section 4.2 (dimension 2, classification)**: every `2`-dimensional nilpotent compatible Lie
algebra over a field `K` is isomorphic to `ncl2 K`. -/
theorem dim2_iso_ncl2_of_isNilpotent {K : Type u} {L : Type v} [Field K]
    [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L]
    (hdim : Module.finrank K L = 2) (hnilp : IsNilpotent K L) :
    Nonempty (CompatibleLieEquiv K L (ncl2 K)) := by
  have hab := dim2_isAbelian_of_isNilpotent hdim hnilp
  have : FiniteDimensional K L := FiniteDimensional.of_finrank_eq_succ hdim
  let e : L ≃ₗ[K] ncl2 K :=
    LinearEquiv.ofFinrankEq L (ncl2 K) (by rw [hdim, CoordCompatibleLie.finrank_eq])
  exact ⟨{
    toLinearEquiv := e
    map_bracket₁' := fun x y ↦ by
      have h1 : (⁅x, y⁆₁ : L) = 0 := hab.1 x y
      have h2 : (⁅e x, e y⁆₁ : ncl2 K) = 0 := bracket₁_ncl2 _ _
      rw [h1, map_zero, h2]
    map_bracket₂' := fun x y ↦ by
      have h1 : (⁅x, y⁆₂ : L) = 0 := hab.2 x y
      have h2 : (⁅e x, e y⁆₂ : ncl2 K) = 0 := bracket₂_ncl2 _ _
      rw [h1, map_zero, h2] }⟩

end LowDimOneTwo

section CohomologyDimOneTwo

universe u

private theorem ncl1_eq_smul_basis (K : Type u) [Field K] (x : ncl1 K) :
    x = x.val 0 • (⟨vec1 1⟩ : ncl1 K) := by
  ext i; fin_cases i; simp

private theorem ncl1_cocycle_subsingleton (K : Type u) [Field K] :
    Subsingleton (CompatibleTwoCocycle K (ncl1 K) K) := by
  refine ⟨fun ω₁ ω₂ ↦ ?_⟩
  ext x y
  · rw [ncl1_eq_smul_basis K x, ncl1_eq_smul_basis K y]
    simp
  · rw [ncl1_eq_smul_basis K x, ncl1_eq_smul_basis K y]
    simp

/-- **Section 4.3 (`H²(NCL₁, K) = 0`, subsingleton)**: the trivial-coefficient second cohomology
`H²(NCL₁, K)` over any field `K` is a subsingleton. -/
theorem secondCohomology_ncl1_subsingleton (K : Type u) [Field K] :
    Subsingleton (CompatibleSecondCohomology K (ncl1 K) K) := by
  have : Subsingleton (CompatibleTwoCocycle K (ncl1 K) K) := ncl1_cocycle_subsingleton K
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨ω₁, rfl⟩ := secondCohomologyMk_surjective K (ncl1 K) K a
  obtain ⟨ω₂, rfl⟩ := secondCohomologyMk_surjective K (ncl1 K) K b
  rw [Subsingleton.elim ω₁ ω₂]

/-- **Section 4.3 (`dim H²(NCL₁, K) = 0`)**: the trivial-coefficient second cohomology
`H²(NCL₁, K)` over any field `K` has dimension `0`. -/
theorem finrank_secondCohomology_ncl1_eq_zero (K : Type u) [Field K] :
    Module.finrank K (CompatibleSecondCohomology K (ncl1 K) K) = 0 := by
  have : Subsingleton (CompatibleSecondCohomology K (ncl1 K) K) :=
    secondCohomology_ncl1_subsingleton K
  exact Module.finrank_zero_of_subsingleton

/-- **Section 4.3 (`T₂(NCL₁) = ∅`)**: because `dim H²(NCL₁, K) = 0`, there are no `2`-dimensional
subspaces in `H²(NCL₁, K)`, so `admissibleGrassmannian K (ncl1 K) 2` is empty. -/
theorem admissibleGrassmannian_ncl1_two_isEmpty (K : Type u) [Field K] :
    IsEmpty (admissibleGrassmannian K (ncl1 K) 2) := by
  refine ⟨fun W ↦ ?_⟩
  have : Subsingleton (CompatibleSecondCohomology K (ncl1 K) K) :=
    secondCohomology_ncl1_subsingleton K
  have h0 : Module.finrank K W.1.submodule = 0 := Module.finrank_zero_of_subsingleton
  have h2 : Module.finrank K W.1.submodule = 2 := W.1.finrank_submodule
  omega

private def det2Bilin (K : Type u) [CommRing K] (a : K) :
    ncl2 K →ₗ[K] ncl2 K →ₗ[K] K where
  toFun x :=
    { toFun := fun y ↦ (x.val 0 * y.val 1 - x.val 1 * y.val 0) * a
      map_add' := fun _ _ ↦ by simp; ring
      map_smul' := fun _ _ ↦ by simp; ring }
  map_add' _ _ := by ext y; simp; ring
  map_smul' _ _ := by ext y; simp; ring

/-- Coordinate `2`-cocycle `(p.1 • Δ₀₁, p.2 • Δ₀₁)` on `ncl2 K` with values in `K`. -/
def cocycleNcl2OfPair (K : Type u) [Field K] (p : K × K) :
    CompatibleTwoCocycle K (ncl2 K) K :=
  CompatibleTwoCocycle.ofBilin (det2Bilin K p.1) (det2Bilin K p.2)
    (fun x ↦ by simp only [LinearMap.coe_mk, AddHom.coe_mk, det2Bilin]; ring)
    (fun x ↦ by simp only [LinearMap.coe_mk, AddHom.coe_mk, det2Bilin]; ring)
    (fun x y z ↦ by simp)
    (fun x y z ↦ by simp)
    (fun x y z ↦ by simp)

@[simp]
theorem cocycleNcl2OfPair_val₁ (K : Type u) [Field K] (p : K × K) (x y : ncl2 K) :
    (cocycleNcl2OfPair K p).val₁ x y = (x.val 0 * y.val 1 - x.val 1 * y.val 0) * p.1 := by
  simp [cocycleNcl2OfPair, det2Bilin]

@[simp]
theorem cocycleNcl2OfPair_val₂ (K : Type u) [Field K] (p : K × K) (x y : ncl2 K) :
    (cocycleNcl2OfPair K p).val₂ x y = (x.val 0 * y.val 1 - x.val 1 * y.val 0) * p.2 := by
  simp [cocycleNcl2OfPair, det2Bilin]

private theorem ncl2_eq_smul_basis (K : Type u) [Field K] (x : ncl2 K) :
    x = x.val 0 • (⟨vec2 1 0⟩ : ncl2 K) + x.val 1 • (⟨vec2 0 1⟩ : ncl2 K) := by
  ext i; fin_cases i <;> simp

private theorem ncl2_cocycle_eq_ofPair (K : Type u) [Field K]
    (ω : CompatibleTwoCocycle K (ncl2 K) K) :
    ω = cocycleNcl2OfPair K (ω.val₁ ⟨vec2 1 0⟩ ⟨vec2 0 1⟩, ω.val₂ ⟨vec2 1 0⟩ ⟨vec2 0 1⟩) := by
  have hskew₁ : ω.val₁ ⟨vec2 0 1⟩ ⟨vec2 1 0⟩ = -ω.val₁ ⟨vec2 1 0⟩ ⟨vec2 0 1⟩ :=
    ω.val₁_skew _ _
  have hskew₂ : ω.val₂ ⟨vec2 0 1⟩ ⟨vec2 1 0⟩ = -ω.val₂ ⟨vec2 1 0⟩ ⟨vec2 0 1⟩ :=
    ω.val₂_skew _ _
  ext x y
  · rw [ncl2_eq_smul_basis K x, ncl2_eq_smul_basis K y]
    simp only [CompatibleTwoCocycle.val₁_add_left, CompatibleTwoCocycle.val₁_add_right,
      CompatibleTwoCocycle.val₁_smul_left, CompatibleTwoCocycle.val₁_smul_right,
      CompatibleTwoCocycle.val₁_self, hskew₁, cocycleNcl2OfPair_val₁,
      vec2_zero, vec2_one, smul_eq_mul]
    ring
  · rw [ncl2_eq_smul_basis K x, ncl2_eq_smul_basis K y]
    simp only [CompatibleTwoCocycle.val₂_add_left, CompatibleTwoCocycle.val₂_add_right,
      CompatibleTwoCocycle.val₂_smul_left, CompatibleTwoCocycle.val₂_smul_right,
      CompatibleTwoCocycle.val₂_self, hskew₂, cocycleNcl2OfPair_val₂,
      vec2_zero, vec2_one, smul_eq_mul]
    ring

private theorem secondCohomologyMk_ncl2_injective (K : Type u) [Field K] :
    Function.Injective (secondCohomologyMk K (ncl2 K) K) := by
  intro ω θ h
  obtain ⟨φ, hφ⟩ := (secondCohomologyMk_eq_iff (R := K) (L := ncl2 K) (V := K)).mp h
  have hd : d₁₂Compatible K (ncl2 K) K φ = 0 := by
    ext x y <;> simp [d₁₂Compatible_val₁, d₁₂Compatible_val₂]
  rw [hd] at hφ
  exact sub_eq_zero.mp hφ.symm

private def ncl2CocyclePairEquiv (K : Type u) [Field K] :
    CompatibleTwoCocycle K (ncl2 K) K ≃ₗ[K] (K × K) where
  toFun ω := (ω.val₁ ⟨vec2 1 0⟩ ⟨vec2 0 1⟩, ω.val₂ ⟨vec2 1 0⟩ ⟨vec2 0 1⟩)
  invFun := cocycleNcl2OfPair K
  left_inv ω := (ncl2_cocycle_eq_ofPair K ω).symm
  right_inv p := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

private theorem ncl2CocyclePairEquiv_apply (K : Type u) [Field K]
    (ω : CompatibleTwoCocycle K (ncl2 K) K) :
    ncl2CocyclePairEquiv K ω = (ω.val₁ ⟨vec2 1 0⟩ ⟨vec2 0 1⟩, ω.val₂ ⟨vec2 1 0⟩ ⟨vec2 0 1⟩) := rfl

private theorem ncl2CocyclePairEquiv_symm_apply (K : Type u) [Field K] (p : K × K) :
    (ncl2CocyclePairEquiv K).symm p = cocycleNcl2OfPair K p := rfl

private noncomputable def ncl2SecondCohomologyEquiv (K : Type u) [Field K] :
    CompatibleTwoCocycle K (ncl2 K) K ≃ₗ[K] CompatibleSecondCohomology K (ncl2 K) K :=
  LinearEquiv.ofBijective (secondCohomologyMk K (ncl2 K) K)
    ⟨secondCohomologyMk_ncl2_injective K, secondCohomologyMk_surjective K (ncl2 K) K⟩

private theorem ncl2SecondCohomologyEquiv_apply (K : Type u) [Field K]
    (ω : CompatibleTwoCocycle K (ncl2 K) K) :
    ncl2SecondCohomologyEquiv K ω = secondCohomologyMk K (ncl2 K) K ω := rfl

/-- **Section 4.3 (`H²(NCL₂, K) ≃ₗ[K] K × K`)**: explicit `K`-linear isomorphism sending a
cohomology class `[ω] ∈ H²(NCL₂, K)` to `(ω₁(e₀, e₁), ω₂(e₀, e₁))`. -/
noncomputable def secondCohomologyNcl2Equiv (K : Type u) [Field K] :
    CompatibleSecondCohomology K (ncl2 K) K ≃ₗ[K] (K × K) :=
  (ncl2SecondCohomologyEquiv K).symm.trans (ncl2CocyclePairEquiv K)

@[simp]
theorem secondCohomologyNcl2Equiv_mk (K : Type u) [Field K]
    (ω : CompatibleTwoCocycle K (ncl2 K) K) :
    secondCohomologyNcl2Equiv K (secondCohomologyMk K (ncl2 K) K ω) =
      (ω.val₁ ⟨vec2 1 0⟩ ⟨vec2 0 1⟩, ω.val₂ ⟨vec2 1 0⟩ ⟨vec2 0 1⟩) := by
  unfold secondCohomologyNcl2Equiv
  rw [LinearEquiv.trans_apply, ← ncl2SecondCohomologyEquiv_apply, LinearEquiv.symm_apply_apply,
    ncl2CocyclePairEquiv_apply]

@[simp]
theorem secondCohomologyNcl2Equiv_symm_apply (K : Type u) [Field K] (p : K × K) :
    (secondCohomologyNcl2Equiv K).symm p =
      secondCohomologyMk K (ncl2 K) K (cocycleNcl2OfPair K p) := by
  unfold secondCohomologyNcl2Equiv
  rw [LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
    ncl2CocyclePairEquiv_symm_apply, ncl2SecondCohomologyEquiv_apply]

/-- **Section 4.3 (`dim H²(NCL₂, K) = 2`)**: the trivial-coefficient second cohomology
`H²(NCL₂, K)` over any field `K` has dimension `2`. -/
theorem finrank_secondCohomology_ncl2_eq_two (K : Type u) [Field K] :
    Module.finrank K (CompatibleSecondCohomology K (ncl2 K) K) = 2 := by
  rw [(secondCohomologyNcl2Equiv K).finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- **Section 4.3 (`T₂(NCL₂)` nonemptiness)**: the full `2`-dimensional space
`⊤ ∈ Gr_K(2, H²(NCL₂, K))` belongs to the admissible Grassmannian locus `T₂(NCL₂)`. -/
theorem admissibleGrassmannian_ncl2_two_nonempty (K : Type u) [Field K] :
    Nonempty (admissibleGrassmannian K (ncl2 K) 2) := by
  have : FiniteDimensional K (CompatibleSecondCohomology K (ncl2 K) K) :=
    (secondCohomologyNcl2Equiv K).symm.finiteDimensional
  let W : Grassmannian K 2 (CompatibleSecondCohomology K (ncl2 K) K) :=
    Grassmannian.ofFinrankEq (finrank_secondCohomology_ncl2_eq_two K)
  let ω : Fin 2 → CompatibleTwoCocycle K (ncl2 K) K :=
    ![cocycleNcl2OfPair K (1, 0), cocycleNcl2OfPair K (0, 1)]
  refine ⟨⟨W, mem_admissibleGrassmannian_iff.mpr ⟨ω, ?_, ?_⟩⟩⟩
  · ext c
    simp only [W, Grassmannian.ofFinrankEq_submodule, Submodule.mem_top, true_iff]
    obtain ⟨η, rfl⟩ := secondCohomologyMk_surjective K (ncl2 K) K c
    have hη : η = η.val₁ ⟨vec2 1 0⟩ ⟨vec2 0 1⟩ • ω 0 +
        η.val₂ ⟨vec2 1 0⟩ ⟨vec2 0 1⟩ • ω 1 := by
      rw [ncl2_cocycle_eq_ofPair K η]
      ext x y <;> simp [ω, smul_eq_mul] <;> ring
    rw [hη, map_add, map_smul, map_smul]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  · rw [eq_bot_iff]
    rintro x ⟨hxann, -⟩
    have hx0 := (Submodule.mem_iInf _).mp hxann 0
    rw [CompatibleTwoCocycle.mem_annihilator_iff] at hx0
    have h0 : x.val 0 = 0 := by simpa [ω] using hx0.1 ⟨vec2 0 1⟩
    have h1 : x.val 1 = 0 := by simpa [ω] using hx0.1 ⟨vec2 1 0⟩
    rw [Submodule.mem_bot]
    ext i; fin_cases i
    · exact h0
    · exact h1

end CohomologyDimOneTwo

section OmittedFourDim

universe u v w

private theorem finrank_center_eq_of_equiv {K : Type u} {L : Type v} {L' : Type w} [Field K]
    [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L]
    [AddCommGroup L'] [Module K L'] [CompatibleLieRing L'] [CompatibleLieAlgebra K L']
    (φ : CompatibleLieEquiv K L L') :
    Module.finrank K (center K L).toSubmodule = Module.finrank K (center K L').toSubmodule := by
  have h1 :=
    (Submodule.equivMapOfInjective φ.toLinearEquiv.toLinearMap φ.toLinearEquiv.injective
      (center K L).toSubmodule).finrank_eq
  have h2 := (LinearEquiv.ofEq _ _ φ.map_center).finrank_eq
  exact h1.trans h2

private theorem commutator_map_of_equiv {K : Type u} {L : Type v} {L' : Type w} [Field K]
    [AddCommGroup L] [Module K L] [CompatibleLieRing L]
    [AddCommGroup L'] [Module K L'] [CompatibleLieRing L']
    (φ : CompatibleLieEquiv K L L') :
    (commutator K L ⊤ ⊤).map φ.toLinearEquiv.toLinearMap = commutator K L' ⊤ ⊤ := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    refine Submodule.span_le.mpr ?_
    rintro z ⟨s, -, t, -, rfl | rfl⟩
    · change φ ⁅s, t⁆₁ ∈ commutator K L' ⊤ ⊤
      rw [φ.map_bracket₁]
      exact Submodule.subset_span ⟨φ s, trivial, φ t, trivial, Or.inl rfl⟩
    · change φ ⁅s, t⁆₂ ∈ commutator K L' ⊤ ⊤
      rw [φ.map_bracket₂]
      exact Submodule.subset_span ⟨φ s, trivial, φ t, trivial, Or.inr rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro w ⟨s', -, t', -, rfl | rfl⟩
    · refine Submodule.mem_map.mpr ⟨⁅φ.symm s', φ.symm t'⁆₁,
        Submodule.subset_span ⟨φ.symm s', trivial, φ.symm t', trivial, Or.inl rfl⟩, ?_⟩
      change φ ⁅φ.symm s', φ.symm t'⁆₁ = ⁅s', t'⁆₁
      rw [φ.map_bracket₁, φ.apply_symm_apply, φ.apply_symm_apply]
    · refine Submodule.mem_map.mpr ⟨⁅φ.symm s', φ.symm t'⁆₂,
        Submodule.subset_span ⟨φ.symm s', trivial, φ.symm t', trivial, Or.inr rfl⟩, ?_⟩
      change φ ⁅φ.symm s', φ.symm t'⁆₂ = ⁅s', t'⁆₂
      rw [φ.map_bracket₂, φ.apply_symm_apply, φ.apply_symm_apply]

private theorem finrank_commutator_eq_of_equiv {K : Type u} {L : Type v} {L' : Type w} [Field K]
    [AddCommGroup L] [Module K L] [CompatibleLieRing L]
    [AddCommGroup L'] [Module K L'] [CompatibleLieRing L']
    (φ : CompatibleLieEquiv K L L') :
    Module.finrank K (commutator K L ⊤ ⊤) = Module.finrank K (commutator K L' ⊤ ⊤) := by
  have h1 :=
    (Submodule.equivMapOfInjective φ.toLinearEquiv.toLinearMap φ.toLinearEquiv.injective
      (commutator K L ⊤ ⊤)).finrank_eq
  have h2 := (LinearEquiv.ofEq _ _ (commutator_map_of_equiv φ)).finrank_eq
  exact h1.trans h2

private theorem finrank_commutator_ncl4_20 (K : Type u) [Field K] :
    Module.finrank K (commutator K (ncl4_20 K) ⊤ ⊤) = 2 := by
  have hmem : ∀ x : ncl4_20 K, x ∈ commutator K (ncl4_20 K) ⊤ ⊤ ↔ x.val 0 = 0 ∧ x.val 1 = 0 := by
    intro x
    constructor
    · intro hx
      have hle : commutator K (ncl4_20 K) ⊤ ⊤ ≤
          { carrier := {y : ncl4_20 K | y.val 0 = 0 ∧ y.val 1 = 0}
            add_mem' := fun ha hb ↦ ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
            zero_mem' := ⟨rfl, rfl⟩
            smul_mem' := fun r _ ha ↦ ⟨by simp [ha.1], by simp [ha.2]⟩ } := by
        refine Submodule.span_le.mpr ?_
        rintro z ⟨s, -, t, -, rfl | rfl⟩ <;> exact ⟨rfl, rfl⟩
      exact hle hx
    · rintro ⟨h0, h1⟩
      let e₀ : ncl4_20 K := ⟨vec4 1 0 0 0⟩
      let e₁ : ncl4_20 K := ⟨vec4 0 1 0 0⟩
      have hb₁ : (⁅e₀, e₁⁆₁ : ncl4_20 K) = ⟨vec4 0 0 1 0⟩ := by
        ext i; simp only [bracket₁_coord4Param_val]
        fin_cases i <;> simp [e₀, e₁]
      have hb₂ : (⁅e₀, e₁⁆₂ : ncl4_20 K) = ⟨vec4 0 0 0 1⟩ := by
        ext i; simp only [bracket₂_coord4Param_val]
        fin_cases i <;> simp [e₀, e₁]
      have hx : x = x.val 2 • ⁅e₀, e₁⁆₁ + x.val 3 • ⁅e₀, e₁⁆₂ := by
        rw [hb₁, hb₂]
        ext i; fin_cases i
        · simp [h0]
        · simp [h1]
        · simp
        · simp
      rw [hx]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨e₀, trivial, e₁, trivial, Or.inl rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨e₀, trivial, e₁, trivial, Or.inr rfl⟩))
  exact LinearEquiv.finrank_eq
    { toFun := fun x ↦ vec2 (x.1.val 2) (x.1.val 3)
      invFun := fun v ↦ ⟨⟨vec4 0 0 (v 0) (v 1)⟩, (hmem _).mpr ⟨rfl, rfl⟩⟩
      left_inv := fun x ↦ by
        ext i; rcases (hmem x.1).mp x.2 with ⟨h0, h1⟩
        fin_cases i
        · exact h0.symm
        · exact h1.symm
        · rfl
        · rfl
      right_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl } |>.trans (by simp)

private theorem finrank_commutator_coord4_single_le_one (K : Type u) [Field K] (c₁ c₂ : K) :
    Module.finrank K (commutator K
      (CoordCompatibleLie K 4 (mkBilin4Param K c₁ 0 0 0) (mkBilin4Param K c₂ 0 0 0)) ⊤ ⊤) ≤ 1 := by
  let v₀ : CoordCompatibleLie K 4 (mkBilin4Param K c₁ 0 0 0) (mkBilin4Param K c₂ 0 0 0) :=
    ⟨vec4 0 0 1 0⟩
  have hle : commutator K
      (CoordCompatibleLie K 4 (mkBilin4Param K c₁ 0 0 0) (mkBilin4Param K c₂ 0 0 0)) ⊤ ⊤ ≤
      Submodule.span K {v₀} := by
    refine Submodule.span_le.mpr ?_
    rintro z ⟨s, -, t, -, rfl | rfl⟩
    · refine Submodule.mem_span_singleton.mpr ⟨c₁ * (s.val 0 * t.val 1 - s.val 1 * t.val 0), ?_⟩
      ext i
      simp only [bracket₁_coord4Param_val, CoordCompatibleLie.smul_val, Pi.smul_apply, smul_eq_mul]
      fin_cases i <;> simp [v₀]
    · refine Submodule.mem_span_singleton.mpr ⟨c₂ * (s.val 0 * t.val 1 - s.val 1 * t.val 0), ?_⟩
      ext i
      simp only [bracket₂_coord4Param_val, CoordCompatibleLie.smul_val, Pi.smul_apply, smul_eq_mul]
      fin_cases i <;> simp [v₀]
  exact (Submodule.finrank_mono hle).trans (by simpa using finrank_span_le_card ({v₀} : Set _))

private theorem isEmpty_equiv_of_finrank_center_ne {K : Type u} {L : Type v} {L' : Type w}
    [Field K] [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L]
    [AddCommGroup L'] [Module K L'] [CompatibleLieRing L'] [CompatibleLieAlgebra K L']
    (h : Module.finrank K (center K L).toSubmodule ≠
      Module.finrank K (center K L').toSubmodule) :
    IsEmpty (CompatibleLieEquiv K L L') :=
  ⟨fun φ ↦ h (finrank_center_eq_of_equiv φ)⟩

/-- **Section 4.4 (omitted `2`-dimensional central extension of `NCL₂`)**: over any field `K`,
`ncl4_20 K` is a `4`-dimensional nilpotent compatible Lie algebra with `2`-dimensional center and
no central components, and is not isomorphic to any of `ncl4_1 K`, ..., `ncl4_19 K α β`. -/
theorem ncl4_20_omitted_extension_of_ncl2 (K : Type u) [Field K] (α β : K) :
    Module.finrank K (ncl4_20 K) = 4 ∧
      IsNilpotent K (ncl4_20 K) ∧
      Module.finrank K (center K (ncl4_20 K)).toSubmodule = 2 ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_20 K) (ncl4_1 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_20 K) (ncl4_2 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_20 K) (ncl4_3 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_20 K) (ncl4_4 K α)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_20 K) (ncl4_5 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_20 K) (ncl4_6 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_20 K) (ncl4_7 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_20 K) (ncl4_8 K β)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_20 K) (ncl4_9 K β)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_20 K) (ncl4_10 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_20 K) (ncl4_11 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_20 K) (ncl4_12 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_20 K) (ncl4_13 K β)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_20 K) (ncl4_14 K β)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_20 K) (ncl4_15 K)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_20 K) (ncl4_16 K α)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_20 K) (ncl4_17 K α)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_20 K) (ncl4_18 K α β)) ∧
      IsEmpty (CompatibleLieEquiv K (ncl4_20 K) (ncl4_19 K α β)) := by
  have hz20 : Module.finrank K (center K (ncl4_20 K)).toSubmodule = 2 := finrank_center_ncl4_20 K
  have hc20 : Module.finrank K (commutator K (ncl4_20 K) ⊤ ⊤) = 2 := finrank_commutator_ncl4_20 K
  refine ⟨CoordCompatibleLie.finrank_eq _ _ _, ncl4_20_isNilpotent K, hz20,
    isEmpty_equiv_of_finrank_center_ne (by rw [hz20, finrank_center_ncl4_1]; omega),
    ⟨fun φ ↦ by
      have h := finrank_commutator_eq_of_equiv φ
      have hle := finrank_commutator_coord4_single_le_one K 1 0
      rw [← h, hc20] at hle; omega⟩,
    ⟨fun φ ↦ by
      have h := finrank_commutator_eq_of_equiv φ
      have hle := finrank_commutator_coord4_single_le_one K 0 1
      rw [← h, hc20] at hle; omega⟩,
    ⟨fun φ ↦ by
      have h := finrank_commutator_eq_of_equiv φ
      have hle := finrank_commutator_coord4_single_le_one K 1 α
      rw [← h, hc20] at hle; omega⟩,
    isEmpty_equiv_of_finrank_center_ne (by rw [hz20, finrank_center_ncl4_5]; omega),
    isEmpty_equiv_of_finrank_center_ne (by rw [hz20, finrank_center_ncl4_6]; omega),
    isEmpty_equiv_of_finrank_center_ne (by rw [hz20, finrank_center_ncl4_7]; omega),
    isEmpty_equiv_of_finrank_center_ne (by rw [hz20, finrank_center_ncl4_8]; omega),
    isEmpty_equiv_of_finrank_center_ne (by rw [hz20, finrank_center_ncl4_9]; omega),
    isEmpty_equiv_of_finrank_center_ne (by rw [hz20, finrank_center_ncl4_10]; omega),
    isEmpty_equiv_of_finrank_center_ne (by rw [hz20, finrank_center_ncl4_11]; omega),
    isEmpty_equiv_of_finrank_center_ne (by rw [hz20, finrank_center_ncl4_12]; omega),
    isEmpty_equiv_of_finrank_center_ne (by rw [hz20, finrank_center_ncl4_13]; omega),
    isEmpty_equiv_of_finrank_center_ne (by rw [hz20, finrank_center_ncl4_14]; omega),
    isEmpty_equiv_of_finrank_center_ne (by rw [hz20, finrank_center_ncl4_15]; omega),
    isEmpty_equiv_of_finrank_center_ne (by rw [hz20, finrank_center_ncl4_16]; omega),
    isEmpty_equiv_of_finrank_center_ne (by rw [hz20, finrank_center_ncl4_17]; omega),
    isEmpty_equiv_of_finrank_center_ne (by rw [hz20, finrank_center_ncl4_18]; omega),
    isEmpty_equiv_of_finrank_center_ne (by rw [hz20, finrank_center_ncl4_19]; omega)⟩

end OmittedFourDim

section Ncl31Admissibility

universe u

private theorem ncl3_1_isAbelian (K : Type u) [CommRing K] : IsAbelian (ncl3_1 K) :=
  ⟨fun _ _ ↦ by
    ext i
    simp only [bracket₁_coord3Param_val, CoordCompatibleLie.zero_val, Pi.zero_apply]
    fin_cases i <;> simp,
   fun _ _ ↦ by
    ext i
    simp only [bracket₂_coord3Param_val, CoordCompatibleLie.zero_val, Pi.zero_apply]
    fin_cases i <;> simp⟩

private theorem ncl3_1_eq_smul_basis (K : Type u) [Field K] (x : ncl3_1 K) :
    x = x.val 0 • (⟨vec3 1 0 0⟩ : ncl3_1 K) + x.val 1 • (⟨vec3 0 1 0⟩ : ncl3_1 K) +
      x.val 2 • (⟨vec3 0 0 1⟩ : ncl3_1 K) := by
  ext i; fin_cases i <;> simp

private theorem ncl3_1_cocycle_eval₁ (K : Type u) [Field K]
    (ω : CompatibleTwoCocycle K (ncl3_1 K) K) (x y : ncl3_1 K) :
    ω.val₁ x y =
      ω.val₁ ⟨vec3 0 1 0⟩ ⟨vec3 0 0 1⟩ * (x.val 1 * y.val 2 - x.val 2 * y.val 1) +
      ω.val₁ ⟨vec3 1 0 0⟩ ⟨vec3 0 0 1⟩ * (x.val 0 * y.val 2 - x.val 2 * y.val 0) +
      ω.val₁ ⟨vec3 1 0 0⟩ ⟨vec3 0 1 0⟩ * (x.val 0 * y.val 1 - x.val 1 * y.val 0) := by
  have hs01 : ω.val₁ ⟨vec3 0 1 0⟩ ⟨vec3 1 0 0⟩ = -ω.val₁ ⟨vec3 1 0 0⟩ ⟨vec3 0 1 0⟩ :=
    ω.val₁_skew _ _
  have hs02 : ω.val₁ ⟨vec3 0 0 1⟩ ⟨vec3 1 0 0⟩ = -ω.val₁ ⟨vec3 1 0 0⟩ ⟨vec3 0 0 1⟩ :=
    ω.val₁_skew _ _
  have hs12 : ω.val₁ ⟨vec3 0 0 1⟩ ⟨vec3 0 1 0⟩ = -ω.val₁ ⟨vec3 0 1 0⟩ ⟨vec3 0 0 1⟩ :=
    ω.val₁_skew _ _
  rw [ncl3_1_eq_smul_basis K x, ncl3_1_eq_smul_basis K y]
  simp only [CompatibleTwoCocycle.val₁_add_left, CompatibleTwoCocycle.val₁_add_right,
    CompatibleTwoCocycle.val₁_smul_left, CompatibleTwoCocycle.val₁_smul_right,
    CompatibleTwoCocycle.val₁_self, hs01, hs02, hs12,
    CoordCompatibleLie.add_val, CoordCompatibleLie.smul_val, Pi.add_apply, Pi.smul_apply,
    vec3_zero, vec3_one, vec3_two, smul_eq_mul]
  ring

private theorem ncl3_1_cocycle_eval₂ (K : Type u) [Field K]
    (ω : CompatibleTwoCocycle K (ncl3_1 K) K) (x y : ncl3_1 K) :
    ω.val₂ x y =
      ω.val₂ ⟨vec3 0 1 0⟩ ⟨vec3 0 0 1⟩ * (x.val 1 * y.val 2 - x.val 2 * y.val 1) +
      ω.val₂ ⟨vec3 1 0 0⟩ ⟨vec3 0 0 1⟩ * (x.val 0 * y.val 2 - x.val 2 * y.val 0) +
      ω.val₂ ⟨vec3 1 0 0⟩ ⟨vec3 0 1 0⟩ * (x.val 0 * y.val 1 - x.val 1 * y.val 0) := by
  have hs01 : ω.val₂ ⟨vec3 0 1 0⟩ ⟨vec3 1 0 0⟩ = -ω.val₂ ⟨vec3 1 0 0⟩ ⟨vec3 0 1 0⟩ :=
    ω.val₂_skew _ _
  have hs02 : ω.val₂ ⟨vec3 0 0 1⟩ ⟨vec3 1 0 0⟩ = -ω.val₂ ⟨vec3 1 0 0⟩ ⟨vec3 0 0 1⟩ :=
    ω.val₂_skew _ _
  have hs12 : ω.val₂ ⟨vec3 0 0 1⟩ ⟨vec3 0 1 0⟩ = -ω.val₂ ⟨vec3 0 1 0⟩ ⟨vec3 0 0 1⟩ :=
    ω.val₂_skew _ _
  rw [ncl3_1_eq_smul_basis K x, ncl3_1_eq_smul_basis K y]
  simp only [CompatibleTwoCocycle.val₂_add_left, CompatibleTwoCocycle.val₂_add_right,
    CompatibleTwoCocycle.val₂_smul_left, CompatibleTwoCocycle.val₂_smul_right,
    CompatibleTwoCocycle.val₂_self, hs01, hs02, hs12,
    CoordCompatibleLie.add_val, CoordCompatibleLie.smul_val, Pi.add_apply, Pi.smul_apply,
    vec3_zero, vec3_one, vec3_two, smul_eq_mul]
  ring

/-- **Section 4.4 (`NCL₃,₁` admissibility criterion)**: a `2`-cocycle `ω ∈ Z²(NCL₃,₁, K)` is
admissible if and only if the two coordinate vectors of `ω.val₁` and `ω.val₂` in the standard
alternating basis `{Δ₁₂, Δ₀₂, Δ₀₁}` are `K`-linearly independent. -/
theorem ncl3_1_admissible_iff_linearIndependent {K : Type u} [Field K]
    (ω : CompatibleTwoCocycle K (ncl3_1 K) K) :
    ω.IsAdmissible ↔
      LinearIndependent K
        ![vec3 (ω.val₁ ⟨vec3 0 1 0⟩ ⟨vec3 0 0 1⟩) (ω.val₁ ⟨vec3 1 0 0⟩ ⟨vec3 0 0 1⟩)
            (ω.val₁ ⟨vec3 1 0 0⟩ ⟨vec3 0 1 0⟩),
          vec3 (ω.val₂ ⟨vec3 0 1 0⟩ ⟨vec3 0 0 1⟩) (ω.val₂ ⟨vec3 1 0 0⟩ ⟨vec3 0 0 1⟩)
            (ω.val₂ ⟨vec3 1 0 0⟩ ⟨vec3 0 1 0⟩)] := by
  let a₁ := ω.val₁ ⟨vec3 0 1 0⟩ ⟨vec3 0 0 1⟩
  let b₁ := ω.val₁ ⟨vec3 1 0 0⟩ ⟨vec3 0 0 1⟩
  let c₁ := ω.val₁ ⟨vec3 1 0 0⟩ ⟨vec3 0 1 0⟩
  let a₂ := ω.val₂ ⟨vec3 0 1 0⟩ ⟨vec3 0 0 1⟩
  let b₂ := ω.val₂ ⟨vec3 1 0 0⟩ ⟨vec3 0 0 1⟩
  let c₂ := ω.val₂ ⟨vec3 1 0 0⟩ ⟨vec3 0 1 0⟩
  let v₁ : Fin 3 → K := vec3 a₁ b₁ c₁
  let v₂ : Fin 3 → K := vec3 a₂ b₂ c₂
  have hZtop : (center K (ncl3_1 K)).toSubmodule = ⊤ :=
    (isAbelian_iff_center_eq_top K (ncl3_1 K)).mp (ncl3_1_isAbelian K)
  rw [isAdmissible_iff_center_inf_annihilator_eq_bot, hZtop, top_inf_eq,
    Fintype.linearIndependent_iff]
  change ω.annihilator = ⊥ ↔
    ∀ g : Fin 2 → K, ∑ i : Fin 2, g i • (![v₁, v₂] i) = 0 → ∀ i : Fin 2, g i = 0
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hann_iff : ∀ x : ncl3_1 K, x ∈ ω.annihilator ↔
      (c₁ * x.val 1 + b₁ * x.val 2 = 0 ∧ c₁ * x.val 0 - a₁ * x.val 2 = 0 ∧
       b₁ * x.val 0 + a₁ * x.val 1 = 0) ∧
      (c₂ * x.val 1 + b₂ * x.val 2 = 0 ∧ c₂ * x.val 0 - a₂ * x.val 2 = 0 ∧
       b₂ * x.val 0 + a₂ * x.val 1 = 0) := by
    intro x
    rw [CompatibleTwoCocycle.mem_annihilator_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨⟨h10, h11, h12⟩, ⟨h20, h21, h22⟩⟩ ↦ ⟨fun y ↦ ?_, fun y ↦ ?_⟩⟩
    · refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
      · have e := h1 ⟨vec3 1 0 0⟩
        rw [ncl3_1_cocycle_eval₁] at e
        simp only [vec3_zero, vec3_one, vec3_two] at e
        dsimp only [a₁, b₁, c₁]; linear_combination -e
      · have e := h1 ⟨vec3 0 1 0⟩
        rw [ncl3_1_cocycle_eval₁] at e
        simp only [vec3_zero, vec3_one, vec3_two] at e
        dsimp only [a₁, b₁, c₁]; linear_combination e
      · have e := h1 ⟨vec3 0 0 1⟩
        rw [ncl3_1_cocycle_eval₁] at e
        simp only [vec3_zero, vec3_one, vec3_two] at e
        dsimp only [a₁, b₁, c₁]; linear_combination e
      · have e := h2 ⟨vec3 1 0 0⟩
        rw [ncl3_1_cocycle_eval₂] at e
        simp only [vec3_zero, vec3_one, vec3_two] at e
        dsimp only [a₂, b₂, c₂]; linear_combination -e
      · have e := h2 ⟨vec3 0 1 0⟩
        rw [ncl3_1_cocycle_eval₂] at e
        simp only [vec3_zero, vec3_one, vec3_two] at e
        dsimp only [a₂, b₂, c₂]; linear_combination e
      · have e := h2 ⟨vec3 0 0 1⟩
        rw [ncl3_1_cocycle_eval₂] at e
        simp only [vec3_zero, vec3_one, vec3_two] at e
        dsimp only [a₂, b₂, c₂]; linear_combination e
    · rw [ncl3_1_cocycle_eval₁]
      dsimp [a₁, b₁, c₁] at h10 h11 h12 ⊢
      calc
        a₁ * (x.val 1 * y.val 2 - x.val 2 * y.val 1) +
            b₁ * (x.val 0 * y.val 2 - x.val 2 * y.val 0) +
            c₁ * (x.val 0 * y.val 1 - x.val 1 * y.val 0)
          = -(c₁ * x.val 1 + b₁ * x.val 2) * y.val 0 +
              (c₁ * x.val 0 - a₁ * x.val 2) * y.val 1 +
              (b₁ * x.val 0 + a₁ * x.val 1) * y.val 2 := by ring
        _ = 0 := by rw [h10, h11, h12]; ring
    · rw [ncl3_1_cocycle_eval₂]
      dsimp [a₂, b₂, c₂] at h20 h21 h22 ⊢
      calc
        a₂ * (x.val 1 * y.val 2 - x.val 2 * y.val 1) +
            b₂ * (x.val 0 * y.val 2 - x.val 2 * y.val 0) +
            c₂ * (x.val 0 * y.val 1 - x.val 1 * y.val 0)
          = -(c₂ * x.val 1 + b₂ * x.val 2) * y.val 0 +
              (c₂ * x.val 0 - a₂ * x.val 2) * y.val 1 +
              (b₂ * x.val 0 + a₂ * x.val 1) * y.val 2 := by ring
        _ = 0 := by rw [h20, h21, h22]; ring
  constructor
  · intro hann g hg
    have hg0 : g 0 * a₁ + g 1 * a₂ = 0 := by simpa [v₁, v₂] using congr_fun hg 0
    have hg1 : g 0 * b₁ + g 1 * b₂ = 0 := by simpa [v₁, v₂] using congr_fun hg 1
    have hg2 : g 0 * c₁ + g 1 * c₂ = 0 := by simpa [v₁, v₂] using congr_fun hg 2
    by_cases h1 : g 1 = 0
    · have ha0 : g 0 * a₁ = 0 := by simpa [h1] using hg0
      have hb0 : g 0 * b₁ = 0 := by simpa [h1] using hg1
      have hc0 : g 0 * c₁ = 0 := by simpa [h1] using hg2
      by_cases h0 : g 0 = 0
      · intro i; fin_cases i <;> assumption
      · exfalso
        have ha₁ : a₁ = 0 := (mul_eq_zero.mp ha0).resolve_left h0
        have hb₁ : b₁ = 0 := (mul_eq_zero.mp hb0).resolve_left h0
        have hc₁ : c₁ = 0 := (mul_eq_zero.mp hc0).resolve_left h0
        let x : ncl3_1 K := ⟨vec3 a₂ (-b₂) c₂⟩
        have hxmem : x ∈ ω.annihilator := (hann_iff x).mpr
          ⟨⟨by simp [x, hb₁, hc₁], by simp [x, ha₁, hc₁], by simp [x, ha₁, hb₁]⟩,
           ⟨by simp [x]; ring, by simp [x]; ring, by simp [x]; ring⟩⟩
        rw [hann, Submodule.mem_bot] at hxmem
        have ha₂ : a₂ = 0 := congr_arg (fun z ↦ z.val 0) hxmem
        have hb₂ : b₂ = 0 := neg_eq_zero.mp (congr_arg (fun z ↦ z.val 1) hxmem)
        have hc₂ : c₂ = 0 := congr_arg (fun z ↦ z.val 2) hxmem
        let e₀ : ncl3_1 K := ⟨vec3 1 0 0⟩
        have he₀ : e₀ ∈ ω.annihilator := (hann_iff e₀).mpr
          ⟨⟨by simp [e₀], by simp [e₀, hc₁], by simp [e₀, hb₁]⟩,
           ⟨by simp [e₀], by simp [e₀, hc₂], by simp [e₀, hb₂]⟩⟩
        rw [hann, Submodule.mem_bot] at he₀
        exact one_ne_zero (congr_arg (fun z ↦ z.val 0) he₀)
    · exfalso
      have ha₂ : a₂ = -(g 0 / g 1) * a₁ := by
        rw [neg_mul, eq_neg_iff_add_eq_zero]
        have : g 1 * (a₂ + (g 0 / g 1) * a₁) = g 0 * a₁ + g 1 * a₂ := by
          field_simp [h1]; ring
        exact (mul_eq_zero.mp (this.trans hg0)).resolve_left h1
      have hb₂ : b₂ = -(g 0 / g 1) * b₁ := by
        rw [neg_mul, eq_neg_iff_add_eq_zero]
        have : g 1 * (b₂ + (g 0 / g 1) * b₁) = g 0 * b₁ + g 1 * b₂ := by
          field_simp [h1]; ring
        exact (mul_eq_zero.mp (this.trans hg1)).resolve_left h1
      have hc₂ : c₂ = -(g 0 / g 1) * c₁ := by
        rw [neg_mul, eq_neg_iff_add_eq_zero]
        have : g 1 * (c₂ + (g 0 / g 1) * c₁) = g 0 * c₁ + g 1 * c₂ := by
          field_simp [h1]; ring
        exact (mul_eq_zero.mp (this.trans hg2)).resolve_left h1
      let x : ncl3_1 K := ⟨vec3 a₁ (-b₁) c₁⟩
      have hxmem : x ∈ ω.annihilator := (hann_iff x).mpr
        ⟨⟨by simp [x]; ring, by simp [x]; ring, by simp [x]; ring⟩,
         ⟨by simp [x, hb₂, hc₂]; ring, by simp [x, ha₂, hc₂]; ring,
          by simp [x, ha₂, hb₂]; ring⟩⟩
      rw [hann, Submodule.mem_bot] at hxmem
      have ha₁ : a₁ = 0 := congr_arg (fun z ↦ z.val 0) hxmem
      have hb₁ : b₁ = 0 := neg_eq_zero.mp (congr_arg (fun z ↦ z.val 1) hxmem)
      have hc₁ : c₁ = 0 := congr_arg (fun z ↦ z.val 2) hxmem
      let e₀ : ncl3_1 K := ⟨vec3 1 0 0⟩
      have he₀ : e₀ ∈ ω.annihilator := (hann_iff e₀).mpr
        ⟨⟨by simp [e₀], by simp [e₀, hc₁], by simp [e₀, hb₁]⟩,
         ⟨by simp [e₀], by simp [e₀, ha₂, hc₂, hc₁], by simp [e₀, ha₂, hb₂, hb₁]⟩⟩
      rw [hann, Submodule.mem_bot] at he₀
      exact one_ne_zero (congr_arg (fun z ↦ z.val 0) he₀)
  · intro hli
    have hv₁_ne : v₁ ≠ 0 := by
      intro hv0
      have h0 : (1 : K) = 0 := by
        simpa using hli ![1, 0] (by simp [hv0]) 0
      exact one_ne_zero h0
    rw [eq_bot_iff]
    intro x hx
    rcases (hann_iff x).mp hx with ⟨⟨h10, h11, h12⟩, ⟨h20, h21, h22⟩⟩
    rw [Submodule.mem_bot]
    have hx0 : x.val 0 = 0 := by
      by_contra hx0
      have hc₁ : c₁ = a₁ * (x.val 2 / x.val 0) := by
        have : x.val 0 * (c₁ - a₁ * (x.val 2 / x.val 0)) = c₁ * x.val 0 - a₁ * x.val 2 := by
          field_simp [hx0]
        exact sub_eq_zero.mp ((mul_eq_zero.mp (this.trans h11)).resolve_left hx0)
      have hb₁ : b₁ = -a₁ * (x.val 1 / x.val 0) := by
        have : x.val 0 * (b₁ - -a₁ * (x.val 1 / x.val 0)) = b₁ * x.val 0 + a₁ * x.val 1 := by
          field_simp [hx0]; ring
        exact sub_eq_zero.mp ((mul_eq_zero.mp (this.trans h12)).resolve_left hx0)
      have hc₂ : c₂ = a₂ * (x.val 2 / x.val 0) := by
        have : x.val 0 * (c₂ - a₂ * (x.val 2 / x.val 0)) = c₂ * x.val 0 - a₂ * x.val 2 := by
          field_simp [hx0]
        exact sub_eq_zero.mp ((mul_eq_zero.mp (this.trans h21)).resolve_left hx0)
      have hb₂ : b₂ = -a₂ * (x.val 1 / x.val 0) := by
        have : x.val 0 * (b₂ - -a₂ * (x.val 1 / x.val 0)) = b₂ * x.val 0 + a₂ * x.val 1 := by
          field_simp [hx0]; ring
        exact sub_eq_zero.mp ((mul_eq_zero.mp (this.trans h22)).resolve_left hx0)
      have hcomb : a₂ • v₁ + (-a₁) • v₂ = 0 := by
        ext i; fin_cases i
        · simp [v₁, v₂]; ring
        · simp [v₁, v₂, hb₁, hb₂]; ring
        · simp [v₁, v₂, hc₁, hc₂]; ring
      have ha₂0 : a₂ = 0 := by simpa using hli ![a₂, -a₁] hcomb 0
      have ha₁0 : a₁ = 0 := neg_eq_zero.mp (by simpa using hli ![a₂, -a₁] hcomb 1)
      apply hv₁_ne
      ext i; fin_cases i <;> simp [v₁, ha₁0, hb₁, hc₁]
    have hx1 : x.val 1 = 0 := by
      by_contra hx1
      have hc₁ : c₁ = -b₁ * (x.val 2 / x.val 1) := by
        have : x.val 1 * (c₁ - -b₁ * (x.val 2 / x.val 1)) = c₁ * x.val 1 + b₁ * x.val 2 := by
          field_simp [hx1]; ring
        exact sub_eq_zero.mp ((mul_eq_zero.mp (this.trans h10)).resolve_left hx1)
      have ha₁ : a₁ = -b₁ * (x.val 0 / x.val 1) := by
        have : x.val 1 * (a₁ - -b₁ * (x.val 0 / x.val 1)) = b₁ * x.val 0 + a₁ * x.val 1 := by
          field_simp [hx1]; ring
        exact sub_eq_zero.mp ((mul_eq_zero.mp (this.trans h12)).resolve_left hx1)
      have hc₂ : c₂ = -b₂ * (x.val 2 / x.val 1) := by
        have : x.val 1 * (c₂ - -b₂ * (x.val 2 / x.val 1)) = c₂ * x.val 1 + b₂ * x.val 2 := by
          field_simp [hx1]; ring
        exact sub_eq_zero.mp ((mul_eq_zero.mp (this.trans h20)).resolve_left hx1)
      have ha₂ : a₂ = -b₂ * (x.val 0 / x.val 1) := by
        have : x.val 1 * (a₂ - -b₂ * (x.val 0 / x.val 1)) = b₂ * x.val 0 + a₂ * x.val 1 := by
          field_simp [hx1]; ring
        exact sub_eq_zero.mp ((mul_eq_zero.mp (this.trans h22)).resolve_left hx1)
      have hcomb : b₂ • v₁ + (-b₁) • v₂ = 0 := by
        ext i; fin_cases i
        · simp [v₁, v₂, ha₁, ha₂]; ring
        · simp [v₁, v₂]; ring
        · simp [v₁, v₂, hc₁, hc₂]; ring
      have hb₂0 : b₂ = 0 := by simpa using hli ![b₂, -b₁] hcomb 0
      have hb₁0 : b₁ = 0 := neg_eq_zero.mp (by simpa using hli ![b₂, -b₁] hcomb 1)
      apply hv₁_ne
      ext i; fin_cases i <;> simp [v₁, ha₁, hb₁0, hc₁]
    have hx2 : x.val 2 = 0 := by
      by_contra hx2
      have hb₁ : b₁ = -c₁ * (x.val 1 / x.val 2) := by
        have : x.val 2 * (b₁ - -c₁ * (x.val 1 / x.val 2)) = c₁ * x.val 1 + b₁ * x.val 2 := by
          field_simp [hx2]; ring
        exact sub_eq_zero.mp ((mul_eq_zero.mp (this.trans h10)).resolve_left hx2)
      have ha₁ : a₁ = c₁ * (x.val 0 / x.val 2) := by
        have : x.val 2 * (a₁ - c₁ * (x.val 0 / x.val 2)) = -(c₁ * x.val 0 - a₁ * x.val 2) := by
          field_simp [hx2]; ring
        exact sub_eq_zero.mp ((mul_eq_zero.mp (this.trans (neg_eq_zero.mpr h11))).resolve_left hx2)
      have hb₂ : b₂ = -c₂ * (x.val 1 / x.val 2) := by
        have : x.val 2 * (b₂ - -c₂ * (x.val 1 / x.val 2)) = c₂ * x.val 1 + b₂ * x.val 2 := by
          field_simp [hx2]; ring
        exact sub_eq_zero.mp ((mul_eq_zero.mp (this.trans h20)).resolve_left hx2)
      have ha₂ : a₂ = c₂ * (x.val 0 / x.val 2) := by
        have : x.val 2 * (a₂ - c₂ * (x.val 0 / x.val 2)) = -(c₂ * x.val 0 - a₂ * x.val 2) := by
          field_simp [hx2]; ring
        exact sub_eq_zero.mp ((mul_eq_zero.mp (this.trans (neg_eq_zero.mpr h21))).resolve_left hx2)
      have hcomb : c₂ • v₁ + (-c₁) • v₂ = 0 := by
        ext i; fin_cases i
        · simp [v₁, v₂, ha₁, ha₂]; ring
        · simp [v₁, v₂, hb₁, hb₂]; ring
        · simp [v₁, v₂]; ring
      have hc₂0 : c₂ = 0 := by simpa using hli ![c₂, -c₁] hcomb 0
      have hc₁0 : c₁ = 0 := neg_eq_zero.mp (by simpa using hli ![c₂, -c₁] hcomb 1)
      apply hv₁_ne
      ext i; fin_cases i <;> simp [v₁, ha₁, hb₁, hc₁0]
    ext i; fin_cases i
    · exact hx0
    · exact hx1
    · exact hx2

private def delta12Ncl31Bilin (K : Type u) [CommRing K] (c : K) :
    ncl3_1 K →ₗ[K] ncl3_1 K →ₗ[K] K where
  toFun x :=
    { toFun := fun y ↦ c * (x.val 1 * y.val 2 - x.val 2 * y.val 1)
      map_add' := fun _ _ ↦ by simp; ring
      map_smul' := fun _ _ ↦ by simp; ring }
  map_add' _ _ := by ext y; simp; ring
  map_smul' _ _ := by ext y; simp; ring

private def cocycleNcl31Scalar (K : Type u) [Field K] (c : K) :
    CompatibleTwoCocycle K (ncl3_1 K) K :=
  CompatibleTwoCocycle.ofBilin (delta12Ncl31Bilin K 1) (delta12Ncl31Bilin K c)
    (fun x ↦ by simp only [LinearMap.coe_mk, AddHom.coe_mk, delta12Ncl31Bilin]; ring)
    (fun x ↦ by simp only [LinearMap.coe_mk, AddHom.coe_mk, delta12Ncl31Bilin]; ring)
    (fun x y z ↦ by
      rw [(ncl3_1_isAbelian K).1 x y, (ncl3_1_isAbelian K).1 z x, (ncl3_1_isAbelian K).1 y z]
      simp)
    (fun x y z ↦ by
      rw [(ncl3_1_isAbelian K).2 x y, (ncl3_1_isAbelian K).2 z x, (ncl3_1_isAbelian K).2 y z]
      simp)
    (fun x y z ↦ by
      rw [(ncl3_1_isAbelian K).2 x y, (ncl3_1_isAbelian K).2 z x, (ncl3_1_isAbelian K).2 y z,
        (ncl3_1_isAbelian K).1 x y, (ncl3_1_isAbelian K).1 z x, (ncl3_1_isAbelian K).1 y z]
      simp)

/-- **Section 4.4 (counterexample over any field with `c ≠ 0, 1`)**: `ω = (Δ₁₂, c • Δ₁₂)` on
`NCL₃,₁` has nonzero and distinct component alternating bilinear maps (`ω.val₁ ≠ 0`, `ω.val₂ ≠ 0`,
`ω.val₁ ≠ ω.val₂`), yet `¬ ω.IsAdmissible` because `⟨vec3 1 0 0⟩ ∈ Z(NCL₃,₁) ∩ ann(ω)`. -/
theorem ncl3_1_admissible_distinct_not_sufficient_of_ne
    {K : Type u} [Field K] {c : K} (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    ∃ ω : CompatibleTwoCocycle K (ncl3_1 K) K,
      ω.val₁ ≠ 0 ∧ ω.val₂ ≠ 0 ∧ ω.val₁ ≠ ω.val₂ ∧ ¬ ω.IsAdmissible := by
  let ω := cocycleNcl31Scalar K c
  let e₀ : ncl3_1 K := ⟨vec3 1 0 0⟩
  let e₁ : ncl3_1 K := ⟨vec3 0 1 0⟩
  let e₂ : ncl3_1 K := ⟨vec3 0 0 1⟩
  refine ⟨ω, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hev : ω.val₁ e₁ e₂ = 0 := by rw [h0]; simp
    simp only [ω, cocycleNcl31Scalar, CompatibleTwoCocycle.ofBilin_val₁, delta12Ncl31Bilin,
      LinearMap.coe_mk, AddHom.coe_mk, e₁, e₂, vec3_one, vec3_two] at hev
    exact one_ne_zero (by linear_combination hev)
  · intro h0
    have hev : ω.val₂ e₁ e₂ = 0 := by rw [h0]; simp
    simp only [ω, cocycleNcl31Scalar, CompatibleTwoCocycle.ofBilin_val₂, delta12Ncl31Bilin,
      LinearMap.coe_mk, AddHom.coe_mk, e₁, e₂, vec3_one, vec3_two] at hev
    exact hc0 (by linear_combination hev)
  · intro heq
    have hev : ω.val₁ e₁ e₂ = ω.val₂ e₁ e₂ := by rw [heq]
    simp only [ω, cocycleNcl31Scalar, CompatibleTwoCocycle.ofBilin_val₁,
      CompatibleTwoCocycle.ofBilin_val₂, delta12Ncl31Bilin, LinearMap.coe_mk, AddHom.coe_mk,
      e₁, e₂, vec3_one, vec3_two] at hev
    exact hc1 (by linear_combination -hev)
  · intro hadm
    have hZtop : (center K (ncl3_1 K)).toSubmodule = ⊤ :=
      (isAbelian_iff_center_eq_top K (ncl3_1 K)).mp (ncl3_1_isAbelian K)
    have he₀Z : e₀ ∈ (center K (ncl3_1 K)).toSubmodule := by rw [hZtop]; trivial
    have he₀ann : e₀ ∈ ω.annihilator :=
      (CompatibleTwoCocycle.mem_annihilator_iff ω).mpr
        ⟨fun y ↦ by simp [ω, cocycleNcl31Scalar, delta12Ncl31Bilin, e₀],
         fun y ↦ by simp [ω, cocycleNcl31Scalar, delta12Ncl31Bilin, e₀]⟩
    have he₀bot : e₀ ∈ (center K (ncl3_1 K)).toSubmodule ⊓ ω.annihilator := ⟨he₀Z, he₀ann⟩
    rw [(isAdmissible_iff_center_inf_annihilator_eq_bot ω).mp hadm, Submodule.mem_bot] at he₀bot
    exact one_ne_zero (congr_arg (fun z ↦ z.val 0) he₀bot)

/-- **Section 4.4 (counterexample over `ℚ`)**: `ω = (Δ₁₂, 2 • Δ₁₂)` on `NCL₃,₁` over `ℚ` has
nonzero and distinct component alternating bilinear maps (`ω.val₁ ≠ 0`, `ω.val₂ ≠ 0`,
`ω.val₁ ≠ ω.val₂`), yet `¬ ω.IsAdmissible`. -/
theorem ncl3_1_admissible_distinct_not_sufficient :
    ∃ ω : CompatibleTwoCocycle ℚ (ncl3_1 ℚ) ℚ,
      ω.val₁ ≠ 0 ∧ ω.val₂ ≠ 0 ∧ ω.val₁ ≠ ω.val₂ ∧ ¬ ω.IsAdmissible :=
  ncl3_1_admissible_distinct_not_sufficient_of_ne
    (by norm_num : (2 : ℚ) ≠ 0) (by norm_num : (2 : ℚ) ≠ 1)

end Ncl31Admissibility

end Papers.arxiv_2406_04036
