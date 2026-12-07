module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kieran Calvert, Karmen Grizelj, Andrey
   Krutov, Pavle Pandžić, "Clifford algebras and Littlewood-Richardson coefficients",
   arXiv:2411.11663 (v1), https://arxiv.org/abs/2411.11663v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11663.EqualRankSpinKostant
public import TauCeti.Algebra.Lie.HighestWeight.CentralCharacter.Isomorphism
public import TauCeti.Algebra.Lie.HighestWeight.CentralCharacter.Linear
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basic

import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
import TauCeti.Algebra.Lie.Submodule.DirectSum
import TauCeti.Algebra.Lie.UniversalEnveloping.Abelian
import TauCeti.Algebra.Lie.Schur
import TauCeti.Algebra.Lie.UniversalEnveloping.Functoriality
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Functoriality
import TauCeti.Algebra.Lie.UniversalEnveloping.Prod
import TauCeti.LinearAlgebra.SymmetricAlgebra.Basic
import TauCeti.LinearAlgebra.SymmetricAlgebra.Evaluation
import TauCeti.LinearAlgebra.SymmetricAlgebra.Functoriality

/-!
# Schur's Lemma and Reductive Harish-Chandra Isomorphism for Equal-Rank Pairs

This module proves, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), the
Schur isomorphism and reductive Harish-Chandra isomorphism for an arbitrary equal-rank complex
reductive symmetric pair `P : EqualRankSymmetricPair 𝔤`:

- **Schur's lemma** (`equalRankSpinProj`, `equalRankEndSpinEquivPi`,
  `equalRankCliffordInvariantsEquivPi`, `finrank_equalRankCliffordInvariants`):
  `Cl(P.𝔭)^P.𝔨 ≃ₐ[ℂ] End_{P.𝔨}(P.SpinModule) ≃ₐ[ℂ] (P.W1 → ℂ)`.
- **Harish-Chandra isomorphism for reductive `P.𝔨`** (`equalRankHarishChandra`,
  `equalRankHarishChandra_symm_mem_pbwFiltration`):
  `Z(U(P.𝔨)) ≃ₐ[ℂ] S(P.𝔱In𝔨)^{W_𝔨}`, sending polynomials of word degree `≤ d` into
  `pbwFiltration ℂ P.𝔨 d`.
-/

public section

namespace Papers.arxiv_2411_11663

open LieAlgebra LieModule Module CliffordAlgebra
open scoped DirectSum TensorProduct

namespace EqualRankSymmetricPair

section Schur

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
  [HasCentralRadical ℂ 𝔤] (P : EqualRankSymmetricPair 𝔤)

private noncomputable def spinLieEndLinearEquivHom :
    P.equalRankSpinLieEnd ≃ₗ[ℂ] (P.SpinModule →ₗ⁅ℂ,P.𝔨⁆ P.SpinModule) where
  toFun f :=
    { toLinearMap := f.1
      map_lie' := fun {X v} ↦ (P.mem_equalRankSpinLieEnd_iff).mp f.2 X v }
  invFun f := ⟨f.toLinearMap,
    (P.mem_equalRankSpinLieEnd_iff).mpr fun X v ↦ f.map_lie (x := X) (m := v)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem coe_spinLieEndLinearEquivHom_symm_apply
    (f : P.SpinModule →ₗ⁅ℂ,P.𝔨⁆ P.SpinModule) (x : P.SpinModule) :
    ((P.spinLieEndLinearEquivHom.symm f : P.equalRankSpinLieEnd) :
      Module.End ℂ P.SpinModule) x = f x := rfl

/-- Orthogonal `P.𝔨`-equivariant projection `π_σ ∈ End_𝔨(S)` onto `P.spinComponent σ`. -/
noncomputable def equalRankSpinProj (σ : P.W1) : P.equalRankSpinLieEnd :=
  let _ := Classical.decEq P.W1
  P.spinLieEndLinearEquivHom.symm
    (P.isInternal_spinComponent.lieModuleProjection
      (N := fun τ : P.W1 ↦ P.spinComponent τ.1) σ)

private theorem coe_equalRankSpinProj_apply (σ : P.W1) (x : P.SpinModule) :
    let _ := Classical.decEq P.W1
    (P.equalRankSpinProj σ : Module.End ℂ P.SpinModule) x =
      P.isInternal_spinComponent.lieModuleProjection
        (N := fun τ : P.W1 ↦ P.spinComponent τ.1) σ x := rfl

/-- `P.equalRankSpinProj σ` acts as the identity on `P.spinComponent σ.1`. -/
@[simp] theorem coe_equalRankSpinProj_apply_of_mem (σ : P.W1) {x : P.SpinModule}
    (hx : x ∈ P.spinComponent σ.1) :
    (P.equalRankSpinProj σ : Module.End ℂ P.SpinModule) x = x := by
  let _ := Classical.decEq P.W1
  rw [coe_equalRankSpinProj_apply]
  exact P.isInternal_spinComponent.lieModuleProjection_apply_of_mem
    (N := fun τ : P.W1 ↦ P.spinComponent τ.1) σ hx

/-- `P.equalRankSpinProj σ` annihilates `P.spinComponent τ.1` for `τ ≠ σ`. -/
theorem coe_equalRankSpinProj_apply_of_mem_of_ne {σ τ : P.W1} (h : τ ≠ σ)
    {x : P.SpinModule} (hx : x ∈ P.spinComponent τ.1) :
    (P.equalRankSpinProj σ : Module.End ℂ P.SpinModule) x = 0 := by
  let _ := Classical.decEq P.W1
  rw [coe_equalRankSpinProj_apply]
  exact P.isInternal_spinComponent.lieModuleProjection_apply_of_ne
    (N := fun u : P.W1 ↦ P.spinComponent u.1) h ⟨x, hx⟩

/-- Range of `P.equalRankSpinProj σ` is `P.spinComponent σ.1`. -/
theorem range_coe_equalRankSpinProj (σ : P.W1) :
    LinearMap.range (P.equalRankSpinProj σ : Module.End ℂ P.SpinModule) =
      (P.spinComponent σ.1).toSubmodule := by
  let _ := Classical.decEq P.W1
  have hr := P.isInternal_spinComponent.lieModuleProjection_range
    (N := fun τ : P.W1 ↦ P.spinComponent τ.1) σ
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    change (P.equalRankSpinProj σ : Module.End ℂ P.SpinModule) x ∈
      (P.spinComponent σ.1).toSubmodule
    rw [coe_equalRankSpinProj_apply]
    have hmem : P.isInternal_spinComponent.lieModuleProjection
        (N := fun τ : P.W1 ↦ P.spinComponent τ.1) σ x ∈
        (P.isInternal_spinComponent.lieModuleProjection
          (N := fun τ : P.W1 ↦ P.spinComponent τ.1) σ).range := ⟨x, rfl⟩
    rwa [hr] at hmem
  · intro x hx; exact ⟨x, P.coe_equalRankSpinProj_apply_of_mem σ hx⟩

/-- Idempotence `π_σ * π_σ = π_σ` inside `P.equalRankSpinLieEnd`. -/
@[simp] theorem equalRankSpinProj_mul_self (σ : P.W1) :
    P.equalRankSpinProj σ * P.equalRankSpinProj σ = P.equalRankSpinProj σ := by
  let _ := Classical.decEq P.W1
  apply Subtype.ext; apply LinearMap.ext; intro x
  change (P.equalRankSpinProj σ : Module.End ℂ P.SpinModule)
      ((P.equalRankSpinProj σ : Module.End ℂ P.SpinModule) x) =
    (P.equalRankSpinProj σ : Module.End ℂ P.SpinModule) x
  simp_rw [coe_equalRankSpinProj_apply]
  exact P.isInternal_spinComponent.lieModuleProjection_apply_apply
    (N := fun τ : P.W1 ↦ P.spinComponent τ.1) σ x

/-- Orthogonality `π_σ * π_τ = 0` for `σ ≠ τ`. -/
@[simp] theorem equalRankSpinProj_mul_of_ne {σ τ : P.W1} (h : σ ≠ τ) :
    P.equalRankSpinProj σ * P.equalRankSpinProj τ = 0 := by
  apply Subtype.ext; apply LinearMap.ext; intro x
  change (P.equalRankSpinProj σ : Module.End ℂ P.SpinModule)
    ((P.equalRankSpinProj τ : Module.End ℂ P.SpinModule) x) = 0
  refine P.coe_equalRankSpinProj_apply_of_mem_of_ne h.symm ?_
  change (P.equalRankSpinProj τ : Module.End ℂ P.SpinModule) x ∈
    (P.spinComponent τ.1).toSubmodule
  rw [← P.range_coe_equalRankSpinProj τ]
  exact LinearMap.mem_range_self _ x

/-- Completeness `∑ σ : P.W1, π_σ = 1` inside `P.equalRankSpinLieEnd`. -/
theorem sum_equalRankSpinProj :
    (∑ σ : P.W1, P.equalRankSpinProj σ) = 1 := by
  let _ := Classical.decEq P.W1
  apply Subtype.ext; apply LinearMap.ext; intro x
  have hsum : (↑(∑ σ : P.W1, P.equalRankSpinProj σ) :
      Module.End ℂ P.SpinModule) x =
      ∑ σ : P.W1, (P.equalRankSpinProj σ : Module.End ℂ P.SpinModule) x := by
    rw [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
  rw [hsum, Subalgebra.coe_one, one_apply_eq_self]
  simp_rw [coe_equalRankSpinProj_apply]
  exact P.isInternal_spinComponent.sum_lieModuleProjection_apply
    (N := fun τ : P.W1 ↦ P.spinComponent τ.1) x

private theorem equalRankSpinLieEnd_apply_mem_spinComponent
    (f : P.equalRankSpinLieEnd) (σ : P.W1) :
    ∃ c : ℂ, ∀ x ∈ P.spinComponent σ.1,
      (f : Module.End ℂ P.SpinModule) x = c • x := by
  let _ := P.isIrreducible_spinComponent σ.2
  let fHom : P.SpinModule →ₗ⁅ℂ,P.𝔨⁆ P.SpinModule := P.spinLieEndLinearEquivHom f
  have hsub : ∀ x ∈ P.spinComponent σ.1,
      (f : Module.End ℂ P.SpinModule) x ∈ P.spinComponent σ.1 := by
    intro x hx
    have hsum : ∑ τ : P.W1, (P.equalRankSpinProj τ : Module.End ℂ P.SpinModule)
        ((f : Module.End ℂ P.SpinModule) x) = (f : Module.End ℂ P.SpinModule) x := by
      have hs := congrArg (fun (e : P.equalRankSpinLieEnd) ↦
        (e : Module.End ℂ P.SpinModule) ((f : Module.End ℂ P.SpinModule) x))
        P.sum_equalRankSpinProj
      simpa [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply] using hs
    rw [← hsum, Finset.sum_eq_single σ]
    · change (P.equalRankSpinProj σ : Module.End ℂ P.SpinModule)
          ((f : Module.End ℂ P.SpinModule) x) ∈ (P.spinComponent σ.1).toSubmodule
      rw [← P.range_coe_equalRankSpinProj σ]
      exact LinearMap.mem_range_self _ _
    · intro τ _ hτ
      let πτHom : P.SpinModule →ₗ⁅ℂ,P.𝔨⁆ P.SpinModule :=
        P.spinLieEndLinearEquivHom (P.equalRankSpinProj τ)
      have hmem_range : ∀ z : P.SpinModule, πτHom (fHom z) ∈ P.spinComponent τ.1 := fun z ↦ by
        change (P.equalRankSpinProj τ : Module.End ℂ P.SpinModule) (fHom z) ∈
          (P.spinComponent τ.1).toSubmodule
        rw [← P.range_coe_equalRankSpinProj τ]
        exact LinearMap.mem_range_self _ _
      let g : P.spinComponent σ.1 →ₗ⁅ℂ,P.𝔨⁆ P.spinComponent τ.1 :=
        (πτHom.comp (fHom.comp (P.spinComponent σ.1).incl)).codRestrict
          (P.spinComponent τ.1) fun z ↦ hmem_range z.1
      let _ := P.isIrreducible_spinComponent τ.2
      have hne : σ.1 ≠ τ.1 := fun h ↦ hτ (Subtype.ext h).symm
      have hg0 := TauCeti.LieModule.eq_zero_of_isEmpty_lieModuleEquiv
        (P.isEmpty_lieModuleEquiv_spinComponent_of_ne σ.2 τ.2 hne) g
      exact congrArg Subtype.val (congrArg (fun h ↦ h ⟨x, hx⟩) hg0)
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  let f_σ : P.spinComponent σ.1 →ₗ⁅ℂ,P.𝔨⁆ P.spinComponent σ.1 :=
    (fHom.comp (P.spinComponent σ.1).incl).codRestrict (P.spinComponent σ.1) fun z ↦ hsub z.1 z.2
  obtain ⟨c, hc⟩ := TauCeti.exists_forall_apply_eq_smul ℂ P.𝔨 (P.spinComponent σ.1) f_σ
  exact ⟨c, fun x hx ↦ congrArg Subtype.val (hc ⟨x, hx⟩)⟩

private noncomputable def scalarOfSpinEnd (f : P.equalRankSpinLieEnd) (σ : P.W1) : ℂ :=
  (P.equalRankSpinLieEnd_apply_mem_spinComponent f σ).choose

private lemma scalarOfSpinEnd_spec (f : P.equalRankSpinLieEnd) (σ : P.W1)
    {x : P.SpinModule} (hx : x ∈ P.spinComponent σ.1) :
    (f : Module.End ℂ P.SpinModule) x = P.scalarOfSpinEnd f σ • x :=
  (P.equalRankSpinLieEnd_apply_mem_spinComponent f σ).choose_spec x hx

private lemma scalarOfSpinEnd_eq (f : P.equalRankSpinLieEnd) (σ : P.W1) (c : ℂ)
    (h : (f : Module.End ℂ P.SpinModule) (P.spinHighestWeightVector σ.1) =
      c • P.spinHighestWeightVector σ.1) :
    P.scalarOfSpinEnd f σ = c :=
  smul_left_injective ℂ (P.spinHighestWeightVector_ne_zero σ.1)
    ((P.scalarOfSpinEnd_spec f σ (P.spinHighestWeightVector_mem_spinComponent σ.1)).symm.trans h)

private lemma coe_sum_smul_equalRankSpinProj_apply (c : P.W1 → ℂ) (τ : P.W1) :
    (↑(∑ σ : P.W1, c σ • P.equalRankSpinProj σ) :
      Module.End ℂ P.SpinModule) (P.spinHighestWeightVector τ.1) =
      c τ • P.spinHighestWeightVector τ.1 := by
  have hsum : (↑(∑ σ : P.W1, c σ • P.equalRankSpinProj σ) :
      Module.End ℂ P.SpinModule) (P.spinHighestWeightVector τ.1) =
      ∑ σ : P.W1, c σ • (P.equalRankSpinProj σ : Module.End ℂ P.SpinModule)
        (P.spinHighestWeightVector τ.1) := by
    rw [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by
      rw [Subalgebra.coe_smul, LinearMap.smul_apply]
  rw [hsum, Finset.sum_eq_single τ]
  · rw [P.coe_equalRankSpinProj_apply_of_mem τ (P.spinHighestWeightVector_mem_spinComponent τ.1)]
  · intro σ _ hσ
    rw [P.coe_equalRankSpinProj_apply_of_mem_of_ne hσ.symm
      (P.spinHighestWeightVector_mem_spinComponent τ.1), smul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private noncomputable def equalRankEndSpinAlgHom :
    P.equalRankSpinLieEnd →ₐ[ℂ] (P.W1 → ℂ) where
  toFun := P.scalarOfSpinEnd
  map_one' := funext fun σ ↦ P.scalarOfSpinEnd_eq 1 σ 1 (by simp)
  map_mul' f g := funext fun σ ↦
    P.scalarOfSpinEnd_eq (f * g) σ (P.scalarOfSpinEnd f σ * P.scalarOfSpinEnd g σ) <| by
      rw [Subalgebra.coe_mul, mul_apply_eq_comp,
        P.scalarOfSpinEnd_spec g σ (P.spinHighestWeightVector_mem_spinComponent σ.1),
        map_smul,
        P.scalarOfSpinEnd_spec f σ (P.spinHighestWeightVector_mem_spinComponent σ.1),
        mul_comm, smul_smul]
  map_zero' := funext fun σ ↦ P.scalarOfSpinEnd_eq 0 σ 0 (by simp)
  map_add' f g := funext fun σ ↦
    P.scalarOfSpinEnd_eq (f + g) σ (P.scalarOfSpinEnd f σ + P.scalarOfSpinEnd g σ) <| by
      rw [AddMemClass.coe_add, LinearMap.add_apply,
        P.scalarOfSpinEnd_spec f σ (P.spinHighestWeightVector_mem_spinComponent σ.1),
        P.scalarOfSpinEnd_spec g σ (P.spinHighestWeightVector_mem_spinComponent σ.1),
        add_smul]
  commutes' r := funext fun σ ↦
    P.scalarOfSpinEnd_eq (algebraMap ℂ _ r) σ r
      (by simp [Algebra.algebraMap_eq_smul_one])

private lemma equalRankEndSpinAlgHom_apply (f : P.equalRankSpinLieEnd) (σ : P.W1) :
    P.equalRankEndSpinAlgHom f σ = P.scalarOfSpinEnd f σ := rfl

private lemma equalRankEndSpinAlgHom_injective :
    Function.Injective P.equalRankEndSpinAlgHom := by
  intro f g hfg
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  have hx : ∑ σ : P.W1, (P.equalRankSpinProj σ : Module.End ℂ P.SpinModule) x = x := by
    have hs := congrArg (fun (e : P.equalRankSpinLieEnd) ↦
      (e : Module.End ℂ P.SpinModule) x) P.sum_equalRankSpinProj
    simpa [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply] using hs
  have hf_sum : (f : Module.End ℂ P.SpinModule)
      (∑ σ : P.W1, (P.equalRankSpinProj σ : Module.End ℂ P.SpinModule) x) =
      ∑ σ : P.W1, (f : Module.End ℂ P.SpinModule)
        ((P.equalRankSpinProj σ : Module.End ℂ P.SpinModule) x) :=
    map_sum (f : Module.End ℂ P.SpinModule) _ _
  have hg_sum : (g : Module.End ℂ P.SpinModule)
      (∑ σ : P.W1, (P.equalRankSpinProj σ : Module.End ℂ P.SpinModule) x) =
      ∑ σ : P.W1, (g : Module.End ℂ P.SpinModule)
        ((P.equalRankSpinProj σ : Module.End ℂ P.SpinModule) x) :=
    map_sum (g : Module.End ℂ P.SpinModule) _ _
  rw [← hx, hf_sum, hg_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hmem : (P.equalRankSpinProj σ : Module.End ℂ P.SpinModule) x ∈ P.spinComponent σ.1 := by
    change (P.equalRankSpinProj σ : Module.End ℂ P.SpinModule) x ∈
      (P.spinComponent σ.1).toSubmodule
    rw [← P.range_coe_equalRankSpinProj σ]
    exact LinearMap.mem_range_self _ x
  have hσ : P.scalarOfSpinEnd f σ = P.scalarOfSpinEnd g σ := by
    simpa [equalRankEndSpinAlgHom_apply] using congrFun hfg σ
  rw [P.scalarOfSpinEnd_spec f σ hmem, P.scalarOfSpinEnd_spec g σ hmem, hσ]

private lemma equalRankEndSpinAlgHom_surjective :
    Function.Surjective P.equalRankEndSpinAlgHom :=
  fun c ↦ ⟨∑ σ : P.W1, c σ • P.equalRankSpinProj σ, funext fun τ ↦
    P.scalarOfSpinEnd_eq _ τ (c τ) (P.coe_sum_smul_equalRankSpinProj_apply c τ)⟩

/-- Schur's lemma algebra isomorphism `End_𝔨(S) ≃ₐ[ℂ] (P.W1 → ℂ)`. -/
noncomputable def equalRankEndSpinEquivPi :
    P.equalRankSpinLieEnd ≃ₐ[ℂ] (P.W1 → ℂ) :=
  AlgEquiv.ofBijective P.equalRankEndSpinAlgHom
    ⟨P.equalRankEndSpinAlgHom_injective, P.equalRankEndSpinAlgHom_surjective⟩

/-- Composite Schur isomorphism `Cl(P.𝔭)^P.𝔨 ≃ₐ[ℂ] (P.W1 → ℂ)`. -/
noncomputable def equalRankCliffordInvariantsEquivPi :
    P.equalRankCliffordInvariants ≃ₐ[ℂ] (P.W1 → ℂ) :=
  P.equalRankCliffordInvariantsEquivEnd.trans P.equalRankEndSpinEquivPi

/-- Evaluation formula for `equalRankCliffordInvariantsEquivPi`. -/
@[simp] theorem equalRankCliffordInvariantsEquivPi_apply
    (c : P.equalRankCliffordInvariants) (σ : P.W1) :
    P.equalRankCliffordInvariantsEquivPi c σ =
      P.equalRankEndSpinEquivPi (P.equalRankCliffordInvariantsEquivEnd c) σ := (rfl)

/-- Every `c ∈ Cl(P.𝔭)^P.𝔨` acts on `P.spinComponent σ.1` as scalar multiplication by
`P.equalRankCliffordInvariantsEquivPi c σ`. -/
theorem coe_equalRankCliffordInvariantsEquivPi_smul_of_mem
    (c : P.equalRankCliffordInvariants) (σ : P.W1) {x : P.SpinModule}
    (hx : x ∈ P.spinComponent σ.1) :
    P.cliffordEquivEndSpin c.1 x = P.equalRankCliffordInvariantsEquivPi c σ • x := by
  rw [← P.coe_equalRankCliffordInvariantsEquivEnd_apply]
  exact P.scalarOfSpinEnd_spec (P.equalRankCliffordInvariantsEquivEnd c) σ hx

/-- Dimension formula `dim_ℂ Cl(P.𝔭)^P.𝔨 = |P.W1|`. -/
@[simp] theorem finrank_equalRankCliffordInvariants :
    Module.finrank ℂ P.equalRankCliffordInvariants = P.W1.card := by
  rw [LinearEquiv.finrank_eq P.equalRankCliffordInvariantsEquivPi.toLinearEquiv,
    Module.finrank_pi, Fintype.card_coe]

end Schur

/-! ### Harish-Chandra Isomorphism for the Reductive Fixed Subalgebra `P.𝔨` -/

section ReductiveHarishChandra

private theorem algebraMap_mem_center_of_free {R A B : Type*} [CommRing R] [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] :
    ∀ x : Subalgebra.center R A ⊗[R] Subalgebra.center R B,
      Algebra.TensorProduct.map (Subalgebra.center R A).val (Subalgebra.center R B).val x ∈
        Subalgebra.center R (A ⊗[R] B) := by
  intro x; rw [Subalgebra.mem_center_iff]; intro y
  induction x using TensorProduct.inductionOn generalizing y with
  | tmul a b =>
    induction y using TensorProduct.inductionOn with
    | tmul u v =>
      simp only [Algebra.TensorProduct.map_tmul, Subalgebra.coe_val,
        Algebra.TensorProduct.tmul_mul_tmul,
        (Subalgebra.mem_center_iff.mp a.2) u, (Subalgebra.mem_center_iff.mp b.2) v]
    | add y₁ y₂ h₁ h₂ => simp only [mul_add, add_mul, h₁, h₂]
  | add x₁ x₂ h₁ h₂ => simp only [map_add, mul_add, add_mul, h₁ y, h₂ y]

private theorem exists_center_tensorProduct_eq (R A B : Type*) [Field R] [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] (z : Subalgebra.center R (A ⊗[R] B)) :
    ∃ x : Subalgebra.center R A ⊗[R] Subalgebra.center R B,
      Algebra.TensorProduct.map (Subalgebra.center R A).val (Subalgebra.center R B).val x =
        z.1 := by
  have hL : z.1 ∈ Subalgebra.centralizer R
      (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B).range := by
    rw [Subalgebra.mem_centralizer_iff]
    intro x _
    exact (Subalgebra.mem_center_iff.mp z.2) x
  rw [Subalgebra.centralizer_coe_range_includeLeft_eq_center_tensorProduct] at hL
  obtain ⟨y, hy⟩ := hL
  have hR : y ∈ (Algebra.TensorProduct.map (AlgHom.id R (Subalgebra.center R A))
      (Subalgebra.center R B).val).range := by
    have hcentral : Algebra.TensorProduct.map (Subalgebra.center R A).val (AlgHom.id R B) y ∈
        Subalgebra.centralizer R
          (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B).range := by
      rw [show (Algebra.TensorProduct.map (Subalgebra.center R A).val (AlgHom.id R B)) y = z.1 from
        hy]
      rw [Subalgebra.mem_centralizer_iff]
      intro x _
      exact (Subalgebra.mem_center_iff.mp z.2) x
    rw [Subalgebra.centralizer_range_includeRight_eq_center_tensorProduct] at hcentral
    obtain ⟨w, hw⟩ := hcentral
    let i := (Subalgebra.center R A).val.toLinearMap
    let j := (Subalgebra.center R B).val.toLinearMap
    obtain ⟨f, hf⟩ := i.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    obtain ⟨g, hg⟩ := j.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have hcomp1 : f.comp i = LinearMap.id := LinearMap.ext fun a ↦ by
      have := LinearMap.congr_fun hf a; simpa using this
    have hcomp2 : g.comp j = LinearMap.id := LinearMap.ext fun b ↦ by
      have := LinearMap.congr_fun hg b; simpa using this
    let w' : Subalgebra.center R A ⊗[R] Subalgebra.center R B :=
      TensorProduct.map f g (Algebra.TensorProduct.map (AlgHom.id R A)
        (Subalgebra.center R B).val w)
    have h1 : TensorProduct.map (AlgHom.id R (Subalgebra.center R A)).toLinearMap j w' =
        TensorProduct.map f LinearMap.id
          (Algebra.TensorProduct.map (AlgHom.id R A) (Subalgebra.center R B).val w) := by
      have hL :
          TensorProduct.map (AlgHom.id R (Subalgebra.center R A)).toLinearMap j w' =
            (TensorProduct.map (AlgHom.id R (Subalgebra.center R A)).toLinearMap j ∘ₗ
              TensorProduct.map f g) (TensorProduct.map (AlgHom.id R A).toLinearMap j w) := rfl
      rw [hL, ← TensorProduct.map_comp, AlgHom.toLinearMap_id, LinearMap.id_comp]
      have hjgj : (j ∘ₗ g) ∘ₗ j = j := by rw [LinearMap.comp_assoc, hcomp2, LinearMap.comp_id]
      calc (TensorProduct.map f (j ∘ₗ g)) (TensorProduct.map (AlgHom.id R A).toLinearMap j w)
          = (TensorProduct.map f (j ∘ₗ g) ∘ₗ TensorProduct.map (AlgHom.id R A).toLinearMap j) w :=
            rfl
        _ = TensorProduct.map (f ∘ₗ (AlgHom.id R A).toLinearMap) ((j ∘ₗ g) ∘ₗ j) w := by
            rw [← TensorProduct.map_comp]
        _ = TensorProduct.map (f ∘ₗ LinearMap.id) (LinearMap.id ∘ₗ j) w := by
            rw [AlgHom.toLinearMap_id, hjgj, LinearMap.id_comp]
        _ = (TensorProduct.map f LinearMap.id ∘ₗ
              TensorProduct.map (AlgHom.id R A).toLinearMap j) w := by
            rw [← TensorProduct.map_comp, AlgHom.toLinearMap_id]
        _ = TensorProduct.map f LinearMap.id
              (Algebra.TensorProduct.map (AlgHom.id R A) (Subalgebra.center R B).val w) := rfl
    have h2 : TensorProduct.map f LinearMap.id
          (Algebra.TensorProduct.map (Subalgebra.center R A).val (AlgHom.id R B) y) = y := by
      change (TensorProduct.map f LinearMap.id ∘ₗ
          TensorProduct.map i (AlgHom.id R B).toLinearMap) y = y
      rw [← TensorProduct.map_comp]
      change TensorProduct.map (f.comp i) (LinearMap.id.comp LinearMap.id) y = y
      rw [hcomp1, LinearMap.id_comp, TensorProduct.map_id, LinearMap.id_apply]
    refine ⟨w', ?_⟩
    change TensorProduct.map (AlgHom.id R (Subalgebra.center R A)).toLinearMap j w' = y
    have hw' : TensorProduct.map (AlgHom.id R A).toLinearMap j w =
        Algebra.TensorProduct.map (Subalgebra.center R A).val (AlgHom.id R B) y := hw
    rw [h1]
    change TensorProduct.map f LinearMap.id
      (TensorProduct.map (AlgHom.id R A).toLinearMap j w) = y
    rw [hw', h2]
  obtain ⟨x, rfl⟩ := hR
  refine ⟨x, ?_⟩
  have hcomp :
      (Algebra.TensorProduct.map (Subalgebra.center R A).val (AlgHom.id R B)).comp
        (Algebra.TensorProduct.map (AlgHom.id R (Subalgebra.center R A))
          (Subalgebra.center R B).val) =
      Algebra.TensorProduct.map ((Subalgebra.center R A).val.comp (AlgHom.id R _))
        ((AlgHom.id R B).comp (Subalgebra.center R B).val) :=
    (Algebra.TensorProduct.map_comp _ _ _ _).symm
  rw [AlgHom.comp_id, AlgHom.id_comp] at hcomp
  rw [← hcomp, AlgHom.comp_apply]
  exact hy

private noncomputable def centerTensorEquiv (R A B : Type*) [Field R] [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] :
    Subalgebra.center R A ⊗[R] Subalgebra.center R B ≃ₐ[R] Subalgebra.center R (A ⊗[R] B) :=
  AlgEquiv.ofBijective
    ((Algebra.TensorProduct.map (Subalgebra.center R A).val (Subalgebra.center R B).val).codRestrict
      (Subalgebra.center R (A ⊗[R] B)) algebraMap_mem_center_of_free)
    ⟨fun x y hxy ↦ by
        have h := congrArg Subtype.val hxy
        change Algebra.TensorProduct.map (Subalgebra.center R A).val
            (Subalgebra.center R B).val x =
          Algebra.TensorProduct.map (Subalgebra.center R A).val
            (Subalgebra.center R B).val y at h
        let i := (Subalgebra.center R A).val.toLinearMap
        let j := (Subalgebra.center R B).val.toLinearMap
        obtain ⟨f, hf⟩ := i.exists_leftInverse_of_injective
          (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
        obtain ⟨g, hg⟩ := j.exists_leftInverse_of_injective
          (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
        have hcomp1 : f.comp i = LinearMap.id := LinearMap.ext fun a ↦ by
          have := LinearMap.congr_fun hf a; simpa using this
        have hcomp2 : g.comp j = LinearMap.id := LinearMap.ext fun b ↦ by
          have := LinearMap.congr_fun hg b; simpa using this
        have hmap := congrArg (TensorProduct.map f g) h
        change (TensorProduct.map f g ∘ₗ TensorProduct.map i j) x =
          (TensorProduct.map f g ∘ₗ TensorProduct.map i j) y at hmap
        rw [← TensorProduct.map_comp, hcomp1, hcomp2, TensorProduct.map_id,
          LinearMap.id_apply] at hmap
        exact hmap,
      fun z ↦ by
        obtain ⟨x, hx⟩ := exists_center_tensorProduct_eq R A B z
        exact ⟨x, Subtype.ext hx⟩⟩

@[simp] private theorem coe_centerTensorEquiv_tmul {R A B : Type*} [Field R] [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] (a : Subalgebra.center R A) (b : Subalgebra.center R B) :
    (centerTensorEquiv R A B (a ⊗ₜ[R] b) : A ⊗[R] B) = (a : A) ⊗ₜ[R] (b : B) := rfl

private noncomputable def centerEquivOfAlgEquiv {R A B : Type*} [CommRing R] [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) :
    Subalgebra.center R A ≃ₐ[R] Subalgebra.center R B :=
  (Subalgebra.equivMapOfInjective (Subalgebra.center R A) e.toAlgHom e.injective).trans
    (Subalgebra.equivOfEq _ _ (by
      ext u; simp only [Subalgebra.mem_map, Subalgebra.mem_center_iff]
      constructor
      · rintro ⟨z, hz, rfl⟩ w
        have := congrArg e (hz (e.symm w))
        simpa using this
      · intro hu
        refine ⟨e.symm u, fun v ↦ ?_, by simp⟩
        have := congrArg e.symm (hu (e v))
        simpa using this))

@[simp] private theorem coe_centerEquivOfAlgEquiv_apply {R A B : Type*} [CommRing R]
    [Ring A] [Ring B] [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) (z : Subalgebra.center R A) :
    (centerEquivOfAlgEquiv e z : B) = e z.1 := rfl

@[simp] private theorem coe_centerEquivOfAlgEquiv_symm {R A B : Type*} [CommRing R]
    [Ring A] [Ring B] [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) (z : Subalgebra.center R B) :
    ((centerEquivOfAlgEquiv e).symm z : A) = e.symm z.1 := by
  apply e.injective
  rw [e.apply_symm_apply, ← coe_centerEquivOfAlgEquiv_apply, AlgEquiv.apply_symm_apply]

private noncomputable def centerMapEquiv {R L₁ L₂ : Type*} [Field R] [LieRing L₁] [LieAlgebra R L₁]
    [LieRing L₂] [LieAlgebra R L₂] (e : L₁ ≃ₗ⁅R⁆ L₂) :
    Subalgebra.center R (UniversalEnvelopingAlgebra R L₁) ≃ₐ[R]
      Subalgebra.center R (UniversalEnvelopingAlgebra R L₂) :=
  centerEquivOfAlgEquiv (TauCeti.UniversalEnvelopingAlgebra.mapEquiv R e)

private noncomputable def lieProdCenterEquiv (R L₁ L₂ : Type*) [Field R] [LieRing L₁]
    [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂] :
    Subalgebra.center R (UniversalEnvelopingAlgebra R (L₁ × L₂)) ≃ₐ[R]
      Subalgebra.center R (UniversalEnvelopingAlgebra R L₁) ⊗[R]
        Subalgebra.center R (UniversalEnvelopingAlgebra R L₂) :=
  (centerEquivOfAlgEquiv (TauCeti.UniversalEnvelopingAlgebra.prodEquivTensor R L₁ L₂)).trans
    (centerTensorEquiv R (UniversalEnvelopingAlgebra R L₁)
      (UniversalEnvelopingAlgebra R L₂)).symm

private noncomputable def abelianCenterEquivSymm {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [IsLieAbelian L] :
    Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) ≃ₐ[ℂ] SymmetricAlgebra ℂ L :=
  let _ := TauCeti.UniversalEnvelopingAlgebra.instCommRing ℂ L
  (Subalgebra.equivOfEq _ ⊤ (by
    rw [eq_top_iff]; intro x _; rw [Subalgebra.mem_center_iff]
    intro y; exact mul_comm y x)).trans
    (Subalgebra.topEquiv.trans (TauCeti.UniversalEnvelopingAlgebra.symmetricAlgebraEquiv ℂ L).symm)

@[simp] private theorem coe_abelianCenterEquivSymm_symm {L : Type*} [LieRing L]
    [LieAlgebra ℂ L] [IsLieAbelian L] (p : SymmetricAlgebra ℂ L) :
    ((abelianCenterEquivSymm (L := L)).symm p : UniversalEnvelopingAlgebra ℂ L) =
      TauCeti.UniversalEnvelopingAlgebra.symmetricAlgebraEquiv ℂ L p := rfl

private lemma coe_centerMapEquiv_symm_lieProdCenterEquiv_symm
    {L L₁ L₂ : Type*} [LieRing L] [LieAlgebra ℂ L]
    [LieRing L₁] [LieAlgebra ℂ L₁] [LieRing L₂] [LieAlgebra ℂ L₂] [IsLieAbelian L₂]
    (e : L ≃ₗ⁅ℂ⁆ L₁ × L₂)
    (a : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L₁))
    (b : SymmetricAlgebra ℂ L₂) :
    (((centerMapEquiv e).symm ((lieProdCenterEquiv ℂ L₁ L₂).symm
        (a ⊗ₜ[ℂ] (abelianCenterEquivSymm (L := L₂)).symm b)) :
        Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L)) :
        UniversalEnvelopingAlgebra ℂ L) =
      TauCeti.UniversalEnvelopingAlgebra.map ℂ (e.symm.toLieHom.comp (LieHom.inl ℂ L₁ L₂)) a.1 *
        TauCeti.UniversalEnvelopingAlgebra.map ℂ (e.symm.toLieHom.comp (LieHom.inr ℂ L₁ L₂))
          (TauCeti.UniversalEnvelopingAlgebra.symmetricAlgebraEquiv ℂ L₂ b) := by
  rw [centerMapEquiv, coe_centerEquivOfAlgEquiv_symm, lieProdCenterEquiv,
    AlgEquiv.symm_trans_apply, AlgEquiv.symm_symm, coe_centerEquivOfAlgEquiv_symm,
    coe_centerTensorEquiv_tmul, TauCeti.UniversalEnvelopingAlgebra.prodEquivTensor_symm_tmul,
    coe_abelianCenterEquivSymm_symm, map_mul, TauCeti.UniversalEnvelopingAlgebra.mapEquiv_symm,
    ← AlgEquiv.coe_toAlgHom, TauCeti.UniversalEnvelopingAlgebra.mapEquiv_toAlgHom,
    ← AlgHom.comp_apply, ← AlgHom.comp_apply,
    ← TauCeti.UniversalEnvelopingAlgebra.map_comp, ← TauCeti.UniversalEnvelopingAlgebra.map_comp]

section AbstractSymProd

private lemma symLift_comp_map {A B C : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [CommRing C] [Algebra ℂ C] (f : B →ₗ[ℂ] C) (g : A →ₗ[ℂ] B) :
    (SymmetricAlgebra.lift f).comp (SymmetricAlgebra.map ℂ g) =
      SymmetricAlgebra.lift (f.comp g) := by
  ext m; simp

private lemma lift_map_weylCoweightHom {ι N : Type*}
    [AddCommGroup N] [Module ℂ N]
    (P₀ : RootPairing ι ℂ (Module.Dual ℂ N) N)
    (hpair : ∀ (μ : Module.Dual ℂ N) (n : N), P₀.toLinearMap μ n = μ n)
    (w : P₀.weylGroup) (lam : Module.Dual ℂ N) (a : SymmetricAlgebra ℂ N) :
    SymmetricAlgebra.lift lam
        (SymmetricAlgebra.map ℂ (weylCoweightHom P₀ w).toLinearMap a) =
      SymmetricAlgebra.lift (w⁻¹ • lam) a := by
  change ((SymmetricAlgebra.lift lam).comp
    (SymmetricAlgebra.map ℂ (weylCoweightHom P₀ w).toLinearMap)) a = _
  rw [symLift_comp_map]
  refine congrArg (fun μ : Module.Dual ℂ N ↦ SymmetricAlgebra.lift μ a) (LinearMap.ext fun n ↦ ?_)
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, weylCoweightHom_apply]
  have h := (RootPairing.Equiv.toLinearMap_weightEquiv
    ((w⁻¹ : P₀.weylGroup) : P₀.Aut) lam n).symm
  rwa [hpair, hpair] at h

private lemma lift_smul_sum_map {M W : Type*} [AddCommGroup M] [Module ℂ M] [Fintype W]
    (act : W → (M →ₗ[ℂ] M)) (lam : Module.Dual ℂ M) (a : SymmetricAlgebra ℂ M) :
    SymmetricAlgebra.lift lam
        ((Fintype.card W : ℂ)⁻¹ • ∑ w : W, SymmetricAlgebra.map ℂ (act w) a) =
      (Fintype.card W : ℂ)⁻¹ • ∑ w : W,
        SymmetricAlgebra.lift (lam.comp (act w)) a := by
  rw [map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  change ((SymmetricAlgebra.lift lam).comp (SymmetricAlgebra.map ℂ (act w))) a = _
  rw [symLift_comp_map]

private lemma lift_weylCoweightHom_sum_inv {ι N : Type*}
    [AddCommGroup N] [Module ℂ N]
    (P₀ : RootPairing ι ℂ (Module.Dual ℂ N) N)
    (hpair : ∀ (μ : Module.Dual ℂ N) (n : N), P₀.toLinearMap μ n = μ n)
    [Fintype P₀.weylGroup]
    (a : SymmetricAlgebra ℂ N) (u : P₀.weylGroup) (lam : Module.Dual ℂ N) :
    SymmetricAlgebra.lift (u • lam)
        ((Fintype.card P₀.weylGroup : ℂ)⁻¹ •
          ∑ w : P₀.weylGroup,
            SymmetricAlgebra.map ℂ (weylCoweightHom P₀ w).toLinearMap a) =
      SymmetricAlgebra.lift lam
        ((Fintype.card P₀.weylGroup : ℂ)⁻¹ •
          ∑ w : P₀.weylGroup,
            SymmetricAlgebra.map ℂ (weylCoweightHom P₀ w).toLinearMap a) := by
  rw [lift_smul_sum_map, lift_smul_sum_map]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft u⁻¹) _ _ fun w ↦ ?_
  change SymmetricAlgebra.lift ((u • lam).comp (weylCoweightHom P₀ w).toLinearMap) a =
    SymmetricAlgebra.lift (lam.comp (weylCoweightHom P₀ (u⁻¹ * w)).toLinearMap) a
  have h1 : (u • lam).comp (weylCoweightHom P₀ w).toLinearMap = w⁻¹ • (u • lam) := by
    ext n
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, weylCoweightHom_apply]
    have h := (RootPairing.Equiv.toLinearMap_weightEquiv
      ((w⁻¹ : P₀.weylGroup) : P₀.Aut) (u • lam) n).symm
    rwa [hpair, hpair] at h
  have h2 : lam.comp (weylCoweightHom P₀ (u⁻¹ * w)).toLinearMap = (u⁻¹ * w)⁻¹ • lam := by
    ext n
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, weylCoweightHom_apply]
    have h := (RootPairing.Equiv.toLinearMap_weightEquiv
      (((u⁻¹ * w)⁻¹ : P₀.weylGroup) : P₀.Aut) lam n).symm
    rwa [hpair, hpair] at h
  rw [h1, h2, mul_inv_rev, inv_inv, mul_smul]

private lemma symmetricAlgebra_map_comp_comm {A B C : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C]
    (f : C →ₗ[ℂ] C) (g : A →ₗ[ℂ] B) (h : A →ₗ[ℂ] C) (k : B →ₗ[ℂ] C)
    (hcomm : f.comp h = k.comp g) (a : SymmetricAlgebra ℂ A) :
    SymmetricAlgebra.map ℂ f (SymmetricAlgebra.map ℂ h a) =
      SymmetricAlgebra.map ℂ k (SymmetricAlgebra.map ℂ g a) := by
  change ((SymmetricAlgebra.map ℂ f).comp (SymmetricAlgebra.map ℂ h)) a =
    ((SymmetricAlgebra.map ℂ k).comp (SymmetricAlgebra.map ℂ g)) a
  rw [SymmetricAlgebra.map_comp_map ℂ, SymmetricAlgebra.map_comp_map ℂ, hcomm]

private lemma symmetricAlgebra_map_comp_fix {A C : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup C] [Module ℂ C]
    (f : C →ₗ[ℂ] C) (h : A →ₗ[ℂ] C) (hfix : f.comp h = h) (a : SymmetricAlgebra ℂ A) :
    SymmetricAlgebra.map ℂ f (SymmetricAlgebra.map ℂ h a) = SymmetricAlgebra.map ℂ h a := by
  change ((SymmetricAlgebra.map ℂ f).comp (SymmetricAlgebra.map ℂ h)) a = _
  rw [SymmetricAlgebra.map_comp_map ℂ, hfix]

private noncomputable def absSymProdToSym {T₁ T₂ T : Type*}
    [AddCommGroup T₁] [Module ℂ T₁] [AddCommGroup T₂] [Module ℂ T₂]
    [AddCommGroup T] [Module ℂ T] (i₁ : T₁ →ₗ[ℂ] T) (i₂ : T₂ →ₗ[ℂ] T) :
    SymmetricAlgebra ℂ T₁ ⊗[ℂ] SymmetricAlgebra ℂ T₂ →ₐ[ℂ] SymmetricAlgebra ℂ T :=
  Algebra.TensorProduct.lift
    (SymmetricAlgebra.map ℂ i₁) (SymmetricAlgebra.map ℂ i₂) (fun _ _ ↦ Commute.all _ _)

private noncomputable def absSymToSymProdLin {T₁ T₂ T : Type*}
    [AddCommGroup T₁] [Module ℂ T₁] [AddCommGroup T₂] [Module ℂ T₂]
    [AddCommGroup T] [Module ℂ T] (e : T ≃ₗ[ℂ] T₁ × T₂) :
    T →ₗ[ℂ] SymmetricAlgebra ℂ T₁ ⊗[ℂ] SymmetricAlgebra ℂ T₂ where
  toFun t :=
    (SymmetricAlgebra.ι ℂ T₁ (e t).1) ⊗ₜ[ℂ] 1 +
      1 ⊗ₜ[ℂ] (SymmetricAlgebra.ι ℂ T₂ (e t).2)
  map_add' a b := by
    simp only [map_add, Prod.fst_add, Prod.snd_add, TensorProduct.add_tmul,
      TensorProduct.tmul_add]
    abel
  map_smul' c a := by
    simp only [map_smul, Prod.smul_fst, Prod.smul_snd, smul_add, RingHom.id_apply]
    rw [TensorProduct.smul_tmul', TensorProduct.tmul_smul]

private noncomputable def absSymToSymProd {T₁ T₂ T : Type*}
    [AddCommGroup T₁] [Module ℂ T₁] [AddCommGroup T₂] [Module ℂ T₂]
    [AddCommGroup T] [Module ℂ T] (e : T ≃ₗ[ℂ] T₁ × T₂) :
    SymmetricAlgebra ℂ T →ₐ[ℂ] SymmetricAlgebra ℂ T₁ ⊗[ℂ] SymmetricAlgebra ℂ T₂ :=
  SymmetricAlgebra.lift (absSymToSymProdLin e)

private lemma absSymProdToSym_comp_absSymToSymProd {T₁ T₂ T : Type*}
    [AddCommGroup T₁] [Module ℂ T₁] [AddCommGroup T₂] [Module ℂ T₂]
    [AddCommGroup T] [Module ℂ T] (e : T ≃ₗ[ℂ] T₁ × T₂)
    (i₁ : T₁ →ₗ[ℂ] T) (i₂ : T₂ →ₗ[ℂ] T)
    (hi₁ : ∀ t₁, i₁ t₁ = e.symm (t₁, 0)) (hi₂ : ∀ t₂, i₂ t₂ = e.symm (0, t₂)) :
    (absSymProdToSym i₁ i₂).comp (absSymToSymProd e) = AlgHom.id ℂ (SymmetricAlgebra ℂ T) := by
  refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun t ↦ ?_)
  change absSymProdToSym i₁ i₂
      (SymmetricAlgebra.lift (absSymToSymProdLin e) (SymmetricAlgebra.ι ℂ T t)) =
    SymmetricAlgebra.ι ℂ T t
  rw [SymmetricAlgebra.lift_ι_apply (absSymToSymProdLin e) t]
  change absSymProdToSym i₁ i₂
      ((SymmetricAlgebra.ι ℂ T₁ (e t).1) ⊗ₜ[ℂ] 1 +
        1 ⊗ₜ[ℂ] (SymmetricAlgebra.ι ℂ T₂ (e t).2)) = _
  rw [map_add]
  change (SymmetricAlgebra.map ℂ i₁ (SymmetricAlgebra.ι ℂ T₁ (e t).1) *
      SymmetricAlgebra.map ℂ i₂ 1) +
    (SymmetricAlgebra.map ℂ i₁ 1 *
      SymmetricAlgebra.map ℂ i₂ (SymmetricAlgebra.ι ℂ T₂ (e t).2)) = _
  rw [map_one, map_one, mul_one, one_mul, SymmetricAlgebra.map_apply_ι,
    SymmetricAlgebra.map_apply_ι, ← map_add, hi₁, hi₂, ← map_add]
  exact congrArg (SymmetricAlgebra.ι ℂ T)
    ((congrArg e.symm (Prod.ext (add_zero _) (zero_add _))).trans (e.symm_apply_apply t))

private lemma absSymToSymProd_comp_absSymProdToSym_left {T₁ T₂ T : Type*}
    [AddCommGroup T₁] [Module ℂ T₁] [AddCommGroup T₂] [Module ℂ T₂]
    [AddCommGroup T] [Module ℂ T] (e : T ≃ₗ[ℂ] T₁ × T₂)
    (i₁ : T₁ →ₗ[ℂ] T) (i₂ : T₂ →ₗ[ℂ] T) (hi₁ : ∀ t₁, i₁ t₁ = e.symm (t₁, 0)) (t : T₁) :
    absSymToSymProd e (absSymProdToSym i₁ i₂ ((SymmetricAlgebra.ι ℂ T₁ t) ⊗ₜ[ℂ] 1)) =
      (SymmetricAlgebra.ι ℂ T₁ t) ⊗ₜ[ℂ] 1 := by
  have h1 : absSymProdToSym i₁ i₂ ((SymmetricAlgebra.ι ℂ T₁ t) ⊗ₜ[ℂ] 1) =
      SymmetricAlgebra.ι ℂ T (i₁ t) := by
    change SymmetricAlgebra.map ℂ i₁ (SymmetricAlgebra.ι ℂ T₁ t) *
      SymmetricAlgebra.map ℂ i₂ 1 = _
    rw [map_one, mul_one, SymmetricAlgebra.map_apply_ι]
  rw [h1]
  change SymmetricAlgebra.lift (absSymToSymProdLin e) (SymmetricAlgebra.ι ℂ T (i₁ t)) = _
  rw [SymmetricAlgebra.lift_ι_apply (absSymToSymProdLin e) (i₁ t)]
  have h2 : e (i₁ t) = (t, 0) := by rw [hi₁]; exact e.apply_symm_apply (t, 0)
  change (SymmetricAlgebra.ι ℂ T₁ (e (i₁ t)).1) ⊗ₜ[ℂ] 1 +
    1 ⊗ₜ[ℂ] (SymmetricAlgebra.ι ℂ T₂ (e (i₁ t)).2) = _
  rw [h2, map_zero, TensorProduct.tmul_zero, add_zero]

private lemma absSymToSymProd_comp_absSymProdToSym_right {T₁ T₂ T : Type*}
    [AddCommGroup T₁] [Module ℂ T₁] [AddCommGroup T₂] [Module ℂ T₂]
    [AddCommGroup T] [Module ℂ T] (e : T ≃ₗ[ℂ] T₁ × T₂)
    (i₁ : T₁ →ₗ[ℂ] T) (i₂ : T₂ →ₗ[ℂ] T) (hi₂ : ∀ t₂, i₂ t₂ = e.symm (0, t₂)) (z : T₂) :
    absSymToSymProd e (absSymProdToSym i₁ i₂ (1 ⊗ₜ[ℂ] (SymmetricAlgebra.ι ℂ T₂ z))) =
      1 ⊗ₜ[ℂ] (SymmetricAlgebra.ι ℂ T₂ z) := by
  have h1 : absSymProdToSym i₁ i₂ (1 ⊗ₜ[ℂ] (SymmetricAlgebra.ι ℂ T₂ z)) =
      SymmetricAlgebra.ι ℂ T (i₂ z) := by
    change SymmetricAlgebra.map ℂ i₁ 1 *
      SymmetricAlgebra.map ℂ i₂ (SymmetricAlgebra.ι ℂ T₂ z) = _
    rw [map_one, one_mul, SymmetricAlgebra.map_apply_ι]
  rw [h1]
  change SymmetricAlgebra.lift (absSymToSymProdLin e) (SymmetricAlgebra.ι ℂ T (i₂ z)) = _
  rw [SymmetricAlgebra.lift_ι_apply (absSymToSymProdLin e) (i₂ z)]
  have h2 : e (i₂ z) = (0, z) := by rw [hi₂]; exact e.apply_symm_apply (0, z)
  change (SymmetricAlgebra.ι ℂ T₁ (e (i₂ z)).1) ⊗ₜ[ℂ] 1 +
    1 ⊗ₜ[ℂ] (SymmetricAlgebra.ι ℂ T₂ (e (i₂ z)).2) = _
  rw [h2, map_zero, TensorProduct.zero_tmul, zero_add]

private noncomputable def absSymProdEquivSym {T₁ T₂ T : Type*}
    [AddCommGroup T₁] [Module ℂ T₁] [AddCommGroup T₂] [Module ℂ T₂]
    [AddCommGroup T] [Module ℂ T] (e : T ≃ₗ[ℂ] T₁ × T₂)
    (i₁ : T₁ →ₗ[ℂ] T) (i₂ : T₂ →ₗ[ℂ] T)
    (hi₁ : ∀ t₁, i₁ t₁ = e.symm (t₁, 0)) (hi₂ : ∀ t₂, i₂ t₂ = e.symm (0, t₂)) :
    SymmetricAlgebra ℂ T₁ ⊗[ℂ] SymmetricAlgebra ℂ T₂ ≃ₐ[ℂ] SymmetricAlgebra ℂ T :=
  AlgEquiv.ofAlgHom (absSymProdToSym i₁ i₂) (absSymToSymProd e)
    (absSymProdToSym_comp_absSymToSymProd e i₁ i₂ hi₁ hi₂)
    (Algebra.TensorProduct.ext
      (SymmetricAlgebra.algHom_ext
        (LinearMap.ext (absSymToSymProd_comp_absSymProdToSym_left e i₁ i₂ hi₁)))
      (SymmetricAlgebra.algHom_ext
        (LinearMap.ext (absSymToSymProd_comp_absSymProdToSym_right e i₁ i₂ hi₂))))

private lemma absSymProdEquivSym_tmul {T₁ T₂ T : Type*}
    [AddCommGroup T₁] [Module ℂ T₁] [AddCommGroup T₂] [Module ℂ T₂]
    [AddCommGroup T] [Module ℂ T] (e : T ≃ₗ[ℂ] T₁ × T₂)
    (i₁ : T₁ →ₗ[ℂ] T) (i₂ : T₂ →ₗ[ℂ] T)
    (hi₁ : ∀ t₁, i₁ t₁ = e.symm (t₁, 0)) (hi₂ : ∀ t₂, i₂ t₂ = e.symm (0, t₂))
    (a : SymmetricAlgebra ℂ T₁) (b : SymmetricAlgebra ℂ T₂) :
    absSymProdEquivSym e i₁ i₂ hi₁ hi₂ (a ⊗ₜ[ℂ] b) =
      SymmetricAlgebra.map ℂ i₁ a * SymmetricAlgebra.map ℂ i₂ b := by
  change absSymProdToSym i₁ i₂ (a ⊗ₜ[ℂ] b) = _
  unfold absSymProdToSym
  rw [Algebra.TensorProduct.lift_tmul]

private lemma absSymProdEquivSym_symm_ι {T₁ T₂ T : Type*}
    [AddCommGroup T₁] [Module ℂ T₁] [AddCommGroup T₂] [Module ℂ T₂]
    [AddCommGroup T] [Module ℂ T] (e : T ≃ₗ[ℂ] T₁ × T₂)
    (i₁ : T₁ →ₗ[ℂ] T) (i₂ : T₂ →ₗ[ℂ] T)
    (hi₁ : ∀ t₁, i₁ t₁ = e.symm (t₁, 0)) (hi₂ : ∀ t₂, i₂ t₂ = e.symm (0, t₂)) (t : T) :
    (absSymProdEquivSym e i₁ i₂ hi₁ hi₂).symm (SymmetricAlgebra.ι ℂ T t) =
      (SymmetricAlgebra.ι ℂ T₁ (e t).1) ⊗ₜ[ℂ] 1 +
        1 ⊗ₜ[ℂ] (SymmetricAlgebra.ι ℂ T₂ (e t).2) := by
  change SymmetricAlgebra.lift (absSymToSymProdLin e) (SymmetricAlgebra.ι ℂ T t) = _
  rw [SymmetricAlgebra.lift_ι_apply (absSymToSymProdLin e) t]
  rfl

private lemma absMemTensorMemInvariants {T₁ T₂ T W G : Type*}
    [AddCommGroup T₁] [Module ℂ T₁] [AddCommGroup T₂] [Module ℂ T₂]
    [AddCommGroup T] [Module ℂ T] [Group W] [Group G]
    (e : T ≃ₗ[ℂ] T₁ × T₂) (i₁ : T₁ →ₗ[ℂ] T) (i₂ : T₂ →ₗ[ℂ] T)
    (hi₁ : ∀ t₁, i₁ t₁ = e.symm (t₁, 0)) (hi₂ : ∀ t₂, i₂ t₂ = e.symm (0, t₂))
    (ρ : Representation ℂ G T) (emb : W →* G)
    (act₁ : W → SymmetricAlgebra ℂ T₁ →ₐ[ℂ] SymmetricAlgebra ℂ T₁)
    (S₁ : Subalgebra ℂ (SymmetricAlgebra ℂ T₁))
    (hS₁ : ∀ (a : S₁) (w : W), act₁ w a.1 = a.1)
    (hact₁ : ∀ (w : W) (a : SymmetricAlgebra ℂ T₁),
      SymmetricAlgebra.map ℂ (ρ (emb w)) (SymmetricAlgebra.map ℂ i₁ a) =
        SymmetricAlgebra.map ℂ i₁ (act₁ w a))
    (hact₂ : ∀ (w : W) (b : SymmetricAlgebra ℂ T₂),
      SymmetricAlgebra.map ℂ (ρ (emb w)) (SymmetricAlgebra.map ℂ i₂ b) =
        SymmetricAlgebra.map ℂ i₂ b)
    (x : S₁ ⊗[ℂ] SymmetricAlgebra ℂ T₂) :
    absSymProdEquivSym e i₁ i₂ hi₁ hi₂
        (TensorProduct.map S₁.val.toLinearMap LinearMap.id x) ∈
      Representation.symmetricAlgebraInvariants (ρ.comp emb.range.subtype) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    rw [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, Subalgebra.coe_val, LinearMap.id_apply,
      absSymProdEquivSym_tmul, Representation.mem_symmetricAlgebraInvariants]
    rintro ⟨g, w, rfl⟩
    have h1 := hact₁ w a.1
    rw [hS₁ a w] at h1
    have h2 := hact₂ w b
    rw [Representation.symmetricAlgebra_comp_apply,
      Representation.symmetricAlgebra_apply ρ, map_mul]
    change SymmetricAlgebra.map ℂ (ρ (emb w)) (SymmetricAlgebra.map ℂ i₁ a.1) *
        SymmetricAlgebra.map ℂ (ρ (emb w)) (SymmetricAlgebra.map ℂ i₂ b) = _
    rw [h1, h2]
  | add x y hx hy =>
    simp only [map_add]
    exact Subalgebra.add_mem _ hx hy

private lemma absSymProdEquivSym_retract_sum {T₁ T₂ T W G : Type*}
    [AddCommGroup T₁] [Module ℂ T₁] [AddCommGroup T₂] [Module ℂ T₂]
    [AddCommGroup T] [Module ℂ T] [Group W] [Fintype W] [Group G]
    (e : T ≃ₗ[ℂ] T₁ × T₂) (i₁ : T₁ →ₗ[ℂ] T) (i₂ : T₂ →ₗ[ℂ] T)
    (hi₁ : ∀ t₁, i₁ t₁ = e.symm (t₁, 0)) (hi₂ : ∀ t₂, i₂ t₂ = e.symm (0, t₂))
    (ρ : Representation ℂ G T) (emb : W →* G)
    (act₁ : W → SymmetricAlgebra ℂ T₁ →ₐ[ℂ] SymmetricAlgebra ℂ T₁)
    (S₁ : Subalgebra ℂ (SymmetricAlgebra ℂ T₁))
    (R₁ : SymmetricAlgebra ℂ T₁ →ₗ[ℂ] S₁)
    (hR₁ : ∀ a, (R₁ a : SymmetricAlgebra ℂ T₁) = (Fintype.card W : ℂ)⁻¹ • ∑ w : W, act₁ w a)
    (hact₁ : ∀ (w : W) (a : SymmetricAlgebra ℂ T₁),
      SymmetricAlgebra.map ℂ (ρ (emb w)) (SymmetricAlgebra.map ℂ i₁ a) =
        SymmetricAlgebra.map ℂ i₁ (act₁ w a))
    (hact₂ : ∀ (w : W) (b : SymmetricAlgebra ℂ T₂),
      SymmetricAlgebra.map ℂ (ρ (emb w)) (SymmetricAlgebra.map ℂ i₂ b) =
        SymmetricAlgebra.map ℂ i₂ b)
    (y : SymmetricAlgebra ℂ T₁ ⊗[ℂ] SymmetricAlgebra ℂ T₂) :
    absSymProdEquivSym e i₁ i₂ hi₁ hi₂
        (TensorProduct.map S₁.val.toLinearMap LinearMap.id
          (TensorProduct.map R₁ LinearMap.id y)) =
      (Fintype.card W : ℂ)⁻¹ •
        ∑ w : W, ρ.symmetricAlgebra (emb w) (absSymProdEquivSym e i₁ i₂ hi₁ hi₂ y) := by
  induction y using TensorProduct.inductionOn with
  | tmul a b =>
    have hL : absSymProdEquivSym e i₁ i₂ hi₁ hi₂
          (TensorProduct.map S₁.val.toLinearMap LinearMap.id
            (TensorProduct.map R₁ LinearMap.id (a ⊗ₜ[ℂ] b))) =
        SymmetricAlgebra.map ℂ i₁ (R₁ a : SymmetricAlgebra ℂ T₁) *
          SymmetricAlgebra.map ℂ i₂ b := by
      change absSymProdEquivSym e i₁ i₂ hi₁ hi₂
        ((R₁ a : SymmetricAlgebra ℂ T₁) ⊗ₜ[ℂ] b) = _
      exact absSymProdEquivSym_tmul e i₁ i₂ hi₁ hi₂ _ _
    have hR : ∀ w : W,
        ρ.symmetricAlgebra (emb w) (absSymProdEquivSym e i₁ i₂ hi₁ hi₂ (a ⊗ₜ[ℂ] b)) =
          SymmetricAlgebra.map ℂ i₁ (act₁ w a) * SymmetricAlgebra.map ℂ i₂ b := fun w ↦ by
      rw [absSymProdEquivSym_tmul, Representation.symmetricAlgebra_apply ρ,
        map_mul, hact₁ w a, hact₂ w b]
    have hmap : SymmetricAlgebra.map ℂ i₁ ((Fintype.card W : ℂ)⁻¹ • ∑ w : W, act₁ w a) =
        (Fintype.card W : ℂ)⁻¹ • ∑ w : W, SymmetricAlgebra.map ℂ i₁ (act₁ w a) :=
      (map_smul (SymmetricAlgebra.map ℂ i₁) _ _).trans
        (congrArg ((Fintype.card W : ℂ)⁻¹ • ·) (map_sum (SymmetricAlgebra.map ℂ i₁) _ _))
    rw [hL, hR₁, hmap, smul_mul_assoc, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun w _ ↦ (hR w).symm
  | add y₁ y₂ h₁ h₂ =>
    simp only [map_add, Finset.sum_add_distrib, smul_add, h₁, h₂]

private lemma absSymProdEquivSym_retract_eq {T₁ T₂ T W G : Type*}
    [AddCommGroup T₁] [Module ℂ T₁] [AddCommGroup T₂] [Module ℂ T₂]
    [AddCommGroup T] [Module ℂ T] [Group W] [Fintype W] [Group G]
    (e : T ≃ₗ[ℂ] T₁ × T₂) (i₁ : T₁ →ₗ[ℂ] T) (i₂ : T₂ →ₗ[ℂ] T)
    (hi₁ : ∀ t₁, i₁ t₁ = e.symm (t₁, 0)) (hi₂ : ∀ t₂, i₂ t₂ = e.symm (0, t₂))
    (ρ : Representation ℂ G T) (emb : W →* G)
    (act₁ : W → SymmetricAlgebra ℂ T₁ →ₐ[ℂ] SymmetricAlgebra ℂ T₁)
    (S₁ : Subalgebra ℂ (SymmetricAlgebra ℂ T₁))
    (R₁ : SymmetricAlgebra ℂ T₁ →ₗ[ℂ] S₁)
    (hR₁ : ∀ a, (R₁ a : SymmetricAlgebra ℂ T₁) = (Fintype.card W : ℂ)⁻¹ • ∑ w : W, act₁ w a)
    (hact₁ : ∀ (w : W) (a : SymmetricAlgebra ℂ T₁),
      SymmetricAlgebra.map ℂ (ρ (emb w)) (SymmetricAlgebra.map ℂ i₁ a) =
        SymmetricAlgebra.map ℂ i₁ (act₁ w a))
    (hact₂ : ∀ (w : W) (b : SymmetricAlgebra ℂ T₂),
      SymmetricAlgebra.map ℂ (ρ (emb w)) (SymmetricAlgebra.map ℂ i₂ b) =
        SymmetricAlgebra.map ℂ i₂ b)
    (q : Representation.symmetricAlgebraInvariants (ρ.comp emb.range.subtype)) :
    absSymProdEquivSym e i₁ i₂ hi₁ hi₂
        (TensorProduct.map S₁.val.toLinearMap LinearMap.id
          (TensorProduct.map R₁ LinearMap.id
            ((absSymProdEquivSym e i₁ i₂ hi₁ hi₂).symm q.1))) =
      q.1 := by
  rw [absSymProdEquivSym_retract_sum e i₁ i₂ hi₁ hi₂ ρ emb act₁ S₁ R₁ hR₁ hact₁ hact₂,
    AlgEquiv.apply_symm_apply]
  have hfix : ∀ w : W, ρ.symmetricAlgebra (emb w) q.1 = q.1 := fun w ↦ by
    have h := (Representation.mem_symmetricAlgebraInvariants _ q.1).mp q.2
      ⟨emb w, ⟨w, rfl⟩⟩
    simpa [Representation.symmetricAlgebra_comp_apply] using h
  have hcard : (Fintype.card W : ℂ)⁻¹ * (Fintype.card W : ℂ) = 1 :=
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  simp_rw [hfix, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    hcard, one_smul]

private noncomputable def absSymProdInvariantsAlgHom {T₁ T₂ T W G : Type*}
    [AddCommGroup T₁] [Module ℂ T₁] [AddCommGroup T₂] [Module ℂ T₂]
    [AddCommGroup T] [Module ℂ T] [Group W] [Group G]
    (e : T ≃ₗ[ℂ] T₁ × T₂) (i₁ : T₁ →ₗ[ℂ] T) (i₂ : T₂ →ₗ[ℂ] T)
    (hi₁ : ∀ t₁, i₁ t₁ = e.symm (t₁, 0)) (hi₂ : ∀ t₂, i₂ t₂ = e.symm (0, t₂))
    (ρ : Representation ℂ G T) (emb : W →* G)
    (act₁ : W → SymmetricAlgebra ℂ T₁ →ₐ[ℂ] SymmetricAlgebra ℂ T₁)
    (S₁ : Subalgebra ℂ (SymmetricAlgebra ℂ T₁))
    (hS₁ : ∀ (a : S₁) (w : W), act₁ w a.1 = a.1)
    (hact₁ : ∀ (w : W) (a : SymmetricAlgebra ℂ T₁),
      SymmetricAlgebra.map ℂ (ρ (emb w)) (SymmetricAlgebra.map ℂ i₁ a) =
        SymmetricAlgebra.map ℂ i₁ (act₁ w a))
    (hact₂ : ∀ (w : W) (b : SymmetricAlgebra ℂ T₂),
      SymmetricAlgebra.map ℂ (ρ (emb w)) (SymmetricAlgebra.map ℂ i₂ b) =
        SymmetricAlgebra.map ℂ i₂ b) :
    S₁ ⊗[ℂ] SymmetricAlgebra ℂ T₂ →ₐ[ℂ]
      Representation.symmetricAlgebraInvariants (ρ.comp emb.range.subtype) :=
  (Algebra.TensorProduct.lift
    ((SymmetricAlgebra.map ℂ i₁).comp S₁.val)
    (SymmetricAlgebra.map ℂ i₂)
    (fun _ _ ↦ Commute.all _ _)).codRestrict
    (Representation.symmetricAlgebraInvariants (ρ.comp emb.range.subtype)) fun x ↦ by
      have h : (Algebra.TensorProduct.lift
          ((SymmetricAlgebra.map ℂ i₁).comp S₁.val)
          (SymmetricAlgebra.map ℂ i₂) (fun _ _ ↦ Commute.all _ _)) x =
          absSymProdEquivSym e i₁ i₂ hi₁ hi₂
            (TensorProduct.map S₁.val.toLinearMap LinearMap.id x) := by
        induction x using TensorProduct.inductionOn with
        | tmul a b => simp [absSymProdEquivSym_tmul]
        | add a b ha hb => simp [map_add, ha, hb]
      rw [h]
      exact absMemTensorMemInvariants e i₁ i₂ hi₁ hi₂ ρ emb act₁ S₁ hS₁ hact₁ hact₂ x

private lemma absVal_symProdInvariantsAlgHom_apply {T₁ T₂ T W G : Type*}
    [AddCommGroup T₁] [Module ℂ T₁] [AddCommGroup T₂] [Module ℂ T₂]
    [AddCommGroup T] [Module ℂ T] [Group W] [Group G]
    (e : T ≃ₗ[ℂ] T₁ × T₂) (i₁ : T₁ →ₗ[ℂ] T) (i₂ : T₂ →ₗ[ℂ] T)
    (hi₁ : ∀ t₁, i₁ t₁ = e.symm (t₁, 0)) (hi₂ : ∀ t₂, i₂ t₂ = e.symm (0, t₂))
    (ρ : Representation ℂ G T) (emb : W →* G)
    (act₁ : W → SymmetricAlgebra ℂ T₁ →ₐ[ℂ] SymmetricAlgebra ℂ T₁)
    (S₁ : Subalgebra ℂ (SymmetricAlgebra ℂ T₁))
    (hS₁ : ∀ (a : S₁) (w : W), act₁ w a.1 = a.1)
    (hact₁ : ∀ (w : W) (a : SymmetricAlgebra ℂ T₁),
      SymmetricAlgebra.map ℂ (ρ (emb w)) (SymmetricAlgebra.map ℂ i₁ a) =
        SymmetricAlgebra.map ℂ i₁ (act₁ w a))
    (hact₂ : ∀ (w : W) (b : SymmetricAlgebra ℂ T₂),
      SymmetricAlgebra.map ℂ (ρ (emb w)) (SymmetricAlgebra.map ℂ i₂ b) =
        SymmetricAlgebra.map ℂ i₂ b)
    (x : S₁ ⊗[ℂ] SymmetricAlgebra ℂ T₂) :
    (absSymProdInvariantsAlgHom e i₁ i₂ hi₁ hi₂ ρ emb act₁ S₁ hS₁ hact₁ hact₂ x :
        SymmetricAlgebra ℂ T) =
      absSymProdEquivSym e i₁ i₂ hi₁ hi₂
        (TensorProduct.map S₁.val.toLinearMap LinearMap.id x) := by
  change (Algebra.TensorProduct.lift
    ((SymmetricAlgebra.map ℂ i₁).comp S₁.val)
    (SymmetricAlgebra.map ℂ i₂) (fun _ _ ↦ Commute.all _ _)) x = _
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp [absSymProdEquivSym_tmul]
  | add a b ha hb => simp [map_add, ha, hb]

private noncomputable def absSymProdInvariantsEquiv {T₁ T₂ T W G : Type*}
    [AddCommGroup T₁] [Module ℂ T₁] [AddCommGroup T₂] [Module ℂ T₂]
    [AddCommGroup T] [Module ℂ T] [Group W] [Fintype W] [Group G]
    (e : T ≃ₗ[ℂ] T₁ × T₂) (i₁ : T₁ →ₗ[ℂ] T) (i₂ : T₂ →ₗ[ℂ] T)
    (hi₁ : ∀ t₁, i₁ t₁ = e.symm (t₁, 0)) (hi₂ : ∀ t₂, i₂ t₂ = e.symm (0, t₂))
    (ρ : Representation ℂ G T) (emb : W →* G)
    (act₁ : W → SymmetricAlgebra ℂ T₁ →ₐ[ℂ] SymmetricAlgebra ℂ T₁)
    (S₁ : Subalgebra ℂ (SymmetricAlgebra ℂ T₁))
    (hS₁ : ∀ (a : S₁) (w : W), act₁ w a.1 = a.1)
    (R₁ : SymmetricAlgebra ℂ T₁ →ₗ[ℂ] S₁)
    (hR₁ : ∀ a, (R₁ a : SymmetricAlgebra ℂ T₁) = (Fintype.card W : ℂ)⁻¹ • ∑ w : W, act₁ w a)
    (hR₁_coe : ∀ a : S₁, R₁ a.1 = a)
    (hact₁ : ∀ (w : W) (a : SymmetricAlgebra ℂ T₁),
      SymmetricAlgebra.map ℂ (ρ (emb w)) (SymmetricAlgebra.map ℂ i₁ a) =
        SymmetricAlgebra.map ℂ i₁ (act₁ w a))
    (hact₂ : ∀ (w : W) (b : SymmetricAlgebra ℂ T₂),
      SymmetricAlgebra.map ℂ (ρ (emb w)) (SymmetricAlgebra.map ℂ i₂ b) =
        SymmetricAlgebra.map ℂ i₂ b) :
    S₁ ⊗[ℂ] SymmetricAlgebra ℂ T₂ ≃ₐ[ℂ]
      Representation.symmetricAlgebraInvariants (ρ.comp emb.range.subtype) :=
  AlgEquiv.ofBijective
    (absSymProdInvariantsAlgHom e i₁ i₂ hi₁ hi₂ ρ emb act₁ S₁ hS₁ hact₁ hact₂)
    ⟨fun x₁ x₂ hx ↦ by
        have h1 := absVal_symProdInvariantsAlgHom_apply e i₁ i₂ hi₁ hi₂ ρ emb act₁ S₁
          hS₁ hact₁ hact₂ x₁
        have h2 := absVal_symProdInvariantsAlgHom_apply e i₁ i₂ hi₁ hi₂ ρ emb act₁ S₁
          hS₁ hact₁ hact₂ x₂
        have hval : absSymProdEquivSym e i₁ i₂ hi₁ hi₂
            (TensorProduct.map S₁.val.toLinearMap LinearMap.id x₁) =
            absSymProdEquivSym e i₁ i₂ hi₁ hi₂
            (TensorProduct.map S₁.val.toLinearMap LinearMap.id x₂) :=
          h1.symm.trans ((congrArg Subtype.val hx).trans h2)
        have hinj := (absSymProdEquivSym e i₁ i₂ hi₁ hi₂).injective hval
        have hretract := congrArg (TensorProduct.map R₁ LinearMap.id) hinj
        have hcomp : R₁.comp S₁.val.toLinearMap = LinearMap.id := LinearMap.ext hR₁_coe
        have hid : ∀ x : S₁ ⊗[ℂ] SymmetricAlgebra ℂ T₂,
            TensorProduct.map R₁ LinearMap.id
              (TensorProduct.map S₁.val.toLinearMap LinearMap.id x) = x := fun x ↦ by
          change (TensorProduct.map R₁ LinearMap.id ∘ₗ
              TensorProduct.map S₁.val.toLinearMap LinearMap.id) x = x
          rw [← TensorProduct.map_comp, hcomp, LinearMap.comp_id, TensorProduct.map_id,
            LinearMap.id_apply]
        rw [hid x₁, hid x₂] at hretract
        exact hretract,
      fun q ↦ by
        refine ⟨TensorProduct.map R₁ LinearMap.id
          ((absSymProdEquivSym e i₁ i₂ hi₁ hi₂).symm q.1), Subtype.ext ?_⟩
        rw [absVal_symProdInvariantsAlgHom_apply e i₁ i₂ hi₁ hi₂ ρ emb act₁ S₁
          hS₁ hact₁ hact₂]
        exact absSymProdEquivSym_retract_eq e i₁ i₂ hi₁ hi₂ ρ emb act₁ S₁ R₁ hR₁ hact₁ hact₂ q⟩

private noncomputable def absSymProdFiltration (T₁ T₂ : Type*)
    [AddCommGroup T₁] [Module ℂ T₁] [AddCommGroup T₂] [Module ℂ T₂] (d : ℕ) :
    Submodule ℂ (SymmetricAlgebra ℂ T₁ ⊗[ℂ] SymmetricAlgebra ℂ T₂) :=
  Submodule.span ℂ {z | ∃ (i j : ℕ) (a : SymmetricAlgebra ℂ T₁)
    (b : SymmetricAlgebra ℂ T₂),
    i + j ≤ d ∧
      a ∈ TauCeti.Algebra.wordFiltration (SymmetricAlgebra.ι ℂ T₁) i ∧
      b ∈ TauCeti.Algebra.wordFiltration (SymmetricAlgebra.ι ℂ T₂) j ∧
      z = a ⊗ₜ[ℂ] b}

private lemma absSymProdFiltration_mono {T₁ T₂ : Type*}
    [AddCommGroup T₁] [Module ℂ T₁] [AddCommGroup T₂] [Module ℂ T₂]
    {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    absSymProdFiltration T₁ T₂ d₁ ≤ absSymProdFiltration T₁ T₂ d₂ :=
  Submodule.span_mono fun _ ⟨i, j, a, b, hij, ha, hb, hz⟩ ↦
    ⟨i, j, a, b, hij.trans h, ha, hb, hz⟩

private lemma absSymProdFiltration_mul {T₁ T₂ : Type*}
    [AddCommGroup T₁] [Module ℂ T₁] [AddCommGroup T₂] [Module ℂ T₂] {d₁ d₂ : ℕ}
    {x y : SymmetricAlgebra ℂ T₁ ⊗[ℂ] SymmetricAlgebra ℂ T₂}
    (hx : x ∈ absSymProdFiltration T₁ T₂ d₁) (hy : y ∈ absSymProdFiltration T₁ T₂ d₂) :
    x * y ∈ absSymProdFiltration T₁ T₂ (d₁ + d₂) := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i₁, j₁, a₁, b₁, h₁, ha₁, hb₁, rfl⟩ := hu
    induction hy using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i₂, j₂, a₂, b₂, h₂, ha₂, hb₂, rfl⟩ := hv
      refine Submodule.subset_span ⟨i₁ + i₂, j₁ + j₂, a₁ * a₂, b₁ * b₂, by omega,
        TauCeti.Algebra.mul_mem_wordFiltration _ ha₁ ha₂,
        TauCeti.Algebra.mul_mem_wordFiltration _ hb₁ hb₂,
        Algebra.TensorProduct.tmul_mul_tmul a₁ a₂ b₁ b₂⟩
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [mul_add]; exact Submodule.add_mem _ h1 h2
    | smul c _ _ h1 => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h1
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [add_mul]; exact Submodule.add_mem _ h1 h2
  | smul c _ _ h1 => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h1

private lemma absSymProdEquivSym_symm_ι_mem_filtration {T₁ T₂ T : Type*}
    [AddCommGroup T₁] [Module ℂ T₁] [AddCommGroup T₂] [Module ℂ T₂]
    [AddCommGroup T] [Module ℂ T] (e : T ≃ₗ[ℂ] T₁ × T₂)
    (i₁ : T₁ →ₗ[ℂ] T) (i₂ : T₂ →ₗ[ℂ] T)
    (hi₁ : ∀ t₁, i₁ t₁ = e.symm (t₁, 0)) (hi₂ : ∀ t₂, i₂ t₂ = e.symm (0, t₂)) (t : T) :
    (absSymProdEquivSym e i₁ i₂ hi₁ hi₂).symm (SymmetricAlgebra.ι ℂ T t) ∈
      absSymProdFiltration T₁ T₂ 1 := by
  rw [absSymProdEquivSym_symm_ι]
  exact Submodule.add_mem _
    (Submodule.subset_span ⟨1, 0, SymmetricAlgebra.ι ℂ T₁ (e t).1, 1, le_rfl,
      TauCeti.Algebra.apply_mem_wordFiltration_one _ _,
      TauCeti.Algebra.one_mem_wordFiltration _ 0, rfl⟩)
    (Submodule.subset_span ⟨0, 1, 1, SymmetricAlgebra.ι ℂ T₂ (e t).2,
      le_rfl, TauCeti.Algebra.one_mem_wordFiltration _ 0,
      TauCeti.Algebra.apply_mem_wordFiltration_one _ _, rfl⟩)

private lemma absSymProdEquivSym_symm_word_mem_filtration {T₁ T₂ T : Type*}
    [AddCommGroup T₁] [Module ℂ T₁] [AddCommGroup T₂] [Module ℂ T₂]
    [AddCommGroup T] [Module ℂ T] (e : T ≃ₗ[ℂ] T₁ × T₂)
    (i₁ : T₁ →ₗ[ℂ] T) (i₂ : T₂ →ₗ[ℂ] T)
    (hi₁ : ∀ t₁, i₁ t₁ = e.symm (t₁, 0)) (hi₂ : ∀ t₂, i₂ t₂ = e.symm (0, t₂)) (l : List T) :
    (absSymProdEquivSym e i₁ i₂ hi₁ hi₂).symm (l.map (SymmetricAlgebra.ι ℂ T)).prod ∈
      absSymProdFiltration T₁ T₂ l.length := by
  induction l with
  | nil =>
    rw [List.map_nil, List.prod_nil, List.length_nil, map_one, Algebra.TensorProduct.one_def]
    exact Submodule.subset_span ⟨0, 0, 1, 1, le_rfl,
      TauCeti.Algebra.one_mem_wordFiltration _ 0,
      TauCeti.Algebra.one_mem_wordFiltration _ 0, rfl⟩
  | cons t l ih =>
    have hmul := absSymProdFiltration_mul
      (absSymProdEquivSym_symm_ι_mem_filtration e i₁ i₂ hi₁ hi₂ t) ih
    have hprod :
        (absSymProdEquivSym e i₁ i₂ hi₁ hi₂).symm ((t :: l).map (SymmetricAlgebra.ι ℂ T)).prod =
          (absSymProdEquivSym e i₁ i₂ hi₁ hi₂).symm (SymmetricAlgebra.ι ℂ T t) *
            (absSymProdEquivSym e i₁ i₂ hi₁ hi₂).symm (l.map (SymmetricAlgebra.ι ℂ T)).prod :=
      (congrArg (absSymProdEquivSym e i₁ i₂ hi₁ hi₂).symm (List.prod_cons)).trans
        ((absSymProdEquivSym e i₁ i₂ hi₁ hi₂).symm.map_mul _ _)
    rw [hprod, List.length_cons, Nat.add_comm l.length 1]
    exact hmul

private lemma absSymProdEquivSym_symm_mem_filtration {T₁ T₂ T : Type*}
    [AddCommGroup T₁] [Module ℂ T₁] [AddCommGroup T₂] [Module ℂ T₂]
    [AddCommGroup T] [Module ℂ T] (e : T ≃ₗ[ℂ] T₁ × T₂)
    (i₁ : T₁ →ₗ[ℂ] T) (i₂ : T₂ →ₗ[ℂ] T)
    (hi₁ : ∀ t₁, i₁ t₁ = e.symm (t₁, 0)) (hi₂ : ∀ t₂, i₂ t₂ = e.symm (0, t₂))
    {d : ℕ} {q : SymmetricAlgebra ℂ T}
    (hq : q ∈ TauCeti.Algebra.wordFiltration (SymmetricAlgebra.ι ℂ T) d) :
    (absSymProdEquivSym e i₁ i₂ hi₁ hi₂).symm q ∈ absSymProdFiltration T₁ T₂ d := by
  have hle : TauCeti.Algebra.wordFiltration (SymmetricAlgebra.ι ℂ T) d ≤
      (absSymProdFiltration T₁ T₂ d).comap
        (absSymProdEquivSym e i₁ i₂ hi₁ hi₂).symm.toAlgHom.toLinearMap := by
    rw [TauCeti.Algebra.wordFiltration_le_iff]
    intro l hl
    rw [Submodule.mem_comap]
    change (absSymProdEquivSym e i₁ i₂ hi₁ hi₂).symm (l.map (SymmetricAlgebra.ι ℂ T)).prod ∈
      absSymProdFiltration T₁ T₂ d
    exact absSymProdFiltration_mono hl
      (absSymProdEquivSym_symm_word_mem_filtration e i₁ i₂ hi₁ hi₂ l)
  exact hle hq

private lemma absMap_sum_mem_wordFiltration {T₁ W : Type*}
    [AddCommGroup T₁] [Module ℂ T₁] [Fintype W] (act : W → (T₁ →ₗ[ℂ] T₁))
    {i : ℕ} {a : SymmetricAlgebra ℂ T₁}
    (ha : a ∈ TauCeti.Algebra.wordFiltration (SymmetricAlgebra.ι ℂ T₁) i) :
    (Fintype.card W : ℂ)⁻¹ • ∑ w : W, SymmetricAlgebra.map ℂ (act w) a ∈
      TauCeti.Algebra.wordFiltration (SymmetricAlgebra.ι ℂ T₁) i := by
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun w _ ↦ ?_)
  refine TauCeti.Algebra.map_mem_wordFiltration _ _ _ (fun m ↦ ?_) ha
  simpa using TauCeti.Algebra.apply_mem_wordFiltration_one (SymmetricAlgebra.ι ℂ T₁) (act w m)

private lemma absSymProd_retract_mem_span {T₁ T₂ : Type*}
    [AddCommGroup T₁] [Module ℂ T₁] [AddCommGroup T₂] [Module ℂ T₂] {d : ℕ}
    (S₁ : Subalgebra ℂ (SymmetricAlgebra ℂ T₁)) (R₁ : SymmetricAlgebra ℂ T₁ →ₗ[ℂ] S₁)
    (hR₁_deg : ∀ (i : ℕ) (a : SymmetricAlgebra ℂ T₁),
      a ∈ TauCeti.Algebra.wordFiltration (SymmetricAlgebra.ι ℂ T₁) i →
        (R₁ a : SymmetricAlgebra ℂ T₁) ∈
          TauCeti.Algebra.wordFiltration (SymmetricAlgebra.ι ℂ T₁) i)
    {y : SymmetricAlgebra ℂ T₁ ⊗[ℂ] SymmetricAlgebra ℂ T₂}
    (hy : y ∈ absSymProdFiltration T₁ T₂ d) :
    TensorProduct.map R₁ LinearMap.id y ∈
      Submodule.span ℂ {z : S₁ ⊗[ℂ] SymmetricAlgebra ℂ T₂ |
        ∃ (i j : ℕ) (a : S₁) (b : SymmetricAlgebra ℂ T₂),
          i + j ≤ d ∧
            a.1 ∈ TauCeti.Algebra.wordFiltration (SymmetricAlgebra.ι ℂ T₁) i ∧
            b ∈ TauCeti.Algebra.wordFiltration (SymmetricAlgebra.ι ℂ T₂) j ∧
            z = a ⊗ₜ[ℂ] b} := by
  let S_inv : Submodule ℂ (S₁ ⊗[ℂ] SymmetricAlgebra ℂ T₂) :=
    Submodule.span ℂ {z | ∃ (i j : ℕ) (a : S₁) (b : SymmetricAlgebra ℂ T₂),
      i + j ≤ d ∧
        a.1 ∈ TauCeti.Algebra.wordFiltration (SymmetricAlgebra.ι ℂ T₁) i ∧
        b ∈ TauCeti.Algebra.wordFiltration (SymmetricAlgebra.ι ℂ T₂) j ∧
        z = a ⊗ₜ[ℂ] b}
  change y ∈ S_inv.comap (TensorProduct.map R₁ LinearMap.id)
  refine Submodule.span_le.mpr ?_ hy
  rintro _ ⟨i, j, a, b, hij, ha, hb, rfl⟩
  exact Submodule.subset_span ⟨i, j, R₁ a, b, hij, hR₁_deg i a ha, hb, rfl⟩

private lemma absHarishChandra_symm_mem_pbwFiltration
    {L L₁ Z T₁ T W G : Type*}
    [LieRing L] [LieAlgebra ℂ L] [LieRing L₁] [LieAlgebra ℂ L₁]
    [LieRing Z] [LieAlgebra ℂ Z] [IsLieAbelian Z]
    [AddCommGroup T₁] [Module ℂ T₁] [AddCommGroup T] [Module ℂ T]
    [Group W] [Group G]
    (e : T ≃ₗ[ℂ] T₁ × Z) (i₁ : T₁ →ₗ[ℂ] T) (i₂ : Z →ₗ[ℂ] T)
    (hi₁ : ∀ t₁, i₁ t₁ = e.symm (t₁, 0)) (hi₂ : ∀ t₂, i₂ t₂ = e.symm (0, t₂))
    (iL₁ : L₁ →ₗ⁅ℂ⁆ L) (iL₂ : Z →ₗ⁅ℂ⁆ L)
    (ρ : Representation ℂ G T) (emb : W →* G)
    (S₁ : Subalgebra ℂ (SymmetricAlgebra ℂ T₁))
    (R₁ : SymmetricAlgebra ℂ T₁ →ₗ[ℂ] S₁)
    (hR₁_deg : ∀ (i : ℕ) (a : SymmetricAlgebra ℂ T₁),
      a ∈ TauCeti.Algebra.wordFiltration (SymmetricAlgebra.ι ℂ T₁) i →
        (R₁ a : SymmetricAlgebra ℂ T₁) ∈
          TauCeti.Algebra.wordFiltration (SymmetricAlgebra.ι ℂ T₁) i)
    (hc : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L₁) ≃ₐ[ℂ] S₁)
    (hc_filt : ∀ {i : ℕ} {a : S₁},
      a.1 ∈ TauCeti.Algebra.wordFiltration (SymmetricAlgebra.ι ℂ T₁) i →
        ((hc.symm a : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L₁)) :
          UniversalEnvelopingAlgebra ℂ L₁) ∈
          TauCeti.UniversalEnvelopingAlgebra.pbwFiltration ℂ L₁ i)
    (symProdInv : S₁ ⊗[ℂ] SymmetricAlgebra ℂ Z ≃ₐ[ℂ]
      Representation.symmetricAlgebraInvariants (ρ.comp emb.range.subtype))
    (hsymm_eq : ∀ q : Representation.symmetricAlgebraInvariants (ρ.comp emb.range.subtype),
      symProdInv.symm q =
        TensorProduct.map R₁ LinearMap.id
          ((absSymProdEquivSym e i₁ i₂ hi₁ hi₂).symm q.1))
    (hcEquiv : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) ≃ₐ[ℂ]
      Representation.symmetricAlgebraInvariants (ρ.comp emb.range.subtype))
    (h_tmul : ∀ (a : S₁) (b : SymmetricAlgebra ℂ Z),
      ((hcEquiv.symm (symProdInv (a ⊗ₜ[ℂ] b)) :
          Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L)) :
          UniversalEnvelopingAlgebra ℂ L) =
        TauCeti.UniversalEnvelopingAlgebra.map ℂ iL₁ (hc.symm a).1 *
          TauCeti.UniversalEnvelopingAlgebra.map ℂ iL₂
            (TauCeti.UniversalEnvelopingAlgebra.symmetricAlgebraEquiv ℂ Z b))
    {d : ℕ} {p : Representation.symmetricAlgebraInvariants (ρ.comp emb.range.subtype)}
    (hp : p.1 ∈ TauCeti.Algebra.wordFiltration (SymmetricAlgebra.ι ℂ T) d) :
    ((hcEquiv.symm p : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L)) :
        UniversalEnvelopingAlgebra ℂ L) ∈
      TauCeti.UniversalEnvelopingAlgebra.pbwFiltration ℂ L d := by
  let S_inv : Submodule ℂ (S₁ ⊗[ℂ] SymmetricAlgebra ℂ Z) :=
    Submodule.span ℂ {z | ∃ (i j : ℕ) (a : S₁) (b : SymmetricAlgebra ℂ Z),
      i + j ≤ d ∧
        a.1 ∈ TauCeti.Algebra.wordFiltration (SymmetricAlgebra.ι ℂ T₁) i ∧
        b ∈ TauCeti.Algebra.wordFiltration (SymmetricAlgebra.ι ℂ Z) j ∧
        z = a ⊗ₜ[ℂ] b}
  have hy := absSymProdEquivSym_symm_mem_filtration e i₁ i₂ hi₁ hi₂ hp
  have hx_mem : TensorProduct.map R₁ LinearMap.id
      ((absSymProdEquivSym e i₁ i₂ hi₁ hi₂).symm p.1) ∈ S_inv :=
    absSymProd_retract_mem_span S₁ R₁ hR₁_deg hy
  have hp_mem : symProdInv.symm p ∈ S_inv := (hsymm_eq p).symm ▸ hx_mem
  let φ : S₁ ⊗[ℂ] SymmetricAlgebra ℂ Z →ₗ[ℂ] UniversalEnvelopingAlgebra ℂ L :=
    (Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L)).val.toLinearMap.comp
      ((hcEquiv.symm.toAlgHom.comp symProdInv.toAlgHom).toLinearMap)
  have hle : S_inv ≤ (TauCeti.UniversalEnvelopingAlgebra.pbwFiltration ℂ L d).comap φ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, j, a, b, hij, ha, hb, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    change ((hcEquiv.symm (symProdInv (a ⊗ₜ[ℂ] b)) :
        Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L)) :
        UniversalEnvelopingAlgebra ℂ L) ∈
      TauCeti.UniversalEnvelopingAlgebra.pbwFiltration ℂ L d
    rw [h_tmul a b]
    have h1 := hc_filt ha
    have h2 : TauCeti.UniversalEnvelopingAlgebra.symmetricAlgebraEquiv ℂ Z b ∈
        TauCeti.UniversalEnvelopingAlgebra.pbwFiltration ℂ Z j :=
      (TauCeti.UniversalEnvelopingAlgebra.symmetricAlgebraEquiv_symm_mem_wordFiltration_iff
        ℂ Z).mp (by rwa [AlgEquiv.symm_apply_apply])
    have hm1 := TauCeti.UniversalEnvelopingAlgebra.map_mem_pbwFiltration ℂ iL₁ h1
    have hm2 := TauCeti.UniversalEnvelopingAlgebra.map_mem_pbwFiltration ℂ iL₂ h2
    exact TauCeti.UniversalEnvelopingAlgebra.pbwFiltration_mono ℂ L hij
      (TauCeti.UniversalEnvelopingAlgebra.mul_mem_pbwFiltration ℂ L hm1 hm2)
  have hmem : ((hcEquiv.symm (symProdInv (symProdInv.symm p)) :
      Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L)) :
      UniversalEnvelopingAlgebra ℂ L) ∈
      TauCeti.UniversalEnvelopingAlgebra.pbwFiltration ℂ L d := hle hp_mem
  rwa [symProdInv.apply_symm_apply] at hmem

end AbstractSymProd

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
  [HasCentralRadical ℂ 𝔤] (P : EqualRankSymmetricPair 𝔤)

/-- Canonical linear inclusion `P.𝔱𝔨 →ₗ[ℂ] P.𝔱In𝔨` into the derived component. -/
noncomputable def 𝔱𝔨To𝔱In𝔨 : P.𝔱𝔨 →ₗ[ℂ] P.𝔱In𝔨 where
  toFun t := P.𝔱In𝔨EquivProd.symm (t, 0)
  map_add' a b := by
    rw [show (a + b, (0 : center ℂ P.𝔨)) = (a, 0) + (b, 0) from
      Prod.ext rfl (add_zero 0).symm, map_add]
  map_smul' c a := by
    rw [show (c • a, (0 : center ℂ P.𝔨)) = c • (a, 0) from
      Prod.ext rfl (smul_zero c).symm, map_smul]; rfl

/-- Canonical linear inclusion `center ℂ P.𝔨 →ₗ[ℂ] P.𝔱In𝔨` into the central component. -/
noncomputable def center𝔨To𝔱In𝔨 : center ℂ P.𝔨 →ₗ[ℂ] P.𝔱In𝔨 where
  toFun z := P.𝔱In𝔨EquivProd.symm (0, z)
  map_add' a b := by
    rw [show ((0 : P.𝔱𝔨), a + b) = (0, a) + (0, b) from
      Prod.ext (add_zero 0).symm rfl, map_add]
  map_smul' c a := by
    rw [show ((0 : P.𝔱𝔨), c • a) = c • (0, a) from
      Prod.ext (smul_zero c).symm rfl, map_smul]; rfl

lemma 𝔱𝔨To𝔱In𝔨_apply (t : P.𝔱𝔨) :
    P.𝔱𝔨To𝔱In𝔨 t = P.𝔱In𝔨EquivProd.symm (t, 0) := by
  unfold 𝔱𝔨To𝔱In𝔨; rfl

lemma center𝔨To𝔱In𝔨_apply (z : center ℂ P.𝔨) :
    P.center𝔨To𝔱In𝔨 z = P.𝔱In𝔨EquivProd.symm (0, z) := by
  unfold center𝔨To𝔱In𝔨; rfl

/-- Algebra equivalence `S(P.𝔱𝔨) ⊗ S(Z(P.𝔨)) ≃ₐ[ℂ] S(P.𝔱In𝔨)` induced by
`P.𝔱In𝔨 ≃ₗ[ℂ] P.𝔱𝔨 × center ℂ P.𝔨`. -/
noncomputable def symProdEquivSym :
    SymmetricAlgebra ℂ P.𝔱𝔨 ⊗[ℂ] SymmetricAlgebra ℂ (center ℂ P.𝔨) ≃ₐ[ℂ]
      SymmetricAlgebra ℂ P.𝔱In𝔨 :=
  absSymProdEquivSym P.𝔱In𝔨EquivProd.toLinearEquiv P.𝔱𝔨To𝔱In𝔨 P.center𝔨To𝔱In𝔨
    P.𝔱𝔨To𝔱In𝔨_apply P.center𝔨To𝔱In𝔨_apply

@[simp] theorem symProdEquivSym_tmul (a : SymmetricAlgebra ℂ P.𝔱𝔨)
    (b : SymmetricAlgebra ℂ (center ℂ P.𝔨)) :
    P.symProdEquivSym (a ⊗ₜ[ℂ] b) =
      SymmetricAlgebra.map ℂ P.𝔱𝔨To𝔱In𝔨 a * SymmetricAlgebra.map ℂ P.center𝔨To𝔱In𝔨 b :=
  absSymProdEquivSym_tmul P.𝔱In𝔨EquivProd.toLinearEquiv P.𝔱𝔨To𝔱In𝔨 P.center𝔨To𝔱In𝔨
    P.𝔱𝔨To𝔱In𝔨_apply P.center𝔨To𝔱In𝔨_apply a b

/-- `W_𝔨`-invariant subalgebra `S(P.𝔱In𝔨)^{W_𝔨}` inside `S(P.𝔱In𝔨)`. -/
noncomputable abbrev weylInvariantsIn𝔨 : Subalgebra ℂ (SymmetricAlgebra ℂ P.𝔱In𝔨) :=
  Representation.symmetricAlgebraInvariants (P.weylGroupIn𝔨.comp P.weylEmbed.range.subtype)

private noncomputable def weyl𝔨SymMap (w : (IsKilling.rootSystem P.𝔱𝔨).weylGroup) :
    SymmetricAlgebra ℂ P.𝔱𝔨 →ₐ[ℂ] SymmetricAlgebra ℂ P.𝔱𝔨 :=
  SymmetricAlgebra.map ℂ (weylCoweightHom (IsKilling.rootSystem P.𝔱𝔨) w).toLinearMap

private lemma lift_weyl𝔨SymMap (w : (IsKilling.rootSystem P.𝔱𝔨).weylGroup)
    (lam : Module.Dual ℂ P.𝔱𝔨) (a : SymmetricAlgebra ℂ P.𝔱𝔨) :
    SymmetricAlgebra.lift lam (P.weyl𝔨SymMap w a) =
      SymmetricAlgebra.lift (w⁻¹ • lam) a :=
  lift_map_weylCoweightHom (IsKilling.rootSystem P.𝔱𝔨) (fun _ _ ↦ rfl) w lam a

private lemma weyl𝔨SymMap_eq_self_of_mem_linearInvariants
    {a : SymmetricAlgebra ℂ P.𝔱𝔨} (ha : a ∈ TauCeti.linearInvariants P.𝔱𝔨)
    (w : (IsKilling.rootSystem P.𝔱𝔨).weylGroup) :
    P.weyl𝔨SymMap w a = a :=
  TauCeti.SymmetricAlgebra.eq_of_forall_lift_apply_eq fun lam ↦
    (P.lift_weyl𝔨SymMap w lam a).trans ((TauCeti.mem_linearInvariants_iff.mp ha) w⁻¹ lam)

private lemma weylEmbed_symmetricAlgebra_map_𝔱𝔨 (w : (IsKilling.rootSystem P.𝔱𝔨).weylGroup)
    (a : SymmetricAlgebra ℂ P.𝔱𝔨) :
    SymmetricAlgebra.map ℂ (P.weylGroupIn𝔨 (P.weylEmbed w)) (SymmetricAlgebra.map ℂ P.𝔱𝔨To𝔱In𝔨 a) =
      SymmetricAlgebra.map ℂ P.𝔱𝔨To𝔱In𝔨 (P.weyl𝔨SymMap w a) :=
  symmetricAlgebra_map_comp_comm (P.weylGroupIn𝔨 (P.weylEmbed w))
    (weylCoweightHom (IsKilling.rootSystem P.𝔱𝔨) w).toLinearMap P.𝔱𝔨To𝔱In𝔨 P.𝔱𝔨To𝔱In𝔨
    (LinearMap.ext fun t ↦
      (congrArg (P.weylGroupIn𝔨 (P.weylEmbed w)) (P.𝔱𝔨To𝔱In𝔨_apply t)).trans
        ((P.weylGroupIn𝔨_weylEmbed_𝔱𝔨 w t).trans (P.𝔱𝔨To𝔱In𝔨_apply _).symm)) a

private lemma weylEmbed_symmetricAlgebra_map_center (w : (IsKilling.rootSystem P.𝔱𝔨).weylGroup)
    (b : SymmetricAlgebra ℂ (center ℂ P.𝔨)) :
    SymmetricAlgebra.map ℂ (P.weylGroupIn𝔨 (P.weylEmbed w))
        (SymmetricAlgebra.map ℂ P.center𝔨To𝔱In𝔨 b) =
      SymmetricAlgebra.map ℂ P.center𝔨To𝔱In𝔨 b :=
  symmetricAlgebra_map_comp_fix (P.weylGroupIn𝔨 (P.weylEmbed w)) P.center𝔨To𝔱In𝔨
    (LinearMap.ext fun z ↦
      (congrArg (P.weylGroupIn𝔨 (P.weylEmbed w)) (P.center𝔨To𝔱In𝔨_apply z)).trans
        ((P.weylGroupIn𝔨_weylEmbed_center w z).trans (P.center𝔨To𝔱In𝔨_apply z).symm)) b

private noncomputable def weyl𝔨Reynolds
    [Fintype (IsKilling.rootSystem P.𝔱𝔨).weylGroup] :
    SymmetricAlgebra ℂ P.𝔱𝔨 →ₗ[ℂ] TauCeti.linearInvariants P.𝔱𝔨 where
  toFun a :=
    ⟨(Fintype.card (IsKilling.rootSystem P.𝔱𝔨).weylGroup : ℂ)⁻¹ •
        ∑ w : (IsKilling.rootSystem P.𝔱𝔨).weylGroup, P.weyl𝔨SymMap w a,
      (TauCeti.mem_linearInvariants_iff).mpr fun u lam ↦
        lift_weylCoweightHom_sum_inv (IsKilling.rootSystem P.𝔱𝔨) (fun _ _ ↦ rfl) a u lam⟩
  map_add' a b := Subtype.ext <| by
    simp only [Subalgebra.coe_add, map_add, Finset.sum_add_distrib, smul_add]
  map_smul' c a := Subtype.ext <| by
    simp only [SetLike.val_smul, RingHom.id_apply, map_smul, ← Finset.smul_sum]
    exact smul_comm _ _ _

private lemma weyl𝔨Reynolds_coe_apply
    [Fintype (IsKilling.rootSystem P.𝔱𝔨).weylGroup] (a : SymmetricAlgebra ℂ P.𝔱𝔨) :
    ((P.weyl𝔨Reynolds a : TauCeti.linearInvariants P.𝔱𝔨) : SymmetricAlgebra ℂ P.𝔱𝔨) =
      (Fintype.card (IsKilling.rootSystem P.𝔱𝔨).weylGroup : ℂ)⁻¹ •
        ∑ w : (IsKilling.rootSystem P.𝔱𝔨).weylGroup, P.weyl𝔨SymMap w a := rfl

private lemma weyl𝔨Reynolds_coe
    [Fintype (IsKilling.rootSystem P.𝔱𝔨).weylGroup] (a : TauCeti.linearInvariants P.𝔱𝔨) :
    P.weyl𝔨Reynolds a.1 = a := by
  apply Subtype.ext
  rw [P.weyl𝔨Reynolds_coe_apply]
  have hfix : ∀ w : (IsKilling.rootSystem P.𝔱𝔨).weylGroup, P.weyl𝔨SymMap w a.1 = a.1 :=
    P.weyl𝔨SymMap_eq_self_of_mem_linearInvariants a.2
  have hcard : (Fintype.card (IsKilling.rootSystem P.𝔱𝔨).weylGroup : ℂ)⁻¹ *
      (Fintype.card (IsKilling.rootSystem P.𝔱𝔨).weylGroup : ℂ) = 1 :=
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  simp_rw [hfix, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    hcard, one_smul]

/-- Algebra equivalence `S(P.𝔱𝔨)^{W_𝔨} ⊗ S(Z(P.𝔨)) ≃ₐ[ℂ] S(P.𝔱In𝔨)^{W_𝔨}`. -/
noncomputable def symProdInvariantsEquiv :
    TauCeti.linearInvariants P.𝔱𝔨 ⊗[ℂ] SymmetricAlgebra ℂ (center ℂ P.𝔨) ≃ₐ[ℂ]
      P.weylInvariantsIn𝔨 :=
  let _ := RootPairing.finite_weylGroup (IsKilling.rootSystem P.𝔱𝔨)
  let _ := Fintype.ofFinite (IsKilling.rootSystem P.𝔱𝔨).weylGroup
  absSymProdInvariantsEquiv P.𝔱In𝔨EquivProd.toLinearEquiv P.𝔱𝔨To𝔱In𝔨 P.center𝔨To𝔱In𝔨
    P.𝔱𝔨To𝔱In𝔨_apply P.center𝔨To𝔱In𝔨_apply P.weylGroupIn𝔨 P.weylEmbed P.weyl𝔨SymMap
    (TauCeti.linearInvariants P.𝔱𝔨) (fun a w ↦ P.weyl𝔨SymMap_eq_self_of_mem_linearInvariants a.2 w)
    P.weyl𝔨Reynolds P.weyl𝔨Reynolds_coe_apply P.weyl𝔨Reynolds_coe
    P.weylEmbed_symmetricAlgebra_map_𝔱𝔨 P.weylEmbed_symmetricAlgebra_map_center

/-- Harish-Chandra algebra isomorphism `Z(U(P.𝔨)) ≃ₐ[ℂ] S(P.𝔱In𝔨)^{W_𝔨}` for an arbitrary
equal-rank complex reductive symmetric pair. -/
noncomputable def equalRankHarishChandra :
    Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ P.𝔨) ≃ₐ[ℂ]
      P.weylInvariantsIn𝔨 :=
  let _ := P.instHasCentralRadical𝔨
  ((centerMapEquiv (LieAlgebra.reductiveProdEquiv ℂ P.𝔨)).trans
    (lieProdCenterEquiv ℂ P.𝔨ss (center ℂ P.𝔨))).trans <|
    (Algebra.TensorProduct.congr
      (TauCeti.harishChandraLinearIso P.b𝔨)
      (abelianCenterEquivSymm (L := center ℂ P.𝔨))).trans P.symProdInvariantsEquiv

lemma coe_symProdInvariantsEquiv_apply
    (x : TauCeti.linearInvariants P.𝔱𝔨 ⊗[ℂ] SymmetricAlgebra ℂ (center ℂ P.𝔨)) :
    (P.symProdInvariantsEquiv x : SymmetricAlgebra ℂ P.𝔱In𝔨) =
      P.symProdEquivSym
        (TensorProduct.map (TauCeti.linearInvariants P.𝔱𝔨).val.toLinearMap LinearMap.id x) :=
  absVal_symProdInvariantsAlgHom_apply P.𝔱In𝔨EquivProd.toLinearEquiv P.𝔱𝔨To𝔱In𝔨 P.center𝔨To𝔱In𝔨
    P.𝔱𝔨To𝔱In𝔨_apply P.center𝔨To𝔱In𝔨_apply P.weylGroupIn𝔨 P.weylEmbed P.weyl𝔨SymMap
    (TauCeti.linearInvariants P.𝔱𝔨) (fun a w ↦ P.weyl𝔨SymMap_eq_self_of_mem_linearInvariants a.2 w)
    P.weylEmbed_symmetricAlgebra_map_𝔱𝔨 P.weylEmbed_symmetricAlgebra_map_center x

lemma coe_equalRankHarishChandra_symm_symProd_tmul
    (a : TauCeti.linearInvariants P.𝔱𝔨) (b : SymmetricAlgebra ℂ (center ℂ P.𝔨)) :
    ((P.equalRankHarishChandra.symm (P.symProdInvariantsEquiv (a ⊗ₜ[ℂ] b)) :
        Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ P.𝔨)) :
        UniversalEnvelopingAlgebra ℂ P.𝔨) =
      TauCeti.UniversalEnvelopingAlgebra.map ℂ P.𝔨ss.incl
          ((TauCeti.harishChandraLinearIso P.b𝔨).symm a).1 *
        TauCeti.UniversalEnvelopingAlgebra.map ℂ (center ℂ P.𝔨).incl
          (TauCeti.UniversalEnvelopingAlgebra.symmetricAlgebraEquiv ℂ (center ℂ P.𝔨) b) := by
  let _ := P.instHasCentralRadical𝔨
  have hstep : P.equalRankHarishChandra.symm (P.symProdInvariantsEquiv (a ⊗ₜ[ℂ] b)) =
      (centerMapEquiv (LieAlgebra.reductiveProdEquiv ℂ P.𝔨)).symm
        ((lieProdCenterEquiv ℂ P.𝔨ss (center ℂ P.𝔨)).symm
          ((TauCeti.harishChandraLinearIso P.b𝔨).symm a ⊗ₜ[ℂ]
            (abelianCenterEquivSymm (L := center ℂ P.𝔨)).symm b)) := by
    rw [AlgEquiv.symm_apply_eq]
    unfold equalRankHarishChandra
    simp only [AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
    change P.symProdInvariantsEquiv (a ⊗ₜ[ℂ] b) =
      P.symProdInvariantsEquiv
        ((TauCeti.harishChandraLinearIso P.b𝔨) ((TauCeti.harishChandraLinearIso P.b𝔨).symm a) ⊗ₜ[ℂ]
          abelianCenterEquivSymm (abelianCenterEquivSymm.symm b))
    exact congrArg P.symProdInvariantsEquiv
      (congrArg₂ (· ⊗ₜ[ℂ] ·)
        ((TauCeti.harishChandraLinearIso P.b𝔨).apply_symm_apply a).symm
        ((abelianCenterEquivSymm (L := center ℂ P.𝔨)).apply_symm_apply b).symm)
  refine (congrArg (fun z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ P.𝔨) ↦
    (z : UniversalEnvelopingAlgebra ℂ P.𝔨)) hstep).trans ?_
  refine (coe_centerMapEquiv_symm_lieProdCenterEquiv_symm
    (LieAlgebra.reductiveProdEquiv ℂ P.𝔨)
    ((TauCeti.harishChandraLinearIso P.b𝔨).symm a) b).trans ?_
  have h1 : (LieAlgebra.reductiveProdEquiv ℂ P.𝔨).symm.toLieHom.comp
      (LieHom.inl ℂ P.𝔨ss (center ℂ P.𝔨)) = P.𝔨ss.incl := by
    ext x; simp [LieAlgebra.reductiveProdEquiv_symm_apply]
  have h2 : (LieAlgebra.reductiveProdEquiv ℂ P.𝔨).symm.toLieHom.comp
      (LieHom.inr ℂ P.𝔨ss (center ℂ P.𝔨)) = (center ℂ P.𝔨).incl := by
    ext z; simp [LieAlgebra.reductiveProdEquiv_symm_apply]
  rw [h1, h2]

/-- Filtration preservation for `equalRankHarishChandra.symm`: polynomials of word degree `≤ d`
map into `pbwFiltration ℂ P.𝔨 d`. -/
theorem equalRankHarishChandra_symm_mem_pbwFiltration {d : ℕ} {p : P.weylInvariantsIn𝔨}
    (hp : p.1 ∈ TauCeti.Algebra.wordFiltration (SymmetricAlgebra.ι ℂ P.𝔱In𝔨) d) :
    ((P.equalRankHarishChandra.symm p :
        Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ P.𝔨)) :
        UniversalEnvelopingAlgebra ℂ P.𝔨) ∈
      TauCeti.UniversalEnvelopingAlgebra.pbwFiltration ℂ P.𝔨 d := by
  have := RootPairing.finite_weylGroup (IsKilling.rootSystem P.𝔱𝔨)
  let _ := Fintype.ofFinite (IsKilling.rootSystem P.𝔱𝔨).weylGroup
  exact absHarishChandra_symm_mem_pbwFiltration
    P.𝔱In𝔨EquivProd.toLinearEquiv P.𝔱𝔨To𝔱In𝔨 P.center𝔨To𝔱In𝔨
    P.𝔱𝔨To𝔱In𝔨_apply P.center𝔨To𝔱In𝔨_apply P.𝔨ss.incl (center ℂ P.𝔨).incl
    P.weylGroupIn𝔨 P.weylEmbed (TauCeti.linearInvariants P.𝔱𝔨) P.weyl𝔨Reynolds
    (fun i a ha ↦ by
      rw [P.weyl𝔨Reynolds_coe_apply]
      exact absMap_sum_mem_wordFiltration
        (fun w ↦ (weylCoweightHom (IsKilling.rootSystem P.𝔱𝔨) w).toLinearMap) ha)
    (TauCeti.harishChandraLinearIso P.b𝔨)
    (fun {i a} ha ↦ (TauCeti.harishChandraLinearIso_symm_mem_pbwFiltration P.b𝔨 a).mpr ha)
    P.symProdInvariantsEquiv
    (fun q ↦ by
      apply P.symProdInvariantsEquiv.injective
      apply Subtype.ext
      refine (congrArg Subtype.val (P.symProdInvariantsEquiv.apply_symm_apply q)).trans ?_
      refine (absSymProdEquivSym_retract_eq P.𝔱In𝔨EquivProd.toLinearEquiv P.𝔱𝔨To𝔱In𝔨
        P.center𝔨To𝔱In𝔨 P.𝔱𝔨To𝔱In𝔨_apply P.center𝔨To𝔱In𝔨_apply P.weylGroupIn𝔨 P.weylEmbed
        P.weyl𝔨SymMap (TauCeti.linearInvariants P.𝔱𝔨) P.weyl𝔨Reynolds P.weyl𝔨Reynolds_coe_apply
        P.weylEmbed_symmetricAlgebra_map_𝔱𝔨 P.weylEmbed_symmetricAlgebra_map_center q).symm.trans ?_
      exact (P.coe_symProdInvariantsEquiv_apply _).symm)
    P.equalRankHarishChandra
    P.coe_equalRankHarishChandra_symm_symProd_tmul
    hp

end ReductiveHarishChandra

end EqualRankSymmetricPair

end Papers.arxiv_2411_11663
