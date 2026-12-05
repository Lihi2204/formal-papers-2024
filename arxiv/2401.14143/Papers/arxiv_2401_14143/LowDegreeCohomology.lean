module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Biswadeep Karmakar, Deepanshi Saraf,
   Mahender Singh, "Generalized (co)homology of symmetric quandles over homogeneous Beck
   modules", arXiv:2401.14143 (arXiv:2401.14143v1), https://arxiv.org/abs/2401.14143, DOI:
   https://doi.org/10.1016/j.jpaa.2025.107956. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_14143.Cohomology

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Low-Degree Symmetric Rack and Symmetric Quandle Cohomology

Explicit function-level 1-cochain, 2-cocycle, and 2-coboundary submodules for generalized symmetric
rack and symmetric quandle cohomology, canonical additive equivalences for `H^2_{SR}` and
`H^2_{SQ}`, the Kamada--Oshiro specialization to trivial coefficients `SymRackAlgebra.TrivialMod`
and `SymQuandleAlgebra.TrivialMod` (including vanishing of `∂_1 = 0`), and concrete non-vacuity
benchmarks, following Section 6 of
Karmakar--Saraf--Singh (`arXiv:2401.14143v1`).

## Main declarations

* `SymRackOneCochain`, `SymRackTwoCocycle`, `SymRackOneCochain.twoCoboundaryMap`,
  `SymRackTwoCoboundary`, `SymRackCochain.equivOne`, `SymRackCochain.kerDTwoEquivTwoCocycle`,
  `SymRackCohomology₂.equivTwoCocycleQuot`, and `SymQuandle*` counterparts.
* `mem_symRackTwoCocycle_trivialMod_iff`, `mem_symRackOneCochain_trivialMod_iff`,
  `SymRackOneCochain.twoCoboundaryMap_trivialMod_apply`, `mem_symRackTwoCoboundary_trivialMod_iff`,
  `SymRackHomologyChain.d_zero_trivialMod`, and `SymQuandle*` counterparts.
* `TrivialFourTwoOrbits`, `nontrivial_symRackCohomology₂_trivialSwapBool`,
  `nontrivial_symQuandleCohomology₂_trivialFour`.

## Source correspondence

* `2024Jan25gencohomsymmetricracks.tex` (`arXiv:2401.14143v1`):
  - Section 6, Remark (`lines 1065–1068`): `mem_symRackTwoCocycle_trivialMod_iff`,
    `mem_symRackOneCochain_trivialMod_iff`, `SymRackOneCochain.twoCoboundaryMap_trivialMod_apply`,
    `mem_symRackTwoCoboundary_trivialMod_iff`, `SymRackHomologyChain.d_zero_trivialMod`, and
    `SymQuandle*` counterparts.
  - Section 6, Remark (`lines 1070–1079`): `SymRackOneCochain`, `SymRackTwoCocycle`,
    `SymRackOneCochain.twoCoboundaryMap`, `SymRackTwoCoboundary`, `SymRackCochain.equivOne`,
    `SymRackCochain.kerDTwoEquivTwoCocycle`, `SymRackCohomology₂.equivTwoCocycleQuot`, and
    `SymQuandle*` counterparts.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_14143
open Quandle
open scoped Quandles
universe u v

/-! ### Explicit 2-Cocycle and 2-Coboundary Characterizations -/

section ExplicitTwoCocycles
private theorem le_ker_comp_mkQ {R : Type*} [Ring R] {C : Type*} [AddCommGroup C] [Module R C]
    {P : Type*} [AddCommGroup P] [Module R P] (D : Submodule R C) (f : (C ⧸ D) →ₗ[R] P) :
    D ≤ LinearMap.ker (f.comp D.mkQ) := by
  intro c hc; rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
    (Submodule.Quotient.mk_eq_zero D).mpr hc, map_zero]

section SymRackTwoCocycle
variable (X : Type u) [SymmetricRack X] (A : Type v) [AddCommGroup A] [Module (SymRackAlgebra X) A]

/-- Explicit `ℤ`-submodule of symmetric rack 1-cochains
`{ v : X → A | ∀ x, η_x • v x = v (ρ(x)) }`. -/
def SymRackOneCochain : Submodule ℤ (X → A) where
  carrier := { v : X → A | ∀ x : X, SymRackAlgebra.eta x • v x = v (SymmetricRack.symm x) }
  zero_mem' x := by simp
  add_mem' ha hb x := by simp only [Pi.add_apply, smul_add, ha x, hb x]
  smul_mem' k _ hv x := by simp only [Pi.smul_apply, smul_comm _ k, hv x]

/-- Explicit `ℤ`-submodule of symmetric rack 2-cocycles `κ : X → X → A` satisfying the three
defining equations in left-acting convention `y ◃ x` for `x * y`. -/
def SymRackTwoCocycle : Submodule ℤ (X → X → A) where
  carrier := { κ : X → X → A |
    (∀ x₁ x₂ x₃ : X, -(SymRackAlgebra.phi (x₃ ◃ x₁) (x₃ ◃ x₂) • κ x₁ x₃) +
      SymRackAlgebra.phi (x₂ ◃ x₁) x₃ • κ x₁ x₂ + κ (x₂ ◃ x₁) x₃ - κ (x₃ ◃ x₁) (x₃ ◃ x₂) -
      SymRackAlgebra.psi (x₃ ◃ x₁) (x₃ ◃ x₂) • κ x₂ x₃ = 0) ∧
    (∀ x₁ x₂ : X, SymRackAlgebra.eta (x₂ ◃ x₁) • κ x₁ x₂ - κ (SymmetricRack.symm x₁) x₂ = 0) ∧
    (∀ x₁ x₂ : X, SymRackAlgebra.phi x₁ x₂ • κ (x₂ ◃ x₁) (SymmetricRack.symm x₂) + κ x₁ x₂ = 0) }
  zero_mem' := ⟨fun _ _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  add_mem' {κ₁ κ₂} h₁ h₂ :=
    ⟨fun x₁ x₂ x₃ ↦ by
      rw [← add_zero (0 : A)]; nth_rw 1 [← h₁.1 x₁ x₂ x₃]; rw [← h₂.1 x₁ x₂ x₃]
      simp only [Pi.add_apply, smul_add]; abel,
     fun x₁ x₂ ↦ by
      rw [← add_zero (0 : A)]; nth_rw 1 [← h₁.2.1 x₁ x₂]; rw [← h₂.2.1 x₁ x₂]
      simp only [Pi.add_apply, smul_add]; abel,
     fun x₁ x₂ ↦ by
      rw [← add_zero (0 : A)]; nth_rw 1 [← h₁.2.2 x₁ x₂]; rw [← h₂.2.2 x₁ x₂]
      simp only [Pi.add_apply, smul_add]; abel⟩
  smul_mem' k {κ} h :=
    ⟨fun x₁ x₂ x₃ ↦ by
      simp only [Pi.smul_apply, smul_comm _ k]
      rw [← smul_neg, ← smul_add, ← smul_add, ← smul_sub, ← smul_sub, h.1 x₁ x₂ x₃, smul_zero],
     fun x₁ x₂ ↦ by simp only [Pi.smul_apply, smul_comm _ k, ← smul_sub, h.2.1 x₁ x₂, smul_zero],
     fun x₁ x₂ ↦ by simp only [Pi.smul_apply, smul_comm _ k, ← smul_add, h.2.2 x₁ x₂, smul_zero]⟩

variable {X A}
theorem symRackOneCochain_def :
    (SymRackOneCochain X A : Set (X → A)) =
      { v : X → A | ∀ x : X, SymRackAlgebra.eta x • v x = v (SymmetricRack.symm x) } := (rfl)
@[simp] theorem mem_symRackOneCochain_iff {v : X → A} :
    v ∈ SymRackOneCochain X A ↔
      ∀ x : X, SymRackAlgebra.eta x • v x = v (SymmetricRack.symm x) := (Iff.rfl)
theorem symRackTwoCocycle_def :
    (SymRackTwoCocycle X A : Set (X → X → A)) = { κ : X → X → A |
      (∀ x₁ x₂ x₃ : X, -(SymRackAlgebra.phi (x₃ ◃ x₁) (x₃ ◃ x₂) • κ x₁ x₃) +
        SymRackAlgebra.phi (x₂ ◃ x₁) x₃ • κ x₁ x₂ + κ (x₂ ◃ x₁) x₃ - κ (x₃ ◃ x₁) (x₃ ◃ x₂) -
        SymRackAlgebra.psi (x₃ ◃ x₁) (x₃ ◃ x₂) • κ x₂ x₃ = 0) ∧
      (∀ x₁ x₂ : X, SymRackAlgebra.eta (x₂ ◃ x₁) • κ x₁ x₂ - κ (SymmetricRack.symm x₁) x₂ = 0) ∧
      (∀ x₁ x₂ : X,
        SymRackAlgebra.phi x₁ x₂ • κ (x₂ ◃ x₁) (SymmetricRack.symm x₂) + κ x₁ x₂ = 0) } := (rfl)
@[simp] theorem mem_symRackTwoCocycle_iff {κ : X → X → A} :
    κ ∈ SymRackTwoCocycle X A ↔
      (∀ x₁ x₂ x₃ : X, -(SymRackAlgebra.phi (x₃ ◃ x₁) (x₃ ◃ x₂) • κ x₁ x₃) +
        SymRackAlgebra.phi (x₂ ◃ x₁) x₃ • κ x₁ x₂ + κ (x₂ ◃ x₁) x₃ - κ (x₃ ◃ x₁) (x₃ ◃ x₂) -
        SymRackAlgebra.psi (x₃ ◃ x₁) (x₃ ◃ x₂) • κ x₂ x₃ = 0) ∧
      (∀ x₁ x₂ : X, SymRackAlgebra.eta (x₂ ◃ x₁) • κ x₁ x₂ - κ (SymmetricRack.symm x₁) x₂ = 0) ∧
      (∀ x₁ x₂ : X,
        SymRackAlgebra.phi x₁ x₂ • κ (x₂ ◃ x₁) (SymmetricRack.symm x₂) + κ x₁ x₂ = 0) := (Iff.rfl)

/-- Canonical `ℤ`-linear equivalence identifying `SymRackCochain X A 1` with
`SymRackOneCochain X A`. -/
noncomputable def SymRackCochain.equivOne :
    SymRackCochain X A 1 ≃ₗ[ℤ] SymRackOneCochain X A :=
  LinearEquiv.ofLinearMap
    { toFun := fun f ↦ ⟨fun x ↦ f (SymRackQuotChain.mk (Finsupp.single ![x] 1)),
        (SymRack.rackDegenSubmodule_one_le_ker_iff _ _).mp (le_ker_comp_mkQ (SymRackDegen X 1) f)⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    { toFun := fun v ↦ SymRackQuotChain.lift (SymRack.liftChain fun y ↦ v.1 (y 0)) <| by
        rw [SymRack.rackDegenSubmodule_one_le_ker_iff]; intro x
        simpa only [RingHom.id_apply, SymRack.liftChain_single, one_smul,
          Matrix.cons_val_zero] using v.2 x
      map_add' := fun _ _ ↦ SymRackQuotChain.hom_ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ SymRackQuotChain.hom_ext fun _ ↦ by simp }
    (LinearMap.ext fun _ ↦ Subtype.ext <| funext fun _ ↦ by simp)
    (LinearMap.ext fun f ↦ SymRackQuotChain.hom_ext fun y ↦ by
      have hy : y = ![y 0] := by funext k; fin_cases k; rfl
      change SymRackQuotChain.lift (SymRack.liftChain fun z ↦
        f (SymRackQuotChain.mk (Finsupp.single ![z 0] 1))) _
        (SymRackQuotChain.mk (Finsupp.single y 1)) = f (SymRackQuotChain.mk (Finsupp.single y 1))
      rw [SymRackQuotChain.lift_mk, SymRack.liftChain_single, one_smul, ← hy])
@[simp] theorem SymRackCochain.equivOne_apply (f : SymRackCochain X A 1) (x : X) :
    (SymRackCochain.equivOne (X := X) (A := A) f : X → A) x =
      f (SymRackQuotChain.mk (Finsupp.single ![x] 1)) := (rfl)
@[simp] theorem SymRackCochain.equivOne_symm_apply_mk_single
    (v : SymRackOneCochain X A) (x : X) :
    (SymRackCochain.equivOne (X := X) (A := A)).symm v
        (SymRackQuotChain.mk (Finsupp.single ![x] 1)) = v.1 x := by
  change (SymRackCochain.equivOne (X := X) (A := A)
    ((SymRackCochain.equivOne (X := X) (A := A)).symm v) : X → A) x = v.1 x
  rw [LinearEquiv.apply_symm_apply]

/-- Canonical `ℤ`-linear equivalence identifying the 2-cocycle kernel
`ker (SymRackCochain.dSucc 1)` with `SymRackTwoCocycle X A`. -/
noncomputable def SymRackCochain.kerDTwoEquivTwoCocycle :
    LinearMap.ker (SymRackCochain.dSucc (X := X) (A := A) 1) ≃ₗ[ℤ] SymRackTwoCocycle X A :=
  LinearEquiv.ofLinearMap
    { toFun := fun ⟨f, hf⟩ ↦ ⟨fun x y ↦ f (SymRackQuotChain.mk (Finsupp.single ![x, y] 1)), by
        have hker := (SymRack.rackDegenSubmodule_two_le_ker_iff _ _).mp
          (le_ker_comp_mkQ (SymRackDegen X 2) f)
        refine ⟨fun x₁ x₂ x₃ ↦ ?_, fun x₁ x₂ ↦ sub_eq_zero.mpr (hker.1 x₁ x₂), hker.2⟩
        have h3 : SymRackCochain.dSucc 1 f
            (SymRackQuotChain.mk (Finsupp.single ![x₁, x₂, x₃] 1)) = 0 := by
          rw [LinearMap.mem_ker.mp hf]; rfl
        rw [SymRackCochain.dSucc_apply, SymRackQuotChain.dSucc_one_mk, map_sub, map_sub, map_add,
          map_add, map_neg, map_smul, map_smul, map_smul] at h3; exact h3⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    { toFun := fun κ ↦ ⟨SymRackQuotChain.lift (SymRack.liftChain fun y ↦ κ.1 (y 0) (y 1)) <| by
          rw [SymRack.rackDegenSubmodule_two_le_ker_iff]; refine ⟨fun x₁ x₂ ↦ ?_, fun x₁ x₂ ↦ ?_⟩
          · simpa only [RingHom.id_apply, SymRack.liftChain_single, one_smul, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_fin_one] using sub_eq_zero.mp (κ.2.2.1 x₁ x₂)
          · simpa only [RingHom.id_apply, SymRack.liftChain_single, one_smul, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_fin_one] using κ.2.2.2 x₁ x₂, by
        rw [LinearMap.mem_ker]; refine SymRackQuotChain.hom_ext fun y ↦ ?_
        have hy : y = ![y 0, y 1, y 2] := by funext k; fin_cases k <;> rfl
        rw [hy, SymRackCochain.dSucc_apply, SymRackQuotChain.dSucc_one_mk, map_sub, map_sub,
          map_add, map_add, map_neg, map_smul, map_smul, map_smul]
        simpa only [SymRackQuotChain.lift_mk, SymRack.liftChain_single, one_smul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          LinearMap.zero_apply] using κ.2.1 (y 0) (y 1) (y 2)⟩
      map_add' := fun _ _ ↦ Subtype.ext <| SymRackQuotChain.hom_ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ Subtype.ext <| SymRackQuotChain.hom_ext fun _ ↦ by simp }
    (LinearMap.ext fun _ ↦ Subtype.ext <| funext fun _ ↦ funext fun _ ↦ by simp)
    (LinearMap.ext fun ⟨f, _⟩ ↦ Subtype.ext <| SymRackQuotChain.hom_ext fun y ↦ by
      have hy : y = ![y 0, y 1] := by funext k; fin_cases k <;> rfl
      change SymRackQuotChain.lift (SymRack.liftChain fun z ↦
        f (SymRackQuotChain.mk (Finsupp.single ![z 0, z 1] 1))) _
        (SymRackQuotChain.mk (Finsupp.single y 1)) = f (SymRackQuotChain.mk (Finsupp.single y 1))
      rw [SymRackQuotChain.lift_mk, SymRack.liftChain_single, one_smul, ← hy])
@[simp] theorem SymRackCochain.kerDTwoEquivTwoCocycle_apply
    (f : LinearMap.ker (SymRackCochain.dSucc (X := X) (A := A) 1)) (x y : X) :
    (SymRackCochain.kerDTwoEquivTwoCocycle (X := X) (A := A) f : X → X → A) x y =
      f.1 (SymRackQuotChain.mk (Finsupp.single ![x, y] 1)) := (rfl)
@[simp] theorem SymRackCochain.kerDTwoEquivTwoCocycle_symm_apply_mk_single
    (κ : SymRackTwoCocycle X A) (x y : X) :
    ((SymRackCochain.kerDTwoEquivTwoCocycle (X := X) (A := A)).symm κ).1
        (SymRackQuotChain.mk (Finsupp.single ![x, y] 1)) = κ.1 x y := by
  change (SymRackCochain.kerDTwoEquivTwoCocycle (X := X) (A := A)
    ((SymRackCochain.kerDTwoEquivTwoCocycle (X := X) (A := A)).symm κ) : X → X → A) x y = κ.1 x y
  rw [LinearEquiv.apply_symm_apply]

/-- Explicit 2-coboundary map `SymRackOneCochain X A →ₗ[ℤ] SymRackTwoCocycle X A` sending
`v ↦ (x, y) ↦ ϕ_{x,y} • v x + ψ_{x,y} • v y - v (y ◃ x)`. -/
def SymRackOneCochain.twoCoboundaryMap :
    SymRackOneCochain X A →ₗ[ℤ] SymRackTwoCocycle X A where
  toFun v := ⟨fun x y ↦
    SymRackAlgebra.phi x y • v.1 x + SymRackAlgebra.psi x y • v.1 y - v.1 (y ◃ x), by
      let f : SymRackCochain X A 1 := (SymRackCochain.equivOne (X := X) (A := A)).symm v
      have hdf : SymRackCochain.dSucc 0 f ∈
          LinearMap.ker (SymRackCochain.dSucc (X := X) (A := A) 1) :=
        LinearMap.mem_ker.mpr <| LinearMap.congr_fun (SymRackCochain.dSucc_comp_dSucc 0) f
      have heq : (SymRackCochain.kerDTwoEquivTwoCocycle (X := X) (A := A)
          ⟨SymRackCochain.dSucc 0 f, hdf⟩ : X → X → A) = fun x y ↦
          SymRackAlgebra.phi x y • v.1 x + SymRackAlgebra.psi x y • v.1 y - v.1 (y ◃ x) := by
        funext x y; rw [SymRackCochain.kerDTwoEquivTwoCocycle_apply, SymRackCochain.dSucc_apply,
          SymRackQuotChain.dSucc_zero_mk, map_add, map_sub, map_smul, map_smul]
        dsimp only [f]; repeat rw [SymRackCochain.equivOne_symm_apply_mk_single]
        abel
      exact heq ▸ (SymRackCochain.kerDTwoEquivTwoCocycle (X := X) (A := A) ⟨_, hdf⟩).2⟩
  map_add' _ _ := Subtype.ext <| funext fun _ ↦ funext fun _ ↦ by
    simp only [Submodule.coe_add, Pi.add_apply, smul_add]; abel
  map_smul' k _ := Subtype.ext <| funext fun _ ↦ funext fun _ ↦ by
    simp only [SetLike.val_smul, Pi.smul_apply, RingHom.id_apply, smul_comm _ k, ← smul_add,
      ← smul_sub]
theorem SymRackOneCochain.twoCoboundaryMap_def (v : SymRackOneCochain X A) :
    (SymRackOneCochain.twoCoboundaryMap (X := X) (A := A) v : X → X → A) = fun x y ↦
      SymRackAlgebra.phi x y • v.1 x + SymRackAlgebra.psi x y • v.1 y - v.1 (y ◃ x) := (rfl)
@[simp] theorem SymRackOneCochain.twoCoboundaryMap_apply (v : SymRackOneCochain X A) (x y : X) :
    (SymRackOneCochain.twoCoboundaryMap (X := X) (A := A) v : X → X → A) x y =
      SymRackAlgebra.phi x y • v.1 x + SymRackAlgebra.psi x y • v.1 y - v.1 (y ◃ x) := (rfl)

variable (X A) in
/-- `ℤ`-submodule of symmetric rack 2-coboundaries inside `SymRackTwoCocycle X A`. -/
def SymRackTwoCoboundary : Submodule ℤ (SymRackTwoCocycle X A) :=
  LinearMap.range (SymRackOneCochain.twoCoboundaryMap (X := X) (A := A))
theorem symRackTwoCoboundary_def :
    SymRackTwoCoboundary X A =
      LinearMap.range (SymRackOneCochain.twoCoboundaryMap (X := X) (A := A)) := (rfl)
@[simp] theorem mem_symRackTwoCoboundary_iff {κ : SymRackTwoCocycle X A} :
    κ ∈ SymRackTwoCoboundary X A ↔
      ∃ v : SymRackOneCochain X A,
        SymRackOneCochain.twoCoboundaryMap (X := X) (A := A) v = κ := LinearMap.mem_range

/-- Canonical additive equivalence identifying `SymRackCohomology₂ X A` with the explicit
2-cocycle quotient `SymRackTwoCocycle X A ⧸ SymRackTwoCoboundary X A`. -/
noncomputable def SymRackCohomology₂.equivTwoCocycleQuot :
    SymRackCohomology₂ X A ≃+ (SymRackTwoCocycle X A ⧸ SymRackTwoCoboundary X A) :=
  (Submodule.Quotient.equiv
    ((LinearMap.range (SymRackCochain.dSucc (X := X) (A := A) 0)).comap
      (LinearMap.ker (SymRackCochain.dSucc (X := X) (A := A) 1)).subtype)
    (SymRackTwoCoboundary X A) (SymRackCochain.kerDTwoEquivTwoCocycle (X := X) (A := A)) <| by
      ext κ; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
        LinearMap.mem_range, mem_symRackTwoCoboundary_iff]
      constructor
      · rintro ⟨⟨v0, _⟩, ⟨g, hg⟩, rfl⟩
        refine ⟨SymRackCochain.equivOne (X := X) (A := A) g,
          Subtype.ext <| funext fun x ↦ funext fun y ↦ ?_⟩
        rw [SymRackOneCochain.twoCoboundaryMap_apply (X := X) (A := A)]
        change SymRackAlgebra.phi x y • g (SymRackQuotChain.mk (Finsupp.single ![x] 1)) +
            SymRackAlgebra.psi x y • g (SymRackQuotChain.mk (Finsupp.single ![y] 1)) -
            g (SymRackQuotChain.mk (Finsupp.single ![y ◃ x] 1)) =
          v0 (SymRackQuotChain.mk (Finsupp.single ![x, y] 1))
        have hgv := congrArg (fun h : SymRackCochain X A 2 ↦
          h (SymRackQuotChain.mk (Finsupp.single ![x, y] 1))) hg
        dsimp only at hgv; rw [← hgv, SymRackCochain.dSucc_apply, SymRackQuotChain.dSucc_zero_mk,
          map_add, map_sub, map_smul, map_smul]; abel
      · rintro ⟨v, rfl⟩
        let g : SymRackCochain X A 1 := (SymRackCochain.equivOne (X := X) (A := A)).symm v
        have hg : SymRackCochain.dSucc 0 g ∈
            LinearMap.ker (SymRackCochain.dSucc (X := X) (A := A) 1) :=
          LinearMap.mem_ker.mpr <| LinearMap.congr_fun (SymRackCochain.dSucc_comp_dSucc 0) g
        refine ⟨⟨SymRackCochain.dSucc 0 g, hg⟩, ⟨g, rfl⟩,
          Subtype.ext <| funext fun x ↦ funext fun y ↦ ?_⟩
        rw [SymRackOneCochain.twoCoboundaryMap_apply (X := X) (A := A)]
        change SymRackCochain.dSucc 0 g (SymRackQuotChain.mk (Finsupp.single ![x, y] 1)) = _
        rw [SymRackCochain.dSucc_apply, SymRackQuotChain.dSucc_zero_mk, map_add, map_sub,
          map_smul, map_smul]
        dsimp only [g]; repeat rw [SymRackCochain.equivOne_symm_apply_mk_single]
        abel).toAddEquiv
@[simp] theorem SymRackCohomology₂.equivTwoCocycleQuot_mk
    (f : LinearMap.ker (SymRackCochain.dSucc (X := X) (A := A) 1)) :
    SymRackCohomology₂.equivTwoCocycleQuot (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (SymRackCochain.kerDTwoEquivTwoCocycle (X := X) (A := A) f) := (rfl)
@[simp] theorem SymRackCohomology₂.equivTwoCocycleQuot_symm_mk (κ : SymRackTwoCocycle X A) :
    SymRackCohomology₂.equivTwoCocycleQuot.symm (Submodule.Quotient.mk κ) =
      Submodule.Quotient.mk
        ((SymRackCochain.kerDTwoEquivTwoCocycle (X := X) (A := A)).symm κ) := (rfl)
end SymRackTwoCocycle

section SymQuandleTwoCocycle
variable (X : Type u) [SymmetricQuandle X]
  (M : Type v) [AddCommGroup M] [Module (SymQuandleAlgebra X) M]

/-- Explicit `ℤ`-submodule of symmetric quandle 1-cochains
`{ v : X → M | ∀ x, η_x • v x = v (ρ(x)) }`. -/
def SymQuandleOneCochain : Submodule ℤ (X → M) where
  carrier := { v : X → M | ∀ x : X, SymQuandleAlgebra.eta x • v x = v (SymmetricRack.symm x) }
  zero_mem' x := by simp
  add_mem' ha hb x := by simp only [Pi.add_apply, smul_add, ha x, hb x]
  smul_mem' k _ hv x := by simp only [Pi.smul_apply, smul_comm _ k, hv x]

/-- Explicit `ℤ`-submodule of symmetric quandle 2-cocycles `κ : X → X → M` satisfying the symmetric
rack 2-cocycle equations together with the diagonal normalization `κ x x = 0`. -/
def SymQuandleTwoCocycle : Submodule ℤ (X → X → M) where
  carrier := { κ : X → X → M |
    (∀ x₁ x₂ x₃ : X, -(SymQuandleAlgebra.phi (x₃ ◃ x₁) (x₃ ◃ x₂) • κ x₁ x₃) +
      SymQuandleAlgebra.phi (x₂ ◃ x₁) x₃ • κ x₁ x₂ + κ (x₂ ◃ x₁) x₃ - κ (x₃ ◃ x₁) (x₃ ◃ x₂) -
      SymQuandleAlgebra.psi (x₃ ◃ x₁) (x₃ ◃ x₂) • κ x₂ x₃ = 0) ∧
    (∀ x₁ x₂ : X, SymQuandleAlgebra.eta (x₂ ◃ x₁) • κ x₁ x₂ - κ (SymmetricRack.symm x₁) x₂ = 0) ∧
    (∀ x₁ x₂ : X,
      SymQuandleAlgebra.phi x₁ x₂ • κ (x₂ ◃ x₁) (SymmetricRack.symm x₂) + κ x₁ x₂ = 0) ∧
    (∀ x : X, κ x x = 0) }
  zero_mem' := ⟨fun _ _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ ↦ rfl⟩
  add_mem' {κ₁ κ₂} h₁ h₂ :=
    ⟨fun x₁ x₂ x₃ ↦ by
      rw [← add_zero (0 : M)]; nth_rw 1 [← h₁.1 x₁ x₂ x₃]; rw [← h₂.1 x₁ x₂ x₃]
      simp only [Pi.add_apply, smul_add]; abel,
     fun x₁ x₂ ↦ by
      rw [← add_zero (0 : M)]; nth_rw 1 [← h₁.2.1 x₁ x₂]; rw [← h₂.2.1 x₁ x₂]
      simp only [Pi.add_apply, smul_add]; abel,
     fun x₁ x₂ ↦ by
      rw [← add_zero (0 : M)]; nth_rw 1 [← h₁.2.2.1 x₁ x₂]; rw [← h₂.2.2.1 x₁ x₂]
      simp only [Pi.add_apply, smul_add]; abel,
     fun x ↦ by simp only [Pi.add_apply, h₁.2.2.2 x, h₂.2.2.2 x, add_zero]⟩
  smul_mem' k {κ} h :=
    ⟨fun x₁ x₂ x₃ ↦ by
      simp only [Pi.smul_apply, smul_comm _ k]
      rw [← smul_neg, ← smul_add, ← smul_add, ← smul_sub, ← smul_sub, h.1 x₁ x₂ x₃, smul_zero],
     fun x₁ x₂ ↦ by simp only [Pi.smul_apply, smul_comm _ k, ← smul_sub, h.2.1 x₁ x₂, smul_zero],
     fun x₁ x₂ ↦ by simp only [Pi.smul_apply, smul_comm _ k, ← smul_add, h.2.2.1 x₁ x₂, smul_zero],
     fun x ↦ by simp only [Pi.smul_apply, h.2.2.2 x, smul_zero]⟩

variable {X M}
theorem symQuandleOneCochain_def :
    (SymQuandleOneCochain X M : Set (X → M)) =
      { v : X → M | ∀ x : X, SymQuandleAlgebra.eta x • v x = v (SymmetricRack.symm x) } := (rfl)
@[simp] theorem mem_symQuandleOneCochain_iff {v : X → M} :
    v ∈ SymQuandleOneCochain X M ↔
      ∀ x : X, SymQuandleAlgebra.eta x • v x = v (SymmetricRack.symm x) := (Iff.rfl)
theorem symQuandleTwoCocycle_def :
    (SymQuandleTwoCocycle X M : Set (X → X → M)) = { κ : X → X → M |
      (∀ x₁ x₂ x₃ : X, -(SymQuandleAlgebra.phi (x₃ ◃ x₁) (x₃ ◃ x₂) • κ x₁ x₃) +
        SymQuandleAlgebra.phi (x₂ ◃ x₁) x₃ • κ x₁ x₂ + κ (x₂ ◃ x₁) x₃ - κ (x₃ ◃ x₁) (x₃ ◃ x₂) -
        SymQuandleAlgebra.psi (x₃ ◃ x₁) (x₃ ◃ x₂) • κ x₂ x₃ = 0) ∧
      (∀ x₁ x₂ : X,
        SymQuandleAlgebra.eta (x₂ ◃ x₁) • κ x₁ x₂ - κ (SymmetricRack.symm x₁) x₂ = 0) ∧
      (∀ x₁ x₂ : X,
        SymQuandleAlgebra.phi x₁ x₂ • κ (x₂ ◃ x₁) (SymmetricRack.symm x₂) + κ x₁ x₂ = 0) ∧
      (∀ x : X, κ x x = 0) } := (rfl)
@[simp] theorem mem_symQuandleTwoCocycle_iff {κ : X → X → M} :
    κ ∈ SymQuandleTwoCocycle X M ↔
      (∀ x₁ x₂ x₃ : X, -(SymQuandleAlgebra.phi (x₃ ◃ x₁) (x₃ ◃ x₂) • κ x₁ x₃) +
        SymQuandleAlgebra.phi (x₂ ◃ x₁) x₃ • κ x₁ x₂ + κ (x₂ ◃ x₁) x₃ - κ (x₃ ◃ x₁) (x₃ ◃ x₂) -
        SymQuandleAlgebra.psi (x₃ ◃ x₁) (x₃ ◃ x₂) • κ x₂ x₃ = 0) ∧
      (∀ x₁ x₂ : X,
        SymQuandleAlgebra.eta (x₂ ◃ x₁) • κ x₁ x₂ - κ (SymmetricRack.symm x₁) x₂ = 0) ∧
      (∀ x₁ x₂ : X,
        SymQuandleAlgebra.phi x₁ x₂ • κ (x₂ ◃ x₁) (SymmetricRack.symm x₂) + κ x₁ x₂ = 0) ∧
      (∀ x : X, κ x x = 0) := (Iff.rfl)

/-- Canonical `ℤ`-linear equivalence identifying `SymQuandleCochain X M 1` with
`SymQuandleOneCochain X M`. -/
noncomputable def SymQuandleCochain.equivOne :
    SymQuandleCochain X M 1 ≃ₗ[ℤ] SymQuandleOneCochain X M :=
  LinearEquiv.ofLinearMap
    { toFun := fun f ↦ ⟨fun x ↦ f (SymQuandleQuotChain.mk (Finsupp.single ![x] 1)),
        (SymRack.quandleDegenSubmodule_one_le_ker_iff _ _).mp
          (le_ker_comp_mkQ (SymQuandleDegen X 1) f)⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    { toFun := fun v ↦ SymQuandleQuotChain.lift (SymRack.liftChain fun y ↦ v.1 (y 0)) <| by
        rw [SymRack.quandleDegenSubmodule_one_le_ker_iff]; intro x
        simpa only [RingHom.id_apply, SymRack.liftChain_single, one_smul,
          Matrix.cons_val_zero] using v.2 x
      map_add' := fun _ _ ↦ SymQuandleQuotChain.hom_ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ SymQuandleQuotChain.hom_ext fun _ ↦ by simp }
    (LinearMap.ext fun _ ↦ Subtype.ext <| funext fun _ ↦ by simp)
    (LinearMap.ext fun f ↦ SymQuandleQuotChain.hom_ext fun y ↦ by
      have hy : y = ![y 0] := by funext k; fin_cases k; rfl
      change SymQuandleQuotChain.lift (SymRack.liftChain fun z ↦
        f (SymQuandleQuotChain.mk (Finsupp.single ![z 0] 1))) _
        (SymQuandleQuotChain.mk (Finsupp.single y 1)) =
        f (SymQuandleQuotChain.mk (Finsupp.single y 1))
      rw [SymQuandleQuotChain.lift_mk, SymRack.liftChain_single, one_smul, ← hy])
@[simp] theorem SymQuandleCochain.equivOne_apply (f : SymQuandleCochain X M 1) (x : X) :
    (SymQuandleCochain.equivOne (X := X) (M := M) f : X → M) x =
      f (SymQuandleQuotChain.mk (Finsupp.single ![x] 1)) := (rfl)
@[simp] theorem SymQuandleCochain.equivOne_symm_apply_mk_single
    (v : SymQuandleOneCochain X M) (x : X) :
    (SymQuandleCochain.equivOne (X := X) (M := M)).symm v
        (SymQuandleQuotChain.mk (Finsupp.single ![x] 1)) = v.1 x := by
  change (SymQuandleCochain.equivOne (X := X) (M := M)
    ((SymQuandleCochain.equivOne (X := X) (M := M)).symm v) : X → M) x = v.1 x
  rw [LinearEquiv.apply_symm_apply]

/-- Canonical `ℤ`-linear equivalence identifying the 2-cocycle kernel
`ker (SymQuandleCochain.dSucc 1)` with `SymQuandleTwoCocycle X M`. -/
noncomputable def SymQuandleCochain.kerDTwoEquivTwoCocycle :
    LinearMap.ker (SymQuandleCochain.dSucc (X := X) (M := M) 1) ≃ₗ[ℤ] SymQuandleTwoCocycle X M :=
  LinearEquiv.ofLinearMap
    { toFun := fun ⟨f, hf⟩ ↦ ⟨fun x y ↦ f (SymQuandleQuotChain.mk (Finsupp.single ![x, y] 1)), by
        have hker := (SymRack.quandleDegenSubmodule_two_le_ker_iff _ _).mp
          (le_ker_comp_mkQ (SymQuandleDegen X 2) f)
        refine ⟨fun x₁ x₂ x₃ ↦ ?_, fun x₁ x₂ ↦ sub_eq_zero.mpr (hker.1 x₁ x₂),
          hker.2.1, hker.2.2⟩
        have h3 : SymQuandleCochain.dSucc 1 f
            (SymQuandleQuotChain.mk (Finsupp.single ![x₁, x₂, x₃] 1)) = 0 := by
          rw [LinearMap.mem_ker.mp hf]; rfl
        rw [SymQuandleCochain.dSucc_apply, SymQuandleQuotChain.dSucc_one_mk, map_sub, map_sub,
          map_add, map_add, map_neg, map_smul, map_smul, map_smul] at h3; exact h3⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    { toFun := fun κ ↦ ⟨SymQuandleQuotChain.lift (SymRack.liftChain fun y ↦ κ.1 (y 0) (y 1)) <| by
          rw [SymRack.quandleDegenSubmodule_two_le_ker_iff]
          refine ⟨fun x₁ x₂ ↦ ?_, fun x₁ x₂ ↦ ?_, fun x ↦ ?_⟩
          · simpa only [RingHom.id_apply, SymRack.liftChain_single, one_smul, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_fin_one] using sub_eq_zero.mp (κ.2.2.1 x₁ x₂)
          · simpa only [RingHom.id_apply, SymRack.liftChain_single, one_smul, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_fin_one] using κ.2.2.2.1 x₁ x₂
          · simpa only [SymRack.liftChain_single, one_smul, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_fin_one] using κ.2.2.2.2 x, by
        rw [LinearMap.mem_ker]; refine SymQuandleQuotChain.hom_ext fun y ↦ ?_
        have hy : y = ![y 0, y 1, y 2] := by funext k; fin_cases k <;> rfl
        rw [hy, SymQuandleCochain.dSucc_apply, SymQuandleQuotChain.dSucc_one_mk, map_sub, map_sub,
          map_add, map_add, map_neg, map_smul, map_smul, map_smul]
        simpa only [SymQuandleQuotChain.lift_mk, SymRack.liftChain_single, one_smul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          LinearMap.zero_apply] using κ.2.1 (y 0) (y 1) (y 2)⟩
      map_add' := fun _ _ ↦ Subtype.ext <| SymQuandleQuotChain.hom_ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ Subtype.ext <| SymQuandleQuotChain.hom_ext fun _ ↦ by simp }
    (LinearMap.ext fun _ ↦ Subtype.ext <| funext fun _ ↦ funext fun _ ↦ by simp)
    (LinearMap.ext fun ⟨f, _⟩ ↦ Subtype.ext <| SymQuandleQuotChain.hom_ext fun y ↦ by
      have hy : y = ![y 0, y 1] := by funext k; fin_cases k <;> rfl
      change SymQuandleQuotChain.lift (SymRack.liftChain fun z ↦
        f (SymQuandleQuotChain.mk (Finsupp.single ![z 0, z 1] 1))) _
        (SymQuandleQuotChain.mk (Finsupp.single y 1)) =
        f (SymQuandleQuotChain.mk (Finsupp.single y 1))
      rw [SymQuandleQuotChain.lift_mk, SymRack.liftChain_single, one_smul, ← hy])
@[simp] theorem SymQuandleCochain.kerDTwoEquivTwoCocycle_apply
    (f : LinearMap.ker (SymQuandleCochain.dSucc (X := X) (M := M) 1)) (x y : X) :
    (SymQuandleCochain.kerDTwoEquivTwoCocycle (X := X) (M := M) f : X → X → M) x y =
      f.1 (SymQuandleQuotChain.mk (Finsupp.single ![x, y] 1)) := (rfl)
@[simp] theorem SymQuandleCochain.kerDTwoEquivTwoCocycle_symm_apply_mk_single
    (κ : SymQuandleTwoCocycle X M) (x y : X) :
    ((SymQuandleCochain.kerDTwoEquivTwoCocycle (X := X) (M := M)).symm κ).1
        (SymQuandleQuotChain.mk (Finsupp.single ![x, y] 1)) = κ.1 x y := by
  change (SymQuandleCochain.kerDTwoEquivTwoCocycle (X := X) (M := M)
    ((SymQuandleCochain.kerDTwoEquivTwoCocycle (X := X) (M := M)).symm κ) : X → X → M) x y =
    κ.1 x y
  rw [LinearEquiv.apply_symm_apply]

/-- Explicit 2-coboundary map `SymQuandleOneCochain X M →ₗ[ℤ] SymQuandleTwoCocycle X M` sending
`v ↦ (x, y) ↦ ϕ_{x,y} • v x + ψ_{x,y} • v y - v (y ◃ x)`. -/
def SymQuandleOneCochain.twoCoboundaryMap :
    SymQuandleOneCochain X M →ₗ[ℤ] SymQuandleTwoCocycle X M where
  toFun v := ⟨fun x y ↦
    SymQuandleAlgebra.phi x y • v.1 x + SymQuandleAlgebra.psi x y • v.1 y - v.1 (y ◃ x), by
      let f : SymQuandleCochain X M 1 := (SymQuandleCochain.equivOne (X := X) (M := M)).symm v
      have hdf : SymQuandleCochain.dSucc 0 f ∈
          LinearMap.ker (SymQuandleCochain.dSucc (X := X) (M := M) 1) :=
        LinearMap.mem_ker.mpr <| LinearMap.congr_fun (SymQuandleCochain.dSucc_comp_dSucc 0) f
      have heq : (SymQuandleCochain.kerDTwoEquivTwoCocycle (X := X) (M := M)
          ⟨SymQuandleCochain.dSucc 0 f, hdf⟩ : X → X → M) = fun x y ↦
          SymQuandleAlgebra.phi x y • v.1 x + SymQuandleAlgebra.psi x y • v.1 y - v.1 (y ◃ x) := by
        funext x y; rw [SymQuandleCochain.kerDTwoEquivTwoCocycle_apply,
          SymQuandleCochain.dSucc_apply, SymQuandleQuotChain.dSucc_zero_mk, map_add, map_sub,
          map_smul, map_smul]
        dsimp only [f]; repeat rw [SymQuandleCochain.equivOne_symm_apply_mk_single]
        abel
      exact heq ▸ (SymQuandleCochain.kerDTwoEquivTwoCocycle (X := X) (M := M) ⟨_, hdf⟩).2⟩
  map_add' _ _ := Subtype.ext <| funext fun _ ↦ funext fun _ ↦ by
    simp only [Submodule.coe_add, Pi.add_apply, smul_add]; abel
  map_smul' k _ := Subtype.ext <| funext fun _ ↦ funext fun _ ↦ by
    simp only [SetLike.val_smul, Pi.smul_apply, RingHom.id_apply, smul_comm _ k, ← smul_add,
      ← smul_sub]
theorem SymQuandleOneCochain.twoCoboundaryMap_def (v : SymQuandleOneCochain X M) :
    (SymQuandleOneCochain.twoCoboundaryMap (X := X) (M := M) v : X → X → M) = fun x y ↦
      SymQuandleAlgebra.phi x y • v.1 x + SymQuandleAlgebra.psi x y • v.1 y - v.1 (y ◃ x) := (rfl)
@[simp] theorem SymQuandleOneCochain.twoCoboundaryMap_apply
    (v : SymQuandleOneCochain X M) (x y : X) :
    (SymQuandleOneCochain.twoCoboundaryMap (X := X) (M := M) v : X → X → M) x y =
      SymQuandleAlgebra.phi x y • v.1 x + SymQuandleAlgebra.psi x y • v.1 y - v.1 (y ◃ x) := (rfl)

variable (X M) in
/-- `ℤ`-submodule of symmetric quandle 2-coboundaries inside `SymQuandleTwoCocycle X M`. -/
def SymQuandleTwoCoboundary : Submodule ℤ (SymQuandleTwoCocycle X M) :=
  LinearMap.range (SymQuandleOneCochain.twoCoboundaryMap (X := X) (M := M))
theorem symQuandleTwoCoboundary_def :
    SymQuandleTwoCoboundary X M =
      LinearMap.range (SymQuandleOneCochain.twoCoboundaryMap (X := X) (M := M)) := (rfl)
@[simp] theorem mem_symQuandleTwoCoboundary_iff {κ : SymQuandleTwoCocycle X M} :
    κ ∈ SymQuandleTwoCoboundary X M ↔
      ∃ v : SymQuandleOneCochain X M,
        SymQuandleOneCochain.twoCoboundaryMap (X := X) (M := M) v = κ := LinearMap.mem_range

/-- Canonical additive equivalence identifying `SymQuandleCohomology₂ X M` with the explicit
2-cocycle quotient `SymQuandleTwoCocycle X M ⧸ SymQuandleTwoCoboundary X M`. -/
noncomputable def SymQuandleCohomology₂.equivTwoCocycleQuot :
    SymQuandleCohomology₂ X M ≃+ (SymQuandleTwoCocycle X M ⧸ SymQuandleTwoCoboundary X M) :=
  (Submodule.Quotient.equiv
    ((LinearMap.range (SymQuandleCochain.dSucc (X := X) (M := M) 0)).comap
      (LinearMap.ker (SymQuandleCochain.dSucc (X := X) (M := M) 1)).subtype)
    (SymQuandleTwoCoboundary X M)
    (SymQuandleCochain.kerDTwoEquivTwoCocycle (X := X) (M := M)) <| by
      ext κ; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
        LinearMap.mem_range, mem_symQuandleTwoCoboundary_iff]
      constructor
      · rintro ⟨⟨v0, _⟩, ⟨g, hg⟩, rfl⟩
        refine ⟨SymQuandleCochain.equivOne (X := X) (M := M) g,
          Subtype.ext <| funext fun x ↦ funext fun y ↦ ?_⟩
        rw [SymQuandleOneCochain.twoCoboundaryMap_apply (X := X) (M := M)]
        change SymQuandleAlgebra.phi x y • g (SymQuandleQuotChain.mk (Finsupp.single ![x] 1)) +
            SymQuandleAlgebra.psi x y • g (SymQuandleQuotChain.mk (Finsupp.single ![y] 1)) -
            g (SymQuandleQuotChain.mk (Finsupp.single ![y ◃ x] 1)) =
          v0 (SymQuandleQuotChain.mk (Finsupp.single ![x, y] 1))
        have hgv := congrArg (fun h : SymQuandleCochain X M 2 ↦
          h (SymQuandleQuotChain.mk (Finsupp.single ![x, y] 1))) hg
        dsimp only at hgv; rw [← hgv, SymQuandleCochain.dSucc_apply,
          SymQuandleQuotChain.dSucc_zero_mk, map_add, map_sub, map_smul, map_smul]; abel
      · rintro ⟨v, rfl⟩
        let g : SymQuandleCochain X M 1 := (SymQuandleCochain.equivOne (X := X) (M := M)).symm v
        have hg : SymQuandleCochain.dSucc 0 g ∈
            LinearMap.ker (SymQuandleCochain.dSucc (X := X) (M := M) 1) :=
          LinearMap.mem_ker.mpr <| LinearMap.congr_fun (SymQuandleCochain.dSucc_comp_dSucc 0) g
        refine ⟨⟨SymQuandleCochain.dSucc 0 g, hg⟩, ⟨g, rfl⟩,
          Subtype.ext <| funext fun x ↦ funext fun y ↦ ?_⟩
        rw [SymQuandleOneCochain.twoCoboundaryMap_apply (X := X) (M := M)]
        change SymQuandleCochain.dSucc 0 g (SymQuandleQuotChain.mk (Finsupp.single ![x, y] 1)) = _
        rw [SymQuandleCochain.dSucc_apply, SymQuandleQuotChain.dSucc_zero_mk, map_add, map_sub,
          map_smul, map_smul]
        dsimp only [g]; repeat rw [SymQuandleCochain.equivOne_symm_apply_mk_single]
        abel).toAddEquiv
@[simp] theorem SymQuandleCohomology₂.equivTwoCocycleQuot_mk
    (f : LinearMap.ker (SymQuandleCochain.dSucc (X := X) (M := M) 1)) :
    SymQuandleCohomology₂.equivTwoCocycleQuot (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (SymQuandleCochain.kerDTwoEquivTwoCocycle (X := X) (M := M) f) := (rfl)
@[simp] theorem SymQuandleCohomology₂.equivTwoCocycleQuot_symm_mk (κ : SymQuandleTwoCocycle X M) :
    SymQuandleCohomology₂.equivTwoCocycleQuot.symm (Submodule.Quotient.mk κ) =
      Submodule.Quotient.mk
        ((SymQuandleCochain.kerDTwoEquivTwoCocycle (X := X) (M := M)).symm κ) := (rfl)
end SymQuandleTwoCocycle
end ExplicitTwoCocycles

/-! ### Kamada--Oshiro Trivial-Coefficient Specialization -/

section TrivialCoefficients
private theorem trivial_cocycle_rel_iff {G : Type*} [AddCommGroup G] (a b c d : G) :
    -a + b + c - d = 0 ↔ a + d = b + c := by
  constructor <;> intro h
  · calc a + d = (b + c) - (-a + b + c - d) := by abel
      _ = b + c := by rw [h, sub_zero]
  · calc -a + b + c - d = (b + c) - (a + d) := by abel
      _ = 0 := by rw [h, sub_self]
private theorem neg_sub_eq_zero_iff {G : Type*} [AddCommGroup G] (a b : G) :
    -a - b = 0 ↔ a + b = 0 := by rw [show -a - b = -(a + b) by abel, neg_eq_zero]

section SymRackTrivial
variable {X : Type u} [SymmetricRack X] {A₀ : Type v} [AddCommGroup A₀]
/-- Kamada--Oshiro specialization of symmetric rack 2-cocycles with coefficients in the trivial
module `SymRackAlgebra.TrivialMod X A₀`. -/
theorem mem_symRackTwoCocycle_trivialMod_iff (κ : X → X → SymRackAlgebra.TrivialMod X A₀) :
    κ ∈ SymRackTwoCocycle X (SymRackAlgebra.TrivialMod X A₀) ↔
      (∀ x₁ x₂ x₃ : X, κ x₁ x₃ + κ (x₃ ◃ x₁) (x₃ ◃ x₂) = κ x₁ x₂ + κ (x₂ ◃ x₁) x₃) ∧
      (∀ x₁ x₂ : X, κ x₁ x₂ + κ (SymmetricRack.symm x₁) x₂ = 0) ∧
      (∀ x₁ x₂ : X, κ x₁ x₂ + κ (x₂ ◃ x₁) (SymmetricRack.symm x₂) = 0) := by
  rw [mem_symRackTwoCocycle_iff]
  simp only [SymRackAlgebra.TrivialMod.phi_smul, SymRackAlgebra.TrivialMod.psi_smul,
    SymRackAlgebra.TrivialMod.eta_smul, sub_zero, trivial_cocycle_rel_iff, neg_sub_eq_zero_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ by rw [add_comm]
/-- Kamada--Oshiro specialization of symmetric rack 1-cochains with coefficients in
`SymRackAlgebra.TrivialMod X A₀`. -/
theorem mem_symRackOneCochain_trivialMod_iff (v : X → SymRackAlgebra.TrivialMod X A₀) :
    v ∈ SymRackOneCochain X (SymRackAlgebra.TrivialMod X A₀) ↔
      ∀ x : X, v (SymmetricRack.symm x) = -v x := by
  rw [mem_symRackOneCochain_iff]; simp only [SymRackAlgebra.TrivialMod.eta_smul, eq_comm]
/-- Simplified 2-coboundary formula `(δ^1 v)(x, y) = v x - v (y ◃ x)` for trivial coefficients. -/
theorem SymRackOneCochain.twoCoboundaryMap_trivialMod_apply
    (v : SymRackOneCochain X (SymRackAlgebra.TrivialMod X A₀)) (x y : X) :
    (SymRackOneCochain.twoCoboundaryMap (X := X) (A := SymRackAlgebra.TrivialMod X A₀) v :
        X → X → SymRackAlgebra.TrivialMod X A₀) x y = v.1 x - v.1 (y ◃ x) := by
  simp only [twoCoboundaryMap_apply, SymRackAlgebra.TrivialMod.phi_smul,
    SymRackAlgebra.TrivialMod.psi_smul, add_zero]
/-- Characterization of symmetric rack 2-coboundaries with coefficients in
`SymRackAlgebra.TrivialMod X A₀`. -/
theorem mem_symRackTwoCoboundary_trivialMod_iff
    (κ : SymRackTwoCocycle X (SymRackAlgebra.TrivialMod X A₀)) :
    κ ∈ SymRackTwoCoboundary X (SymRackAlgebra.TrivialMod X A₀) ↔
      ∃ v : X → SymRackAlgebra.TrivialMod X A₀,
        (∀ x : X, v (SymmetricRack.symm x) = -v x) ∧ ∀ x y : X, v x - v (y ◃ x) = κ.1 x y := by
  rw [mem_symRackTwoCoboundary_iff]
  refine ⟨fun ⟨⟨v, hv⟩, h⟩ ↦ ⟨v, (mem_symRackOneCochain_trivialMod_iff v).mp hv, fun x y ↦ ?_⟩,
    fun ⟨v, hv, hκ⟩ ↦ ⟨⟨v, (mem_symRackOneCochain_trivialMod_iff v).mpr hv⟩,
      Subtype.ext <| funext fun x ↦ funext fun y ↦ ?_⟩⟩
  · subst h; exact (SymRackOneCochain.twoCoboundaryMap_trivialMod_apply ⟨v, hv⟩ x y).symm
  · rw [SymRackOneCochain.twoCoboundaryMap_trivialMod_apply, hκ]
/-- On the trivial module `SymRackAlgebra.TrivialMod X A₀`, the degree-1 homology differential
`∂_1 : C_1^{SR} →ₗ[ℤ] C_0^{SR}` vanishes identically because `ψ_{x,y}` acts by `0`. -/
theorem SymRackHomologyChain.d_zero_trivialMod (p : X) :
    SymRackHomologyChain.d (X := X) (M := SymRackAlgebra.TrivialMod X A₀) p 0 = 0 := by
  refine LinearMap.ext fun x ↦ ?_; rw [LinearMap.zero_apply]
  exact TauCeti.BalancedTensorProduct.induction_on ℤ (SymRackAlgebra X) x
    (fun m c ↦ Submodule.Quotient.induction_on (SymRackDegen X 1) c fun z ↦
      Finsupp.induction_linear z
        (by rw [Submodule.Quotient.mk_zero, TauCeti.BalancedTensorProduct.tmul_zero, map_zero])
        (fun a b ha hb ↦ by
          rw [Submodule.Quotient.mk_add, TauCeti.BalancedTensorProduct.tmul_add, map_add, ha, hb,
            add_zero])
        fun y r ↦ by
          have hr : Finsupp.single y r = r • Finsupp.single y (1 : SymRackAlgebra X) := by
            rw [Finsupp.smul_single, smul_eq_mul, mul_one]
          change SymRackHomologyChain.d p 0 (TauCeti.BalancedTensorProduct.tmul ℤ _ m
            (SymRackQuotChain.mk _)) = 0
          rw [hr, map_smul, ← TauCeti.BalancedTensorProduct.balance, SymRackHomologyChain.d_tmul,
            SymRackQuotChain.d_mk, SymRack.boundary_one_single, RingHom.id_apply, map_smul,
            ← TauCeti.BalancedTensorProduct.balance, MulOpposite.op_neg, neg_smul,
            SymRackAlgebra.TrivialMod.op_psi_smul, neg_zero,
            TauCeti.BalancedTensorProduct.zero_tmul])
    fun _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero]
end SymRackTrivial

section SymQuandleTrivial
variable {X : Type u} [SymmetricQuandle X] {A₀ : Type v} [AddCommGroup A₀]
/-- Kamada--Oshiro specialization of symmetric quandle 2-cocycles with coefficients in the trivial
module `SymQuandleAlgebra.TrivialMod X A₀`. -/
theorem mem_symQuandleTwoCocycle_trivialMod_iff (κ : X → X → SymQuandleAlgebra.TrivialMod X A₀) :
    κ ∈ SymQuandleTwoCocycle X (SymQuandleAlgebra.TrivialMod X A₀) ↔
      (∀ x₁ x₂ x₃ : X, κ x₁ x₃ + κ (x₃ ◃ x₁) (x₃ ◃ x₂) = κ x₁ x₂ + κ (x₂ ◃ x₁) x₃) ∧
      (∀ x₁ x₂ : X, κ x₁ x₂ + κ (SymmetricRack.symm x₁) x₂ = 0) ∧
      (∀ x₁ x₂ : X, κ x₁ x₂ + κ (x₂ ◃ x₁) (SymmetricRack.symm x₂) = 0) ∧
      (∀ x : X, κ x x = 0) := by
  rw [mem_symQuandleTwoCocycle_iff]
  simp only [SymQuandleAlgebra.TrivialMod.phi_smul, SymQuandleAlgebra.TrivialMod.psi_smul,
    SymQuandleAlgebra.TrivialMod.eta_smul, sub_zero, trivial_cocycle_rel_iff, neg_sub_eq_zero_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_left fun _ ↦ forall₂_congr fun _ _ ↦ by rw [add_comm]
/-- Kamada--Oshiro specialization of symmetric quandle 1-cochains with coefficients in
`SymQuandleAlgebra.TrivialMod X A₀`. -/
theorem mem_symQuandleOneCochain_trivialMod_iff (v : X → SymQuandleAlgebra.TrivialMod X A₀) :
    v ∈ SymQuandleOneCochain X (SymQuandleAlgebra.TrivialMod X A₀) ↔
      ∀ x : X, v (SymmetricRack.symm x) = -v x := by
  rw [mem_symQuandleOneCochain_iff]; simp only [SymQuandleAlgebra.TrivialMod.eta_smul, eq_comm]
/-- Simplified 2-coboundary formula `(δ^1 v)(x, y) = v x - v (y ◃ x)` for trivial coefficients. -/
theorem SymQuandleOneCochain.twoCoboundaryMap_trivialMod_apply
    (v : SymQuandleOneCochain X (SymQuandleAlgebra.TrivialMod X A₀)) (x y : X) :
    (SymQuandleOneCochain.twoCoboundaryMap (X := X) (M := SymQuandleAlgebra.TrivialMod X A₀) v :
        X → X → SymQuandleAlgebra.TrivialMod X A₀) x y = v.1 x - v.1 (y ◃ x) := by
  simp only [twoCoboundaryMap_apply, SymQuandleAlgebra.TrivialMod.phi_smul,
    SymQuandleAlgebra.TrivialMod.psi_smul, add_zero]
/-- Characterization of symmetric quandle 2-coboundaries with coefficients in
`SymQuandleAlgebra.TrivialMod X A₀`. -/
theorem mem_symQuandleTwoCoboundary_trivialMod_iff
    (κ : SymQuandleTwoCocycle X (SymQuandleAlgebra.TrivialMod X A₀)) :
    κ ∈ SymQuandleTwoCoboundary X (SymQuandleAlgebra.TrivialMod X A₀) ↔
      ∃ v : X → SymQuandleAlgebra.TrivialMod X A₀,
        (∀ x : X, v (SymmetricRack.symm x) = -v x) ∧ ∀ x y : X, v x - v (y ◃ x) = κ.1 x y := by
  rw [mem_symQuandleTwoCoboundary_iff]
  refine ⟨fun ⟨⟨v, hv⟩, h⟩ ↦ ⟨v, (mem_symQuandleOneCochain_trivialMod_iff v).mp hv, fun x y ↦ ?_⟩,
    fun ⟨v, hv, hκ⟩ ↦ ⟨⟨v, (mem_symQuandleOneCochain_trivialMod_iff v).mpr hv⟩,
      Subtype.ext <| funext fun x ↦ funext fun y ↦ ?_⟩⟩
  · subst h; exact (SymQuandleOneCochain.twoCoboundaryMap_trivialMod_apply ⟨v, hv⟩ x y).symm
  · rw [SymQuandleOneCochain.twoCoboundaryMap_trivialMod_apply, hκ]
/-- On the trivial module `SymQuandleAlgebra.TrivialMod X A₀`, the degree-1 homology differential
`∂_1 : C_1^{SQ} →ₗ[ℤ] C_0^{SQ}` vanishes identically because `ψ_{x,y}` acts by `0`. -/
theorem SymQuandleHomologyChain.d_zero_trivialMod (p : X) :
    SymQuandleHomologyChain.d (X := X) (M := SymQuandleAlgebra.TrivialMod X A₀) p 0 = 0 := by
  refine LinearMap.ext fun x ↦ ?_; rw [LinearMap.zero_apply]
  exact TauCeti.BalancedTensorProduct.induction_on ℤ (SymQuandleAlgebra X) x
    (fun m c ↦ Submodule.Quotient.induction_on (SymQuandleDegen X 1) c fun z ↦
      Finsupp.induction_linear z
        (by rw [Submodule.Quotient.mk_zero, TauCeti.BalancedTensorProduct.tmul_zero, map_zero])
        (fun a b ha hb ↦ by
          rw [Submodule.Quotient.mk_add, TauCeti.BalancedTensorProduct.tmul_add, map_add, ha, hb,
            add_zero])
        fun y r ↦ by
          have hr : Finsupp.single y r = r • Finsupp.single y (1 : SymQuandleAlgebra X) := by
            rw [Finsupp.smul_single, smul_eq_mul, mul_one]
          have hpsi : (SymRackAlgebra.toSymQuandleAlgebra (X := X)).toRingHom
              (SymRackAlgebra.psi (p ◃⁻¹ y 0) p) = SymQuandleAlgebra.psi (p ◃⁻¹ y 0) p :=
            SymRackAlgebra.toSymQuandleAlgebra_psi _ _
          change SymQuandleHomologyChain.d p 0 (TauCeti.BalancedTensorProduct.tmul ℤ _ m
            (SymQuandleQuotChain.mk _)) = 0
          rw [hr, map_smul, ← TauCeti.BalancedTensorProduct.balance, SymQuandleHomologyChain.d_tmul,
            SymQuandleQuotChain.d_mk, SymRack.boundary_one_single, hpsi, map_smul,
            ← TauCeti.BalancedTensorProduct.balance, MulOpposite.op_neg, neg_smul,
            SymQuandleAlgebra.TrivialMod.op_psi_smul, neg_zero,
            TauCeti.BalancedTensorProduct.zero_tmul])
    fun _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero]
end SymQuandleTrivial
end TrivialCoefficients

/-! ### Non-Vacuity Benchmarks -/

section NonVacuity
/-- Involutivity of the first-coordinate swap `(a, b) ↦ (!a, b)` on `Bool × Bool`. -/
theorem swapFirst_involutive : Function.Involutive (fun p : Bool × Bool ↦ (!p.1, p.2)) :=
  fun p ↦ Prod.ext (Bool.not_not p.1) rfl

/-- Four-element trivial symmetric quandle on `Bool × Bool` with two swap-orbits
`(a, b) ↦ (!a, b)`. -/
abbrev TrivialFourTwoOrbits : Type :=
  Quandle.SymQuandle.TrivialWith (fun p : Bool × Bool ↦ (!p.1, p.2)) swapFirst_involutive

/-- Non-vacuity benchmark: the second symmetric rack cohomology `H^2_{SR}` of the two-element
trivial swap symmetric quandle `SymQuandle.TrivialSwapBool` with trivial `ℤ`-coefficients is
nontrivial, witnessed by the cocycle `κ(x, y) = 1` for `x = y` and `-1` for `x ≠ y`. -/
theorem nontrivial_symRackCohomology₂_trivialSwapBool :
    Nontrivial (SymRackCohomology₂ SymQuandle.TrivialSwapBool
      (SymRackAlgebra.TrivialMod SymQuandle.TrivialSwapBool ℤ)) := by
  let κ : SymQuandle.TrivialSwapBool → SymQuandle.TrivialSwapBool →
      SymRackAlgebra.TrivialMod SymQuandle.TrivialSwapBool ℤ := fun x y ↦
    SymRackAlgebra.TrivialMod.ofVal (if x.val = y.val then (1 : ℤ) else -1)
  have hκ : κ ∈ SymRackTwoCocycle SymQuandle.TrivialSwapBool
      (SymRackAlgebra.TrivialMod SymQuandle.TrivialSwapBool ℤ) := by
    rw [mem_symRackTwoCocycle_trivialMod_iff]
    refine ⟨fun _ _ _ ↦ by simp only [SymQuandle.TrivialWith.act_eq]; exact add_comm _ _,
      fun x₁ x₂ ↦ ?_, fun x₁ x₂ ↦ ?_⟩ <;>
      { apply AugTrivialMod.ext
        rcases x₁ with ⟨a₁⟩; rcases x₂ with ⟨a₂⟩; cases a₁ <;> cases a₂ <;> simp [κ] }
  let c : _ ⧸ SymRackTwoCoboundary SymQuandle.TrivialSwapBool
      (SymRackAlgebra.TrivialMod SymQuandle.TrivialSwapBool ℤ) := Submodule.Quotient.mk ⟨κ, hκ⟩
  have hc : c ≠ 0 := by
    intro h0; rw [Submodule.Quotient.mk_eq_zero, mem_symRackTwoCoboundary_trivialMod_iff] at h0
    obtain ⟨v, _, hv⟩ := h0
    have hval := congrArg AugTrivialMod.val
      (hv (SymQuandle.TrivialWith.ofVal false) (SymQuandle.TrivialWith.ofVal false))
    rw [SymQuandle.TrivialWith.act_eq, sub_self, AugTrivialMod.val_zero] at hval; simp [κ] at hval
  exact ⟨⟨0, SymRackCohomology₂.equivTwoCocycleQuot.symm c, fun h ↦ hc (by
    simpa only [map_zero, AddEquiv.apply_symm_apply] using
      congrArg SymRackCohomology₂.equivTwoCocycleQuot h.symm)⟩⟩

/-- Non-vacuity benchmark: the second symmetric quandle cohomology `H^2_{SQ}` of the four-element
trivial symmetric quandle `TrivialFourTwoOrbits` with trivial `ℤ`-coefficients is nontrivial,
witnessed by an explicit off-orbit 2-cocycle vanishing on the diagonal. -/
theorem nontrivial_symQuandleCohomology₂_trivialFour :
    Nontrivial (SymQuandleCohomology₂ TrivialFourTwoOrbits
      (SymQuandleAlgebra.TrivialMod TrivialFourTwoOrbits ℤ)) := by
  let sgn : Bool → ℤ := fun b ↦ if b then -1 else 1
  let κ : TrivialFourTwoOrbits → TrivialFourTwoOrbits →
      SymQuandleAlgebra.TrivialMod TrivialFourTwoOrbits ℤ := fun x y ↦
    SymQuandleAlgebra.TrivialMod.ofVal
      (if x.val.2 = y.val.2 then (0 : ℤ) else sgn x.val.1 * sgn y.val.1)
  have hκ : κ ∈ SymQuandleTwoCocycle TrivialFourTwoOrbits
      (SymQuandleAlgebra.TrivialMod TrivialFourTwoOrbits ℤ) := by
    rw [mem_symQuandleTwoCocycle_trivialMod_iff]
    refine ⟨fun _ _ _ ↦ by simp only [SymQuandle.TrivialWith.act_eq]; exact add_comm _ _,
      fun x₁ x₂ ↦ ?_, fun x₁ x₂ ↦ ?_, fun _ ↦ by apply AugTrivialMod.ext; simp [κ]⟩ <;>
      { apply AugTrivialMod.ext; rcases x₁ with ⟨⟨a₁, b₁⟩⟩; rcases x₂ with ⟨⟨a₂, b₂⟩⟩
        cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> simp [κ, sgn] }
  let c : _ ⧸ SymQuandleTwoCoboundary TrivialFourTwoOrbits
      (SymQuandleAlgebra.TrivialMod TrivialFourTwoOrbits ℤ) := Submodule.Quotient.mk ⟨κ, hκ⟩
  have hc : c ≠ 0 := by
    intro h0; rw [Submodule.Quotient.mk_eq_zero, mem_symQuandleTwoCoboundary_trivialMod_iff] at h0
    obtain ⟨v, _, hv⟩ := h0
    have hval := congrArg AugTrivialMod.val (hv (SymQuandle.TrivialWith.ofVal (false, false))
      (SymQuandle.TrivialWith.ofVal (false, true)))
    rw [SymQuandle.TrivialWith.act_eq, sub_self, AugTrivialMod.val_zero] at hval
    simp [κ, sgn] at hval
  exact ⟨⟨0, SymQuandleCohomology₂.equivTwoCocycleQuot.symm c, fun h ↦ hc (by
    simpa only [map_zero, AddEquiv.apply_symm_apply] using
      congrArg SymQuandleCohomology₂.equivTwoCocycleQuot h.symm)⟩⟩
end NonVacuity

end Papers.arxiv_2401_14143
