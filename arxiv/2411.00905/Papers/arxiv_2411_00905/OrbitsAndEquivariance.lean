module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans Harder, Feliks Nüske, Friedrich M.
   Philipp, Manuel Schaller, Karl Worthmann, Sebastian Peitz, "Group-Convolutional Extended
   Dynamic Mode Decomposition", arXiv:2411.00905v2, https://arxiv.org/abs/2411.00905, DOI:
   https://doi.org/10.1016/j.physd.2025.134725. Original paper copyright (c) 2024-2025 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BlockCyclicBand
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.Analysis.Calculus.Deriv.CompMul

/-!
# Orbits, Free Right Group Actions, Equivariant Matrices, and Group Convolution Kernels

Formalization of Sections 2.1 and 2.2 (with the transposed-kernel left-eigenpair passage in
Section 2.3) of Harder, Nüske, Philipp, Schaller, Worthmann, and Peitz,
*Group-Convolutional Extended Dynamic Mode Decomposition* (`arXiv:2411.00905v2`).

## Main declarations

1. **Group actions, freeness, invariance/equivariance, orbits, and transversals**:
   `rightAct`, `rightActEquiv`, `IsFreeLeftAction`,
   `IsFreeRightAction`, `isFreeRightAction_self`, `IsLeftInvariant`,
   `IsLeftEquivariant`, `IsRightInvariant`, `IsRightEquivariant`,
   `rightOrbit`, `rightOrbit_eq_or_disjoint`,
   `iUnion_rightOrbit_eq_univ`, `IsOrbitRepSet`, `exists_isOrbitRepSet`,
   `IsOrbitRepSet.orbitCoordEquiv`, `IsOrbitRepSet.card_eq_mul`,
   `IsOrbitRepSet.vecOrbitEquiv`, and `sum_norm_sq_vecOrbitEquiv`.
2. **Equivariant matrices and induced vector actions**: `IsEquivariantMatrix`, closure
   under `0`, `1`, `+`, `-`, `•`, `*`, `ᵀ`, and `ᴴ`, `leftInducedAct`,
   `leftInducedMulAction`, `invInducedMap`, `invInducedMap_mul`,
   `invInducedMap_not_mul_compat_perm_fin3`,
   `isEquivariantMatrix_iff_mulVec_leftInducedAct`,
   `isEquivariantMatrix_iff_isLeftEquivariant_mulVec`, and
   `isEquivariantMatrix_iff_mulVec_invInducedMap`.
3. **Convolution kernels, group convolution, and transposed kernels**: `toConvKernel`,
   `fromConvKernel`, `isEquivariantMatrix_fromConvKernel`,
   `fromConvKernel_toConvKernel`, `toConvKernel_fromConvKernel`,
   `equivariantMatrixEquivConvKernel`, `convKernelAct`,
   `vecOrbitEquiv_mulVec_eq_convKernelAct`, `transposeKernel`,
   `toConvKernel_transpose`, `vecOrbitEquiv_transpose_mulVec`,
   `transpose_mulVec_eq_smul_iff_vecMul`, and
   `leftEigenpair_iff_convKernelAct_transposeKernel`.
4. **Examples**: square symmetries (`card_dihedralGroup_four`,
   `dihedralGroup_four_r_one_mul_r_one`, `dihedralGroup_four_sr_mul_self`),
   diagonal `ZMod 2` orbits (`zmod2DiagMulAction`, `isFreeRightAction_zmod2_diag`,
   `isOrbitRepSet_zmod2_zero_one`), `C²(ℝ)` reflection (`C2Real`,
   `pdeLiteralReflMap_one_ne_id`, `dxxOp_equivariant`,
   `dxSqOp_equivariant`, `dxOp_not_equivariant`), block-circulant and 1D periodic
   heat matrices (`isEquivariantMatrix_iff_isBlockCirculant`,
   `isEquivariantMatrix_unit_iff_exists_circulant`, `periodicHeatStencil`,
   `periodicHeatMatrix`, `isEquivariantMatrix_periodicHeatMatrix`,
   `periodicHeatStencil_four`), and the spring chain (`springSystemMatrix`,
   `isEquivariantMatrix_springSystemMatrix`, `springTransversalEquiv`,
   `springKernelId`, `springKernelRefl`,
   `toConvKernel_springSystemMatrix_one`, `toConvKernel_springSystemMatrix_refl`,
   `convKernelAct_zmod2_one`, `convKernelAct_zmod2_refl`,
   `springOrbitVec`, `springOrbitVec_mulVec_one`,
   `springOrbitVec_mulVec_refl`).

## Source correspondence

- `convolutional_edmd.tex` (`arXiv:2411.00905v2`):
  - `\label{sec:groups}` & `\label{ex:orbits}`: `card_dihedralGroup_four`,
    `dihedralGroup_four_r_one_mul_r_one`, `dihedralGroup_four_sr_mul_self`,
    `rightAct`, `IsFreeLeftAction`, `IsFreeRightAction`,
    `IsLeftInvariant`, `IsLeftEquivariant`, `IsRightInvariant`,
    `IsRightEquivariant`, `rightOrbit`, `rightOrbit_eq_or_disjoint`,
    `zmod2DiagMulAction`, `isFreeRightAction_zmod2_diag`,
    `rightOrbit_zmod2_zero_zero`, `rightOrbit_zmod2_zero_one`,
    `isOrbitRepSet_zmod2_zero_one`, `isOrbitRepSet_zmod2_one_zero`,
    `C2Real`, `pdeLiteralReflMap_one_ne_id`, `dxxOp_equivariant`,
    `dxSqOp_equivariant`, `dxOp_not_equivariant`.
  - `\label{rem:orbits-and-free-actions}`: `IsOrbitRepSet`,
    `exists_isOrbitRepSet`, `IsOrbitRepSet.orbitCoordEquiv`,
    `IsOrbitRepSet.vecOrbitEquiv`, `sum_norm_sq_vecOrbitEquiv`.
  - `\label{sec:equivariant-matrices}` & `\label{thr:equivariant-matrices}`:
    `IsEquivariantMatrix`, `leftInducedAct`, `leftInducedMulAction`,
    `invInducedMap`, `invInducedMap_not_mul_compat_perm_fin3`,
    `isEquivariantMatrix_iff_mulVec_leftInducedAct`,
    `isEquivariantMatrix_iff_isLeftEquivariant_mulVec`,
    `isEquivariantMatrix_iff_mulVec_invInducedMap`.
  - `\label{ex:block-circulant}`, periodic heat circulant example, `\label{ex:spring-system}`,
    `\label{eq:spring-example-group-action}`, `\label{ex:spring-system-convolutions}`, &
    `\label{eq:spring-example-block-convolutional-form}`:
    `instMulActionBlockShift`, `isFreeRightAction_blockShift`,
    `blockZeroTransversal`, `isOrbitRepSet_blockZeroTransversal`,
    `isEquivariantMatrix_iff_isBlockCirculant`,
    `isEquivariantMatrix_unit_iff_exists_circulant`, `periodicHeatStencil`,
    `mulVec_circulant_periodicHeatStencil`, `periodicHeatMatrix`,
    `isEquivariantMatrix_periodicHeatMatrix`, `periodicHeatStencil_four`,
    `periodicHeatMatrix_four_apply`, `springReflMulAction`,
    `isFreeRightAction_springRefl`, `springTransversal`,
    `isOrbitRepSet_springTransversal`, `springSystemMatrix`,
    `isEquivariantMatrix_springSystemMatrix`, `springTransversalEquiv`,
    `springKernelId`, `springKernelRefl`,
    `toConvKernel_springSystemMatrix_one`, `toConvKernel_springSystemMatrix_refl`,
    `convKernelAct_zmod2_one`, `convKernelAct_zmod2_refl`,
    `springOrbitVec`, `springOrbitVec_one`, `springOrbitVec_refl`,
    `springOrbitVec_mulVec_one`, `springOrbitVec_mulVec_refl`.
  - `\label{eq:corresponding-convolution-kernel}`, `\label{eq:corresponding-equivariant-matrix}`,
    `\label{eq:definition-convolution}`, `\label{eq:matrix-multiplication-equals-convolution}`, &
    transposed kernels: `toConvKernel`, `fromConvKernel`,
    `equivariantMatrixEquivConvKernel`, `convKernelAct`,
    `vecOrbitEquiv_mulVec_eq_convKernelAct`, `transposeKernel`,
    `toConvKernel_transpose`, `vecOrbitEquiv_transpose_mulVec`,
    `leftEigenpair_iff_convKernelAct_transposeKernel`.

## Formalization notes

1. **Right-orbit action convention in `\label{thr:equivariant-matrices}`**: For a right group
   action `o · (g h) = (o · g) · h`, `(g · y)_o := y_{o · g⁻¹}` reverses composition order via
   `((g h) · y)_o = (h · (g · y))_o` (`invInducedMap_mul`), failing left-action
   associativity on non-abelian groups (`invInducedMap_not_mul_compat_perm_fin3` on
   `Equiv.Perm (Fin 3)`). The uninverted formula `(g · y)_o := y_{o · g}` matching
   `\label{ass:equivariance-observable}` is a genuine left action (`leftInducedMulAction`),
   and matrix equivariance holds iff `Matrix.mulVec` commutes with either family.
2. **Sign convention in the `C²(ℝ)` PDE reflection example (`\label{sec:groups}`)**: For
   `{+1, -1}` (`ℤˣ`), `(g · y)(x) = y(-g · x)` maps `1 = +1` to `x ↦ y(-x)`, refuting `1 · y = y`
   on `y(x) = x` (`pdeLiteralReflMap_one_ne_id`). Removing the minus sign yields the left
   action `(g · y)(x) = y(g · x)` (`instMulActionUnitsIntC2Real`), under which `∂_{xx}²`
   and `(∂_x ·)²` are equivariant while `∂_x` is not.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2411_00905

/-! ### 1. Right group actions, freeness, orbits, and orbit-representative transversals -/

/-- Right action of `g : G` on `o : O` modeled via `[MulAction Gᵐᵒᵖ O]`, satisfying
`rightAct (g * h) o = rightAct h (rightAct g o)` (`o · (g h) = (o · g) · h`). -/
def rightAct {G O : Type*} [Monoid G] [MulAction Gᵐᵒᵖ O] (g : G) (o : O) : O :=
  MulOpposite.op g • o

/-- Right orbit `{o · g : g ∈ G}` of `o : O` under a right `G`-action. -/
def rightOrbit (G : Type*) {O : Type*} [Monoid G] [MulAction Gᵐᵒᵖ O] (o : O) : Set O :=
  Set.range fun g : G ↦ rightAct g o

section RightActionMonoid
variable {G O : Type*} [Monoid G] [MulAction Gᵐᵒᵖ O]

theorem rightAct_def (g : G) (o : O) : rightAct g o = MulOpposite.op g • o := rfl
@[simp, grind =] theorem rightAct_one (o : O) : rightAct (1 : G) o = o := one_smul Gᵐᵒᵖ o
@[simp, grind =] theorem rightAct_mul (g h : G) (o : O) :
    rightAct (g * h) o = rightAct h (rightAct g o) := by
  rw [rightAct_def, MulOpposite.op_mul, mul_smul, ← rightAct_def, ← rightAct_def]

theorem rightOrbit_def (o : O) : rightOrbit G o = Set.range fun g : G ↦ rightAct g o := rfl
@[simp, grind =] theorem mem_rightOrbit_iff {o o' : O} :
    o' ∈ rightOrbit G o ↔ ∃ g : G, rightAct g o = o' := Iff.rfl
/-- Every element `o : O` lies in its own right `G`-orbit. -/
theorem mem_rightOrbit_self (o : O) : o ∈ rightOrbit G o := ⟨1, rightAct_one o⟩
/-- Every group-shifted element `rightAct g o` lies in `rightOrbit G o`. -/
theorem rightAct_mem_rightOrbit (g : G) (o : O) : rightAct g o ∈ rightOrbit G o := ⟨g, rfl⟩
end RightActionMonoid

@[simp, grind =]
theorem rightAct_self_eq_mul {G : Type*} [Monoid G] (g x : G) : rightAct g x = x * g := rfl

section RightActionGroup
variable {G O : Type*} [Group G] [MulAction Gᵐᵒᵖ O]

@[simp, grind =] theorem rightAct_inv_self (g : G) (o : O) : rightAct g⁻¹ (rightAct g o) = o := by
  rw [← rightAct_mul, mul_inv_cancel, rightAct_one]
@[simp, grind =] theorem rightAct_self_inv (g : G) (o : O) : rightAct g (rightAct g⁻¹ o) = o := by
  rw [← rightAct_mul, inv_mul_cancel, rightAct_one]

/-- Permutation of `O` induced by right action of a group element `g : G`. -/
def rightActEquiv (g : G) : O ≃ O :=
  ⟨rightAct g, rightAct g⁻¹, rightAct_inv_self g, rightAct_self_inv g⟩

@[simp, grind =]
theorem rightActEquiv_apply (g : G) (o : O) : rightActEquiv g o = rightAct g o := rfl
@[simp, grind =]
theorem rightActEquiv_symm_apply (g : G) (o : O) : (rightActEquiv g).symm o = rightAct g⁻¹ o := rfl

/-- Right action by any group element `g : G` is a bijection on `O`. -/
theorem rightAct_bijective (g : G) : Function.Bijective (rightAct g : O → O) :=
  (rightActEquiv g).bijective

/-- Right orbits are invariant under shifting the basepoint along the group action. -/
theorem rightOrbit_rightAct (g : G) (o : O) : rightOrbit G (rightAct g o) = rightOrbit G o := by
  ext o'; simp only [mem_rightOrbit_iff]
  exact ⟨fun ⟨h, hh⟩ ↦ ⟨g * h, by rw [rightAct_mul, hh]⟩,
    fun ⟨h, hh⟩ ↦ ⟨g⁻¹ * h, by rw [rightAct_mul, rightAct_inv_self, hh]⟩⟩

/-- Two elements have equal right `G`-orbits iff the first lies in the orbit of the second. -/
theorem rightOrbit_eq_iff {o₁ o₂ : O} :
    rightOrbit G o₁ = rightOrbit G o₂ ↔ o₁ ∈ rightOrbit G o₂ :=
  ⟨fun h ↦ h ▸ mem_rightOrbit_self o₁, fun ⟨g, hg⟩ ↦ hg ▸ rightOrbit_rightAct g o₂⟩

/-- Distinct right `G`-orbits are disjoint: every pair of orbits is either equal or disjoint. -/
theorem rightOrbit_eq_or_disjoint (o₁ o₂ : O) :
    rightOrbit G o₁ = rightOrbit G o₂ ∨ Disjoint (rightOrbit G o₁) (rightOrbit G o₂) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  by_cases hne : (rightOrbit G o₁ ∩ rightOrbit G o₂).Nonempty
  · left; rcases hne with ⟨_, ⟨g₁, rfl⟩, ⟨g₂, hx⟩⟩; dsimp only at hx ⊢
    rw [← rightOrbit_rightAct g₁ o₁, ← hx, rightOrbit_rightAct g₂ o₂]
  · exact Or.inr (Set.not_nonempty_iff_eq_empty.mp hne)

/-- The union of all right `G`-orbits covers `O`. -/
theorem iUnion_rightOrbit_eq_univ : (⋃ o : O, rightOrbit G o) = Set.univ :=
  Set.eq_univ_of_forall fun o ↦ Set.mem_iUnion.mpr ⟨o, mem_rightOrbit_self o⟩
end RightActionGroup

section FreeActions
/-- A left action of a group `G` on `Y` is **free** if `g • y = h • y → g = h` for all `y : Y`. -/
def IsFreeLeftAction (G Y : Type*) [Group G] [MulAction G Y] : Prop :=
  ∀ (y : Y) ⦃g h : G⦄, g • y = h • y → g = h

theorem isFreeLeftAction_def (G Y : Type*) [Group G] [MulAction G Y] :
    IsFreeLeftAction G Y ↔ ∀ (y : Y) ⦃g h : G⦄, g • y = h • y → g = h := Iff.rfl

/-- A left group action is free if and only if only the identity element fixes any point. -/
theorem isFreeLeftAction_iff_eq_one {G Y : Type*} [Group G] [MulAction G Y] :
    IsFreeLeftAction G Y ↔ ∀ (y : Y) (g : G), g • y = y → g = 1 := by
  refine ⟨fun hfree y g hg ↦ hfree y (by rw [hg, one_smul]), fun h y g k hgk ↦ ?_⟩
  have hfix : (k⁻¹ * g) • y = y := by rw [mul_smul, hgk, inv_smul_smul]
  exact (inv_mul_eq_one.mp (h y (k⁻¹ * g) hfix)).symm

/-- A right action of `G` on `O` is **free** if `rightAct g o = rightAct h o → g = h` for `o`. -/
def IsFreeRightAction (G O : Type*) [Group G] [MulAction Gᵐᵒᵖ O] : Prop :=
  ∀ (o : O) ⦃g h : G⦄, rightAct g o = rightAct h o → g = h

theorem isFreeRightAction_def (G O : Type*) [Group G] [MulAction Gᵐᵒᵖ O] :
    IsFreeRightAction G O ↔ ∀ (o : O) ⦃g h : G⦄, rightAct g o = rightAct h o → g = h := Iff.rfl

/-- A right group action is free if and only if only the identity element fixes any point. -/
theorem isFreeRightAction_iff_eq_one {G O : Type*} [Group G] [MulAction Gᵐᵒᵖ O] :
    IsFreeRightAction G O ↔ ∀ (o : O) (g : G), rightAct g o = o → g = 1 := by
  refine ⟨fun hfree o g hg ↦ hfree o (by rw [hg, rightAct_one]), fun h o g k hgk ↦ ?_⟩
  have hfix : rightAct (g * k⁻¹) o = o := by rw [rightAct_mul, hgk, rightAct_inv_self]
  exact mul_inv_eq_one.mp (h o (g * k⁻¹) hfix)

/-- Right multiplication of a group `G` on itself is a free right action. -/
theorem isFreeRightAction_self (G : Type*) [Group G] : IsFreeRightAction G G :=
  fun _ _ _ h ↦ mul_left_cancel h
end FreeActions

section InvarianceAndEquivariance
/-- A map `f : X → Y` is **left `G`-invariant** if `f (g • x) = f x` for all `g, x`. -/
def IsLeftInvariant (G : Type*) {X Y : Type*} [SMul G X] (f : X → Y) : Prop :=
  ∀ (g : G) (x : X), f (g • x) = f x
theorem isLeftInvariant_def (G : Type*) {X Y : Type*} [SMul G X] (f : X → Y) :
    IsLeftInvariant G f ↔ ∀ (g : G) (x : X), f (g • x) = f x := Iff.rfl
@[simp, grind =] theorem isLeftInvariant_iff {G X Y : Type*} [SMul G X] {f : X → Y} :
    IsLeftInvariant G f ↔ ∀ (g : G) (x : X), f (g • x) = f x := Iff.rfl

/-- A map `f : X → Y` is **left `G`-equivariant** if `f (g • x) = g • f x` for all `g, x`. -/
def IsLeftEquivariant (G : Type*) {X Y : Type*} [SMul G X] [SMul G Y] (f : X → Y) : Prop :=
  ∀ (g : G) (x : X), f (g • x) = g • f x
theorem isLeftEquivariant_def (G : Type*) {X Y : Type*} [SMul G X] [SMul G Y] (f : X → Y) :
    IsLeftEquivariant G f ↔ ∀ (g : G) (x : X), f (g • x) = g • f x := Iff.rfl
@[simp, grind =] theorem isLeftEquivariant_iff {G X Y : Type*} [SMul G X] [SMul G Y] {f : X → Y} :
    IsLeftEquivariant G f ↔ ∀ (g : G) (x : X), f (g • x) = g • f x := Iff.rfl

/-- A map `f : X → Y` is **right `G`-invariant** if `f (rightAct g x) = f x` for all `g, x`. -/
def IsRightInvariant (G : Type*) {X Y : Type*} [Monoid G] [MulAction Gᵐᵒᵖ X] (f : X → Y) : Prop :=
  ∀ (g : G) (x : X), f (rightAct g x) = f x
theorem isRightInvariant_def (G : Type*) {X Y : Type*} [Monoid G] [MulAction Gᵐᵒᵖ X] (f : X → Y) :
    IsRightInvariant G f ↔ ∀ (g : G) (x : X), f (rightAct g x) = f x := Iff.rfl
@[simp, grind =] theorem isRightInvariant_iff {G X Y : Type*} [Monoid G] [MulAction Gᵐᵒᵖ X]
    {f : X → Y} : IsRightInvariant G f ↔ ∀ (g : G) (x : X), f (rightAct g x) = f x := Iff.rfl

/-- A map `f : X → Y` is **right `G`-equivariant** if `f (rightAct g x) = rightAct g (f x)`. -/
def IsRightEquivariant (G : Type*) {X Y : Type*} [Monoid G] [MulAction Gᵐᵒᵖ X] [MulAction Gᵐᵒᵖ Y]
    (f : X → Y) : Prop := ∀ (g : G) (x : X), f (rightAct g x) = rightAct g (f x)
theorem isRightEquivariant_def (G : Type*) {X Y : Type*} [Monoid G] [MulAction Gᵐᵒᵖ X]
    [MulAction Gᵐᵒᵖ Y] (f : X → Y) :
    IsRightEquivariant G f ↔ ∀ (g : G) (x : X), f (rightAct g x) = rightAct g (f x) := Iff.rfl
@[simp, grind =] theorem isRightEquivariant_iff {G X Y : Type*} [Monoid G] [MulAction Gᵐᵒᵖ X]
    [MulAction Gᵐᵒᵖ Y] {f : X → Y} :
    IsRightEquivariant G f ↔ ∀ (g : G) (x : X), f (rightAct g x) = rightAct g (f x) := Iff.rfl
end InvarianceAndEquivariance

/-- A finite set `S : Finset O` is a **complete set of orbit representatives** (transversal) for a
right `G`-action on `O` if every `o : O` lies in the orbit of some `s ∈ S` and distinct elements of
`S` lie in distinct `G`-orbits. -/
def IsOrbitRepSet (G : Type*) {O : Type*} [Group G] [MulAction Gᵐᵒᵖ O] (S : Finset O) : Prop :=
  (∀ o : O, ∃ s ∈ S, ∃ g : G, rightAct g s = o) ∧
    ∀ ⦃s₁⦄, s₁ ∈ S → ∀ ⦃s₂⦄, s₂ ∈ S → ∀ g : G, rightAct g s₁ = s₂ → s₁ = s₂

private def rightOrbitSetoid (G O : Type*) [Group G] [MulAction Gᵐᵒᵖ O] : Setoid O where
  r o₁ o₂ := ∃ g : G, rightAct g o₁ = o₂
  iseqv := ⟨fun o ↦ ⟨1, rightAct_one o⟩, fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by rw [← hg, rightAct_inv_self]⟩,
    fun ⟨g, hg⟩ ⟨h, hh⟩ ↦ ⟨g * h, by rw [rightAct_mul, hg, hh]⟩⟩

/-- Every right action of a group `G` on a finite type `O` admits a complete finite set of orbit
representatives. -/
theorem exists_isOrbitRepSet (G O : Type*) [Group G] [Finite O] [MulAction Gᵐᵒᵖ O] :
    ∃ S : Finset O, IsOrbitRepSet G S := by
  classical
  cases nonempty_fintype O
  let r := rightOrbitSetoid G O
  let rep : O → O := fun o ↦ Quotient.out (Quotient.mk r o)
  refine ⟨Finset.univ.image rep, ⟨fun o ↦ ⟨rep o, Finset.mem_image_of_mem rep (Finset.mem_univ o),
    Quotient.exact (Quotient.out_eq (Quotient.mk r o))⟩, fun s₁ hs₁ s₂ hs₂ g hg ↦ ?_⟩⟩
  rcases Finset.mem_image.mp hs₁ with ⟨o₁, -, rfl⟩
  rcases Finset.mem_image.mp hs₂ with ⟨o₂, -, rfl⟩
  have hq₁ : Quotient.mk r (rep o₁) = Quotient.mk r o₁ := Quotient.out_eq _
  have hq₂ : Quotient.mk r (rep o₂) = Quotient.mk r o₂ := Quotient.out_eq _
  have hq : Quotient.mk r (rep o₁) = Quotient.mk r (rep o₂) := Quotient.sound ⟨g, hg⟩
  exact congrArg Quotient.out (hq₁.symm.trans (hq.trans hq₂))

section OrbitRepSet
variable {G O : Type*} [Group G] [MulAction Gᵐᵒᵖ O]

theorem isOrbitRepSet_def (S : Finset O) :
    IsOrbitRepSet G S ↔ (∀ o : O, ∃ s ∈ S, ∃ g : G, rightAct g s = o) ∧
      ∀ ⦃s₁⦄, s₁ ∈ S → ∀ ⦃s₂⦄, s₂ ∈ S → ∀ g : G, rightAct g s₁ = s₂ → s₁ = s₂ := Iff.rfl

/-- Canonical orbit-coordinate bijection `S × G ≃ O` sending `(s, g)` to `rightAct g s.1`. -/
noncomputable def IsOrbitRepSet.orbitCoordEquiv {S : Finset O}
    (hfree : IsFreeRightAction G O) (hS : IsOrbitRepSet G S) : S × G ≃ O :=
  Equiv.ofBijective (fun p : S × G ↦ rightAct p.2 p.1.1)
    ⟨by
      rintro ⟨⟨s₁, hs₁⟩, g₁⟩ ⟨⟨s₂, hs₂⟩, g₂⟩ hEq; dsimp only at hEq
      have hsub : rightAct (g₁ * g₂⁻¹) s₁ = s₂ := by rw [rightAct_mul, hEq, rightAct_inv_self]
      have hs : s₁ = s₂ := hS.2 hs₁ hs₂ (g₁ * g₂⁻¹) hsub
      subst hs; exact Prod.ext rfl (hfree s₁ hEq),
     fun o ↦ let ⟨s, hs, g, hg⟩ := hS.1 o; ⟨(⟨s, hs⟩, g), hg⟩⟩

@[simp, grind =] theorem IsOrbitRepSet.orbitCoordEquiv_apply {S : Finset O}
    (hfree : IsFreeRightAction G O) (hS : IsOrbitRepSet G S) (p : S × G) :
    hS.orbitCoordEquiv hfree p = rightAct p.2 p.1.1 := rfl
@[simp, grind =] theorem IsOrbitRepSet.orbitCoordEquiv_symm_rightAct {S : Finset O}
    (hfree : IsFreeRightAction G O) (hS : IsOrbitRepSet G S) (s : S) (g : G) :
    (hS.orbitCoordEquiv hfree).symm (rightAct g s.1) = (s, g) :=
  (hS.orbitCoordEquiv hfree).symm_apply_eq.mpr rfl

/-- When `G` acts freely on `O` with orbit-representative set `S`, `|O| = |S| * |G|`. -/
theorem IsOrbitRepSet.card_eq_mul [Fintype G] [Fintype O] {S : Finset O}
    (hfree : IsFreeRightAction G O) (hS : IsOrbitRepSet G S) :
    Fintype.card O = S.card * Fintype.card G := by
  rw [← Fintype.card_congr (hS.orbitCoordEquiv hfree), Fintype.card_prod, Fintype.card_coe]

/-- Reindexing a finite sum over `O` along orbit coordinates `(g, s) ∈ G × S`. -/
theorem IsOrbitRepSet.sum_orbit [Fintype G] [Fintype O] {M : Type*} [AddCommMonoid M]
    {S : Finset O} (hfree : IsFreeRightAction G O) (hS : IsOrbitRepSet G S) (f : O → M) :
    ∑ g : G, ∑ s : S, f (rightAct g s.1) = ∑ o : O, f o := by
  rw [Finset.sum_comm, ← Fintype.sum_prod_type (fun p : S × G ↦ f (rightAct p.2 p.1.1))]
  exact Equiv.sum_comp (hS.orbitCoordEquiv hfree) f

/-- `R`-linear bijection `(O → R) ≃ₗ[R] (G → S → R)` sending `y ↦ fun g s ↦ y (rightAct g s.1)`. -/
noncomputable def IsOrbitRepSet.vecOrbitEquiv (R : Type*) [Semiring R] {S : Finset O}
    (hfree : IsFreeRightAction G O) (hS : IsOrbitRepSet G S) : (O → R) ≃ₗ[R] (G → S → R) where
  toFun y g s := y (rightAct g s.1)
  invFun u o := let p := (hS.orbitCoordEquiv hfree).symm o; u p.2 p.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv y := funext fun o ↦ congrArg y ((hS.orbitCoordEquiv hfree).apply_symm_apply o)
  right_inv u := by ext g s; simp only [orbitCoordEquiv_symm_rightAct]

@[simp, grind =] theorem IsOrbitRepSet.vecOrbitEquiv_apply (R : Type*) [Semiring R] {S : Finset O}
    (hfree : IsFreeRightAction G O) (hS : IsOrbitRepSet G S) (y : O → R) (g : G) (s : S) :
    hS.vecOrbitEquiv R hfree y g s = y (rightAct g s.1) := rfl
@[simp, grind =] theorem IsOrbitRepSet.vecOrbitEquiv_symm_apply_rightAct (R : Type*) [Semiring R]
    {S : Finset O} (hfree : IsFreeRightAction G O) (hS : IsOrbitRepSet G S) (u : G → S → R)
    (g : G) (s : S) : (hS.vecOrbitEquiv R hfree).symm u (rightAct g s.1) = u g s := by
  change u ((hS.orbitCoordEquiv hfree).symm (rightAct g s.1)).2
    ((hS.orbitCoordEquiv hfree).symm (rightAct g s.1)).1 = u g s
  rw [hS.orbitCoordEquiv_symm_rightAct]

/-- Squared-norm identity for the orbit-coordinate representation of any vector `y : O → E`. -/
theorem sum_norm_sq_vecOrbitEquiv [Fintype G] [Fintype O] {E : Type*} [SeminormedAddCommGroup E]
    {S : Finset O} (hfree : IsFreeRightAction G O) (hS : IsOrbitRepSet G S) (y : O → E) :
    ∑ g : G, ∑ s : S, ‖y (rightAct g s.1)‖ ^ 2 = ∑ o : O, ‖y o‖ ^ 2 :=
  hS.sum_orbit hfree fun o ↦ ‖y o‖ ^ 2
end OrbitRepSet

/-! ### 2. Equivariant matrices, induced vector actions, and group convolution kernels -/

/-- A matrix `K : Matrix O O R` is **equivariant** with respect to a right `G`-action on `O` if
`K (rightAct g o) (rightAct g o') = K o o'` for all `o, o' : O` and `g : G`. -/
def IsEquivariantMatrix (G : Type*) {O R : Type*} [Monoid G] [MulAction Gᵐᵒᵖ O]
    (K : Matrix O O R) : Prop :=
  ∀ (o o' : O) (g : G), K (rightAct g o) (rightAct g o') = K o o'

section EquivariantMatrices
variable {G O R : Type*} [Monoid G] [MulAction Gᵐᵒᵖ O]

theorem isEquivariantMatrix_def (K : Matrix O O R) :
    IsEquivariantMatrix G K ↔ ∀ (o o' : O) (g : G), K (rightAct g o) (rightAct g o') = K o o' :=
  Iff.rfl
@[simp, grind =] theorem isEquivariantMatrix_iff {K : Matrix O O R} :
    IsEquivariantMatrix G K ↔ ∀ (o o' : O) (g : G), K (rightAct g o) (rightAct g o') = K o o' :=
  Iff.rfl

/-- The zero matrix is equivariant. -/
theorem isEquivariantMatrix_zero [Zero R] : IsEquivariantMatrix G (0 : Matrix O O R) :=
  fun _ _ _ ↦ rfl

/-- Equivariant matrices are closed under addition. -/
theorem IsEquivariantMatrix.add [Add R] {K₁ K₂ : Matrix O O R}
    (h₁ : IsEquivariantMatrix G K₁) (h₂ : IsEquivariantMatrix G K₂) :
    IsEquivariantMatrix G (K₁ + K₂) := fun o o' g ↦ by simp [h₁ o o' g, h₂ o o' g]

/-- Equivariant matrices are closed under negation. -/
theorem IsEquivariantMatrix.neg [Neg R] {K : Matrix O O R} (hK : IsEquivariantMatrix G K) :
    IsEquivariantMatrix G (-K) := fun o o' g ↦ by simp [hK o o' g]

/-- Equivariant matrices are closed under subtraction. -/
theorem IsEquivariantMatrix.sub [Sub R] {K₁ K₂ : Matrix O O R}
    (h₁ : IsEquivariantMatrix G K₁) (h₂ : IsEquivariantMatrix G K₂) :
    IsEquivariantMatrix G (K₁ - K₂) := fun o o' g ↦ by simp [h₁ o o' g, h₂ o o' g]

/-- Equivariant matrices are closed under scalar multiplication. -/
theorem IsEquivariantMatrix.smul {M : Type*} [SMul M R] (c : M) {K : Matrix O O R}
    (hK : IsEquivariantMatrix G K) : IsEquivariantMatrix G (c • K) :=
  fun o o' g ↦ by simp [hK o o' g]

/-- Equivariant matrices are closed under matrix transposition. -/
theorem IsEquivariantMatrix.transpose {K : Matrix O O R} (hK : IsEquivariantMatrix G K) :
    IsEquivariantMatrix G Kᵀ := fun o o' g ↦ hK o' o g

theorem isEquivariantMatrix_transpose_iff {K : Matrix O O R} :
    IsEquivariantMatrix G Kᵀ ↔ IsEquivariantMatrix G K :=
  ⟨fun h ↦ h.transpose, IsEquivariantMatrix.transpose⟩

/-- Equivariant matrices are closed under conjugate transposition. -/
theorem IsEquivariantMatrix.conjTranspose [Star R] {K : Matrix O O R}
    (hK : IsEquivariantMatrix G K) : IsEquivariantMatrix G Kᴴ :=
  fun o o' g ↦ by simp [Matrix.conjTranspose_apply, hK o' o g]

/-- Zero instance on the subtype of `G`-equivariant matrices. -/
instance instZeroSubtypeEquivariantMatrix [Zero R] :
    Zero {K : Matrix O O R // IsEquivariantMatrix G K} := ⟨⟨0, isEquivariantMatrix_zero⟩⟩

/-- Addition instance on the subtype of `G`-equivariant matrices. -/
instance instAddSubtypeEquivariantMatrix [Add R] :
    Add {K : Matrix O O R // IsEquivariantMatrix G K} :=
  ⟨fun K₁ K₂ ↦ ⟨K₁.1 + K₂.1, K₁.2.add K₂.2⟩⟩

/-- Scalar multiplication instance on the subtype of `G`-equivariant matrices. -/
instance instSMulSubtypeEquivariantMatrix {M : Type*} [SMul M R] :
    SMul M {K : Matrix O O R // IsEquivariantMatrix G K} := ⟨fun c K ↦ ⟨c • K.1, K.2.smul c⟩⟩

/-- Additive commutative monoid structure on the subtype of `G`-equivariant matrices. -/
instance instAddCommMonoidSubtypeEquivariantMatrix [AddCommMonoid R] :
    AddCommMonoid {K : Matrix O O R // IsEquivariantMatrix G K} :=
  Function.Injective.addCommMonoid Subtype.val Subtype.coe_injective
    rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Module structure on the subtype of `G`-equivariant matrices. -/
instance instModuleSubtypeEquivariantMatrix {M : Type*} [Semiring M] [AddCommMonoid R]
    [Module M R] : Module M {K : Matrix O O R // IsEquivariantMatrix G K} :=
  Function.Injective.module M { toFun := Subtype.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    Subtype.coe_injective (fun _ _ ↦ rfl)
end EquivariantMatrices

section EquivariantMatricesGroup
variable {G O R : Type*} [Group G] [MulAction Gᵐᵒᵖ O]

/-- Shifting the left index of an equivariant matrix by `g⁻¹` moves `g` to the right index. -/
theorem IsEquivariantMatrix.apply_rightAct_inv_left {K : Matrix O O R}
    (hK : IsEquivariantMatrix G K) (g : G) (o o' : O) :
    K (rightAct g⁻¹ o) o' = K o (rightAct g o') := by simpa using (hK (rightAct g⁻¹ o) o' g).symm

/-- Shifting the right index of an equivariant matrix by `g⁻¹` moves `g` to the left index. -/
theorem IsEquivariantMatrix.apply_rightAct_inv_right {K : Matrix O O R}
    (hK : IsEquivariantMatrix G K) (g : G) (o o' : O) :
    K o (rightAct g⁻¹ o') = K (rightAct g o) o' := by simpa using (hK o (rightAct g⁻¹ o') g).symm

/-- The identity matrix is equivariant under any group action. -/
theorem isEquivariantMatrix_one [DecidableEq O] [Zero R] [One R] :
    IsEquivariantMatrix G (1 : Matrix O O R) := fun o o' g ↦ by
  have hinj : rightAct g o = rightAct g o' ↔ o = o' := (rightActEquiv g).injective.eq_iff
  simp [Matrix.one_apply, hinj]

/-- Equivariant matrices are closed under matrix multiplication. -/
theorem IsEquivariantMatrix.mul [Fintype O] [Mul R] [AddCommMonoid R]
    {K₁ K₂ : Matrix O O R} (h₁ : IsEquivariantMatrix G K₁) (h₂ : IsEquivariantMatrix G K₂) :
    IsEquivariantMatrix G (K₁ * K₂) := by
  intro o o' g; simp only [Matrix.mul_apply]; rw [← Equiv.sum_comp (rightActEquiv g)]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [rightActEquiv_apply, h₁ o m g, h₂ m o' g]
end EquivariantMatricesGroup

/-! ### 3. Induced vector actions, equivariant linear maps, and the `S₃` counterexample -/

section InducedVectorActions
/-- Genuine left action `(g · y)_o := y (rightAct g o)` on `O → R` induced by a right `G`-action. -/
def leftInducedAct {G O R : Type*} [Monoid G] [MulAction Gᵐᵒᵖ O] (g : G) (y : O → R) : O → R :=
  fun o ↦ y (rightAct g o)

theorem leftInducedAct_def {G O R : Type*} [Monoid G] [MulAction Gᵐᵒᵖ O] (g : G) (y : O → R) :
    leftInducedAct g y = fun o ↦ y (rightAct g o) := rfl
@[simp, grind =] theorem leftInducedAct_apply {G O R : Type*} [Monoid G] [MulAction Gᵐᵒᵖ O]
    (g : G) (y : O → R) (o : O) : leftInducedAct g y o = y (rightAct g o) := rfl
@[simp, grind =] theorem leftInducedAct_one {G O R : Type*} [Monoid G] [MulAction Gᵐᵒᵖ O]
    (y : O → R) : leftInducedAct (1 : G) y = y := by ext o; simp
@[simp, grind =] theorem leftInducedAct_mul {G O R : Type*} [Monoid G] [MulAction Gᵐᵒᵖ O]
    (g h : G) (y : O → R) :
    leftInducedAct (g * h) y = leftInducedAct g (leftInducedAct h y) := by ext o; simp

/-- Bundled `MulAction G (O → R)` structure for `leftInducedAct`. -/
@[instance_reducible]
def leftInducedMulAction {G O R : Type*} [Monoid G] [MulAction Gᵐᵒᵖ O] : MulAction G (O → R) :=
  { smul := leftInducedAct, one_smul := leftInducedAct_one, mul_smul := leftInducedAct_mul }

/-- The inverted-index map `(g, y) ↦ fun o ↦ y (rightAct g⁻¹ o)` on `O → R`. -/
def invInducedMap {G O R : Type*} [Group G] [MulAction Gᵐᵒᵖ O] (g : G) (y : O → R) : O → R :=
  fun o ↦ y (rightAct g⁻¹ o)

theorem invInducedMap_def {G O R : Type*} [Group G] [MulAction Gᵐᵒᵖ O] (g : G) (y : O → R) :
    invInducedMap g y = fun o ↦ y (rightAct g⁻¹ o) := rfl
@[simp, grind =] theorem invInducedMap_apply {G O R : Type*} [Group G] [MulAction Gᵐᵒᵖ O]
    (g : G) (y : O → R) (o : O) : invInducedMap g y o = y (rightAct g⁻¹ o) := rfl
@[simp, grind =] theorem invInducedMap_one {G O R : Type*} [Group G] [MulAction Gᵐᵒᵖ O]
    (y : O → R) : invInducedMap (1 : G) y = y := by ext o; simp

/-- Because `rightAct` is a right action (`o · (g h) = (o · g) · h`), `invInducedMap` reverses
group multiplication order: `invInducedMap (g * h) y = invInducedMap h (invInducedMap g y)`. -/
theorem invInducedMap_mul {G O R : Type*} [Group G] [MulAction Gᵐᵒᵖ O] (g h : G) (y : O → R) :
    invInducedMap (g * h) y = invInducedMap h (invInducedMap g y) := by ext o; simp [mul_inv_rev]

/-- Concrete non-abelian counterexample on `Equiv.Perm (Fin 3)` acting on itself by right
multiplication: `invInducedMap` fails the left-action associativity identity. -/
theorem invInducedMap_not_mul_compat_perm_fin3 :
    ∃ (g h : Equiv.Perm (Fin 3)) (y : Equiv.Perm (Fin 3) → ℂ),
      invInducedMap (g * h) y ≠ invInducedMap g (invInducedMap h y) := by
  let g : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let h : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let y : Equiv.Perm (Fin 3) → ℂ := fun σ ↦ ((σ 0).val : ℂ)
  refine ⟨g, h, y, fun hEq ↦ ?_⟩
  have h1 : (((h⁻¹ * g⁻¹) 0).val : ℂ) = (((g⁻¹ * h⁻¹) 0).val : ℂ) := by
    simpa only [invInducedMap_apply, rightAct_self_eq_mul, one_mul, mul_inv_rev, y]
      using congrFun hEq 1
  have hlhs : ((h⁻¹ * g⁻¹) 0).val = 2 := by decide
  have hrhs : ((g⁻¹ * h⁻¹) 0).val = 1 := by decide
  rw [hlhs, hrhs] at h1; norm_num at h1

/-- A matrix `K : Matrix O O R` is `G`-equivariant iff `y ↦ K *ᵥ y` commutes with `leftInducedAct g`
for every `g : G`. -/
theorem isEquivariantMatrix_iff_mulVec_leftInducedAct {G O R : Type*} [Group G]
    [MulAction Gᵐᵒᵖ O] [Fintype O] [Semiring R] {K : Matrix O O R} :
    IsEquivariantMatrix G K ↔
      ∀ (g : G) (y : O → R), K *ᵥ leftInducedAct g y = leftInducedAct g (K *ᵥ y) := by
  refine ⟨fun hK g y ↦ ?_, fun h o o' g ↦ ?_⟩
  · ext o; simp only [Matrix.mulVec, dotProduct, leftInducedAct_apply]
    rw [← Equiv.sum_comp (rightActEquiv g) (fun m ↦ K (rightAct g o) m * y m)]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [rightActEquiv_apply, hK o m g]
  · classical
    let e : O → R := Pi.single (rightAct g o') 1
    have hfun := congrFun (h g e) o
    simp only [Matrix.mulVec, dotProduct, leftInducedAct_apply] at hfun
    have hlhs : (∑ m : O, K o m * e (rightAct g m)) = K o o' := by
      rw [Finset.sum_eq_single o']
      · simp [e]
      · intro m _ hm
        have hne : rightAct g m ≠ rightAct g o' := fun hEq ↦ hm ((rightActEquiv g).injective hEq)
        simp [e, Pi.single_eq_of_ne hne]
      · exact fun hm ↦ (hm (Finset.mem_univ _)).elim
    have hrhs : (∑ m : O, K (rightAct g o) m * e m) = K (rightAct g o) (rightAct g o') := by
      rw [Finset.sum_eq_single (rightAct g o')]
      · simp [e]
      · intro m _ hm; simp [e, Pi.single_eq_of_ne hm]
      · exact fun hm ↦ (hm (Finset.mem_univ _)).elim
    rw [hlhs, hrhs] at hfun; exact hfun.symm

/-- A matrix `K : Matrix O O R` is `G`-equivariant iff `y ↦ K *ᵥ y` commutes with `invInducedMap g`
for every `g : G`. -/
theorem isEquivariantMatrix_iff_mulVec_invInducedMap {G O R : Type*} [Group G]
    [MulAction Gᵐᵒᵖ O] [Fintype O] [Semiring R] {K : Matrix O O R} :
    IsEquivariantMatrix G K ↔
      ∀ (g : G) (y : O → R), K *ᵥ invInducedMap g y = invInducedMap g (K *ᵥ y) := by
  have heq : ∀ (g : G) (y : O → R), invInducedMap g y = leftInducedAct g⁻¹ y := fun _ _ ↦ rfl
  rw [isEquivariantMatrix_iff_mulVec_leftInducedAct]
  exact ⟨fun h g y ↦ by simpa only [heq] using h g⁻¹ y,
    fun h g y ↦ by simpa only [heq, inv_inv] using h g⁻¹ y⟩

section LeftEquivariantMulVec
attribute [local instance] leftInducedMulAction

/-- With respect to `leftInducedMulAction` on `O → R`, a matrix `K : Matrix O O R` is
`G`-equivariant if and only if `Matrix.mulVec K` satisfies `IsLeftEquivariant G`. -/
theorem isEquivariantMatrix_iff_isLeftEquivariant_mulVec {G O R : Type*} [Group G]
    [MulAction Gᵐᵒᵖ O] [Fintype O] [Semiring R] {K : Matrix O O R} :
    IsEquivariantMatrix G K ↔ IsLeftEquivariant G (Matrix.mulVec K) :=
  isEquivariantMatrix_iff_mulVec_leftInducedAct
end LeftEquivariantMulVec
end InducedVectorActions

/-! ### 4. Convolution kernels, group convolution, and transposed kernels -/

section ConvolutionKernels
variable {G O R : Type*} [Group G] [MulAction Gᵐᵒᵖ O]

/-- Convolution kernel `A : G → Matrix S S R` associated to `K : Matrix O O R`, defined by
`A g s s' = K s.1 (rightAct g⁻¹ s'.1)`. -/
def toConvKernel {S : Finset O} (_hS : IsOrbitRepSet G S) (K : Matrix O O R) :
    G → Matrix S S R := fun g ↦ Matrix.of fun s s' ↦ K s.1 (rightAct g⁻¹ s'.1)

theorem toConvKernel_def {S : Finset O} (hS : IsOrbitRepSet G S) (K : Matrix O O R) :
    toConvKernel hS K = fun g ↦ Matrix.of fun s s' ↦ K s.1 (rightAct g⁻¹ s'.1) := rfl
@[simp, grind =] theorem toConvKernel_apply {S : Finset O} (hS : IsOrbitRepSet G S)
    (K : Matrix O O R) (g : G) (s s' : S) :
    toConvKernel hS K g s s' = K s.1 (rightAct g⁻¹ s'.1) := rfl

/-- Equivariant matrix `K : Matrix O O R` reconstructed from `A : G → Matrix S S R` via
`K (s · g) (s' · h) = A (g * h⁻¹) s s'`. -/
noncomputable def fromConvKernel {S : Finset O} (hfree : IsFreeRightAction G O)
    (hS : IsOrbitRepSet G S) (A : G → Matrix S S R) : Matrix O O R :=
  Matrix.of fun o o' ↦
    let p := (hS.orbitCoordEquiv hfree).symm o
    let p' := (hS.orbitCoordEquiv hfree).symm o'
    A (p.2 * p'.2⁻¹) p.1 p'.1

theorem fromConvKernel_def {S : Finset O} (hfree : IsFreeRightAction G O)
    (hS : IsOrbitRepSet G S) (A : G → Matrix S S R) :
    fromConvKernel hfree hS A = Matrix.of fun o o' ↦
      let p := (hS.orbitCoordEquiv hfree).symm o
      let p' := (hS.orbitCoordEquiv hfree).symm o'
      A (p.2 * p'.2⁻¹) p.1 p'.1 := rfl
@[simp, grind =] theorem fromConvKernel_apply_rightAct {S : Finset O}
    (hfree : IsFreeRightAction G O) (hS : IsOrbitRepSet G S) (A : G → Matrix S S R)
    (g h : G) (s s' : S) :
    fromConvKernel hfree hS A (rightAct g s.1) (rightAct h s'.1) = A (g * h⁻¹) s s' := by
  simp [fromConvKernel_def]

/-- Every matrix reconstructed via `fromConvKernel` is `G`-equivariant. -/
theorem isEquivariantMatrix_fromConvKernel {S : Finset O} (hfree : IsFreeRightAction G O)
    (hS : IsOrbitRepSet G S) (A : G → Matrix S S R) :
    IsEquivariantMatrix G (fromConvKernel hfree hS A) := by
  intro o o' k
  obtain ⟨⟨s, g⟩, rfl⟩ := (hS.orbitCoordEquiv hfree).surjective o
  obtain ⟨⟨s', h⟩, rfl⟩ := (hS.orbitCoordEquiv hfree).surjective o'
  simp only [IsOrbitRepSet.orbitCoordEquiv_apply, ← rightAct_mul, fromConvKernel_apply_rightAct,
    mul_inv_rev, mul_assoc, mul_inv_cancel_left]

/-- Reconstructing from `toConvKernel hS K` recovers any `G`-equivariant matrix `K`. -/
theorem fromConvKernel_toConvKernel {S : Finset O} (hfree : IsFreeRightAction G O)
    (hS : IsOrbitRepSet G S) {K : Matrix O O R} (hK : IsEquivariantMatrix G K) :
    fromConvKernel hfree hS (toConvKernel hS K) = K := by
  ext o o'
  obtain ⟨⟨s, g⟩, rfl⟩ := (hS.orbitCoordEquiv hfree).surjective o
  obtain ⟨⟨s', h⟩, rfl⟩ := (hS.orbitCoordEquiv hfree).surjective o'
  simp only [IsOrbitRepSet.orbitCoordEquiv_apply, fromConvKernel_apply_rightAct,
    toConvKernel_apply, mul_inv_rev, inv_inv, rightAct_mul]
  rw [← hK s.1 (rightAct g⁻¹ (rightAct h s'.1)) g, rightAct_self_inv]

/-- Extracting the convolution kernel of `fromConvKernel hfree hS A` recovers `A`. -/
@[simp, grind =] theorem toConvKernel_fromConvKernel {S : Finset O} (hfree : IsFreeRightAction G O)
    (hS : IsOrbitRepSet G S) (A : G → Matrix S S R) :
    toConvKernel hS (fromConvKernel hfree hS A) = A := by
  ext g s s'
  have hs : s.1 = rightAct (1 : G) s.1 := (rightAct_one s.1).symm
  rw [toConvKernel_apply]; nth_rw 1 [hs]; rw [fromConvKernel_apply_rightAct, one_mul, inv_inv]

/-- `R`-linear bijection between `G`-equivariant matrices on `O` and kernels `G → Matrix S S R`. -/
noncomputable def equivariantMatrixEquivConvKernel (R : Type*) [Semiring R] {S : Finset O}
    (hfree : IsFreeRightAction G O) (hS : IsOrbitRepSet G S) :
    {K : Matrix O O R // IsEquivariantMatrix G K} ≃ₗ[R] (G → Matrix S S R) where
  toFun K := toConvKernel hS K.1
  invFun A := ⟨fromConvKernel hfree hS A, isEquivariantMatrix_fromConvKernel hfree hS A⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv K := Subtype.ext (fromConvKernel_toConvKernel hfree hS K.2)
  right_inv A := toConvKernel_fromConvKernel hfree hS A

@[simp, grind =] theorem equivariantMatrixEquivConvKernel_apply (R : Type*) [Semiring R]
    {S : Finset O} (hfree : IsFreeRightAction G O) (hS : IsOrbitRepSet G S)
    (K : {K : Matrix O O R // IsEquivariantMatrix G K}) :
    equivariantMatrixEquivConvKernel R hfree hS K = toConvKernel hS K.1 := rfl
@[simp, grind =] theorem coe_equivariantMatrixEquivConvKernel_symm (R : Type*) [Semiring R]
    {S : Finset O} (hfree : IsFreeRightAction G O) (hS : IsOrbitRepSet G S)
    (A : G → Matrix S S R) :
    ((equivariantMatrixEquivConvKernel R hfree hS).symm A).1 = fromConvKernel hfree hS A := rfl
end ConvolutionKernels

section GroupConvolution
/-- Group convolution `(A * u)(g) = ∑ h : G, A(h) *ᵥ u(h⁻¹ * g)` of `A` with `u`. -/
def convKernelAct {G S R : Type*} [Group G] [Fintype G] [Fintype S] [Semiring R]
    (A : G → Matrix S S R) (u : G → S → R) : G → S → R :=
  fun g ↦ ∑ h : G, (A h) *ᵥ (u (h⁻¹ * g))

theorem convKernelAct_def {G S R : Type*} [Group G] [Fintype G] [Fintype S] [Semiring R]
    (A : G → Matrix S S R) (u : G → S → R) :
    convKernelAct A u = fun g ↦ ∑ h : G, (A h) *ᵥ (u (h⁻¹ * g)) := rfl
@[simp, grind =] theorem convKernelAct_apply {G S R : Type*} [Group G] [Fintype G] [Fintype S]
    [Semiring R] (A : G → Matrix S S R) (u : G → S → R) (g : G) :
    convKernelAct A u g = ∑ h : G, (A h) *ᵥ (u (h⁻¹ * g)) := rfl

/-- Matrix-vector multiplication by a `G`-equivariant matrix `K` equals group convolution with its
kernel `toConvKernel hS K` in orbit coordinates (`K y = A * y`). -/
theorem vecOrbitEquiv_mulVec_eq_convKernelAct {G O R : Type*} [Group G] [MulAction Gᵐᵒᵖ O]
    [Fintype G] [Fintype O] [Semiring R] {S : Finset O}
    (hfree : IsFreeRightAction G O) (hS : IsOrbitRepSet G S)
    {K : Matrix O O R} (hK : IsEquivariantMatrix G K) (y : O → R) :
    hS.vecOrbitEquiv R hfree (K *ᵥ y) =
      convKernelAct (toConvKernel hS K) (hS.vecOrbitEquiv R hfree y) := by
  ext g s
  let e : G ≃ G := ⟨fun k ↦ g * k⁻¹, fun h ↦ h⁻¹ * g, fun k ↦ by simp, fun h ↦ by simp⟩
  calc
    hS.vecOrbitEquiv R hfree (K *ᵥ y) g s
      = ∑ o' : O, K (rightAct g s.1) o' * y o' := by simp [Matrix.mulVec, dotProduct]
    _ = ∑ k : G, ∑ s' : S, K (rightAct g s.1) (rightAct k s'.1) * y (rightAct k s'.1) :=
          (hS.sum_orbit hfree fun o' ↦ K (rightAct g s.1) o' * y o').symm
    _ = ∑ k : G, ∑ s' : S,
          K s.1 (rightAct (e k)⁻¹ s'.1) * y (rightAct ((e k)⁻¹ * g) s'.1) := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
          have he1 : (e k)⁻¹ * g = k := by simp [e]
          have he2 : (e k)⁻¹ = k * g⁻¹ := by simp [e]
          rw [he1, he2, rightAct_mul]
          have hshift := hK s.1 (rightAct g⁻¹ (rightAct k s'.1)) g
          rw [rightAct_self_inv] at hshift; rw [hshift]
    _ = ∑ h : G, ∑ s' : S, K s.1 (rightAct h⁻¹ s'.1) * y (rightAct (h⁻¹ * g) s'.1) :=
          Equiv.sum_comp e fun h ↦
            ∑ s' : S, K s.1 (rightAct h⁻¹ s'.1) * y (rightAct (h⁻¹ * g) s'.1)
    _ = convKernelAct (toConvKernel hS K) (hS.vecOrbitEquiv R hfree y) g s := by
          simp [convKernelAct_apply, Matrix.mulVec, dotProduct]

/-- Transposed convolution kernel `Aᵀ(g) := (A(g⁻¹))ᵀ` corresponding to `Kᵀ`. -/
def transposeKernel {G S R : Type*} [Inv G] (A : G → Matrix S S R) : G → Matrix S S R :=
  fun g ↦ (A g⁻¹)ᵀ

theorem transposeKernel_def {G S R : Type*} [Inv G] (A : G → Matrix S S R) :
    transposeKernel A = fun g ↦ (A g⁻¹)ᵀ := rfl
@[simp, grind =] theorem transposeKernel_apply {G S R : Type*} [Inv G]
    (A : G → Matrix S S R) (g : G) : transposeKernel A g = (A g⁻¹)ᵀ := rfl
@[simp, grind =] theorem transposeKernel_entry {G S R : Type*} [Inv G]
    (A : G → Matrix S S R) (g : G) (s s' : S) : transposeKernel A g s s' = A g⁻¹ s' s := rfl
@[simp, grind =] theorem transposeKernel_transposeKernel {G S R : Type*} [InvolutiveInv G]
    (A : G → Matrix S S R) : transposeKernel (transposeKernel A) = A := by ext g s s'; simp

/-- The convolution kernel of `Kᵀ` for an equivariant matrix `K` is
`transposeKernel (toConvKernel hS K)`. -/
theorem toConvKernel_transpose {G O R : Type*} [Group G] [MulAction Gᵐᵒᵖ O] {S : Finset O}
    (hS : IsOrbitRepSet G S) {K : Matrix O O R} (hK : IsEquivariantMatrix G K) :
    toConvKernel hS Kᵀ = transposeKernel (toConvKernel hS K) := by
  ext g s s'
  simp only [toConvKernel_apply, Matrix.transpose_apply, transposeKernel_entry, inv_inv]
  exact hK.apply_rightAct_inv_left g s'.1 s.1

/-- Matrix-vector multiplication by `Kᵀ` corresponds in orbit coordinates to group convolution with
`transposeKernel (toConvKernel hS K)`. -/
theorem vecOrbitEquiv_transpose_mulVec {G O R : Type*} [Group G] [MulAction Gᵐᵒᵖ O]
    [Fintype G] [Fintype O] [Semiring R] {S : Finset O}
    (hfree : IsFreeRightAction G O) (hS : IsOrbitRepSet G S)
    {K : Matrix O O R} (hK : IsEquivariantMatrix G K) (y : O → R) :
    hS.vecOrbitEquiv R hfree (Kᵀ *ᵥ y) =
      convKernelAct (transposeKernel (toConvKernel hS K)) (hS.vecOrbitEquiv R hfree y) := by
  rw [← toConvKernel_transpose hS hK]
  exact vecOrbitEquiv_mulVec_eq_convKernelAct hfree hS hK.transpose y

/-- Over a commutative semiring, right eigenpairs of `Kᵀ` coincide with left eigenpairs of `K`. -/
theorem transpose_mulVec_eq_smul_iff_vecMul {O R : Type*} [Fintype O] [CommSemiring R]
    {K : Matrix O O R} {v : O → R} {μ : R} :
    Kᵀ *ᵥ v = μ • v ↔ Matrix.vecMul v K = μ • v := by rw [Matrix.mulVec_transpose]

/-- Left eigenpairs `Matrix.vecMul v K = μ • v` of an equivariant matrix `K` over a commutative
semiring correspond to convolution eigenpairs of `transposeKernel (toConvKernel hS K)`. -/
theorem leftEigenpair_iff_convKernelAct_transposeKernel {G O R : Type*} [Group G]
    [MulAction Gᵐᵒᵖ O] [Fintype G] [Fintype O] [CommSemiring R] {S : Finset O}
    (hfree : IsFreeRightAction G O) (hS : IsOrbitRepSet G S)
    {K : Matrix O O R} (hK : IsEquivariantMatrix G K) {v : O → R} {μ : R} :
    Matrix.vecMul v K = μ • v ↔
      convKernelAct (transposeKernel (toConvKernel hS K)) (hS.vecOrbitEquiv R hfree v) =
        μ • hS.vecOrbitEquiv R hfree v := by
  rw [← transpose_mulVec_eq_smul_iff_vecMul, ← (hS.vecOrbitEquiv R hfree).injective.eq_iff,
    map_smul, vecOrbitEquiv_transpose_mulVec hfree hS hK]
end GroupConvolution

/-! ### 5. Compiled examples from Sections 2.1 and 2.2 -/

section SquareSymmetryExample
/-- The symmetry group `DihedralGroup 4` of the square has cardinality `8`. -/
theorem card_dihedralGroup_four : Fintype.card (DihedralGroup 4) = 8 := DihedralGroup.card

/-- In `DihedralGroup 4`, composing two 90-degree rotations `r 1` yields `r 2`. -/
theorem dihedralGroup_four_r_one_mul_r_one :
    DihedralGroup.r (1 : ZMod 4) * DihedralGroup.r 1 = DihedralGroup.r 2 := by
  rw [DihedralGroup.r_mul_r, one_add_one_eq_two]

/-- Every reflection `sr i` (`i : ZMod 4`) in `DihedralGroup 4` satisfies `sr i * sr i = 1`. -/
theorem dihedralGroup_four_sr_mul_self (i : ZMod 4) :
    DihedralGroup.sr i * DihedralGroup.sr i = 1 := DihedralGroup.sr_mul_self i
end SquareSymmetryExample

private lemma multiplicative_zmod2_cases (g : Multiplicative (ZMod 2)) :
    g = 1 ∨ g = Multiplicative.ofAdd 1 := by
  generalize hk : g.toAdd = k; fin_cases k
  · exact Or.inl (Multiplicative.toAdd.injective hk)
  · exact Or.inr (Multiplicative.toAdd.injective hk)

private lemma univ_multiplicative_zmod2 :
    (Finset.univ : Finset (Multiplicative (ZMod 2))) = {1, Multiplicative.ofAdd 1} := by
  ext g; simp [multiplicative_zmod2_cases g]

private lemma sum_multiplicative_zmod2 {M : Type*} [AddCommMonoid M]
    (f : Multiplicative (ZMod 2) → M) :
    ∑ h : Multiplicative (ZMod 2), f h = f 1 + f (Multiplicative.ofAdd 1) := by
  rw [univ_multiplicative_zmod2, Finset.sum_pair (by decide)]

section ZMod2OrbitsExample
/-- Diagonal right action of `Multiplicative (ZMod 2)` on `ZMod 2 × ZMod 2` via
`(a, b) · g = (a + g.toAdd, b + g.toAdd)`. -/
@[instance_reducible]
def zmod2DiagMulAction : MulAction (Multiplicative (ZMod 2))ᵐᵒᵖ (ZMod 2 × ZMod 2) where
  smul g p := (p.1 + g.unop.toAdd, p.2 + g.unop.toAdd)
  one_smul p := Prod.ext (add_zero p.1) (add_zero p.2)
  mul_smul _ _ p := Prod.ext (add_assoc p.1 _ _).symm (add_assoc p.2 _ _).symm

attribute [local instance] zmod2DiagMulAction

@[simp, grind =] theorem rightAct_zmod2Diag (g : Multiplicative (ZMod 2)) (p : ZMod 2 × ZMod 2) :
    rightAct g p = (p.1 + g.toAdd, p.2 + g.toAdd) := rfl

/-- The diagonal right action of `Multiplicative (ZMod 2)` on `ZMod 2 × ZMod 2` is free. -/
theorem isFreeRightAction_zmod2_diag :
    IsFreeRightAction (Multiplicative (ZMod 2)) (ZMod 2 × ZMod 2) :=
  fun _ _ _ hEq ↦ Multiplicative.toAdd.injective (add_left_cancel (congrArg Prod.fst hEq))

/-- The diagonal `ZMod 2` orbit of `(0, 0)` is `{(0, 0), (1, 1)}`. -/
theorem rightOrbit_zmod2_zero_zero :
    rightOrbit (Multiplicative (ZMod 2)) ((0, 0) : ZMod 2 × ZMod 2) = {(0, 0), (1, 1)} := by
  ext ⟨a, b⟩
  simp only [mem_rightOrbit_iff, rightAct_zmod2Diag, zero_add, Set.mem_insert_iff,
    Set.mem_singleton_iff, Prod.mk.injEq]
  refine ⟨fun ⟨g, ha, hb⟩ ↦ ?_, fun h ↦ ?_⟩
  · subst ha hb; rcases multiplicative_zmod2_cases g with rfl | rfl <;> decide
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨1, rfl, rfl⟩, ⟨Multiplicative.ofAdd 1, rfl, rfl⟩]

/-- The diagonal `ZMod 2` orbit of `(0, 1)` is `{(0, 1), (1, 0)}`. -/
theorem rightOrbit_zmod2_zero_one :
    rightOrbit (Multiplicative (ZMod 2)) ((0, 1) : ZMod 2 × ZMod 2) = {(0, 1), (1, 0)} := by
  ext ⟨a, b⟩
  simp only [mem_rightOrbit_iff, rightAct_zmod2Diag, zero_add, Set.mem_insert_iff,
    Set.mem_singleton_iff, Prod.mk.injEq]
  refine ⟨fun ⟨g, ha, hb⟩ ↦ ?_, fun h ↦ ?_⟩
  · subst ha hb; rcases multiplicative_zmod2_cases g with rfl | rfl <;> decide
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨1, rfl, by decide⟩, ⟨Multiplicative.ofAdd 1, rfl, by decide⟩]

/-- `{(0, 0), (0, 1)}` is a complete set of orbit representatives for `zmod2DiagMulAction`. -/
theorem isOrbitRepSet_zmod2_zero_one :
    IsOrbitRepSet (Multiplicative (ZMod 2)) ({(0, 0), (0, 1)} : Finset (ZMod 2 × ZMod 2)) := by
  refine ⟨fun ⟨a, b⟩ ↦ ?_, fun s₁ hs₁ s₂ hs₂ g hg ↦ ?_⟩
  · fin_cases a <;> fin_cases b
    exacts [⟨(0, 0), by simp, 1, by decide⟩, ⟨(0, 1), by simp, 1, by decide⟩,
      ⟨(0, 1), by simp, Multiplicative.ofAdd 1, by decide⟩,
      ⟨(0, 0), by simp, Multiplicative.ofAdd 1, by decide⟩]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hs₁ hs₂
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;>
      rcases multiplicative_zmod2_cases g with rfl | rfl <;> revert hg <;> decide

/-- `{(0, 0), (1, 0)}` is also a complete set of orbit representatives for `zmod2DiagMulAction`. -/
theorem isOrbitRepSet_zmod2_one_zero :
    IsOrbitRepSet (Multiplicative (ZMod 2)) ({(0, 0), (1, 0)} : Finset (ZMod 2 × ZMod 2)) := by
  refine ⟨fun ⟨a, b⟩ ↦ ?_, fun s₁ hs₁ s₂ hs₂ g hg ↦ ?_⟩
  · fin_cases a <;> fin_cases b
    exacts [⟨(0, 0), by simp, 1, by decide⟩, ⟨(1, 0), by simp, Multiplicative.ofAdd 1, by decide⟩,
      ⟨(1, 0), by simp, 1, by decide⟩, ⟨(0, 0), by simp, Multiplicative.ofAdd 1, by decide⟩]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hs₁ hs₂
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;>
      rcases multiplicative_zmod2_cases g with rfl | rfl <;> revert hg <;> decide
end ZMod2OrbitsExample

section PDEReflectionExample
/-- Space `C²(ℝ)` of twice continuously differentiable functions `ℝ → ℝ`. -/
def C2Real : Type := {y : ℝ → ℝ // ContDiff ℝ 2 y}

/-- Literal formula `(g, y) ↦ fun x ↦ y (-g * x)` on `C²(ℝ)` for `g ∈ {+1, -1}` (`ℤˣ`). -/
def pdeLiteralReflMap (g : ℤˣ) (y : C2Real) : C2Real :=
  ⟨fun x ↦ y.1 (-((g : ℤ) : ℝ) * x), y.2.comp (contDiff_const.mul contDiff_id)⟩

theorem pdeLiteralReflMap_def (g : ℤˣ) (y : C2Real) :
    pdeLiteralReflMap g y =
      ⟨fun x ↦ y.1 (-((g : ℤ) : ℝ) * x), y.2.comp (contDiff_const.mul contDiff_id)⟩ := rfl

/-- At `1 : ℤˣ` (`+1`), `pdeLiteralReflMap 1` reflects the spatial variable rather than fixing
`y(x) = x`, refuting `1 • y = y`. -/
theorem pdeLiteralReflMap_one_ne_id :
    (pdeLiteralReflMap 1 ⟨id, contDiff_id⟩).1 1 ≠ (⟨id, contDiff_id⟩ : C2Real).1 1 := by
  change -(((1 : ℤˣ) : ℤ) : ℝ) * 1 ≠ 1; norm_num

/-- Repaired genuine left action `(g • y)(x) = y(((g : ℤ) : ℝ) * x)` of `ℤˣ` on `C²(ℝ)`. -/
instance instMulActionUnitsIntC2Real : MulAction ℤˣ C2Real where
  smul g y := ⟨fun x ↦ y.1 (((g : ℤ) : ℝ) * x), y.2.comp (contDiff_const.mul contDiff_id)⟩
  one_smul y := Subtype.ext <| funext fun x ↦ by
    change y.1 ((((1 : ℤˣ) : ℤ) : ℝ) * x) = y.1 x; simp
  mul_smul g h y := Subtype.ext <| funext fun x ↦ by
    change y.1 ((((g * h : ℤˣ) : ℤ) : ℝ) * x) = y.1 (((h : ℤ) : ℝ) * (((g : ℤ) : ℝ) * x))
    push_cast; ring_nf

@[simp, grind =] theorem smul_c2Real_apply (g : ℤˣ) (y : C2Real) (x : ℝ) :
    (g • y).1 x = y.1 (((g : ℤ) : ℝ) * x) := rfl

/-- Induced spatial reflection action of `ℤˣ` on functions `ℝ → ℝ`. -/
def reflActFun (g : ℤˣ) (f : ℝ → ℝ) : ℝ → ℝ := fun x ↦ f (((g : ℤ) : ℝ) * x)
theorem reflActFun_def (g : ℤˣ) (f : ℝ → ℝ) : reflActFun g f = fun x ↦ f (((g : ℤ) : ℝ) * x) := rfl
@[simp, grind =] theorem reflActFun_apply (g : ℤˣ) (f : ℝ → ℝ) (x : ℝ) :
    reflActFun g f x = f (((g : ℤ) : ℝ) * x) := rfl

/-- First derivative operator `∂_x` on `C²(ℝ)`. -/
noncomputable def dxOp (y : C2Real) : ℝ → ℝ := deriv y.1
theorem dxOp_def (y : C2Real) : dxOp y = deriv y.1 := rfl

/-- Second derivative operator `∂_{xx}²` on `C²(ℝ)`. -/
noncomputable def dxxOp (y : C2Real) : ℝ → ℝ := iteratedDeriv 2 y.1
theorem dxxOp_def (y : C2Real) : dxxOp y = iteratedDeriv 2 y.1 := rfl

/-- Squared first derivative operator `(∂_x y)²` on `C²(ℝ)`. -/
noncomputable def dxSqOp (y : C2Real) : ℝ → ℝ := fun x ↦ (deriv y.1 x) ^ 2
theorem dxSqOp_def (y : C2Real) : dxSqOp y = fun x ↦ (deriv y.1 x) ^ 2 := rfl

private lemma units_int_cast_sq_eq_one (g : ℤˣ) : (((g : ℤ) : ℝ)) ^ 2 = 1 := by
  rcases Int.units_eq_one_or g with rfl | rfl <;> norm_num

/-- Under `g ∈ ℤˣ`, `∂_x (g • y)` picks up the sign factor `(g : ℝ)`. -/
theorem dxOp_smul (g : ℤˣ) (y : C2Real) :
    dxOp (g • y) = ((g : ℤ) : ℝ) • reflActFun g (dxOp y) := by
  ext x
  change deriv (fun t ↦ y.1 (((g : ℤ) : ℝ) * t)) x =
    ((g : ℤ) : ℝ) * deriv y.1 (((g : ℤ) : ℝ) * x)
  simpa [smul_eq_mul] using deriv_comp_mul_left (((g : ℤ) : ℝ)) y.1 x

/-- The second derivative operator `dxxOp` (`∂_{xx}²`) is equivariant under `ℤˣ` on `C²(ℝ)`. -/
theorem dxxOp_equivariant (g : ℤˣ) (y : C2Real) :
    dxxOp (g • y) = reflActFun g (dxxOp y) := by
  ext x; let c : ℝ := ((g : ℤ) : ℝ)
  have hd1 : deriv (fun t ↦ y.1 (c * t)) = fun t ↦ c * deriv y.1 (c * t) :=
    funext fun t ↦ by simpa [smul_eq_mul] using deriv_comp_mul_left c y.1 t
  have hd2 : iteratedDeriv 2 (fun t ↦ y.1 (c * t)) x = c ^ 2 * iteratedDeriv 2 y.1 (c * x) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1,
      deriv_const_mul_field]
    have hdc : deriv (fun t ↦ deriv y.1 (c * t)) x = c * deriv (deriv y.1) (c * x) := by
      simpa [smul_eq_mul] using deriv_comp_mul_left c (deriv y.1) x
    rw [hdc, iteratedDeriv_succ, iteratedDeriv_one]; ring
  change iteratedDeriv 2 (fun t ↦ y.1 (c * t)) x = iteratedDeriv 2 y.1 (c * x)
  rw [hd2, units_int_cast_sq_eq_one g, one_mul]

/-- The gradient-squared operator `dxSqOp` (`(∂_x y)²`) is equivariant under `ℤˣ` on `C²(ℝ)`. -/
theorem dxSqOp_equivariant (g : ℤˣ) (y : C2Real) :
    dxSqOp (g • y) = reflActFun g (dxSqOp y) := by
  ext x; have hd := congrFun (dxOp_smul g y) x
  simp only [dxOp_def, Pi.smul_apply, smul_eq_mul, reflActFun_apply] at hd
  calc
    dxSqOp (g • y) x = (deriv (g • y).1 x) ^ 2 := rfl
    _ = (((g : ℤ) : ℝ) * deriv y.1 (((g : ℤ) : ℝ) * x)) ^ 2 := by rw [hd]
    _ = (((g : ℤ) : ℝ)) ^ 2 * (deriv y.1 (((g : ℤ) : ℝ) * x)) ^ 2 := by ring
    _ = reflActFun g (dxSqOp y) x := by rw [units_int_cast_sq_eq_one g, one_mul]; rfl

/-- The first derivative operator `dxOp` (`∂_x`) is not equivariant under `ℤˣ` on `C²(ℝ)`. -/
theorem dxOp_not_equivariant :
    ∃ (g : ℤˣ) (y : C2Real), dxOp (g • y) ≠ reflActFun g (dxOp y) := by
  let y₀ : C2Real := ⟨id, contDiff_id⟩
  refine ⟨-1, y₀, fun hEq ↦ ?_⟩
  have h0 := congrFun hEq 0; rw [congrFun (dxOp_smul (-1) y₀) 0] at h0
  simp only [Pi.smul_apply, smul_eq_mul, reflActFun_apply, mul_zero, dxOp_def,
    show deriv y₀.1 0 = 1 from deriv_id 0] at h0
  norm_num at h0
end PDEReflectionExample

section BlockCirculantExample
/-- Free right action of `Multiplicative (ZMod n)` (`[NeZero n]`) on `Fin n × α` shifting the
`Fin n` block index via `ZMod.finEquiv n`. -/
@[instance_reducible]
def instMulActionBlockShift {n : ℕ} {α : Type*} [NeZero n] :
    MulAction (Multiplicative (ZMod n))ᵐᵒᵖ (Fin n × α) where
  smul g p := (p.1 + (ZMod.finEquiv n).symm g.unop.toAdd, p.2)
  one_smul p := Prod.ext (by change p.1 + (ZMod.finEquiv n).symm 0 = p.1; simp) rfl
  mul_smul g h p := Prod.ext (by
    change p.1 + (ZMod.finEquiv n).symm (h.unop.toAdd + g.unop.toAdd) =
      p.1 + (ZMod.finEquiv n).symm h.unop.toAdd + (ZMod.finEquiv n).symm g.unop.toAdd
    rw [map_add, add_assoc]) rfl

attribute [local instance] instMulActionBlockShift

@[simp, grind =] theorem rightAct_blockShift {n : ℕ} {α : Type*} [NeZero n]
    (g : Multiplicative (ZMod n)) (p : Fin n × α) :
    rightAct g p = (p.1 + (ZMod.finEquiv n).symm g.toAdd, p.2) := rfl

/-- Shifting the `Fin n` block index is a free right action of `Multiplicative (ZMod n)`. -/
theorem isFreeRightAction_blockShift (n : ℕ) (α : Type*) [NeZero n] :
    IsFreeRightAction (Multiplicative (ZMod n)) (Fin n × α) := by
  intro p g h hEq
  have h1 : p.1 + (ZMod.finEquiv n).symm g.toAdd = p.1 + (ZMod.finEquiv n).symm h.toAdd :=
    congrArg Prod.fst hEq
  exact Multiplicative.toAdd.injective ((ZMod.finEquiv n).symm.injective (add_left_cancel h1))

/-- Canonical `0`-th block orbit-representative set `{(0, a) : a ∈ α}` in `Fin n × α`. -/
def blockZeroTransversal (n : ℕ) (α : Type*) [NeZero n] [Fintype α] : Finset (Fin n × α) :=
  Finset.univ.map ⟨fun a ↦ (0, a), fun _ _ h ↦ (Prod.mk.inj h).2⟩

@[simp, grind =] theorem mem_blockZeroTransversal_iff {n : ℕ} {α : Type*} [NeZero n] [Fintype α]
    {p : Fin n × α} : p ∈ blockZeroTransversal n α ↔ p.1 = 0 := by
  rcases p with ⟨i, a⟩; simp only [blockZeroTransversal, Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, hb⟩ ↦ (congrArg Prod.fst hb).symm, fun hi ↦ ⟨a, Prod.ext hi.symm rfl⟩⟩

/-- `blockZeroTransversal n α` is a complete set of orbit representatives on `Fin n × α`. -/
theorem isOrbitRepSet_blockZeroTransversal (n : ℕ) (α : Type*) [NeZero n] [Fintype α] :
    IsOrbitRepSet (Multiplicative (ZMod n)) (blockZeroTransversal n α) := by
  refine ⟨fun ⟨i, a⟩ ↦ ⟨(0, a), by simp, Multiplicative.ofAdd (ZMod.finEquiv n i), by simp⟩,
    fun ⟨i₁, a₁⟩ hs₁ ⟨i₂, a₂⟩ hs₂ g hg ↦ ?_⟩
  rw [mem_blockZeroTransversal_iff] at hs₁ hs₂; dsimp only at hs₁ hs₂; subst hs₁ hs₂
  rw [rightAct_blockShift] at hg; have ha : a₁ = a₂ := congrArg Prod.snd hg; exact Prod.ext rfl ha

/-- A block matrix `K : Matrix (Fin n × α) (Fin n × α) R` (`[NeZero n]`) is equivariant under the
cyclic block-shift action of `Multiplicative (ZMod n)` if and only if it is block circulant. -/
theorem isEquivariantMatrix_iff_isBlockCirculant {n : ℕ} {α R : Type*} [NeZero n]
    {K : Matrix (Fin n × α) (Fin n × α) R} :
    IsEquivariantMatrix (Multiplicative (ZMod n)) K ↔ Matrix.IsBlockCirculant K := by
  rw [isEquivariantMatrix_iff, Matrix.isBlockCirculant_iff]
  refine ⟨fun hK i j k a c ↦ ?_,
    fun hBC ⟨i, a⟩ ⟨j, c⟩ g ↦ hBC i j ((ZMod.finEquiv n).symm g.toAdd) a c⟩
  simpa using hK (i, a) (j, c) (Multiplicative.ofAdd (ZMod.finEquiv n k))

/-- For `Unit` blocks (`m = 1`), `Multiplicative (ZMod n)`-equivariant matrices on `Fin n × Unit`
are precisely scalar circulant matrices `Matrix.circulant v`. -/
theorem isEquivariantMatrix_unit_iff_exists_circulant {n : ℕ} {R : Type*} [NeZero n]
    {U : Matrix (Fin n × Unit) (Fin n × Unit) R} :
    IsEquivariantMatrix (Multiplicative (ZMod n)) U ↔
      ∃ v : Fin n → R, ∀ i j : Fin n, U (i, ()) (j, ()) = Matrix.circulant v i j :=
  isEquivariantMatrix_iff_isBlockCirculant.trans Matrix.isBlockCirculant_unit_iff_exists_circulant
end BlockCirculantExample

section PeriodicHeatExample
attribute [local instance] instMulActionBlockShift

/-- Stencil generator `v : Fin n → R` (`[NeZero n]`) of the 1D periodic finite-difference
Laplacian (`2 y_i - y_{i - 1} - y_{i + 1}`), equal to `[2, -1, 0, …, 0, -1]` for `3 ≤ n`. -/
def periodicHeatStencil (n : ℕ) (R : Type*) [NeZero n] [Ring R] (k : Fin n) : R :=
  (if k = 0 then 2 else 0) - (if k = 1 then 1 else 0) - (if k = -1 then 1 else 0)
theorem periodicHeatStencil_def (n : ℕ) (R : Type*) [NeZero n] [Ring R] :
    periodicHeatStencil n R = fun k ↦
      (if k = 0 then 2 else 0) - (if k = 1 then 1 else 0) - (if k = -1 then 1 else 0) := rfl
@[simp, grind =] theorem periodicHeatStencil_apply {n : ℕ} {R : Type*} [NeZero n] [Ring R]
    (k : Fin n) : periodicHeatStencil n R k =
      (if k = 0 then 2 else 0) - (if k = 1 then 1 else 0) - (if k = -1 then 1 else 0) := rfl

/-- Multiplying `Matrix.circulant (periodicHeatStencil n R)` by `y : Fin n → R` evaluates
`2 * y i - y (i - 1) - y (i + 1)` at every grid node `i`. -/
theorem mulVec_circulant_periodicHeatStencil {n : ℕ} {R : Type*} [NeZero n] [Ring R]
    (y : Fin n → R) (i : Fin n) :
    (Matrix.circulant (periodicHeatStencil n R) *ᵥ y) i = 2 * y i - y (i - 1) - y (i + 1) := by
  have h0 : ∀ j : Fin n, (i - j = 0) ↔ j = i := fun j ↦
    ⟨fun h ↦ (sub_eq_zero.mp h).symm, fun h ↦ h ▸ sub_self i⟩
  have h1 : ∀ j : Fin n, (i - j = 1) ↔ j = i - 1 := fun j ↦
    ⟨fun h ↦ by rw [← h, sub_sub_cancel], fun h ↦ h ▸ sub_sub_cancel i 1⟩
  have hm1 : ∀ j : Fin n, (i - j = -1) ↔ j = i + 1 := fun j ↦
    ⟨fun h ↦ by have hi := eq_add_of_sub_eq h; rw [hi]; abel, fun h ↦ by rw [h]; abel⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.circulant_apply, periodicHeatStencil_apply, sub_mul,
    Finset.sum_sub_distrib, ite_mul, zero_mul, one_mul, h0, h1, hm1, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- Discrete 1D periodic heat / Laplacian stencil matrix on `Fin n × Unit` (`[NeZero n]`). -/
def periodicHeatMatrix (n : ℕ) (R : Type*) [NeZero n] [Ring R] :
    Matrix (Fin n × Unit) (Fin n × Unit) R :=
  Matrix.of fun p q ↦ Matrix.circulant (periodicHeatStencil n R) p.1 q.1
theorem periodicHeatMatrix_def (n : ℕ) (R : Type*) [NeZero n] [Ring R] :
    periodicHeatMatrix n R =
      Matrix.of fun p q ↦ Matrix.circulant (periodicHeatStencil n R) p.1 q.1 := rfl
@[simp, grind =] theorem periodicHeatMatrix_apply {n : ℕ} {R : Type*} [NeZero n] [Ring R]
    (p q : Fin n × Unit) :
    periodicHeatMatrix n R p q = Matrix.circulant (periodicHeatStencil n R) p.1 q.1 := rfl

/-- `periodicHeatMatrix n R` is `Multiplicative (ZMod n)`-equivariant via
`isEquivariantMatrix_unit_iff_exists_circulant`. -/
theorem isEquivariantMatrix_periodicHeatMatrix (n : ℕ) (R : Type*) [NeZero n] [Ring R] :
    IsEquivariantMatrix (Multiplicative (ZMod n)) (periodicHeatMatrix n R) :=
  isEquivariantMatrix_unit_iff_exists_circulant.mpr ⟨periodicHeatStencil n R, fun _ _ ↦ rfl⟩

/-- For `n = 4`, `periodicHeatStencil 4 R` equals the explicit `[2, -1, 0, -1]` stencil. -/
theorem periodicHeatStencil_four (R : Type*) [Ring R] :
    periodicHeatStencil 4 R = ![2, -1, 0, -1] := by
  have hm : (-1 : Fin 4) = 3 := by decide
  ext k; rw [periodicHeatStencil_apply, hm]
  fin_cases k <;> simp

/-- For `n = 4`, `periodicHeatMatrix 4 R` is generated by `Matrix.circulant ![2, -1, 0, -1]`. -/
theorem periodicHeatMatrix_four_apply (R : Type*) [Ring R] (i j : Fin 4) :
    periodicHeatMatrix 4 R (i, ()) (j, ()) = Matrix.circulant ![2, -1, 0, -1] i j := by
  rw [periodicHeatMatrix_apply, periodicHeatStencil_four]
end PeriodicHeatExample

section SpringSystemExample
/-- Center-reflection permutation on `Fin 8` for the four-node spring chain. -/
def springReflIndex : Fin 8 → Fin 8
  | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0 | 4 => 7 | 5 => 6 | 6 => 5 | 7 => 4

/-- Right action of `Multiplicative (ZMod 2)` on `Fin 8` reflecting positions and velocities. -/
@[instance_reducible]
def springReflMulAction : MulAction (Multiplicative (ZMod 2))ᵐᵒᵖ (Fin 8) where
  smul g i := if g.unop.toAdd = 0 then i else springReflIndex i
  one_smul _ := rfl
  mul_smul g h i := by
    rcases g with ⟨g⟩; rcases h with ⟨h⟩
    rcases multiplicative_zmod2_cases g with rfl | rfl <;>
      rcases multiplicative_zmod2_cases h with rfl | rfl <;> fin_cases i <;> rfl
attribute [local instance] springReflMulAction

/-- Center reflection on `Fin 8` is a free right action of `Multiplicative (ZMod 2)`. -/
theorem isFreeRightAction_springRefl : IsFreeRightAction (Multiplicative (ZMod 2)) (Fin 8) := by
  intro i g h hEq; rcases multiplicative_zmod2_cases g with rfl | rfl <;>
    rcases multiplicative_zmod2_cases h with rfl | rfl
  · rfl
  · fin_cases i <;> revert hEq <;> decide
  · fin_cases i <;> revert hEq <;> decide
  · rfl

/-- Orbit-representative set `{0, 1, 4, 5}` (1-indexed `{1, 2, 5, 6}`) for the spring chain. -/
def springTransversal : Finset (Fin 8) := {0, 1, 4, 5}

/-- `springTransversal` is a complete set of orbit representatives on `Fin 8`. -/
theorem isOrbitRepSet_springTransversal :
    IsOrbitRepSet (Multiplicative (ZMod 2)) springTransversal := by
  refine ⟨fun i ↦ ?_, fun s₁ hs₁ s₂ hs₂ g hg ↦ ?_⟩
  · fin_cases i
    exacts [⟨0, by decide, 1, rfl⟩, ⟨1, by decide, 1, rfl⟩,
      ⟨1, by decide, Multiplicative.ofAdd 1, rfl⟩, ⟨0, by decide, Multiplicative.ofAdd 1, rfl⟩,
      ⟨4, by decide, 1, rfl⟩, ⟨5, by decide, 1, rfl⟩,
      ⟨5, by decide, Multiplicative.ofAdd 1, rfl⟩, ⟨4, by decide, Multiplicative.ofAdd 1, rfl⟩]
  · rcases multiplicative_zmod2_cases g with rfl | rfl
    · simpa only [rightAct_one] using hg
    · simp only [springTransversal, Finset.mem_insert, Finset.mem_singleton] at hs₁ hs₂
      rcases hs₁ with rfl | rfl | rfl | rfl <;>
        rcases hs₂ with rfl | rfl | rfl | rfl <;> revert hg <;> decide

/-- State-space matrix `K : Matrix (Fin 8) (Fin 8) ℝ` of the four-node spring chain. -/
noncomputable def springSystemMatrix (k m : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 4 | 1, 5 | 2, 6 | 3, 7 => 1 | 4, 0 | 5, 1 | 6, 2 | 7, 3 => -2 * k / m
    | 4, 1 | 5, 0 | 5, 2 | 6, 1 | 6, 3 | 7, 2 => k / m | _, _ => 0

/-- The `8 × 8` state matrix `springSystemMatrix k m` is equivariant under center reflection. -/
theorem isEquivariantMatrix_springSystemMatrix (k m : ℝ) :
    IsEquivariantMatrix (Multiplicative (ZMod 2)) (springSystemMatrix k m) := by
  intro i j g; rcases multiplicative_zmod2_cases g with rfl | rfl
  · simp only [rightAct_one]
  · change springSystemMatrix k m (springReflIndex i) (springReflIndex j) =
      springSystemMatrix k m i j; fin_cases i <;> fin_cases j <;> rfl

/-- Ascending-order equivalence `Fin 4 ≃ springTransversal` (`0 ↦ 0`, `1 ↦ 1`, `2 ↦ 4`, `3 ↦ 5`). -/
def springTransversalEquiv : Fin 4 ≃ springTransversal where
  toFun | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨4, by decide⟩ | 3 => ⟨5, by decide⟩
  invFun s := match s.1.val with | 0 => 0 | 1 => 1 | 4 => 2 | _ => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv := by rintro ⟨x, hx⟩; fin_cases x <;> first | rfl | exact (by revert hx; decide)
@[simp, grind =] theorem coe_springTransversalEquiv (i : Fin 4) :
    (springTransversalEquiv i : Fin 8) = ![0, 1, 4, 5] i := by fin_cases i <;> rfl

/-- Identity-element `4 × 4` convolution kernel block `A(e)` of the four-node spring chain. -/
noncomputable def springKernelId (k m : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 2 | 1, 3 => 1 | 2, 0 | 3, 1 => -2 * k / m | 2, 1 | 3, 0 => k / m | _, _ => 0
theorem springKernelId_def (k m : ℝ) : springKernelId k m =
    Matrix.of fun i j ↦ match i.val, j.val with
      | 0, 2 | 1, 3 => 1 | 2, 0 | 3, 1 => -2 * k / m | 2, 1 | 3, 0 => k / m | _, _ => 0 := rfl

/-- Reflection-element `4 × 4` convolution kernel block `A(a)` (`a = Multiplicative.ofAdd 1`). -/
noncomputable def springKernelRefl (k m : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i.val, j.val with | 3, 1 => k / m | _, _ => 0
theorem springKernelRefl_def (k m : ℝ) : springKernelRefl k m =
    Matrix.of fun i j ↦ match i.val, j.val with | 3, 1 => k / m | _, _ => 0 := rfl

/-- At `1 : Multiplicative (ZMod 2)`, `toConvKernel` of `springSystemMatrix k m` reindexed along
`springTransversalEquiv` equals `springKernelId k m`. -/
theorem toConvKernel_springSystemMatrix_one (k m : ℝ) :
    (toConvKernel isOrbitRepSet_springTransversal (springSystemMatrix k m) 1).reindex
      springTransversalEquiv.symm springTransversalEquiv.symm = springKernelId k m := by
  ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  fin_cases i <;> fin_cases j <;> rfl

/-- At `Multiplicative.ofAdd 1`, `toConvKernel` of `springSystemMatrix k m` reindexed along
`springTransversalEquiv` equals `springKernelRefl k m`. -/
theorem toConvKernel_springSystemMatrix_refl (k m : ℝ) :
    (toConvKernel isOrbitRepSet_springTransversal (springSystemMatrix k m)
      (Multiplicative.ofAdd 1)).reindex
      springTransversalEquiv.symm springTransversalEquiv.symm = springKernelRefl k m := by
  ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  fin_cases i <;> fin_cases j <;> rfl

/-- First row `(convKernelAct A u) 1 = A 1 *ᵥ u 1 + A a *ᵥ u a` over `Multiplicative (ZMod 2)`. -/
theorem convKernelAct_zmod2_one {S R : Type*} [Fintype S] [Semiring R]
    (A : Multiplicative (ZMod 2) → Matrix S S R) (u : Multiplicative (ZMod 2) → S → R) :
    convKernelAct A u 1 =
      A 1 *ᵥ u 1 + A (Multiplicative.ofAdd 1) *ᵥ u (Multiplicative.ofAdd 1) := by
  have ha : (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ * 1 = Multiplicative.ofAdd 1 := by decide
  rw [convKernelAct_apply, sum_multiplicative_zmod2, inv_one, one_mul, ha]

/-- Second row `(convKernelAct A u) a = A a *ᵥ u 1 + A 1 *ᵥ u a` over `Multiplicative (ZMod 2)`. -/
theorem convKernelAct_zmod2_refl {S R : Type*} [Fintype S] [Semiring R]
    (A : Multiplicative (ZMod 2) → Matrix S S R) (u : Multiplicative (ZMod 2) → S → R) :
    convKernelAct A u (Multiplicative.ofAdd 1) =
      A (Multiplicative.ofAdd 1) *ᵥ u 1 + A 1 *ᵥ u (Multiplicative.ofAdd 1) := by
  have h1 : (1 : Multiplicative (ZMod 2))⁻¹ * Multiplicative.ofAdd 1 =
      Multiplicative.ofAdd 1 := by decide
  have ha : (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ * Multiplicative.ofAdd 1 = 1 := by decide
  rw [convKernelAct_apply, sum_multiplicative_zmod2, h1, ha, add_comm]

/-- Orbit-coordinate vector `y(g) : Fin 4 → ℝ` of `y : Fin 8 → ℝ` along `springTransversalEquiv`. -/
noncomputable def springOrbitVec (y : Fin 8 → ℝ) (g : Multiplicative (ZMod 2)) : Fin 4 → ℝ :=
  fun i ↦ isOrbitRepSet_springTransversal.vecOrbitEquiv ℝ isFreeRightAction_springRefl y g
    (springTransversalEquiv i)
theorem springOrbitVec_def (y : Fin 8 → ℝ) (g : Multiplicative (ZMod 2)) :
    springOrbitVec y g =
      (isOrbitRepSet_springTransversal.vecOrbitEquiv ℝ isFreeRightAction_springRefl y g) ∘
        springTransversalEquiv := rfl
@[simp, grind =] theorem springOrbitVec_apply (y : Fin 8 → ℝ) (g : Multiplicative (ZMod 2))
    (i : Fin 4) : springOrbitVec y g i = y (rightAct g (springTransversalEquiv i : Fin 8)) := rfl
/-- At `1`, `springOrbitVec y 1` collects `[p₁, p₂, ṗ₁, ṗ₂]ᵀ` (`![y 0, y 1, y 4, y 5]`). -/
theorem springOrbitVec_one (y : Fin 8 → ℝ) :
    springOrbitVec y 1 = ![y 0, y 1, y 4, y 5] := by ext i; fin_cases i <;> rfl
/-- At `Multiplicative.ofAdd 1`, `springOrbitVec` collects `[p₄, p₃, ṗ₄, ṗ₃]ᵀ`. -/
theorem springOrbitVec_refl (y : Fin 8 → ℝ) :
    springOrbitVec y (Multiplicative.ofAdd 1) = ![y 3, y 2, y 7, y 6] := by
  ext i; fin_cases i <;> rfl
private lemma reindex_symm_mulVec_comp {α β R : Type*} [Fintype α] [Fintype β] [Semiring R]
    (e : α ≃ β) (M : Matrix β β R) (v : β → R) :
    ((M *ᵥ v) ∘ e) = (M.reindex e.symm e.symm) *ᵥ (v ∘ e) := by
  ext i; simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_symm]
  exact (Equiv.sum_comp e fun s ↦ M (e i) s * v s).symm

/-- First `4`-component block equation `(K y)(e) = A(e) y(e) + A(a) y(a)` for the spring chain. -/
theorem springOrbitVec_mulVec_one (k m : ℝ) (y : Fin 8 → ℝ) :
    springOrbitVec (springSystemMatrix k m *ᵥ y) 1 =
      springKernelId k m *ᵥ springOrbitVec y 1 +
        springKernelRefl k m *ᵥ springOrbitVec y (Multiplicative.ofAdd 1) := by
  rw [springOrbitVec_def, vecOrbitEquiv_mulVec_eq_convKernelAct isFreeRightAction_springRefl
    isOrbitRepSet_springTransversal (isEquivariantMatrix_springSystemMatrix k m) y,
    convKernelAct_zmod2_one, Pi.add_comp, reindex_symm_mulVec_comp, reindex_symm_mulVec_comp,
    toConvKernel_springSystemMatrix_one, toConvKernel_springSystemMatrix_refl,
    ← springOrbitVec_def, ← springOrbitVec_def]

/-- Second `4`-component block equation `(K y)(a) = A(a) y(e) + A(e) y(a)` for the spring chain. -/
theorem springOrbitVec_mulVec_refl (k m : ℝ) (y : Fin 8 → ℝ) :
    springOrbitVec (springSystemMatrix k m *ᵥ y) (Multiplicative.ofAdd 1) =
      springKernelRefl k m *ᵥ springOrbitVec y 1 +
        springKernelId k m *ᵥ springOrbitVec y (Multiplicative.ofAdd 1) := by
  rw [springOrbitVec_def, vecOrbitEquiv_mulVec_eq_convKernelAct isFreeRightAction_springRefl
    isOrbitRepSet_springTransversal (isEquivariantMatrix_springSystemMatrix k m) y,
    convKernelAct_zmod2_refl, Pi.add_comp, reindex_symm_mulVec_comp, reindex_symm_mulVec_comp,
    toConvKernel_springSystemMatrix_refl, toConvKernel_springSystemMatrix_one,
    ← springOrbitVec_def, ← springOrbitVec_def]
end SpringSystemExample

end Papers.arxiv_2411_00905

end
