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

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import PaperLib.Algebra.Lie.CompactRealForm
public import PaperLib.Algebra.Lie.KostantRallis
public import PaperLib.Algebra.Lie.Reductive
public import PaperLib.Geometry.Lie.SymmetricPair
public import TauCeti.Algebra.Lie.Reductive.Basic

import Mathlib.LinearAlgebra.QuadraticForm.Basic
import TauCeti.Algebra.Lie.Weights.Dimension
import TauCeti.Algebra.Lie.BaseChange.Complex
import TauCeti.Algebra.Lie.BaseChange.Hom
import TauCeti.Algebra.Lie.BaseChange.MaxTrivSubmodule
import TauCeti.Algebra.Lie.BaseChange.Radical
import TauCeti.Algebra.Lie.InvariantForm.Basic
import TauCeti.Algebra.Lie.InvariantForm.Positive
import TauCeti.Algebra.Lie.Killing.Basic
import TauCeti.Algebra.Lie.Killing.DualBasis
import TauCeti.Algebra.Lie.Killing.InvariantForm
import TauCeti.Algebra.Lie.Submodule.Decomposition
import TauCeti.Algebra.Lie.Weights.Basic
import TauCeti.Algebra.Lie.Weights.Killing
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.LinearAlgebra.QuadraticForm.PosDef

/-!
# Equal-Rank Symmetric Pairs, Spin Polarization, and Kostant's Decomposition

This module formalizes the equal-rank connected compact/reductive symmetric pair `(𝔤, 𝔨)` of
`arXiv:2411.11663v1` Section 2:

- the general data structure `EqualRankSymmetricPair 𝔤` together with the compact real form
  constructor `EqualRankSymmetricPair.ofCompactRealForm`;
- the root-space partition `Δ = Δ_𝔨 ⊔ Δ_𝔭`, reductivity `HasCentralRadical ℂ P.𝔨` of the
  fixed subalgebra `𝔨`, compatible base `b_𝔨`, Weyl group embedding `W_𝔨 →* W_𝔤`, and Kostant's
  coset transversal `W^1`;
- spin polarization `𝔭 = 𝔭⁺ ⊕ 𝔭⁻`, `Cl(𝔭) ≃ₐ[ℂ] End_ℂ(S)`, `α : U(𝔨) →ₐ[ℂ] Cl(𝔭)`, and the
  multiplicity-free `𝔨`-decomposition `S = ⨁_{σ ∈ W^1} E_{σρ - ρ_𝔨}` inducing
  `Cl(𝔭)^𝔨 ≃ₐ[ℂ] (W^1 → ℂ)`.
-/

public section

namespace Papers.arxiv_2411_11663

open LieAlgebra LieModule Module
open scoped DirectSum TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Equal-Rank Symmetric Pairs and Compact Real Forms -/

section Setup

/-- An equal-rank complex reductive symmetric pair `(𝔤, 𝔨)` with an involutive `ℂ`-Lie
automorphism `θ`, a nondegenerate `ad`- and `θ`-invariant symmetric bilinear form `B`, and a
common Cartan subalgebra `𝔱 ≤ 𝔨 = 𝔤^θ`. -/
structure EqualRankSymmetricPair (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
    [FiniteDimensional ℂ 𝔤] [HasCentralRadical ℂ 𝔤] where
  /-- Involution defining the symmetric pair. -/
  θ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤
  /-- Involutivity `θ (θ x) = x`. -/
  θ_involutive : θ.IsInvolutive
  /-- Nondegenerate symmetric bilinear form on `𝔤`. -/
  B : LinearMap.BilinForm ℂ 𝔤
  /-- Symmetry of `B`. -/
  B_symm : B.IsSymm
  /-- Nondegeneracy of `B`. -/
  B_nondeg : B.Nondegenerate
  /-- `ad`-invariance of `B`. -/
  B_lieInv : B.lieInvariant 𝔤
  /-- `θ`-invariance of `B`. -/
  B_θ : ∀ x y : 𝔤, B (θ x) (θ y) = B x y
  /-- Common Cartan subalgebra contained in the fixed subalgebra `𝔨 = 𝔤^θ`. -/
  𝔱 : LieSubalgebra ℂ 𝔤
  /-- `𝔱` is a Cartan subalgebra of `𝔤`. -/
  𝔱_cartan : 𝔱.IsCartanSubalgebra
  /-- Equal rank: `𝔱 ≤ 𝔤^θ`. -/
  𝔱_le_fixed : 𝔱.toSubmodule ≤ θ.toLieHom.fixedSubalgebra.toSubmodule

namespace EqualRankSymmetricPair

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
  [HasCentralRadical ℂ 𝔤] (P : EqualRankSymmetricPair 𝔤)

instance instIsCartanSubalgebra𝔱 : P.𝔱.IsCartanSubalgebra := P.𝔱_cartan

/-- The fixed subalgebra `𝔨 = 𝔤^θ` of an equal-rank symmetric pair. -/
noncomputable abbrev 𝔨 : LieSubalgebra ℂ 𝔤 :=
  P.θ.toLieHom.fixedSubalgebra

/-- The `-1`-eigenspace `𝔭 = 𝔤^{-θ}` of an equal-rank symmetric pair. -/
noncomputable abbrev 𝔭 : Submodule ℂ 𝔤 :=
  P.θ.antiFixedSubmodule

theorem mem_𝔨_iff {x : 𝔤} : x ∈ P.𝔨 ↔ P.θ x = x :=
  LieHom.mem_fixedSubalgebra

theorem mem_𝔭_iff {x : 𝔤} : x ∈ P.𝔭 ↔ P.θ x = -x :=
  LieEquiv.mem_antiFixedSubmodule_iff

/-- `(𝔨, 𝔭)` is a symmetric decomposition of `𝔤`. -/
theorem isSymmetricDecomposition : LieAlgebra.IsSymmetricDecomposition P.𝔨 P.𝔭 :=
  P.θ_involutive.isSymmetricDecomposition (isUnit_of_invertible (2 : ℂ))

/-- Complementarity `𝔨 ⊕ 𝔭 = 𝔤`. -/
theorem isCompl_𝔨_𝔭 : IsCompl P.𝔨.toSubmodule P.𝔭 :=
  P.isSymmetricDecomposition.isCompl

/-- The isotropy Lie module action of `P.𝔨` on `P.𝔭`. -/
noncomputable instance instLieRingModule𝔨𝔭 : LieRingModule P.𝔨 P.𝔭 :=
  LieEquiv.instLieRingModuleFixedSubalgebraAntiFixedSubmodule P.θ

/-- The `ℂ`-Lie module action of `P.𝔨` on `P.𝔭`. -/
noncomputable instance instLieModule𝔨𝔭 : LieModule ℂ P.𝔨 P.𝔭 :=
  LieEquiv.instLieModuleFixedSubalgebraAntiFixedSubmodule P.θ

/-- `𝔭` is the `B`-orthogonal complement of `𝔨`. -/
theorem orthogonal_𝔨_eq_𝔭 : P.B.orthogonal P.𝔨.toSubmodule = P.𝔭 :=
  P.θ_involutive.orthogonal_fixedSubalgebra (isUnit_of_invertible (2 : ℂ)) P.B_θ
    P.B_nondeg.2

/-- Restriction of `P.B` to `P.𝔨` is nondegenerate. -/
theorem B_restrict_𝔨_nondeg : (P.B.restrict P.𝔨.toSubmodule).Nondegenerate :=
  LieEquiv.nondegenerate_restrict_fixedSubalgebra P.θ_involutive (isUnit_of_invertible (2 : ℂ))
    P.B_symm.isRefl P.B_nondeg P.B_θ

/-- Restriction of `P.B` to `P.𝔭` is nondegenerate. -/
theorem B_restrict_𝔭_nondeg : (P.B.restrict P.𝔭).Nondegenerate :=
  LieEquiv.nondegenerate_restrict_antiFixedSubmodule P.θ_involutive (isUnit_of_invertible (2 : ℂ))
    P.B_symm.isRefl P.B_nondeg P.B_θ

/-- Restriction of `P.B` to `P.𝔭` is symmetric. -/
theorem B_restrict_𝔭_symm : (P.B.restrict P.𝔭).IsSymm :=
  ⟨fun (x y : P.𝔭) ↦ P.B_symm.eq x.1 y.1⟩

/-- Quadratic form on `P.𝔭` associated to `P.B`. -/
noncomputable def 𝔭QuadraticForm : QuadraticForm ℂ P.𝔭 :=
  (P.B.restrict P.𝔭).toQuadraticMap

theorem polarBilin_𝔭QuadraticForm (x y : P.𝔭) :
    QuadraticMap.polarBilin P.𝔭QuadraticForm x y = 2 * P.B x.1 y.1 := by
  change P.B (x.1 + y.1) (x.1 + y.1) - P.B x.1 x.1 - P.B y.1 y.1 = 2 * P.B x.1 y.1
  simp only [map_add, LinearMap.add_apply, P.B_symm.eq y.1 x.1]
  ring

theorem 𝔭QuadraticForm_nondegenerate : P.𝔭QuadraticForm.Nondegenerate := by
  rw [← QuadraticMap.nondegenerate_polar_iff]
  refine ⟨fun x hx ↦ P.B_restrict_𝔭_nondeg.1 x fun y ↦ ?_,
    fun y hy ↦ P.B_restrict_𝔭_nondeg.2 y fun x ↦ ?_⟩
  · have := hx y
    rw [P.polarBilin_𝔭QuadraticForm x y] at this
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  · have := hy x
    rw [P.polarBilin_𝔭QuadraticForm x y] at this
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero

end EqualRankSymmetricPair

section CompactRealForm

/-- Complexification of a finite-dimensional compact real Lie algebra is reductive. -/
theorem hasCentralRadical_baseChange_of_compact {𝔤₀ : Type*} [LieRing 𝔤₀]
    [LieAlgebra ℝ 𝔤₀] [FiniteDimensional ℝ 𝔤₀] (hcmp : IsCompactRealLieAlgebra 𝔤₀) :
    HasCentralRadical ℂ (ℂ ⊗[ℝ] 𝔤₀) := by
  have := hcmp.hasCentralRadical
  refine LieAlgebra.hasCentralRadical_of_radical_le ℂ (ℂ ⊗[ℝ] 𝔤₀) ?_
  rw [LieAlgebra.radical_baseChange ℝ 𝔤₀ ℂ, LieAlgebra.radical_eq_center]
  exact LieModule.baseChange_maxTrivSubmodule_le ℝ ℂ 𝔤₀ 𝔤₀

/-- Constructs an equal-rank complex symmetric pair on `𝔤 = ℂ ⊗[ℝ] 𝔤₀` from a finite-dimensional
compact real Lie algebra `𝔤₀`, a Lie involution `θ₀` on `𝔤₀`, and an equal-rank Cartan
subalgebra `𝔱` of `𝔤` inside `𝔤^θ`. -/
noncomputable def EqualRankSymmetricPair.ofCompactRealForm {𝔤₀ : Type*} [LieRing 𝔤₀]
    [LieAlgebra ℝ 𝔤₀] [FiniteDimensional ℝ 𝔤₀] (hcmp : IsCompactRealLieAlgebra 𝔤₀)
    (θ₀ : 𝔤₀ ≃ₗ⁅ℝ⁆ 𝔤₀) (hθ₀ : θ₀.IsInvolutive)
    (𝔱 : LieSubalgebra ℂ (ℂ ⊗[ℝ] 𝔤₀)) [𝔱.IsCartanSubalgebra]
    (h𝔱_le : 𝔱.toSubmodule ≤ (LieEquiv.baseChange ℂ θ₀).toLieHom.fixedSubalgebra.toSubmodule) :
    let _ := hasCentralRadical_baseChange_of_compact hcmp
    EqualRankSymmetricPair (ℂ ⊗[ℝ] 𝔤₀) := by
  classical
  let _ := hasCentralRadical_baseChange_of_compact hcmp
  rw [LieAlgebra.isCompactRealLieAlgebra_iff] at hcmp
  let B₀ := Classical.choose hcmp
  have hB₀ := Classical.choose_spec hcmp
  let B₁ : LinearMap.BilinForm ℝ 𝔤₀ :=
    B₀ + B₀.compl₁₂ θ₀.toLinearMap θ₀.toLinearMap
  have hB₁_symm : B₁.IsSymm := ⟨by
    intro x y
    change B₀ x y + B₀ (θ₀ x) (θ₀ y) = B₀ y x + B₀ (θ₀ y) (θ₀ x)
    rw [hB₀.1.eq x y, hB₀.1.eq (θ₀ x) (θ₀ y)]⟩
  have hB₁_pos : B₁.toQuadraticMap.PosDef := by
    rw [LinearMap.BilinForm.posDef_toQuadraticMap_iff]
    intro x hx
    change 0 < B₀ x x + B₀ (θ₀ x) (θ₀ x)
    have hx₀ : 0 < B₀ x x :=
      (LinearMap.BilinForm.posDef_toQuadraticMap_iff B₀).mp hB₀.2.1 x hx
    have hxθ : 0 ≤ B₀ (θ₀ x) (θ₀ x) := by
      by_cases h : θ₀ x = 0
      · simp [h]
      · exact ((LinearMap.BilinForm.posDef_toQuadraticMap_iff B₀).mp hB₀.2.1 (θ₀ x) h).le
    linarith
  have hB₁_nondeg : B₁.Nondegenerate :=
    hB₁_symm.isRefl.nondegenerate_iff_separatingLeft.mpr fun x hx ↦ by
      by_contra hne
      have hp : 0 < B₁ x x :=
        (LinearMap.BilinForm.posDef_toQuadraticMap_iff B₁).mp hB₁_pos x hne
      rw [hx x] at hp
      exact lt_irrefl 0 hp
  have hB₁_lieInv : B₁.lieInvariant 𝔤₀ := by
    intro x y z
    change B₀ ⁅x, y⁆ z + B₀ (θ₀ ⁅x, y⁆) (θ₀ z) = -(B₀ y ⁅x, z⁆ + B₀ (θ₀ y) (θ₀ ⁅x, z⁆))
    rw [θ₀.map_lie, θ₀.map_lie, hB₀.2.2 x y z, hB₀.2.2 (θ₀ x) (θ₀ y) (θ₀ z)]
    ring
  have hB₁_θ : ∀ x y : 𝔤₀, B₁ (θ₀ x) (θ₀ y) = B₁ x y := by
    intro x y
    change B₀ (θ₀ x) (θ₀ y) + B₀ (θ₀ (θ₀ x)) (θ₀ (θ₀ y)) = B₀ x y + B₀ (θ₀ x) (θ₀ y)
    rw [hθ₀ x, hθ₀ y, add_comm]
  let B : LinearMap.BilinForm ℂ (ℂ ⊗[ℝ] 𝔤₀) := B₁.baseChange ℂ
  have hB_symm : B.IsSymm := ⟨fun x y ↦ by
    induction x using TensorProduct.inductionOn generalizing y with
    | tmul cx x₀ =>
      induction y using TensorProduct.inductionOn with
      | tmul cy y₀ =>
        simp only [B, LinearMap.BilinForm.baseChange_tmul, hB₁_symm.eq x₀ y₀, mul_comm cx cy]
      | add y₁ y₂ hy₁ hy₂ => simp only [map_add, LinearMap.add_apply, hy₁, hy₂]
    | add x₁ x₂ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, hx₁, hx₂]⟩
  refine
    { θ := LieEquiv.baseChange ℂ θ₀
      θ_involutive := fun x ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul c y => simp [hθ₀ y]
        | add x y hx hy => simp [hx, hy]
      B := B
      B_symm := hB_symm
      B_nondeg := hB₁_nondeg.baseChange ℂ
      B_lieInv := fun x y z ↦ by
        induction x using TensorProduct.inductionOn generalizing y z with
        | tmul cx x₀ =>
          induction y using TensorProduct.inductionOn generalizing z with
          | tmul cy y₀ =>
            induction z using TensorProduct.inductionOn with
            | tmul cz z₀ =>
              simp only [B, LieAlgebra.ExtendScalars.bracket_tmul,
                LinearMap.BilinForm.baseChange_tmul]
              rw [hB₁_lieInv x₀ y₀ z₀]
              simp only [Algebra.smul_def, Complex.coe_algebraMap, map_neg]
              ring
            | add z₁ z₂ hz₁ hz₂ =>
              simp only [lie_add, map_add, hz₁, hz₂, neg_add]
          | add y₁ y₂ hy₁ hy₂ =>
            simp only [lie_add, map_add, LinearMap.add_apply, hy₁, hy₂, neg_add]
        | add x₁ x₂ hx₁ hx₂ =>
          simp only [add_lie, map_add, LinearMap.add_apply, hx₁, hx₂, neg_add]
      B_θ := fun x y ↦ by
        induction x using TensorProduct.inductionOn generalizing y with
        | tmul cx x₀ =>
          induction y using TensorProduct.inductionOn with
          | tmul cy y₀ =>
            simp [B, LinearMap.BilinForm.baseChange_tmul, hB₁_θ x₀ y₀]
          | add y₁ y₂ hy₁ hy₂ => simp only [map_add, hy₁, hy₂]
        | add x₁ x₂ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, hx₁, hx₂]
      𝔱 := 𝔱
      𝔱_cartan := inferInstance
      𝔱_le_fixed := h𝔱_le }

@[simp] theorem EqualRankSymmetricPair.ofCompactRealForm_θ {𝔤₀ : Type*} [LieRing 𝔤₀]
    [LieAlgebra ℝ 𝔤₀] [FiniteDimensional ℝ 𝔤₀] (hcmp : IsCompactRealLieAlgebra 𝔤₀)
    (θ₀ : 𝔤₀ ≃ₗ⁅ℝ⁆ 𝔤₀) (hθ₀ : θ₀.IsInvolutive)
    (𝔱 : LieSubalgebra ℂ (ℂ ⊗[ℝ] 𝔤₀)) [𝔱.IsCartanSubalgebra]
    (h𝔱_le : 𝔱.toSubmodule ≤
      (LieEquiv.baseChange ℂ θ₀).toLieHom.fixedSubalgebra.toSubmodule) :
    let _ := hasCentralRadical_baseChange_of_compact hcmp
    (EqualRankSymmetricPair.ofCompactRealForm hcmp θ₀ hθ₀ 𝔱 h𝔱_le).θ =
      LieEquiv.baseChange ℂ θ₀ := by
  unfold EqualRankSymmetricPair.ofCompactRealForm
  rfl

@[simp] theorem EqualRankSymmetricPair.ofCompactRealForm_𝔱 {𝔤₀ : Type*} [LieRing 𝔤₀]
    [LieAlgebra ℝ 𝔤₀] [FiniteDimensional ℝ 𝔤₀] (hcmp : IsCompactRealLieAlgebra 𝔤₀)
    (θ₀ : 𝔤₀ ≃ₗ⁅ℝ⁆ 𝔤₀) (hθ₀ : θ₀.IsInvolutive)
    (𝔱 : LieSubalgebra ℂ (ℂ ⊗[ℝ] 𝔤₀)) [𝔱.IsCartanSubalgebra]
    (h𝔱_le : 𝔱.toSubmodule ≤
      (LieEquiv.baseChange ℂ θ₀).toLieHom.fixedSubalgebra.toSubmodule) :
    let _ := hasCentralRadical_baseChange_of_compact hcmp
    (EqualRankSymmetricPair.ofCompactRealForm hcmp θ₀ hθ₀ 𝔱 h𝔱_le).𝔱 = 𝔱 := by
  unfold EqualRankSymmetricPair.ofCompactRealForm
  rfl

end CompactRealForm

/-! ### Semisimple Ideal, Root Space Partition, and Reductivity of `𝔨` -/

namespace EqualRankSymmetricPair

/-- The semisimple derived ideal `𝔤_ss = [𝔤, 𝔤]`. -/
noncomputable abbrev 𝔤ss (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] : LieIdeal ℂ 𝔤 :=
  derivedSeries ℂ 𝔤 1

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
  [HasCentralRadical ℂ 𝔤]

section RootStructure

variable (P : EqualRankSymmetricPair 𝔤)

/-- `center ℂ 𝔤` lies inside the Cartan subalgebra `P.𝔱`. -/
theorem center_le_𝔱 : (center ℂ 𝔤 : Submodule ℂ 𝔤) ≤ P.𝔱.toSubmodule := by
  intro z hz
  have hnorm : z ∈ P.𝔱.normalizer := by
    rw [LieSubalgebra.mem_normalizer_iff]
    intro y _
    have h0 : ⁅z, y⁆ = 0 := by
      rw [← lie_skew]
      exact neg_eq_zero.mpr ((mem_maxTrivSubmodule ℂ 𝔤 𝔤 z).mp hz y)
    rw [h0]
    exact P.𝔱.zero_mem
  rwa [P.𝔱_cartan.self_normalizing] at hnorm

/-- The Cartan subalgebra `𝔱_ss = 𝔱 ∩ 𝔤_ss` of `𝔤_ss`. -/
noncomputable def 𝔱ss : LieSubalgebra ℂ (𝔤ss 𝔤) :=
  P.𝔱.comap (𝔤ss 𝔤).incl

@[simp] theorem mem_𝔱ss_iff {x : 𝔤ss 𝔤} : x ∈ P.𝔱ss ↔ (x : 𝔤) ∈ P.𝔱 := Iff.rfl

instance instIsNilpotent𝔱ss : LieRing.IsNilpotent P.𝔱ss := by
  let f : P.𝔱ss →ₗ⁅ℂ⁆ P.𝔱 :=
    { toFun := fun t ↦ ⟨t.1.1, t.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := rfl }
  have hinj : Function.Injective f := fun _ _ h ↦
    Subtype.ext (Subtype.ext (congrArg (fun t : P.𝔱 ↦ (t : 𝔤)) h))
  have : LieModule.IsNilpotent P.𝔱 P.𝔱 := P.𝔱_cartan.nilpotent
  exact hinj.lieModuleIsNilpotent (f := f) (fun _ _ ↦ rfl)

/-- `𝔱_ss` is a Cartan subalgebra of `𝔤_ss`. -/
instance instIsCartanSubalgebra𝔱ss : P.𝔱ss.IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := by
    apply le_antisymm _ (LieSubalgebra.le_normalizer P.𝔱ss)
    intro y hy
    rw [LieSubalgebra.mem_normalizer_iff] at hy
    have hnorm : (y : 𝔤) ∈ P.𝔱.normalizer := by
      rw [LieSubalgebra.mem_normalizer_iff]
      intro x hx
      obtain ⟨z, hz, u, hu, hzu⟩ :=
        TauCeti.exists_mem_center_add_mem_derivedSeries ℂ 𝔤 x
      have hu𝔱 : u ∈ P.𝔱 := by
        have h : x - z ∈ P.𝔱 := P.𝔱.sub_mem hx (P.center_le_𝔱 hz)
        rwa [← hzu, add_sub_cancel_left] at h
      have hzy : ⁅(y : 𝔤), z⁆ = 0 := (mem_maxTrivSubmodule ℂ 𝔤 𝔤 z).mp hz y
      have huy : ⁅y, (⟨u, hu⟩ : 𝔤ss 𝔤)⁆ ∈ P.𝔱ss := hy ⟨u, hu⟩ hu𝔱
      have : ⁅(y : 𝔤), x⁆ = ⁅(y : 𝔤), z⁆ + ⁅(y : 𝔤), u⁆ := by
        rw [← hzu, lie_add]
      rw [this, hzy, zero_add]
      exact huy
    rwa [P.𝔱_cartan.self_normalizing] at hnorm

/-- `P.𝔱` is abelian (since `P.𝔱 ≃ P.𝔱ss × center ℂ 𝔤` and `P.𝔱ss` is a Cartan subalgebra of a
Killing Lie algebra). -/
instance instIsLieAbelian𝔱ss : IsLieAbelian P.𝔱ss :=
  inferInstance

/-- `P.𝔱 ≃ₗ⁅ℂ⁆ P.𝔱ss × center ℂ 𝔤`. -/
noncomputable def 𝔱EquivProd : P.𝔱 ≃ₗ⁅ℂ⁆ P.𝔱ss × center ℂ 𝔤 where
  toFun t :=
    ⟨⟨LieAlgebra.reductiveProjDerived ℂ 𝔤 t.1, by
      change (LieAlgebra.reductiveProjDerived ℂ 𝔤 t.1 : 𝔤) ∈ P.𝔱
      have h2 := LieAlgebra.add_reductiveProjDerived_reductiveProjCenter ℂ 𝔤 t.1
      rw [eq_sub_iff_add_eq.mpr h2]
      exact P.𝔱.sub_mem t.2 (P.center_le_𝔱 (LieAlgebra.reductiveProjCenter ℂ 𝔤 t.1).2)⟩,
      LieAlgebra.reductiveProjCenter ℂ 𝔤 t.1⟩
  invFun p := ⟨(p.1.1 : 𝔤) + (p.2 : 𝔤),
    P.𝔱.add_mem p.1.2 (P.center_le_𝔱 p.2.2)⟩
  left_inv t := Subtype.ext (LieAlgebra.add_reductiveProjDerived_reductiveProjCenter ℂ 𝔤 t.1)
  right_inv p := Prod.ext
    (Subtype.ext <| Subtype.ext <| by
      have h := LieAlgebra.reductiveProjDerived_of_mem_derivedSeries p.1.1.2
      have hc := LieAlgebra.reductiveProjDerived_of_mem_center (K := ℂ) p.2.2
      change (LieAlgebra.reductiveProjDerived ℂ 𝔤 ((p.1.1 : 𝔤) + (p.2 : 𝔤)) : 𝔤) = p.1.1
      rw [map_add, LieSubmodule.coe_add, h, hc, ZeroMemClass.coe_zero, add_zero])
    (Subtype.ext <| by
      have hd := LieAlgebra.reductiveProjCenter_of_mem_derivedSeries (K := ℂ) p.1.1.2
      have hc := LieAlgebra.reductiveProjCenter_of_mem_center (K := ℂ) p.2.2
      change (LieAlgebra.reductiveProjCenter ℂ 𝔤 ((p.1.1 : 𝔤) + (p.2 : 𝔤)) : 𝔤) = p.2
      rw [map_add, LieSubmodule.coe_add, hd, hc, ZeroMemClass.coe_zero, zero_add])
  map_add' t₁ t₂ := Prod.ext
    (Subtype.ext <| Subtype.ext <| by simp [map_add])
    (Subtype.ext <| by simp [map_add])
  map_smul' c t := Prod.ext
    (Subtype.ext <| Subtype.ext <| by simp [map_smul])
    (Subtype.ext <| by simp [map_smul])
  map_lie' {t₁ t₂} := Prod.ext
    (Subtype.ext <| Subtype.ext <| by
      change ((LieAlgebra.reductiveProjDerived ℂ 𝔤 ⁅t₁.1, t₂.1⁆ : 𝔤ss 𝔤) : 𝔤) =
        ⁅(LieAlgebra.reductiveProjDerived ℂ 𝔤 t₁.1 : 𝔤ss 𝔤),
          (LieAlgebra.reductiveProjDerived ℂ 𝔤 t₂.1 : 𝔤ss 𝔤)⁆
      rw [(LieAlgebra.reductiveProjDerived ℂ 𝔤).map_lie])
    (Subtype.ext <| by
      change (LieAlgebra.reductiveProjCenter ℂ 𝔤 ⁅t₁.1, t₂.1⁆ : 𝔤) =
        ⁅LieAlgebra.reductiveProjCenter ℂ 𝔤 t₁.1, LieAlgebra.reductiveProjCenter ℂ 𝔤 t₂.1⁆
      rw [(LieAlgebra.reductiveProjCenter ℂ 𝔤).map_lie])

@[simp] theorem coe_𝔱EquivProd_fst (t : P.𝔱) :
    (P.𝔱EquivProd t).1.1 = LieAlgebra.reductiveProjDerived ℂ 𝔤 t.1 := by rfl

@[simp] theorem coe_𝔱EquivProd_snd (t : P.𝔱) :
    (P.𝔱EquivProd t).2 = LieAlgebra.reductiveProjCenter ℂ 𝔤 t.1 := by rfl

instance instIsLieAbelian𝔱 : IsLieAbelian P.𝔱 := by
  refine ⟨fun x y ↦ P.𝔱EquivProd.injective ?_⟩
  rw [P.𝔱EquivProd.toLieHom.map_lie, map_zero]
  apply Prod.ext
  · exact (inferInstance : IsLieAbelian P.𝔱ss).trivial _ _
  · exact (inferInstance : IsLieAbelian (center ℂ 𝔤)).trivial _ _

/-- Restriction of the involution `P.θ` to `𝔤_ss = [𝔤, 𝔤]`. -/
private theorem apply_mem_𝔤ss (x : 𝔤) (hx : x ∈ 𝔤ss 𝔤) : P.θ x ∈ 𝔤ss 𝔤 :=
  LieIdeal.derivedSeries_map_le (f := P.θ.toLieHom) 1 (LieIdeal.mem_map hx)

/-- Restriction of the involution `P.θ` to the semisimple derived ideal `𝔤ss 𝔤`. -/
noncomputable def θss : 𝔤ss 𝔤 ≃ₗ⁅ℂ⁆ 𝔤ss 𝔤 where
  toFun x := ⟨P.θ x.1, P.apply_mem_𝔤ss x.1 x.2⟩
  invFun x := ⟨P.θ x.1, P.apply_mem_𝔤ss x.1 x.2⟩
  left_inv x := Subtype.ext (P.θ_involutive x.1)
  right_inv x := Subtype.ext (P.θ_involutive x.1)
  map_add' x y := Subtype.ext (P.θ.map_add x.1 y.1)
  map_smul' c x := Subtype.ext (P.θ.map_smul c x.1)
  map_lie' {x y} := Subtype.ext (P.θ.map_lie (x := x.1) (y := y.1))

@[simp] theorem coe_θss (x : 𝔤ss 𝔤) : (P.θss x : 𝔤) = P.θ x.1 := by
  unfold θss; rfl

theorem θss_involutive : P.θss.IsInvolutive := fun x ↦ Subtype.ext (P.θ_involutive x.1)

/-- The fixed subalgebra `𝔨₀ = (𝔤_ss)^{θ_ss} = 𝔨 ∩ 𝔤_ss`. -/
noncomputable abbrev 𝔨₀ : LieSubalgebra ℂ (𝔤ss 𝔤) :=
  P.θss.toLieHom.fixedSubalgebra

/-- The `-1`-eigenspace `𝔭₀` inside `𝔤_ss`. -/
noncomputable abbrev 𝔭₀ : Submodule ℂ (𝔤ss 𝔤) :=
  P.θss.antiFixedSubmodule

theorem mem_𝔨₀_iff {x : 𝔤ss 𝔤} : x ∈ P.𝔨₀ ↔ P.θ x.1 = x.1 := by
  rw [LieHom.mem_fixedSubalgebra]
  exact ⟨fun h ↦ by simpa using congrArg Subtype.val h, fun h ↦ Subtype.ext (by simpa using h)⟩

theorem 𝔱ss_le_𝔨₀ : P.𝔱ss.toSubmodule ≤ P.𝔨₀.toSubmodule := by
  intro x hx
  rw [LieSubalgebra.mem_toSubmodule, P.mem_𝔨₀_iff]
  exact (LieHom.mem_fixedSubalgebra).mp (P.𝔱_le_fixed hx)

/-- `P.𝔭` is contained in `𝔤ss 𝔤`. -/
theorem 𝔭_le_𝔤ss : P.𝔭 ≤ (𝔤ss 𝔤 : Submodule ℂ 𝔤) := by
  intro y hy
  obtain ⟨z, hz, u, hu, hzu⟩ := TauCeti.exists_mem_center_add_mem_derivedSeries ℂ 𝔤 y
  have hzθ : P.θ z = z := (LieHom.mem_fixedSubalgebra).mp (P.𝔱_le_fixed (P.center_le_𝔱 hz))
  have hyθ : P.θ y = -y := (LieEquiv.mem_antiFixedSubmodule_iff).mp hy
  have h1 : z + P.θ u = -z + (-u) := by
    calc z + P.θ u = P.θ z + P.θ u := by rw [hzθ]
      _ = P.θ (z + u) := (P.θ.map_add z u).symm
      _ = P.θ y := by rw [hzu]
      _ = -y := hyθ
      _ = -(z + u) := by rw [hzu]
      _ = -z + (-u) := neg_add z u
  have h2 : (2 : ℂ) • z = -(u + P.θ u) := by
    calc (2 : ℂ) • z = z + z := two_smul _ _
      _ = (z + P.θ u) - (-z + (-u)) - (u + P.θ u) := by abel
      _ = (-z + (-u)) - (-z + (-u)) - (u + P.θ u) := by rw [h1]
      _ = -(u + P.θ u) := by abel
  have h2z_ss : (2 : ℂ) • z ∈ 𝔤ss 𝔤 := by
    rw [h2]
    exact (𝔤ss 𝔤).neg_mem ((𝔤ss 𝔤).add_mem hu (P.apply_mem_𝔤ss u hu))
  have h2z_center : (2 : ℂ) • z ∈ center ℂ 𝔤 := (center ℂ 𝔤).smul_mem 2 hz
  have hdisj := (TauCeti.isCompl_center_derivedSeries ℂ 𝔤).disjoint
  have hz0 : (2 : ℂ) • z = 0 := hdisj.le_bot ⟨h2z_center, h2z_ss⟩
  have hzz : z = 0 := (smul_eq_zero.mp hz0).resolve_left two_ne_zero
  rw [← hzu, hzz, zero_add]
  exact hu

/-- `𝔨 ≃ₗ⁅ℂ⁆ 𝔨₀ × center ℂ 𝔤`. -/
noncomputable def 𝔨EquivProd : P.𝔨 ≃ₗ⁅ℂ⁆ P.𝔨₀ × center ℂ 𝔤 where
  toFun k :=
    ⟨⟨LieAlgebra.reductiveProjDerived ℂ 𝔤 k.1, by
      have h2 : (LieAlgebra.reductiveProjDerived ℂ 𝔤 k.1 : 𝔤) +
          (LieAlgebra.reductiveProjCenter ℂ 𝔤 k.1 : 𝔤) = k.1 :=
        LieAlgebra.add_reductiveProjDerived_reductiveProjCenter ℂ 𝔤 k.1
      have hsub : (LieAlgebra.reductiveProjDerived ℂ 𝔤 k.1 : 𝔤) =
          k.1 - (LieAlgebra.reductiveProjCenter ℂ 𝔤 k.1 : 𝔤) :=
        eq_sub_iff_add_eq.mpr h2
      rw [P.mem_𝔨₀_iff, hsub, map_sub]
      have hkθ : P.θ k.1 = k.1 := P.mem_𝔨_iff.mp k.2
      have hzθ : P.θ (LieAlgebra.reductiveProjCenter ℂ 𝔤 k.1 : 𝔤) =
          (LieAlgebra.reductiveProjCenter ℂ 𝔤 k.1 : 𝔤) :=
        P.mem_𝔨_iff.mp (P.𝔱_le_fixed (P.center_le_𝔱 (LieAlgebra.reductiveProjCenter ℂ 𝔤 k.1).2))
      rw [hkθ, hzθ]⟩, LieAlgebra.reductiveProjCenter ℂ 𝔤 k.1⟩
  invFun p := ⟨(p.1.1 : 𝔤) + (p.2 : 𝔤), by
    rw [P.mem_𝔨_iff, map_add, P.mem_𝔨₀_iff.mp p.1.2,
      P.mem_𝔨_iff.mp (P.𝔱_le_fixed (P.center_le_𝔱 p.2.2))]⟩
  left_inv k := Subtype.ext <|
    LieAlgebra.add_reductiveProjDerived_reductiveProjCenter ℂ 𝔤 k.1
  right_inv p := Prod.ext
    (Subtype.ext <| Subtype.ext <| by
      have h := LieAlgebra.reductiveProjDerived_of_mem_derivedSeries p.1.1.2
      have hc := LieAlgebra.reductiveProjDerived_of_mem_center (K := ℂ) p.2.2
      change (LieAlgebra.reductiveProjDerived ℂ 𝔤 ((p.1.1 : 𝔤) + (p.2 : 𝔤)) : 𝔤) = p.1.1
      rw [map_add, LieSubmodule.coe_add, h, hc, ZeroMemClass.coe_zero, add_zero])
    (Subtype.ext <| by
      have hd := LieAlgebra.reductiveProjCenter_of_mem_derivedSeries (K := ℂ) p.1.1.2
      have hc := LieAlgebra.reductiveProjCenter_of_mem_center (K := ℂ) p.2.2
      change (LieAlgebra.reductiveProjCenter ℂ 𝔤 ((p.1.1 : 𝔤) + (p.2 : 𝔤)) : 𝔤) = p.2
      rw [map_add, LieSubmodule.coe_add, hd, hc, ZeroMemClass.coe_zero, zero_add])
  map_add' k₁ k₂ := Prod.ext
    (Subtype.ext <| Subtype.ext <| by simp [map_add])
    (Subtype.ext <| by simp [map_add])
  map_smul' c k := Prod.ext
    (Subtype.ext <| Subtype.ext <| by simp [map_smul])
    (Subtype.ext <| by simp [map_smul])
  map_lie' {k₁ k₂} := Prod.ext
    (Subtype.ext <| Subtype.ext <| by
      change ((LieAlgebra.reductiveProjDerived ℂ 𝔤 ⁅k₁.1, k₂.1⁆ : 𝔤ss 𝔤) : 𝔤) =
        ⁅(LieAlgebra.reductiveProjDerived ℂ 𝔤 k₁.1 : 𝔤ss 𝔤),
          (LieAlgebra.reductiveProjDerived ℂ 𝔤 k₂.1 : 𝔤ss 𝔤)⁆
      rw [(LieAlgebra.reductiveProjDerived ℂ 𝔤).map_lie])
    (Subtype.ext <| by
      change (LieAlgebra.reductiveProjCenter ℂ 𝔤 ⁅k₁.1, k₂.1⁆ : 𝔤) =
        ⁅LieAlgebra.reductiveProjCenter ℂ 𝔤 k₁.1, LieAlgebra.reductiveProjCenter ℂ 𝔤 k₂.1⁆
      rw [(LieAlgebra.reductiveProjCenter ℂ 𝔤).map_lie])

@[simp] theorem coe_𝔨EquivProd_fst (k : P.𝔨) :
    (P.𝔨EquivProd k).1.1 = LieAlgebra.reductiveProjDerived ℂ 𝔤 k.1 := by rfl

@[simp] theorem coe_𝔨EquivProd_snd (k : P.𝔨) :
    (P.𝔨EquivProd k).2 = LieAlgebra.reductiveProjCenter ℂ 𝔤 k.1 := by rfl

/-- A root `α` of `(𝔤_ss, 𝔱_ss)` is compact (`α ∈ Δ_𝔨`) if `𝔤_α ≤ 𝔨₀`. -/
def IsCompactRoot (α : Weight ℂ P.𝔱ss (𝔤ss 𝔤)) : Prop :=
  (rootSpace P.𝔱ss α).toSubmodule ≤ P.𝔨₀.toSubmodule

theorem isCompactRoot_iff {α : Weight ℂ P.𝔱ss (𝔤ss 𝔤)} :
    P.IsCompactRoot α ↔ (rootSpace P.𝔱ss α).toSubmodule ≤ P.𝔨₀.toSubmodule := Iff.rfl

/-- A root `α` of `(𝔤_ss, 𝔱_ss)` is noncompact (`α ∈ Δ_𝔭`) if `𝔤_α ≤ 𝔭₀`. -/
def IsNoncompactRoot (α : Weight ℂ P.𝔱ss (𝔤ss 𝔤)) : Prop :=
  (rootSpace P.𝔱ss α).toSubmodule ≤ P.𝔭₀

theorem isNoncompactRoot_iff {α : Weight ℂ P.𝔱ss (𝔤ss 𝔤)} :
    P.IsNoncompactRoot α ↔ (rootSpace P.𝔱ss α).toSubmodule ≤ P.𝔭₀ := Iff.rfl

/-- Every nonzero root of `(𝔤_ss, 𝔱_ss)` is either compact or noncompact, and never both. -/
theorem isCompactRoot_or_isNoncompactRoot (α : Weight ℂ P.𝔱ss (𝔤ss 𝔤)) :
    P.IsCompactRoot α ∨ P.IsNoncompactRoot α := by
  by_cases hα : α.IsZero
  · left
    rw [IsCompactRoot, TauCeti.toSubmodule_rootSpace_eq_of_isZero hα]
    exact P.𝔱ss_le_𝔨₀
  · obtain ⟨e, he_mem, he0⟩ := α.exists_ne_zero
    have hθe : P.θss e ∈ rootSpace P.𝔱ss α := by
      rw [TauCeti.mem_genWeightSpace_iff_forall_lie_eq_smul] at he_mem ⊢
      intro x
      have hx : (x : 𝔤ss 𝔤) ∈ P.𝔨₀ := P.𝔱ss_le_𝔨₀ x.2
      have hxθ : P.θss (x : 𝔤ss 𝔤) = x := (LieHom.mem_fixedSubalgebra).mp hx
      calc
        ⁅(x : 𝔤ss 𝔤), P.θss e⁆ = ⁅P.θss (x : 𝔤ss 𝔤), P.θss e⁆ := by rw [hxθ]
        _ = P.θss ⁅(x : 𝔤ss 𝔤), e⁆ := (P.θss.map_lie (x := (x : 𝔤ss 𝔤)) (y := e)).symm
        _ = P.θss (α x • e) := by rw [he_mem x]
        _ = α x • P.θss e := P.θss.map_smul (α x) e
    have hspan : (rootSpace P.𝔱ss α).toSubmodule = ℂ ∙ e :=
      IsKilling.toSubmodule_rootSpace_eq_span α hα e he0 he_mem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (by rw [← hspan]; exact hθe)
    have hc2 : c * c = 1 := by
      have h1 : P.θss (P.θss e) = e := P.θss_involutive e
      rw [← hc, map_smul, ← hc, smul_smul, mul_comm] at h1
      have hsub : (c * c - 1) • e = 0 := by
        rw [sub_smul, one_smul, h1, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right he0)
    rcases mul_self_eq_one_iff.mp hc2 with rfl | rfl
    · left
      intro v hv
      change v ∈ (rootSpace P.𝔱ss α).toSubmodule at hv
      rw [hspan, Submodule.mem_span_singleton] at hv
      obtain ⟨r, rfl⟩ := hv
      rw [LieSubalgebra.mem_toSubmodule, LieHom.mem_fixedSubalgebra]
      change P.θss (r • e) = r • e
      rw [map_smul, ← hc, one_smul]
    · right
      intro v hv
      change v ∈ (rootSpace P.𝔱ss α).toSubmodule at hv
      rw [hspan, Submodule.mem_span_singleton] at hv
      obtain ⟨r, rfl⟩ := hv
      rw [LieEquiv.mem_antiFixedSubmodule_iff, map_smul, ← hc, neg_one_smul, smul_neg]

theorem not_isCompactRoot_and_isNoncompactRoot (α : Weight ℂ P.𝔱ss (𝔤ss 𝔤)) :
    ¬ (P.IsCompactRoot α ∧ P.IsNoncompactRoot α) := by
  rintro ⟨hc, hnc⟩
  obtain ⟨e, he_mem, he0⟩ := α.exists_ne_zero
  have he1 : P.θss e = e := (LieHom.mem_fixedSubalgebra).mp (hc he_mem)
  have he2 : P.θss e = -e := (LieEquiv.mem_antiFixedSubmodule_iff).mp (hnc he_mem)
  have : (2 : ℂ) • e = 0 := by
    rw [two_smul]
    calc e + e = P.θss e + e := by rw [he1]
      _ = -e + e := by rw [he2]
      _ = 0 := neg_add_cancel e
  exact he0 ((smul_eq_zero.mp this).resolve_left two_ne_zero)

private lemma killingForm_θss (x y : 𝔤ss 𝔤) :
    killingForm ℂ (𝔤ss 𝔤) (P.θss x) (P.θss y) = killingForm ℂ (𝔤ss 𝔤) x y := by
  simp only [killingForm_apply_apply]
  have hconj : (ad ℂ (𝔤ss 𝔤) (P.θss x) ∘ₗ ad ℂ (𝔤ss 𝔤) (P.θss y)) =
      P.θss.toLinearEquiv.conj (ad ℂ (𝔤ss 𝔤) x ∘ₗ ad ℂ (𝔤ss 𝔤) y) := by
    apply LinearMap.ext
    intro z
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.conj_apply, ad_apply]
    change ⁅P.θss x, ⁅P.θss y, z⁆⁆ = P.θss ⁅x, ⁅y, P.θss.symm z⁆⁆
    rw [P.θss.map_lie, P.θss.map_lie, P.θss.apply_symm_apply]
  rw [hconj, LinearMap.trace_conj']

/-- A root `α` is compact iff `-α` is compact. -/
theorem isCompactRoot_neg_iff (α : Weight ℂ P.𝔱ss (𝔤ss 𝔤)) :
    P.IsCompactRoot (-α) ↔ P.IsCompactRoot α := by
  suffices h : ∀ β : Weight ℂ P.𝔱ss (𝔤ss 𝔤), P.IsCompactRoot β → P.IsCompactRoot (-β) from
    ⟨fun hneg ↦ by simpa using h (-α) hneg, h α⟩
  intro β hβ
  by_cases hβ0 : β.IsZero
  · rw [IsCompactRoot, TauCeti.toSubmodule_rootSpace_eq_of_isZero hβ0.neg]
    exact P.𝔱ss_le_𝔨₀
  · rcases P.isCompactRoot_or_isNoncompactRoot (-β) with h | hnc
    · exact h
    · exfalso
      obtain ⟨e, he, he0⟩ := β.exists_ne_zero
      obtain ⟨f, hf, hf0⟩ := (-β).exists_ne_zero
      have hkf : killingForm ℂ (𝔤ss 𝔤) e f ≠ 0 :=
        TauCeti.killingForm_ne_zero_of_mem_rootSpace hβ0 he he0 hf hf0
      have heθ : P.θss e = e := (LieHom.mem_fixedSubalgebra).mp (hβ he)
      have hfθ : P.θss f = -f := (LieEquiv.mem_antiFixedSubmodule_iff).mp (hnc hf)
      have hneg : killingForm ℂ (𝔤ss 𝔤) e f = -killingForm ℂ (𝔤ss 𝔤) e f := by
        calc killingForm ℂ (𝔤ss 𝔤) e f
            = killingForm ℂ (𝔤ss 𝔤) (P.θss e) (P.θss f) := (P.killingForm_θss e f).symm
          _ = killingForm ℂ (𝔤ss 𝔤) e (-f) := by rw [heθ, hfθ]
          _ = -killingForm ℂ (𝔤ss 𝔤) e f := map_neg _ _
      exact hkf (by linear_combination hneg / 2)

/-- `IsNoncompactRoot` is closed under negation. -/
theorem isNoncompactRoot_neg_iff (α : Weight ℂ P.𝔱ss (𝔤ss 𝔤)) :
    P.IsNoncompactRoot (-α) ↔ P.IsNoncompactRoot α := by
  constructor
  · intro h
    rcases P.isCompactRoot_or_isNoncompactRoot α with hc | hnc
    · exfalso
      exact P.not_isCompactRoot_and_isNoncompactRoot (-α) ⟨(P.isCompactRoot_neg_iff α).mpr hc, h⟩
    · exact hnc
  · intro h
    rcases P.isCompactRoot_or_isNoncompactRoot (-α) with hc | hnc
    · exfalso
      exact P.not_isCompactRoot_and_isNoncompactRoot α ⟨(P.isCompactRoot_neg_iff α).mp hc, h⟩
    · exact hnc

/-- Any `P.𝔱ss`-invariant `ℂ`-submodule of `𝔤ss 𝔤` splits along the root spaces. -/
private lemma mem_iSup_inf_rootSpace_of_lie_mem (N : LieSubmodule ℂ P.𝔱ss (𝔤ss 𝔤))
    (x : 𝔤ss 𝔤) (hx : x ∈ N) :
    x ∈ ⨆ α : Weight ℂ P.𝔱ss (𝔤ss 𝔤),
      (N.toSubmodule ⊓ (rootSpace P.𝔱ss α).toSubmodule) := by
  have hx' : x ∈ (⨆ α : Weight ℂ P.𝔱ss (𝔤ss 𝔤), N ⊓ rootSpace P.𝔱ss α) := by
    rw [← LieModule.eq_iSup_inf_genWeightSpace ℂ P.𝔱ss (𝔤ss 𝔤) N]; exact hx
  rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.iSup_toSubmodule] at hx'
  simpa only [LieSubmodule.inf_toSubmodule] using hx'

private lemma mem_derivedSeries_succ_of_lie_ideal {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (I : LieIdeal ℂ L) {k : ℕ} {c : ℂ} (hc : c ≠ 0) {h x : L}
    (hhI : h ∈ I) (hxI : x ∈ I)
    (hh : (⟨h, hhI⟩ : I) ∈ LieAlgebra.derivedSeries ℂ I k)
    (hx : (⟨x, hxI⟩ : I) ∈ LieAlgebra.derivedSeries ℂ I k)
    (hEq : ⁅h, x⁆ = c • x) :
    (⟨x, hxI⟩ : I) ∈ LieAlgebra.derivedSeries ℂ I (k + 1) := by
  have h1 : c⁻¹ • (⟨⁅h, x⁆, I.lie_mem hxI⟩ : I) = ⟨x, hxI⟩ := by
    apply Subtype.ext
    change c⁻¹ • ⁅h, x⁆ = x
    rw [hEq, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [← h1, LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
  exact Submodule.smul_mem _ c⁻¹
    (LieSubmodule.lie_mem_lie (x := (⟨h, hhI⟩ : I)) (m := (⟨x, hxI⟩ : I)) hh hx)

/-- The subalgebra `𝔨₀ = 𝔨 ∩ 𝔤_ss` has central radical. -/
theorem hasCentralRadical_𝔨₀ : HasCentralRadical ℂ P.𝔨₀ := by
  refine LieAlgebra.hasCentralRadical_of_radical_le ℂ P.𝔨₀ ?_
  let rad := LieAlgebra.radical ℂ P.𝔨₀
  let tTo𝔨₀ : P.𝔱ss →ₗ⁅ℂ⁆ P.𝔨₀ :=
    { toFun := fun t ↦ ⟨t.1, P.𝔱ss_le_𝔨₀ t.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := rfl }
  let 𝔨₀Sub : LieSubmodule ℂ P.𝔱ss (𝔤ss 𝔤) :=
    { carrier := P.𝔨₀.toSubmodule
      zero_mem' := P.𝔨₀.zero_mem
      add_mem' := P.𝔨₀.add_mem
      smul_mem' := P.𝔨₀.smul_mem
      lie_mem := fun {t x} hx ↦ P.𝔨₀.lie_mem (P.𝔱ss_le_𝔨₀ t.2) hx }
  let radSub : LieSubmodule ℂ P.𝔱ss (𝔤ss 𝔤) :=
    { carrier := {x : 𝔤ss 𝔤 | ∃ y ∈ rad, (y : 𝔤ss 𝔤) = x}
      zero_mem' := ⟨0, rad.zero_mem, rfl⟩
      add_mem' := by
        rintro _ _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
        exact ⟨y₁ + y₂, rad.add_mem hy₁ hy₂, rfl⟩
      smul_mem' := by
        rintro c _ ⟨y, hy, rfl⟩
        exact ⟨c • y, rad.smul_mem c hy, rfl⟩
      lie_mem := by
        rintro t _ ⟨y, hy, rfl⟩
        exact ⟨⁅tTo𝔨₀ t, y⁆, rad.lie_mem hy, rfl⟩ }
  -- Step 1: `radSub` cannot intersect any nonzero root space.
  have hno_root : ∀ α : Weight ℂ P.𝔱ss (𝔤ss 𝔤), α.IsNonZero →
      radSub.toSubmodule ⊓ (rootSpace P.𝔱ss α).toSubmodule = ⊥ := by
    intro α hα
    rw [eq_bot_iff]
    rintro e ⟨⟨e𝔨, he_rad, rfl⟩, he_root⟩
    by_contra he0
    have hc : P.IsCompactRoot α := by
      have hspan : (rootSpace P.𝔱ss α).toSubmodule = ℂ ∙ (e𝔨 : 𝔤ss 𝔤) :=
        IsKilling.toSubmodule_rootSpace_eq_span α hα (e𝔨 : 𝔤ss 𝔤) he0 he_root
      intro v hv
      change v ∈ (rootSpace P.𝔱ss α).toSubmodule at hv
      rw [hspan, Submodule.mem_span_singleton] at hv
      obtain ⟨r, rfl⟩ := hv
      exact P.𝔨₀.smul_mem r e𝔨.2
    have hneg_c : P.IsCompactRoot (-α) := (P.isCompactRoot_neg_iff α).mpr hc
    obtain ⟨f, hf_root, hf0⟩ := (-α).exists_ne_zero
    let f𝔨 : P.𝔨₀ := ⟨f, hneg_c hf_root⟩
    have hkf : killingForm ℂ (𝔤ss 𝔤) (e𝔨 : 𝔤ss 𝔤) f ≠ 0 :=
      TauCeti.killingForm_ne_zero_of_mem_rootSpace hα he_root he0 hf_root hf0
    let h𝔨 : P.𝔨₀ := ⁅e𝔨, f𝔨⁆
    have hh_rad : h𝔨 ∈ rad := by
      change ⁅e𝔨, f𝔨⁆ ∈ rad
      rw [← lie_skew]
      exact rad.neg_mem (rad.lie_mem he_rad)
    have hh_val : (h𝔨 : 𝔤ss 𝔤) =
        killingForm ℂ (𝔤ss 𝔤) (e𝔨 : 𝔤ss 𝔤) f • (IsKilling.cartanEquivDual P.𝔱ss).symm α :=
      IsKilling.lie_eq_killingForm_smul_of_mem_rootSpace_of_mem_rootSpace_neg he_root hf_root
    let h_cart : P.𝔱ss :=
      killingForm ℂ (𝔤ss 𝔤) (e𝔨 : 𝔤ss 𝔤) f • (IsKilling.cartanEquivDual P.𝔱ss).symm α
    have hc_ne : α h_cart ≠ 0 := by
      have h1 : α ((IsKilling.cartanEquivDual P.𝔱ss).symm (α : Module.Dual ℂ P.𝔱ss)) ≠ 0 :=
        IsKilling.root_apply_cartanEquivDual_symm_ne_zero hα
      change α (killingForm ℂ (𝔤ss 𝔤) (e𝔨 : 𝔤ss 𝔤) f •
        (IsKilling.cartanEquivDual P.𝔱ss).symm (α : Module.Dual ℂ P.𝔱ss)) ≠ 0
      rw [map_smul, smul_eq_mul]
      exact mul_ne_zero hkf h1
    let c : ℂ := α h_cart
    have hhe : ⁅h𝔨, e𝔨⁆ = c • e𝔨 := Subtype.ext <| by
      change ⁅(h𝔨 : 𝔤ss 𝔤), (e𝔨 : 𝔤ss 𝔤)⁆ = c • (e𝔨 : 𝔤ss 𝔤)
      rw [hh_val]
      exact IsKilling.lie_eq_smul_of_mem_rootSpace he_root h_cart
    have hhf : ⁅h𝔨, f𝔨⁆ = (-c) • f𝔨 := Subtype.ext <| by
      change ⁅(h𝔨 : 𝔤ss 𝔤), (f𝔨 : 𝔤ss 𝔤)⁆ = (-c) • (f𝔨 : 𝔤ss 𝔤)
      rw [hh_val]
      change ⁅(h_cart : 𝔤ss 𝔤), f⁆ = (-c) • f
      simpa [c, Weight.coe_neg, neg_smul] using
        IsKilling.lie_eq_smul_of_mem_rootSpace hf_root h_cart
    have hf_rad : f𝔨 ∈ rad := by
      have hf_eq : f𝔨 = (-c)⁻¹ • ⁅h𝔨, f𝔨⁆ := by
        rw [hhf, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hc_ne), one_smul]
      rw [hf_eq, ← lie_skew]
      exact rad.smul_mem _ (rad.neg_mem (rad.lie_mem hh_rad))
    have hmem_ds : ∀ n : ℕ,
        (⟨e𝔨, he_rad⟩ : rad) ∈ LieAlgebra.derivedSeries ℂ rad n ∧
        (⟨f𝔨, hf_rad⟩ : rad) ∈ LieAlgebra.derivedSeries ℂ rad n ∧
        (⟨h𝔨, hh_rad⟩ : rad) ∈ LieAlgebra.derivedSeries ℂ rad n := by
      intro n
      induction n with
      | zero => exact ⟨trivial, trivial, trivial⟩
      | succ k ih =>
        refine
          ⟨mem_derivedSeries_succ_of_lie_ideal rad hc_ne hh_rad he_rad ih.2.2 ih.1 hhe,
           mem_derivedSeries_succ_of_lie_ideal rad (neg_ne_zero.mpr hc_ne)
             hh_rad hf_rad ih.2.2 ih.2.1 hhf, ?_⟩
        rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
        exact LieSubmodule.lie_mem_lie (x := (⟨e𝔨, he_rad⟩ : rad))
          (m := (⟨f𝔨, hf_rad⟩ : rad)) ih.1 ih.2.1
    have hsolv : LieAlgebra.IsSolvable rad := LieAlgebra.radicalIsSolvable ℂ P.𝔨₀
    obtain ⟨N, hN⟩ := @LieAlgebra.IsSolvable.solvable ℂ rad _ _ _ hsolv
    have heN := (hmem_ds N).1
    rw [hN] at heN
    exact he0 (congrArg (fun z : rad ↦ (z.1 : 𝔤ss 𝔤)) heN)
  -- Step 2: Therefore `radSub ≤ P.𝔱ss`.
  have hrad_le_𝔱 : radSub.toSubmodule ≤ P.𝔱ss.toSubmodule := by
    intro x hx
    have hx_sup := P.mem_iSup_inf_rootSpace_of_lie_mem radSub x hx
    have hle : (⨆ α : Weight ℂ P.𝔱ss (𝔤ss 𝔤),
        radSub.toSubmodule ⊓ (rootSpace P.𝔱ss α).toSubmodule) ≤ P.𝔱ss.toSubmodule := by
      rw [iSup_le_iff]
      intro α
      by_cases hα : α.IsZero
      · exact inf_le_right.trans (by rw [TauCeti.toSubmodule_rootSpace_eq_of_isZero hα])
      · rw [hno_root α hα]; exact bot_le
    exact hle hx_sup
  -- Step 3: Every element of `rad` commutes with `P.𝔱ss` and every compact root space.
  intro z hz
  have hz_mem : (z : 𝔤ss 𝔤) ∈ P.𝔱ss := hrad_le_𝔱 ⟨z, hz, rfl⟩
  let zt : P.𝔱ss := ⟨(z : 𝔤ss 𝔤), hz_mem⟩
  rw [LieModule.mem_maxTrivSubmodule]
  intro y
  have hy_sup := P.mem_iSup_inf_rootSpace_of_lie_mem 𝔨₀Sub (y : 𝔤ss 𝔤) y.2
  have hcent : ∀ x ∈ ⨆ α : Weight ℂ P.𝔱ss (𝔤ss 𝔤),
      𝔨₀Sub.toSubmodule ⊓ (rootSpace P.𝔱ss α).toSubmodule,
      ⁅x, (z : 𝔤ss 𝔤)⁆ = 0 := by
    intro x hx
    induction hx using Submodule.iSup_induction' with
    | mem α u hu =>
      rcases hu with ⟨hu𝔨, hu_root⟩
      by_cases hα : α.IsZero
      · rw [TauCeti.toSubmodule_rootSpace_eq_of_isZero hα] at hu_root
        have hab : IsLieAbelian P.𝔱ss := inferInstance
        exact congrArg Subtype.val (hab.trivial ⟨u, hu_root⟩ zt)
      · have hze : ⁅(z : 𝔤ss 𝔤), u⁆ = α zt • u := by
          simpa [zt] using IsKilling.lie_eq_smul_of_mem_rootSpace hu_root zt
        have hcomm : ⁅z, ⟨u, hu𝔨⟩⁆ ∈ rad := by
          rw [← lie_skew]; exact rad.neg_mem (rad.lie_mem hz)
        have h_in : ⁅(z : 𝔤ss 𝔤), u⁆ ∈ radSub.toSubmodule ⊓ (rootSpace P.𝔱ss α).toSubmodule := by
          refine ⟨⟨⁅z, ⟨u, hu𝔨⟩⁆, hcomm, rfl⟩, ?_⟩
          rw [hze]
          exact (rootSpace P.𝔱ss α).smul_mem (α zt) hu_root
        rw [hno_root α hα, Submodule.mem_bot] at h_in
        rw [← lie_skew u (z : 𝔤ss 𝔤), h_in, neg_zero]
    | zero => simp
    | add u v _ _ hu hv => rw [add_lie, hu, hv, add_zero]
  exact Subtype.ext (hcent (y : 𝔤ss 𝔤) hy_sup)

/-- `P.𝔨` has central radical. -/
instance instHasCentralRadical𝔨 : HasCentralRadical ℂ P.𝔨 := by
  have := P.hasCentralRadical_𝔨₀
  refine LieAlgebra.hasCentralRadical_of_radical_le ℂ P.𝔨 ?_
  intro z hz
  rw [LieModule.mem_maxTrivSubmodule]
  intro y
  let p := P.𝔨EquivProd z
  let q := P.𝔨EquivProd y
  have hp1_mem : p.1 ∈ LieAlgebra.radical ℂ P.𝔨₀ := by
    let proj : P.𝔨 →ₗ⁅ℂ⁆ P.𝔨₀ := (LieHom.fst ℂ P.𝔨₀ (center ℂ 𝔤)).comp P.𝔨EquivProd.toLieHom
    have hsurj : Function.Surjective proj := fun x ↦ ⟨P.𝔨EquivProd.symm (x, 0), by simp [proj]⟩
    let rad := LieAlgebra.radical ℂ P.𝔨
    let im : LieIdeal ℂ P.𝔨₀ :=
      { carrier := {x : P.𝔨₀ | ∃ w ∈ rad, proj w = x}
        zero_mem' := ⟨0, rad.zero_mem, map_zero _⟩
        add_mem' := by
          rintro _ _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, rfl⟩
          exact ⟨w₁ + w₂, rad.add_mem hw₁ hw₂, map_add _ _ _⟩
        smul_mem' := by
          rintro c _ ⟨w, hw, rfl⟩
          exact ⟨c • w, rad.smul_mem c hw, map_smul _ _ _⟩
        lie_mem := by
          rintro a _ ⟨w, hw, rfl⟩
          obtain ⟨b, rfl⟩ := hsurj a
          exact ⟨⁅b, w⁆, rad.lie_mem hw, proj.map_lie _ _⟩ }
    let radToIm : rad →ₗ⁅ℂ⁆ im :=
      { toFun := fun w ↦ ⟨proj w.1, ⟨w.1, w.2, rfl⟩⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _)
        map_lie' := Subtype.ext (proj.map_lie _ _) }
    have hsolv : LieAlgebra.IsSolvable rad := LieAlgebra.radicalIsSolvable ℂ P.𝔨
    have hsurj_im : Function.Surjective radToIm :=
      fun x ↦ ⟨⟨x.2.choose, x.2.choose_spec.1⟩, Subtype.ext x.2.choose_spec.2⟩
    have him_solv : LieAlgebra.IsSolvable im :=
      @Function.Surjective.lieAlgebra_isSolvable _ _ _ _ _ _ _ _ _ hsolv hsurj_im
    have him_le : im ≤ LieAlgebra.radical ℂ P.𝔨₀ :=
      (LieIdeal.solvable_iff_le_radical ℂ P.𝔨₀ im).mp him_solv
    exact him_le ⟨z, hz, rfl⟩
  rw [LieAlgebra.radical_eq_center, LieModule.mem_maxTrivSubmodule] at hp1_mem
  have hq : ⁅p, q⁆ = 0 := by
    apply Prod.ext
    · change ⁅p.1, q.1⁆ = 0
      rw [← lie_skew, hp1_mem q.1, neg_zero]
    · have hab : IsLieAbelian (center ℂ 𝔤) := inferInstance
      exact hab.trivial p.2 q.2
  have hz' := congrArg P.𝔨EquivProd.symm hq
  have hz0 : P.𝔨EquivProd.symm 0 = 0 := map_zero P.𝔨EquivProd.symm.toLinearEquiv
  rw [P.𝔨EquivProd.symm.map_lie, hz0,
    P.𝔨EquivProd.symm_apply_apply, P.𝔨EquivProd.symm_apply_apply] at hz'
  rw [← lie_skew, hz', neg_zero]

/-- Semisimple derived ideal `𝔨_ss = [𝔨, 𝔨]`. -/
noncomputable abbrev 𝔨ss : LieIdeal ℂ P.𝔨 :=
  derivedSeries ℂ P.𝔨 1

/-- `𝔨_ss` has nondegenerate Killing form. -/
noncomputable instance instIsKilling𝔨ss : IsKilling ℂ P.𝔨ss :=
  @TauCeti.isKilling_derivedSeries ℂ P.𝔨 _ _ _ _ _ P.instHasCentralRadical𝔨

/-- Cartan subalgebra `P.𝔱` viewed inside `P.𝔨`. -/
noncomputable def 𝔱In𝔨 : LieSubalgebra ℂ P.𝔨 :=
  P.𝔱.comap P.𝔨.incl

@[simp] theorem mem_𝔱In𝔨_iff {x : P.𝔨} : x ∈ P.𝔱In𝔨 ↔ (x : 𝔤) ∈ P.𝔱 := Iff.rfl

/-- `P.𝔱In𝔨` is a Cartan subalgebra of `P.𝔨`. -/
instance instIsCartanSubalgebra𝔱In𝔨 : P.𝔱In𝔨.IsCartanSubalgebra := by
  let e : P.𝔱 ≃ₗ⁅ℂ⁆ P.𝔱In𝔨 :=
    { toFun := fun t ↦ ⟨⟨t.1, P.𝔱_le_fixed t.2⟩, t.2⟩
      invFun := fun t ↦ ⟨t.1.1, t.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := rfl }
  refine
    { nilpotent := by
        have : LieModule.IsNilpotent P.𝔱 P.𝔱 := P.𝔱_cartan.nilpotent
        exact e.symm.injective.lieModuleIsNilpotent (f := e.symm.toLieHom) (fun _ _ ↦ rfl)
      self_normalizing := by
        apply le_antisymm _ (LieSubalgebra.le_normalizer _)
        intro y hy
        rw [LieSubalgebra.mem_normalizer_iff] at hy
        have hnorm : (y : 𝔤) ∈ P.𝔱.normalizer := by
          rw [LieSubalgebra.mem_normalizer_iff]
          intro x hx
          exact hy ⟨x, P.𝔱_le_fixed hx⟩ hx
        rwa [P.𝔱_cartan.self_normalizing] at hnorm }

/-- `center ℂ P.𝔨` lies inside `P.𝔱In𝔨`. -/
theorem center𝔨_le_𝔱In𝔨 : (center ℂ P.𝔨 : Submodule ℂ P.𝔨) ≤ P.𝔱In𝔨.toSubmodule := by
  intro z hz
  have hnorm : z ∈ P.𝔱In𝔨.normalizer := by
    rw [LieSubalgebra.mem_normalizer_iff]
    intro y _
    have h0 : ⁅z, y⁆ = 0 := by
      rw [← lie_skew]
      exact neg_eq_zero.mpr ((mem_maxTrivSubmodule ℂ P.𝔨 P.𝔨 z).mp hz y)
    rw [h0]
    exact P.𝔱In𝔨.zero_mem
  rwa [P.instIsCartanSubalgebra𝔱In𝔨.self_normalizing] at hnorm

/-- The Cartan subalgebra `𝔱_𝔨 = 𝔱 ∩ 𝔨_ss` of `𝔨_ss`. -/
noncomputable def 𝔱𝔨 : LieSubalgebra ℂ P.𝔨ss :=
  P.𝔱In𝔨.comap P.𝔨ss.incl

@[simp] theorem mem_𝔱𝔨_iff {x : P.𝔨ss} : x ∈ P.𝔱𝔨 ↔ (x : P.𝔨) ∈ P.𝔱In𝔨 := Iff.rfl

instance instIsNilpotent𝔱𝔨 : LieRing.IsNilpotent P.𝔱𝔨 := by
  let f : P.𝔱𝔨 →ₗ⁅ℂ⁆ P.𝔱In𝔨 :=
    { toFun := fun t ↦ ⟨t.1.1, t.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := rfl }
  have hinj : Function.Injective f := fun _ _ h ↦
    Subtype.ext (Subtype.ext (congrArg (fun t : P.𝔱In𝔨 ↦ t.1) h))
  have : LieModule.IsNilpotent P.𝔱In𝔨 P.𝔱In𝔨 := P.instIsCartanSubalgebra𝔱In𝔨.nilpotent
  exact hinj.lieModuleIsNilpotent (f := f) (fun _ _ ↦ rfl)

/-- `𝔱_𝔨` is a Cartan subalgebra of `𝔨_ss`. -/
instance instIsCartanSubalgebra𝔱𝔨 : P.𝔱𝔨.IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := by
    apply le_antisymm _ (LieSubalgebra.le_normalizer P.𝔱𝔨)
    intro y hy
    rw [LieSubalgebra.mem_normalizer_iff] at hy
    have hnorm : (y : P.𝔨) ∈ P.𝔱In𝔨.normalizer := by
      rw [LieSubalgebra.mem_normalizer_iff]
      intro x hx
      obtain ⟨z, hz, u, hu, hzu⟩ :=
        TauCeti.exists_mem_center_add_mem_derivedSeries ℂ P.𝔨 x
      have hu𝔱 : u ∈ P.𝔱In𝔨 := by
        have h : x - z ∈ P.𝔱In𝔨 := P.𝔱In𝔨.sub_mem hx (P.center𝔨_le_𝔱In𝔨 hz)
        rwa [← hzu, add_sub_cancel_left] at h
      have hzy : ⁅(y : P.𝔨), z⁆ = 0 := (mem_maxTrivSubmodule ℂ P.𝔨 P.𝔨 z).mp hz y
      have huy : ⁅y, (⟨u, hu⟩ : P.𝔨ss)⁆ ∈ P.𝔱𝔨 := hy ⟨u, hu⟩ hu𝔱
      have : ⁅(y : P.𝔨), x⁆ = ⁅(y : P.𝔨), z⁆ + ⁅(y : P.𝔨), u⁆ := by
        rw [← hzu, lie_add]
      rw [this, hzy, zero_add]
      exact huy
    rwa [P.instIsCartanSubalgebra𝔱In𝔨.self_normalizing] at hnorm

/-- Every element of `𝔨_ss = [𝔨, 𝔨]` lies in `𝔤_ss = [𝔤, 𝔤]`. -/
theorem 𝔨ss_le_𝔤ss (u : P.𝔨ss) : ((u : P.𝔨) : 𝔤) ∈ 𝔤ss 𝔤 :=
  LieIdeal.derivedSeries_map_le (f := P.𝔨.incl) 1 (LieIdeal.mem_map u.2)

/-- Canonical Lie embedding `𝔨_ss →ₗ⁅ℂ⁆ 𝔤_ss`. -/
noncomputable def 𝔨ssTo𝔤ss : P.𝔨ss →ₗ⁅ℂ⁆ 𝔤ss 𝔤 where
  toFun u := ⟨u.1.1, P.𝔨ss_le_𝔤ss u⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

@[simp] theorem coe_𝔨ssTo𝔤ss (u : P.𝔨ss) : (P.𝔨ssTo𝔤ss u : 𝔤) = ((u : P.𝔨) : 𝔤) := by rfl

theorem injective_𝔨ssTo𝔤ss : Function.Injective P.𝔨ssTo𝔤ss := by
  intro x y h
  have hval : ((x : P.𝔨) : 𝔤) = ((y : P.𝔨) : 𝔤) := congrArg (fun v : 𝔤ss 𝔤 ↦ (v : 𝔤)) h
  exact Subtype.ext (Subtype.ext hval)

/-- Canonical Lie embedding `𝔱_𝔨 →ₗ⁅ℂ⁆ 𝔱_ss`. -/
noncomputable def 𝔱𝔨To𝔱ss : P.𝔱𝔨 →ₗ⁅ℂ⁆ P.𝔱ss where
  toFun t := ⟨P.𝔨ssTo𝔤ss t.1, t.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

@[simp] theorem coe_𝔱𝔨To𝔱ss (t : P.𝔱𝔨) : (P.𝔱𝔨To𝔱ss t : 𝔤ss 𝔤) = P.𝔨ssTo𝔤ss t.1 := by rfl

theorem injective_𝔱𝔨To𝔱ss : Function.Injective P.𝔱𝔨To𝔱ss :=
  fun _ _ h ↦ Subtype.ext (P.injective_𝔨ssTo𝔤ss (congrArg (fun t : P.𝔱ss ↦ t.1) h))

/-- Center of `𝔨₀` viewed inside `P.𝔱ss`. -/
theorem center𝔨₀_le_𝔱ss :
    ((center ℂ P.𝔨₀).toSubmodule.map P.𝔨₀.incl.toLinearMap : Submodule ℂ (𝔤ss 𝔤)) ≤
      P.𝔱ss.toSubmodule := by
  intro z hz
  rw [Submodule.mem_map] at hz
  obtain ⟨z₀, hz₀, rfl⟩ := hz
  have hnorm : (z₀ : 𝔤ss 𝔤) ∈ P.𝔱ss.normalizer := by
    rw [LieSubalgebra.mem_normalizer_iff]
    intro y hy
    have hy₀ : y ∈ P.𝔨₀ := P.𝔱ss_le_𝔨₀ hy
    have h0 : ⁅z₀, (⟨y, hy₀⟩ : P.𝔨₀)⁆ = 0 := by
      rw [← lie_skew]
      exact neg_eq_zero.mpr ((mem_maxTrivSubmodule ℂ P.𝔨₀ P.𝔨₀ z₀).mp hz₀ ⟨y, hy₀⟩)
    have h0' : ⁅(z₀ : 𝔤ss 𝔤), y⁆ = 0 := congrArg Subtype.val h0
    rw [h0']
    exact P.𝔱ss.zero_mem
  rwa [P.instIsCartanSubalgebra𝔱ss.self_normalizing] at hnorm

end RootStructure

end EqualRankSymmetricPair

end Setup

end Papers.arxiv_2411_11663
