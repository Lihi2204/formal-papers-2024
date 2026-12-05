module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Peter Grindrod and Ka Man Yim, "Dynamical Systems On Generalised Klein Bottles",
   arXiv:2411.06215 (v1), https://arxiv.org/abs/2411.06215. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.GroupTheory.SemidirectProduct

import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Equivariant Averaging Operators and Multivariate Fourier Intertwining

This module formalizes Appendix C ("Technical lemmas for group actions and symmetries") of
Peter Grindrod and Ka Man Yim, *Dynamical Systems On Generalised Klein Bottles*
(`arXiv:2411.06215v1`).

## Main declarations

* `EquivariantProjection.glMulAut`, `EquivariantProjection.affineMulAut`: semidirect-product
  action of $\mathrm{GL}(\iota, R)$ on $\mathrm{Multiplicative}(\iota \to R)$ and `Aff(ℝⁿ)`.
* `EquivariantProjection.affineParamMap_respects_one_mul_iff`,
  `EquivariantProjection.cocycle_map_mul_eq_add_iff_forall_eq_one`: 1-cocycle characterization of
  group homomorphisms into $\mathrm{Aff}(\mathbb{R}^\iota)$ and additivity criterion.
* `EquivariantProjection.kleinLinearHom`, `EquivariantProjection.kleinLinearHom_unique`,
  `EquivariantProjection.existsUnique_kleinLinearHom`: block-diagonal linear representation for
  $\mathbb{Z}^{k_1} \rtimes_\varphi \mathbb{Z}^{k_2}$ and its uniqueness.
* `EquivariantProjection.symmetryOp`, `EquivariantProjection.mem_ker_symmetryOp_iff`,
  `EquivariantProjection.symmetryOp_idem`: equivariant projection $\mathcal{L}$ and idempotence.
* `EquivariantProjection.groupoidCoboundary`,
  `EquivariantProjection.sum_inner_groupoidCoboundary_eq`,
  `EquivariantProjection.adjoint_comp_groupoidCoboundaryEuclidean`: action-groupoid / cellular-sheaf
  coboundary $d$ and formal adjoint identity $d^\dagger d = 2|G|\mathcal{L}$.
* `EquivariantProjection.torusAffineAction`,
  `EquivariantProjection.measurePreserving_torusAffineAction`: continuous Haar-measure-preserving
  affine torus action on `UnitAddTorus d`.
* `EquivariantProjection.dualSymmetryOp`, `EquivariantProjection.mFourierCoeff_torusSymmetryOp`,
  `EquivariantProjection.torusAffine_equivariant_iff_mFourierCoeff_mem_ker`,
  `EquivariantProjection.torusSymmetryOp_invFourierFinsupp`: dual Fourier symmetry operator
  $\mathcal{L}^\star$ and all three forms of the Fourier intertwining theorem.
* `EquivariantProjection.dualFreqAction`, `EquivariantProjection.finsuppEquivOrbitDirectSum`,
  `EquivariantProjection.finsuppEquivOrbitDirectSum_dualSymmetryOpFinsupp`: dual frequency action
  and direct-sum decomposition of $\mathcal{L}^\star$ into finite-orbit blocks.

## Source correspondence

* Appendix C affine semidirect product, cocycle law, and Klein-bottle Remark:
  `EquivariantProjection.affineSemidirect_mul`, `EquivariantProjection.affineSemidirect_mul_smul`,
  `EquivariantProjection.affineParamMap_respects_one_mul_iff`,
  `EquivariantProjection.cocycle_map_mul_eq_add_iff_forall_eq_one`,
  `EquivariantProjection.kleinLinearHom_unique`,
  `EquivariantProjection.kleinAffineHom_smul_sumElim`.
* `\label{lem:symmetry_fourier}` and `\label{eq:torus_sym_fourier_operator}`:
  `EquivariantProjection.dualSymmetryOp`, `EquivariantProjection.mFourierCoeff_torusSymmetryOp`,
  `EquivariantProjection.mFourierCoeff_torusSymmetryOp_continuousRep`,
  `EquivariantProjection.torusAffine_equivariant_iff_mFourierCoeff_mem_ker`,
  `EquivariantProjection.torusAffine_equivariant_iff_mFourierCoeff_mem_ker_pi`,
  `EquivariantProjection.torusAffine_equivariant_iff_mFourierCoeff_mem_ker_complex`,
  `EquivariantProjection.torusSymmetryOp_invFourierFinsupp`,
  `EquivariantProjection.mFourierCoeff_torusSymmetryOp_invFourierFinsupp`.
* `\label{lem:block}`: `EquivariantProjection.dualFreqAction`,
  `EquivariantProjection.finite_dualFreqOrbit`,
  `EquivariantProjection.dualSymmetryOp_eq_on_invariant`,
  `EquivariantProjection.dualSymmetryOpRestrict`,
  `EquivariantProjection.finsuppEquivOrbitDirectSum`,
  `EquivariantProjection.finsuppEquivOrbitDirectSum_dualSymmetryOpFinsupp`.
* `\label{lem:symmetry}` and `\label{eq:general_symmetry_operator}`:
  `EquivariantProjection.symmetryOp`, `EquivariantProjection.mem_ker_symmetryOp_iff`.
* `\label{rmk:laplacian}`: `EquivariantProjection.groupoidCoboundary`,
  `EquivariantProjection.groupoidCoboundary_one_eq_zero_iff`,
  `EquivariantProjection.sum_inner_groupoidCoboundary_eq`,
  `EquivariantProjection.adjoint_comp_groupoidCoboundaryEuclidean`.
-/

public section
noncomputable section
open MeasureTheory Complex
open scoped DirectSum Matrix
namespace Papers.arxiv_2411_06215.EquivariantProjection

/-! ### Section 1: Affine Group Semidirect Product, Cocycle Law, and Klein Lattice Uniqueness -/

section AffineGroup

/-- Multiplicative automorphism action of `Matrix.GeneralLinearGroup ι R` on
`Multiplicative (ι → R)` via matrix-vector multiplication `v ↦ A *ᵥ v`. -/
def glMulAut (ι R : Type*) [Fintype ι] [DecidableEq ι] [CommRing R] :
    Matrix.GeneralLinearGroup ι R →* MulAut (Multiplicative (ι → R)) where
  toFun U :=
    { toFun := fun v ↦ Multiplicative.ofAdd (U.1.mulVec (Multiplicative.toAdd v))
      invFun := fun v ↦ Multiplicative.ofAdd ((U⁻¹).1.mulVec (Multiplicative.toAdd v))
      left_inv := fun v ↦ by simp [Matrix.mulVec_mulVec]
      right_inv := fun v ↦ by simp [Matrix.mulVec_mulVec]
      map_mul' := fun u v ↦ by simp [Matrix.mulVec_add] }
  map_one' := by ext v; simp
  map_mul' U V := by ext v; simp [Matrix.mulVec_mulVec]

theorem glMulAut_def (ι R : Type*) [Fintype ι] [DecidableEq ι] [CommRing R]
    (U : Matrix.GeneralLinearGroup ι R) (v : Multiplicative (ι → R)) :
    glMulAut ι R U v = Multiplicative.ofAdd (U.1.mulVec (Multiplicative.toAdd v)) := by rfl
@[simp, grind =]
theorem glMulAut_ofAdd {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (U : Matrix.GeneralLinearGroup ι R) (v : ι → R) :
    glMulAut ι R U (Multiplicative.ofAdd v) = Multiplicative.ofAdd (U.1.mulVec v) := by rfl
@[simp, grind =]
theorem toAdd_glMulAut_apply {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (U : Matrix.GeneralLinearGroup ι R) (v : Multiplicative (ι → R)) :
    Multiplicative.toAdd (glMulAut ι R U v) = U.1.mulVec (Multiplicative.toAdd v) := by rfl

/-- Specialization of `glMulAut` to `Fin n` over `ℝ`, modeling `Aff(ℝⁿ)` as a semidirect product. -/
abbrev affineMulAut (n : ℕ) :
    Matrix.GeneralLinearGroup (Fin n) ℝ →* MulAut (Multiplicative (Fin n → ℝ)) :=
  glMulAut (Fin n) ℝ

/-- Left affine action `(b, A) • x = A *ᵥ x + b` of `Aff(ℝ^ι)` on `ι → ℝ`. -/
instance instMulActionAffineSemidirect {ι : Type*} [Fintype ι] [DecidableEq ι] :
    MulAction (Multiplicative (ι → ℝ) ⋊[glMulAut ι ℝ] Matrix.GeneralLinearGroup ι ℝ) (ι → ℝ) where
  smul g x := g.right.1.mulVec x + Multiplicative.toAdd g.left
  one_smul x := by
    change (1 : Matrix.GeneralLinearGroup ι ℝ).1.mulVec x +
      Multiplicative.toAdd (1 : Multiplicative (ι → ℝ)) = x; simp
  mul_smul g' g x := by
    change (g'.right * g.right).1.mulVec x +
        Multiplicative.toAdd (g'.left * glMulAut ι ℝ g'.right g.left) =
      g'.right.1.mulVec (g.right.1.mulVec x + Multiplicative.toAdd g.left) +
        Multiplicative.toAdd g'.left
    simp only [Units.val_mul, toAdd_mul, toAdd_glMulAut_apply, Matrix.mulVec_add,
      Matrix.mulVec_mulVec]; abel

/-- Evaluates the affine semidirect product action `(b, A) • x = A *ᵥ x + b` on `ι → ℝ`. -/
@[grind =]
theorem affineSemidirect_smul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → ℝ) (A : Matrix.GeneralLinearGroup ι ℝ) (x : ι → ℝ) :
    (⟨Multiplicative.ofAdd b, A⟩ :
      Multiplicative (ι → ℝ) ⋊[glMulAut ι ℝ] Matrix.GeneralLinearGroup ι ℝ) • x =
      A.1.mulVec x + b := by rfl

/-- Semidirect product multiplication `(b', A') * (b, A) = (b' + A' *ᵥ b, A' * A)` in `Aff(ℝⁿ)`. -/
theorem affineSemidirect_mul {n : ℕ} (b' b : Fin n → ℝ)
    (A' A : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    (⟨Multiplicative.ofAdd b', A'⟩ :
        Multiplicative (Fin n → ℝ) ⋊[affineMulAut n] Matrix.GeneralLinearGroup (Fin n) ℝ) *
      ⟨Multiplicative.ofAdd b, A⟩ =
      ⟨Multiplicative.ofAdd (b' + A'.1.mulVec b), A' * A⟩ := SemidirectProduct.ext rfl rfl

/-- Compatibility `(b', A') • ((b, A) • x) = ((b', A') * (b, A)) • x` in `Aff(ℝⁿ)`. -/
theorem affineSemidirect_mul_smul {n : ℕ} (b' b : Fin n → ℝ)
    (A' A : Matrix.GeneralLinearGroup (Fin n) ℝ) (x : Fin n → ℝ) :
    (⟨Multiplicative.ofAdd b', A'⟩ :
        Multiplicative (Fin n → ℝ) ⋊[affineMulAut n] Matrix.GeneralLinearGroup (Fin n) ℝ) •
      ((⟨Multiplicative.ofAdd b, A⟩ :
        Multiplicative (Fin n → ℝ) ⋊[affineMulAut n] Matrix.GeneralLinearGroup (Fin n) ℝ) • x) =
      ((⟨Multiplicative.ofAdd b', A'⟩ :
        Multiplicative (Fin n → ℝ) ⋊[affineMulAut n] Matrix.GeneralLinearGroup (Fin n) ℝ) *
        ⟨Multiplicative.ofAdd b, A⟩) • x := (mul_smul _ _ x).symm

/-- Parameterized map `g ↦ (b g, A g)` from `G` into the affine semidirect product on `ι → ℝ`. -/
def affineParamMap {G ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : G → ι → ℝ) (A : G → Matrix.GeneralLinearGroup ι ℝ) (g : G) :
    Multiplicative (ι → ℝ) ⋊[glMulAut ι ℝ] Matrix.GeneralLinearGroup ι ℝ :=
  ⟨Multiplicative.ofAdd (b g), A g⟩
theorem affineParamMap_def {G ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : G → ι → ℝ) (A : G → Matrix.GeneralLinearGroup ι ℝ) (g : G) :
    affineParamMap b A g = ⟨Multiplicative.ofAdd (b g), A g⟩ := by rfl
@[simp, grind =]
theorem affineParamMap_left {G ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : G → ι → ℝ) (A : G → Matrix.GeneralLinearGroup ι ℝ) (g : G) :
    (affineParamMap b A g).left = Multiplicative.ofAdd (b g) := by rfl
@[simp, grind =]
theorem affineParamMap_right {G ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : G → ι → ℝ) (A : G → Matrix.GeneralLinearGroup ι ℝ) (g : G) :
    (affineParamMap b A g).right = A g := by rfl

/-- For any group `G`, `g ↦ (b g, A g)` preserves `1` and `*` iff `A` preserves `1` and `*` and
`b` satisfies `b (g * h) = (A g).1.mulVec (b h) + b g`. -/
theorem affineParamMap_respects_one_mul_iff {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
    (b : G → ι → ℝ) (A : G → Matrix.GeneralLinearGroup ι ℝ) :
    (affineParamMap b A 1 = 1 ∧
        ∀ g h : G, affineParamMap b A (g * h) = affineParamMap b A g * affineParamMap b A h) ↔
      (A 1 = 1 ∧ ∀ g h : G, A (g * h) = A g * A h) ∧
        ∀ g h : G, b (g * h) = (A g).1.mulVec (b h) + b g := by
  constructor
  · rintro ⟨hone, hmul⟩
    refine ⟨⟨congrArg SemidirectProduct.right hone,
        fun g h ↦ congrArg SemidirectProduct.right (hmul g h)⟩, fun g h ↦ ?_⟩
    simpa [affineParamMap, add_comm] using
      congrArg (Multiplicative.toAdd ∘ SemidirectProduct.left) (hmul g h)
  · rintro ⟨⟨hA1, hAmul⟩, hbcocycle⟩
    have hb1 : b 1 = 0 := by
      have h11 := hbcocycle 1 1; rw [mul_one, hA1, Units.val_one, Matrix.one_mulVec] at h11
      exact left_eq_add.mp h11
    refine ⟨SemidirectProduct.ext (by simp [affineParamMap, hb1]) hA1, fun g h ↦ ?_⟩
    exact SemidirectProduct.ext (by simp [affineParamMap, hbcocycle g h, add_comm]) (hAmul g h)

/-- Bundled group homomorphism `G →* Aff(ℝ^ι)` from a representation `A` and 1-cocycle `b`. -/
def affineHomOfCocycle {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
    (A : G →* Matrix.GeneralLinearGroup ι ℝ) (b : G → ι → ℝ)
    (hb : ∀ g h : G, b (g * h) = (A g).1.mulVec (b h) + b g) :
    G →* Multiplicative (ι → ℝ) ⋊[glMulAut ι ℝ] Matrix.GeneralLinearGroup ι ℝ where
  toFun := affineParamMap b A
  map_one' := ((affineParamMap_respects_one_mul_iff b A).2 ⟨⟨A.map_one, A.map_mul⟩, hb⟩).1
  map_mul' := ((affineParamMap_respects_one_mul_iff b A).2 ⟨⟨A.map_one, A.map_mul⟩, hb⟩).2
theorem affineHomOfCocycle_def {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
    (A : G →* Matrix.GeneralLinearGroup ι ℝ) (b : G → ι → ℝ)
    (hb : ∀ g h : G, b (g * h) = (A g).1.mulVec (b h) + b g) (g : G) :
    affineHomOfCocycle A b hb g = ⟨Multiplicative.ofAdd (b g), A g⟩ := by rfl
@[simp, grind =]
theorem affineHomOfCocycle_smul {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
    (A : G →* Matrix.GeneralLinearGroup ι ℝ) (b : G → ι → ℝ)
    (hb : ∀ g h : G, b (g * h) = (A g).1.mulVec (b h) + b g) (g : G) (x : ι → ℝ) :
    affineHomOfCocycle A b hb g • x = (A g).1.mulVec x + b g := by rfl

/-- If `b : G → (ι → ℝ)` satisfies `b (g * h) = A(g) b(h) + b(g)` and its image spans `ι → ℝ`
over `ℝ`, then `b` is additive (`b (g * h) = b g + b h`) iff `∀ g, A g = 1`. -/
theorem cocycle_map_mul_eq_add_iff_forall_eq_one {G ι : Type*} [Group G] [Fintype ι]
    [DecidableEq ι] {A : G → Matrix.GeneralLinearGroup ι ℝ} {b : G → ι → ℝ}
    (hb : ∀ g h : G, b (g * h) = (A g).1.mulVec (b h) + b g)
    (hspan : Submodule.span ℝ (Set.range b) = ⊤) :
    (∀ g h : G, b (g * h) = b g + b h) ↔ ∀ g : G, A g = 1 := by
  constructor
  · intro hadd g
    have hle : Submodule.span ℝ (Set.range b) ≤
        LinearMap.eqLocus (Matrix.mulVecLin (A g).1) LinearMap.id := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨h, rfl⟩
      exact add_right_cancel (by rw [← hb g h, hadd g h, add_comm] :
        (A g).1.mulVec (b h) + b g = b h + b g)
    rw [hspan, top_le_iff] at hle
    apply Matrix.GeneralLinearGroup.ext; intro i j
    have hv : (A g).1.mulVec (Pi.single j 1 : ι → ℝ) = (Pi.single j 1 : ι → ℝ) :=
      SetLike.ext_iff.1 hle (Pi.single j 1) |>.2 trivial
    have hij : (A g).1 i j = (Pi.single j 1 : ι → ℝ) i := by simpa using congr_fun hv i
    rw [hij]; by_cases h : i = j <;> simp [h]
  · intro hA g h
    rw [hb g h, hA g, Units.val_one, Matrix.one_mulVec, add_comm]

/-- Without a spanning hypothesis on `b`, the zero map `b = 0` satisfies both the 1-cocycle law
and additivity for a non-trivial homomorphism `G →* GL(Fin 1, ℝ)`. -/
theorem exists_cocycle_additive_ne_one :
    ∃ (A : Matrix.GeneralLinearGroup (Fin 1) ℝ →* Matrix.GeneralLinearGroup (Fin 1) ℝ)
      (b : Matrix.GeneralLinearGroup (Fin 1) ℝ → Fin 1 → ℝ),
      (∀ g h, b (g * h) = (A g).1.mulVec (b h) + b g) ∧
      (∀ g h, b (g * h) = b g + b h) ∧
      ∃ g, A g ≠ 1 := by
  refine ⟨MonoidHom.id _, 0, fun _ _ ↦ by simp, fun _ _ ↦ by simp,
    ⟨-1, -1, by simp, by simp⟩, fun h ↦ ?_⟩
  have h00 : (-1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 :=
    congrArg (fun M : Matrix.GeneralLinearGroup (Fin 1) ℝ ↦ M.1 0 0) h
  norm_num at h00
end AffineGroup

section KleinLatticeGroup
variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]

/-- Semidirect product twisting map `Multiplicative (ι₂ → ℤ) →* MulAut (Multiplicative (ι₁ → ℤ))`
induced by `φ : Multiplicative (ι₂ → ℤ) →* GL(ι₁, ℤ)`. -/
def kleinLatticeMulAut (φ : Multiplicative (ι₂ → ℤ) →* Matrix.GeneralLinearGroup ι₁ ℤ) :
    Multiplicative (ι₂ → ℤ) →* MulAut (Multiplicative (ι₁ → ℤ)) := (glMulAut ι₁ ℤ).comp φ
theorem kleinLatticeMulAut_def (φ : Multiplicative (ι₂ → ℤ) →* Matrix.GeneralLinearGroup ι₁ ℤ)
    (z : Multiplicative (ι₂ → ℤ)) : kleinLatticeMulAut φ z = glMulAut ι₁ ℤ (φ z) := by rfl
/-- Semidirect product multiplication `(λ', ζ') * (λ, ζ) = (φ(ζ') λ + λ', ζ + ζ')`. -/
@[grind =]
theorem kleinLattice_mul (φ : Multiplicative (ι₂ → ℤ) →* Matrix.GeneralLinearGroup ι₁ ℤ)
    (l' l : ι₁ → ℤ) (z' z : ι₂ → ℤ) :
    (⟨Multiplicative.ofAdd l', Multiplicative.ofAdd z'⟩ :
        Multiplicative (ι₁ → ℤ) ⋊[kleinLatticeMulAut φ] Multiplicative (ι₂ → ℤ)) *
      ⟨Multiplicative.ofAdd l, Multiplicative.ofAdd z⟩ =
      ⟨Multiplicative.ofAdd ((φ (Multiplicative.ofAdd z')).1.mulVec l + l'),
        Multiplicative.ofAdd (z + z')⟩ := by
  refine SemidirectProduct.ext ?_ ?_
  · rw [SemidirectProduct.mul_left, kleinLatticeMulAut_def, glMulAut_ofAdd, ← ofAdd_add, add_comm]
  · rw [SemidirectProduct.mul_right, ← ofAdd_add, add_comm]

/-- Standard coordinate embedding `b(λ, ζ) = (λ, ζ)` of `ℤ^{ι₁} ⋊_φ ℤ^{ι₂}` into `ι₁ ⊕ ι₂ → ℝ`. -/
def kleinTranslation {φ : Multiplicative (ι₂ → ℤ) →* Matrix.GeneralLinearGroup ι₁ ℤ}
    (g : Multiplicative (ι₁ → ℤ) ⋊[kleinLatticeMulAut φ] Multiplicative (ι₂ → ℤ)) :
    ι₁ ⊕ ι₂ → ℝ :=
  Sum.elim (Int.cast ∘ Multiplicative.toAdd g.left) (Int.cast ∘ Multiplicative.toAdd g.right)
theorem kleinTranslation_def {φ : Multiplicative (ι₂ → ℤ) →* Matrix.GeneralLinearGroup ι₁ ℤ}
    (g : Multiplicative (ι₁ → ℤ) ⋊[kleinLatticeMulAut φ] Multiplicative (ι₂ → ℤ)) :
    kleinTranslation g = Sum.elim (Int.cast ∘ Multiplicative.toAdd g.left)
      (Int.cast ∘ Multiplicative.toAdd g.right) := by rfl
/-- Evaluates `kleinTranslation` on an explicit semidirect pair `(λ, ζ)`. -/
@[grind =]
theorem kleinTranslation_mk (φ : Multiplicative (ι₂ → ℤ) →* Matrix.GeneralLinearGroup ι₁ ℤ)
    (l : ι₁ → ℤ) (z : ι₂ → ℤ) :
    kleinTranslation (φ := φ) ⟨Multiplicative.ofAdd l, Multiplicative.ofAdd z⟩ =
      Sum.elim (Int.cast ∘ l) (Int.cast ∘ z) := by rfl

private lemma exists_kleinTranslation_eq_single
    (φ : Multiplicative (ι₂ → ℤ) →* Matrix.GeneralLinearGroup ι₁ ℤ) (s : ι₁ ⊕ ι₂) :
    ∃ g : Multiplicative (ι₁ → ℤ) ⋊[kleinLatticeMulAut φ] Multiplicative (ι₂ → ℤ),
      kleinTranslation g = (by classical exact (Pi.single s 1 : ι₁ ⊕ ι₂ → ℝ)) := by
  classical
  cases s with
  | inl i =>
    refine ⟨⟨Multiplicative.ofAdd (Pi.single i 1), 1⟩, ?_⟩; ext r; rcases r with i' | j'
    · by_cases h : i' = i <;> simp [kleinTranslation, h]
    · simp [kleinTranslation]
  | inr j =>
    refine ⟨⟨1, Multiplicative.ofAdd (Pi.single j 1)⟩, ?_⟩; ext r; rcases r with i' | j'
    · simp [kleinTranslation]
    · by_cases h : j' = j <;> simp [kleinTranslation, h]

/-- The image of `kleinTranslation` spans `(ι₁ ⊕ ι₂) → ℝ` over `ℝ`. -/
theorem span_range_kleinTranslation [Finite ι₂]
    (φ : Multiplicative (ι₂ → ℤ) →* Matrix.GeneralLinearGroup ι₁ ℤ) :
    Submodule.span ℝ (Set.range (kleinTranslation (φ := φ))) = ⊤ := by
  classical
  cases nonempty_fintype ι₂; rw [eq_top_iff]; intro v _
  have hv : v = ∑ s : ι₁ ⊕ ι₂, v s • (Pi.single s 1 : ι₁ ⊕ ι₂ → ℝ) := by
    ext s; simp [Pi.single_apply]
  rw [hv]
  exact Submodule.sum_mem _ fun s _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (exists_kleinTranslation_eq_single φ s))

section WithSecondFintype
variable [Fintype ι₂] [DecidableEq ι₂]

private def blockDiagInlGL {R : Type*} [CommRing R] :
    Matrix.GeneralLinearGroup ι₁ R →* Matrix.GeneralLinearGroup (ι₁ ⊕ ι₂) R where
  toFun U :=
    { val := Matrix.fromBlocks U.1 0 0 1
      inv := Matrix.fromBlocks (U⁻¹).1 0 0 1
      val_inv := by simp [Matrix.fromBlocks_multiply]
      inv_val := by simp [Matrix.fromBlocks_multiply] }
  map_one' := by
    apply Matrix.GeneralLinearGroup.ext; intro r s
    rcases r with i | j <;> rcases s with i' | j'
    · by_cases h : i = i' <;> simp [h]
    · simp
    · simp
    · by_cases h : j = j' <;> simp [h]
  map_mul' U V := by
    apply Matrix.GeneralLinearGroup.ext; intro r s; simp [Matrix.fromBlocks_multiply]

/-- Canonical block-diagonal linear representation `(λ, ζ) ↦ fromBlocks (φ(ζ)) 0 0 1` of the
generalised Klein bottle deck group `ℤ^{ι₁} ⋊_φ ℤ^{ι₂}` in `GL(ι₁ ⊕ ι₂, ℝ)`. -/
def kleinLinearHom (φ : Multiplicative (ι₂ → ℤ) →* Matrix.GeneralLinearGroup ι₁ ℤ) :
    (Multiplicative (ι₁ → ℤ) ⋊[kleinLatticeMulAut φ] Multiplicative (ι₂ → ℤ)) →*
      Matrix.GeneralLinearGroup (ι₁ ⊕ ι₂) ℝ :=
  ((blockDiagInlGL.comp (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ))).comp φ).comp
    SemidirectProduct.rightHom
theorem kleinLinearHom_def (φ : Multiplicative (ι₂ → ℤ) →* Matrix.GeneralLinearGroup ι₁ ℤ)
    (g : Multiplicative (ι₁ → ℤ) ⋊[kleinLatticeMulAut φ] Multiplicative (ι₂ → ℤ)) :
    (kleinLinearHom φ g).1 = Matrix.fromBlocks ((φ g.right).1.map Int.cast) 0 0 1 := by
  ext r s; rcases r with i | j <;> rcases s with i' | j' <;> rfl
@[simp, grind =]
theorem val_kleinLinearHom (φ : Multiplicative (ι₂ → ℤ) →* Matrix.GeneralLinearGroup ι₁ ℤ)
    (g : Multiplicative (ι₁ → ℤ) ⋊[kleinLatticeMulAut φ] Multiplicative (ι₂ → ℤ)) :
    (kleinLinearHom φ g : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ) =
      Matrix.fromBlocks ((φ g.right).1.map Int.cast) 0 0 1 := kleinLinearHom_def φ g

/-- `kleinTranslation` satisfies the 1-cocycle law with respect to `kleinLinearHom φ`. -/
theorem kleinTranslation_mul (φ : Multiplicative (ι₂ → ℤ) →* Matrix.GeneralLinearGroup ι₁ ℤ)
    (g' g : Multiplicative (ι₁ → ℤ) ⋊[kleinLatticeMulAut φ] Multiplicative (ι₂ → ℤ)) :
    kleinTranslation (g' * g) =
      (kleinLinearHom φ g').1.mulVec (kleinTranslation g) + kleinTranslation g' := by
  rw [kleinLinearHom_def, kleinTranslation_def g, Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, Matrix.one_mulVec, add_zero, zero_add]
  rw [kleinTranslation_def (g' * g), kleinTranslation_def g']
  ext r; rcases r with i | j
  · simp [kleinLatticeMulAut_def, Matrix.mulVec, dotProduct, add_comm]
  · simp [add_comm]

/-- Uniqueness of the linear part for the generalised Klein bottle deck group: any map
`A : (ℤ^{ι₁} ⋊_φ ℤ^{ι₂}) → GL(ι₁ ⊕ ι₂, ℝ)` compatible with the 1-cocycle `kleinTranslation`
is uniquely `kleinLinearHom φ` (`A₁₁ = φ(ζ')`, `A₁₂ = 0`, `A₂₁ = 0`, `A₂₂ = 1`). -/
theorem kleinLinearHom_unique (φ : Multiplicative (ι₂ → ℤ) →* Matrix.GeneralLinearGroup ι₁ ℤ)
    {A : (Multiplicative (ι₁ → ℤ) ⋊[kleinLatticeMulAut φ] Multiplicative (ι₂ → ℤ)) →
      Matrix.GeneralLinearGroup (ι₁ ⊕ ι₂) ℝ}
    (hA : ∀ g' g, kleinTranslation (g' * g) =
      (A g').1.mulVec (kleinTranslation g) + kleinTranslation g')
    (g' : Multiplicative (ι₁ → ℤ) ⋊[kleinLatticeMulAut φ] Multiplicative (ι₂ → ℤ)) :
    A g' = kleinLinearHom φ g' := by
  have heq : ∀ g, (A g').1.mulVec (kleinTranslation g) =
      (kleinLinearHom φ g').1.mulVec (kleinTranslation g) := fun g ↦
    add_right_cancel ((hA g' g).symm.trans (kleinTranslation_mul φ g' g))
  apply Matrix.GeneralLinearGroup.ext; intro r s
  obtain ⟨g, hg⟩ := exists_kleinTranslation_eq_single φ s
  have hg' : kleinTranslation g = (Pi.single s 1 : ι₁ ⊕ ι₂ → ℝ) := by
    ext t; have ht := congr_fun hg t; by_cases h : t = s <;> simpa [h] using ht
  simpa [hg'] using congr_fun (heq g) r

/-- `kleinLinearHom φ` is the unique homomorphism `(ℤ^{ι₁} ⋊_φ ℤ^{ι₂}) →* GL(ι₁ ⊕ ι₂, ℝ)`
compatible with the standard integer translation cocycle `kleinTranslation`. -/
theorem existsUnique_kleinLinearHom
    (φ : Multiplicative (ι₂ → ℤ) →* Matrix.GeneralLinearGroup ι₁ ℤ) :
    ∃! A : (Multiplicative (ι₁ → ℤ) ⋊[kleinLatticeMulAut φ] Multiplicative (ι₂ → ℤ)) →*
        Matrix.GeneralLinearGroup (ι₁ ⊕ ι₂) ℝ,
      ∀ g' g, kleinTranslation (g' * g) =
        (A g').1.mulVec (kleinTranslation g) + kleinTranslation g' :=
  ⟨kleinLinearHom φ, kleinTranslation_mul φ, fun _ hA ↦
    MonoidHom.ext (kleinLinearHom_unique φ hA)⟩

/-- Explicit affine action `(λ, ζ) • (x, y) = (φ(ζ) x + λ, y + ζ)` of `ℤ^{ι₁} ⋊_φ ℤ^{ι₂}` on
`(ι₁ ⊕ ι₂) → ℝ`. -/
@[grind =]
theorem kleinAffineHom_smul_sumElim
    (φ : Multiplicative (ι₂ → ℤ) →* Matrix.GeneralLinearGroup ι₁ ℤ)
    (l : ι₁ → ℤ) (z : ι₂ → ℤ) (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    affineHomOfCocycle (kleinLinearHom φ) kleinTranslation (kleinTranslation_mul φ)
        ⟨Multiplicative.ofAdd l, Multiplicative.ofAdd z⟩ • Sum.elim x y =
      Sum.elim (((φ (Multiplicative.ofAdd z)).1.map Int.cast).mulVec x + (Int.cast ∘ l))
        (y + (Int.cast ∘ z)) := by
  rw [affineHomOfCocycle_smul, kleinLinearHom_def, kleinTranslation_mk, Matrix.fromBlocks_mulVec]
  ext r; rcases r with i | j <;> simp

end WithSecondFintype

end KleinLatticeGroup

/-! ### Section 2: General Equivariant Averaging Operator -/

section SymmetryOperator

/-- Linear-equivalence representation `G →* ((ι → ℂ) ≃ₗ[ℂ] (ι → ℂ))` from `ρ : G →* GL(ι, ℂ)`. -/
def matrixLinearRep {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.GeneralLinearGroup ι ℂ) : G →* ((ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)) :=
  (Matrix.GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ (ι → ℂ))).toMonoidHom.comp ρ
theorem matrixLinearRep_def {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.GeneralLinearGroup ι ℂ) (g : G) (v : ι → ℂ) :
    matrixLinearRep ρ g v = (ρ g).1.mulVec v := by rfl
@[simp, grind =]
theorem matrixLinearRep_apply {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.GeneralLinearGroup ι ℂ) (g : G) (v : ι → ℂ) :
    matrixLinearRep ρ g v = (ρ g).1.mulVec v := by rfl

/-- Linear-equivalence representation on `EuclideanSpace ℂ ι` from `ρ : G →* GL(ι, ℂ)`. -/
def matrixEuclideanRep {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.GeneralLinearGroup ι ℂ) :
    G →* (EuclideanSpace ℂ ι ≃ₗ[ℂ] EuclideanSpace ℂ ι) :=
  ((LinearMap.GeneralLinearGroup.congrLinearEquiv
      (EuclideanSpace.equiv ι ℂ).symm.toLinearEquiv).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ (EuclideanSpace ℂ ι))).toMonoidHom.comp
    (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp ρ)
theorem matrixEuclideanRep_def {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.GeneralLinearGroup ι ℂ) (g : G) (v : EuclideanSpace ℂ ι) :
    (matrixEuclideanRep ρ g v).ofLp = (ρ g).1.mulVec v.ofLp := by rfl
@[simp, grind =]
theorem ofLp_matrixEuclideanRep_apply {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.GeneralLinearGroup ι ℂ) (g : G) (v : EuclideanSpace ℂ ι) :
    (matrixEuclideanRep ρ g v).ofLp = (ρ g).1.mulVec v.ofLp := by rfl

/-- Forgetful homomorphism promoting `G →* (E ≃L[ℂ] E)` to `G →* (E ≃ₗ[ℂ] E)`. -/
def continuousRepToLinearRep {G E : Type*} [Group G] [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (χ : G →* (E ≃L[ℂ] E)) : G →* (E ≃ₗ[ℂ] E) where
  toFun g := (χ g).toLinearEquiv
  map_one' := by ext v; exact congr_arg (fun e : E ≃L[ℂ] E ↦ e v) χ.map_one
  map_mul' g h := by ext v; exact congr_arg (fun e : E ≃L[ℂ] E ↦ e v) (χ.map_mul g h)
@[simp, grind =]
theorem continuousRepToLinearRep_apply {G E : Type*} [Group G] [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] (χ : G →* (E ≃L[ℂ] E)) (g : G) (v : E) :
    continuousRepToLinearRep χ g v = χ g v := by rfl

private def finiteDimRepToContinuousRep {G E : Type*} [Group G] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] (χ : G →* (E ≃ₗ[ℂ] E)) : G →* (E ≃L[ℂ] E) where
  toFun g := (χ g).toContinuousLinearEquiv
  map_one' := by ext v; exact congr_arg (fun e : E ≃ₗ[ℂ] E ↦ e v) χ.map_one
  map_mul' g₁ g₂ := by ext v; exact congr_arg (fun e : E ≃ₗ[ℂ] E ↦ e v) (χ.map_mul g₁ g₂)
private lemma continuousRepToLinearRep_finiteDim {G E : Type*} [Group G] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] (χ : G →* (E ≃ₗ[ℂ] E)) :
    continuousRepToLinearRep (finiteDimRepToContinuousRep χ) = χ := by ext g v; rfl

variable {G X E : Type*} [Group G] [Fintype G] [MulAction G X] [AddCommGroup E] [Module ℂ E]

/-- Equivariant symmetry defect operator
`(𝓛 f)(x) = f x - (|G| : ℂ)⁻¹ • ∑ g : G, χ g⁻¹ (f (g • x))`, whose kernel consists of the
`χ`-equivariant maps. -/
def symmetryOp (χ : G →* (E ≃ₗ[ℂ] E)) : (X → E) →ₗ[ℂ] (X → E) where
  toFun f x := f x - (Fintype.card G : ℂ)⁻¹ • ∑ g : G, χ g⁻¹ (f (g • x))
  map_add' f₁ f₂ := by ext x; simp [Finset.sum_add_distrib, smul_add, sub_add_sub_comm]
  map_smul' c f := by ext x; simp [Finset.smul_sum, smul_sub, smul_comm (Fintype.card G : ℂ)⁻¹ c]
theorem symmetryOp_def (χ : G →* (E ≃ₗ[ℂ] E)) (f : X → E) (x : X) :
    symmetryOp χ f x = f x - (Fintype.card G : ℂ)⁻¹ • ∑ g : G, χ g⁻¹ (f (g • x)) := by rfl
@[simp, grind =]
theorem symmetryOp_apply (χ : G →* (E ≃ₗ[ℂ] E)) (f : X → E) (x : X) :
    symmetryOp χ f x = f x - (Fintype.card G : ℂ)⁻¹ • ∑ g : G, χ g⁻¹ (f (g • x)) := by rfl
/-- Evaluates `symmetryOp` for the trivial scalar representation `χ = 1`. -/
@[grind =] theorem symmetryOp_one_apply (f : X → E) (x : X) :
    symmetryOp (1 : G →* (E ≃ₗ[ℂ] E)) f x =
      f x - (Fintype.card G : ℂ)⁻¹ • ∑ g : G, f (g • x) := by simp
private lemma avgTerm_equivariant (χ : G →* (E ≃ₗ[ℂ] E)) (f : X → E) (h : G) (x : X) :
    (Fintype.card G : ℂ)⁻¹ • (∑ g : G, χ g⁻¹ (f (g • (h • x)))) =
      χ h ((Fintype.card G : ℂ)⁻¹ • ∑ g : G, χ g⁻¹ (f (g • x))) := by
  rw [map_smul, map_sum]; congr 1
  refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g ↦ ?_
  have hmul : χ g⁻¹ = χ h * χ (g * h)⁻¹ := by rw [← map_mul]; simp
  rw [← mul_smul, hmul]; rfl
/-- Kernel characterization of `χ`-equivariant functions:
`f ∈ ker (symmetryOp χ)` iff `∀ g x, f (g • x) = χ g (f x)`. -/
theorem mem_ker_symmetryOp_iff (χ : G →* (E ≃ₗ[ℂ] E)) (f : X → E) :
    f ∈ LinearMap.ker (symmetryOp (X := X) χ) ↔ ∀ (g : G) (x : X), f (g • x) = χ g (f x) := by
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  constructor
  · intro hf h x
    have hx : ∀ y : X, f y = (Fintype.card G : ℂ)⁻¹ • ∑ g : G, χ g⁻¹ (f (g • y)) := fun y ↦
      sub_eq_zero.mp (congr_fun (LinearMap.mem_ker.mp hf) y)
    rw [hx (h • x), avgTerm_equivariant, ← hx x]
  · intro heq
    rw [LinearMap.mem_ker]; ext x; rw [Pi.zero_apply, symmetryOp_def]
    have hsum : (∑ g : G, χ g⁻¹ (f (g • x))) = (Fintype.card G : ℂ) • f x := by
      have hterm : ∀ g : G, χ g⁻¹ (f (g • x)) = f x := fun g ↦ by simp [heq g x]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
    rw [hsum, inv_smul_smul₀ hcard, sub_self]
/-- Trivial-representation specialization of `mem_ker_symmetryOp_iff`. -/
theorem mem_ker_symmetryOp_one_iff (f : X → E) :
    f ∈ LinearMap.ker (symmetryOp (X := X) (1 : G →* (E ≃ₗ[ℂ] E))) ↔
      ∀ (g : G) (x : X), f (g • x) = f x := by
  simpa using mem_ker_symmetryOp_iff (1 : G →* (E ≃ₗ[ℂ] E)) f
/-- `symmetryOp χ` is an idempotent projection operator (`𝓛 (𝓛 f) = 𝓛 f`). -/
theorem symmetryOp_idem (χ : G →* (E ≃ₗ[ℂ] E)) (f : X → E) :
    symmetryOp χ (symmetryOp χ f) = symmetryOp χ f := by
  let avg : X → E := fun x ↦ (Fintype.card G : ℂ)⁻¹ • ∑ g : G, χ g⁻¹ (f (g • x))
  have havg : avg ∈ LinearMap.ker (symmetryOp (X := X) χ) :=
    (mem_ker_symmetryOp_iff χ avg).2 fun h x ↦ avgTerm_equivariant χ f h x
  have hf_sub : symmetryOp χ f = f - avg := funext fun x ↦ symmetryOp_apply χ f x
  nth_rw 1 [hf_sub]; rw [map_sub, LinearMap.mem_ker.mp havg, sub_zero]

@[simp]
theorem symmetryOp_comp_self (χ : G →* (E ≃ₗ[ℂ] E)) :
    (symmetryOp (X := X) χ).comp (symmetryOp χ) = symmetryOp χ := LinearMap.ext (symmetryOp_idem χ)
end SymmetryOperator

/-! ### Section 3: Action-Groupoid / Cellular-Sheaf Graph Laplacian -/

section GroupoidLaplacian
variable {G X : Type*} [Group G] [MulAction G X]

section ModuleCoboundary
variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- Action-groupoid / cellular-sheaf coboundary operator `d` sending `f : X → E` to
`(x, g) ↦ χ g⁻¹ (f (g • x)) - f x`. -/
def groupoidCoboundary (χ : G →* (E ≃ₗ[ℂ] E)) : (X → E) →ₗ[ℂ] (X × G → E) where
  toFun f p := χ p.2⁻¹ (f (p.2 • p.1)) - f p.1
  map_add' f₁ f₂ := by ext p; simp [sub_add_sub_comm]
  map_smul' c f := by ext p; simp [smul_sub]
theorem groupoidCoboundary_def (χ : G →* (E ≃ₗ[ℂ] E)) (f : X → E) (p : X × G) :
    groupoidCoboundary χ f p = χ p.2⁻¹ (f (p.2 • p.1)) - f p.1 := by rfl
@[simp, grind =]
theorem groupoidCoboundary_apply (χ : G →* (E ≃ₗ[ℂ] E)) (f : X → E) (x : X) (g : G) :
    groupoidCoboundary χ f (x, g) = χ g⁻¹ (f (g • x)) - f x := by rfl
/-- Evaluates `groupoidCoboundary` for the trivial scalar representation `χ = 1`. -/
@[grind =]
theorem groupoidCoboundary_one_apply (f : X → E) (x : X) (g : G) :
    groupoidCoboundary (1 : G →* (E ≃ₗ[ℂ] E)) f (x, g) = f (g • x) - f x := by simp

/-- A vertex function lies in `ker (groupoidCoboundary χ)` iff it is `χ`-equivariant. -/
theorem groupoidCoboundary_eq_zero_iff (χ : G →* (E ≃ₗ[ℂ] E)) (f : X → E) :
    groupoidCoboundary χ f = 0 ↔ ∀ (g : G) (x : X), f (g • x) = χ g (f x) := by
  constructor
  · intro h g x
    have hxg : χ g⁻¹ (f (g • x)) = f x := sub_eq_zero.mp (by simpa using congr_fun h (x, g))
    rw [← hxg]; simp
  · intro h; ext ⟨x, g⟩; simp [h g x]

/-- For trivial `χ = 1`, `groupoidCoboundary 1 f = 0 ↔ ∀ g x, f (g • x) = f x`. -/
theorem groupoidCoboundary_one_eq_zero_iff (f : X → E) :
    groupoidCoboundary (1 : G →* (E ≃ₗ[ℂ] E)) f = 0 ↔ ∀ (g : G) (x : X), f (g • x) = f x := by
  simpa using groupoidCoboundary_eq_zero_iff (1 : G →* (E ≃ₗ[ℂ] E)) f

/-- For a finite group `G`, `groupoidCoboundary χ f = 0 ↔ f ∈ ker (symmetryOp χ)`. -/
theorem groupoidCoboundary_eq_zero_iff_mem_ker_symmetryOp [Fintype G]
    (χ : G →* (E ≃ₗ[ℂ] E)) (f : X → E) :
    groupoidCoboundary χ f = 0 ↔ f ∈ LinearMap.ker (symmetryOp (X := X) χ) :=
  (groupoidCoboundary_eq_zero_iff χ f).trans (mem_ker_symmetryOp_iff χ f).symm
end ModuleCoboundary

/-- Formal adjoint / cellular-sheaf Laplacian identity: on a finite `G`-set `X`, when every `χ g`
preserves the `ℂ`-inner product on `E`,
`∑ p, ⟪d f p, d u p⟫_ℂ = (2 * |G|) * ∑ x, ⟪symmetryOp χ f x, u x⟫_ℂ`. -/
theorem sum_inner_groupoidCoboundary_eq [Fintype G] [Fintype X]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (χ : G →* (E ≃ₗ[ℂ] E))
    (hχ : ∀ (g : G) (v w : E), inner ℂ (χ g v) (χ g w) = inner ℂ v w) (f u : X → E) :
    ∑ p : X × G, inner ℂ (groupoidCoboundary χ f p) (groupoidCoboundary χ u p) =
      (2 * Fintype.card G : ℂ) * ∑ x : X, inner ℂ (symmetryOp χ f x) (u x) := by
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Fintype.sum_prod_type]
  have hexpand : ∀ x : X, ∀ g : G,
      inner ℂ (groupoidCoboundary χ f (x, g)) (groupoidCoboundary χ u (x, g)) =
        inner ℂ (f (g • x)) (u (g • x)) - inner ℂ (χ g⁻¹ (f (g • x))) (u x) -
          inner ℂ (f x) (χ g⁻¹ (u (g • x))) + inner ℂ (f x) (u x) := fun x g ↦ by
    simp only [groupoidCoboundary_apply, inner_sub_left, inner_sub_right, hχ g⁻¹]; ring
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hterm1 : (∑ x : X, ∑ g : G, inner ℂ (f (g • x)) (u (g • x))) =
      (Fintype.card G : ℂ) * ∑ x : X, inner ℂ (f x) (u x) := by
    rw [Finset.sum_comm]
    have hperm : ∀ g : G, (∑ x : X, inner ℂ (f (g • x)) (u (g • x))) =
        ∑ y : X, inner ℂ (f y) (u y) := fun g ↦
      Fintype.sum_equiv (MulAction.toPerm g) _ _ fun _ ↦ rfl
    simp_rw [hperm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hterm4 : (∑ x : X, ∑ _g : G, inner ℂ (f x) (u x)) =
      (Fintype.card G : ℂ) * ∑ x : X, inner ℂ (f x) (u x) := by
    simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hterm3 : (∑ x : X, ∑ g : G, inner ℂ (f x) (χ g⁻¹ (u (g • x)))) =
      ∑ x : X, ∑ g : G, inner ℂ (χ g⁻¹ (f (g • x))) (u x) := by
    rw [Finset.sum_comm]
    calc
      (∑ g : G, ∑ x : X, inner ℂ (f x) (χ g⁻¹ (u (g • x)))) =
          ∑ g : G, ∑ x : X, inner ℂ (χ g (f x)) (u (g • x)) := by
        refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← hχ g (f x) (χ g⁻¹ (u (g • x)))]; simp
      _ = ∑ g : G, ∑ y : X, inner ℂ (χ g (f (g⁻¹ • y))) (u y) :=
        Finset.sum_congr rfl fun g _ ↦ Fintype.sum_equiv (MulAction.toPerm g) _ _ fun _ ↦ by simp
      _ = ∑ h : G, ∑ y : X, inner ℂ (χ h⁻¹ (f (h • y))) (u y) :=
        Fintype.sum_equiv (Equiv.inv G) _ _ fun _ ↦ by simp
      _ = ∑ x : X, ∑ g : G, inner ℂ (χ g⁻¹ (f (g • x))) (u x) := Finset.sum_comm
  have hrhs : (2 * Fintype.card G : ℂ) * (∑ x : X, inner ℂ (symmetryOp χ f x) (u x)) =
      2 * ((Fintype.card G : ℂ) * ∑ x : X, inner ℂ (f x) (u x)) -
        2 * ∑ x : X, ∑ g : G, inner ℂ (χ g⁻¹ (f (g • x))) (u x) := by
    have hpt : ∀ x : X, inner ℂ (symmetryOp χ f x) (u x) =
        inner ℂ (f x) (u x) -
          (Fintype.card G : ℂ)⁻¹ * ∑ g : G, inner ℂ (χ g⁻¹ (f (g • x))) (u x) := fun x ↦ by
      rw [symmetryOp_def, inner_sub_left, inner_smul_left, sum_inner]; simp
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [mul_sub, ← mul_assoc (2 * (Fintype.card G : ℂ)) (Fintype.card G : ℂ)⁻¹,
      mul_assoc (2 : ℂ) (Fintype.card G : ℂ) (Fintype.card G : ℂ)⁻¹, mul_inv_cancel₀ hcard,
      mul_one]; ring
  rw [hterm1, hterm3, hterm4, hrhs]; ring

/-- Graph-Laplacian specialization (`χ = 1`) of `sum_inner_groupoidCoboundary_eq`. -/
theorem sum_inner_groupoidCoboundary_one_eq [Fintype G] [Fintype X]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (f u : X → E) :
    ∑ p : X × G, inner ℂ (groupoidCoboundary (1 : G →* (E ≃ₗ[ℂ] E)) f p)
        (groupoidCoboundary (1 : G →* (E ≃ₗ[ℂ] E)) u p) =
      (2 * Fintype.card G : ℂ) *
        ∑ x : X, inner ℂ (symmetryOp (1 : G →* (E ≃ₗ[ℂ] E)) f x) (u x) :=
  sum_inner_groupoidCoboundary_eq 1 (fun _ _ _ ↦ by simp) f u

/-- Bundled continuous linear coboundary operator on `PiLp 2` vertex/edge spaces. -/
def groupoidCoboundaryEuclidean [Fintype G] [Fintype X] {m : ℕ}
    (χ : G →* (EuclideanSpace ℂ (Fin m) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin m))) :
    PiLp 2 (fun _ : X ↦ EuclideanSpace ℂ (Fin m)) →L[ℂ]
      PiLp 2 (fun _ : X × G ↦ EuclideanSpace ℂ (Fin m)) :=
  LinearMap.toContinuousLinearMap
    ((WithLp.linearEquiv 2 ℂ (X × G → EuclideanSpace ℂ (Fin m))).symm.toLinearMap.comp
      ((groupoidCoboundary χ).comp
        (WithLp.linearEquiv 2 ℂ (X → EuclideanSpace ℂ (Fin m))).toLinearMap))
@[simp, grind =]
theorem groupoidCoboundaryEuclidean_apply [Fintype G] [Fintype X] {m : ℕ}
    (χ : G →* (EuclideanSpace ℂ (Fin m) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin m)))
    (f : PiLp 2 (fun _ : X ↦ EuclideanSpace ℂ (Fin m))) (p : X × G) :
    groupoidCoboundaryEuclidean χ f p = groupoidCoboundary χ f.ofLp p := by rfl

/-- Bundled continuous linear symmetry operator on `PiLp 2 (fun _ : X ↦ EuclideanSpace ℂ (Fin m))`.
-/
def symmetryOpEuclidean [Fintype G] [Fintype X] {m : ℕ}
    (χ : G →* (EuclideanSpace ℂ (Fin m) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin m))) :
    PiLp 2 (fun _ : X ↦ EuclideanSpace ℂ (Fin m)) →L[ℂ]
      PiLp 2 (fun _ : X ↦ EuclideanSpace ℂ (Fin m)) :=
  LinearMap.toContinuousLinearMap
    ((WithLp.linearEquiv 2 ℂ (X → EuclideanSpace ℂ (Fin m))).symm.toLinearMap.comp
      ((symmetryOp χ).comp
        (WithLp.linearEquiv 2 ℂ (X → EuclideanSpace ℂ (Fin m))).toLinearMap))
@[simp, grind =]
theorem symmetryOpEuclidean_apply [Fintype G] [Fintype X] {m : ℕ}
    (χ : G →* (EuclideanSpace ℂ (Fin m) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin m)))
    (f : PiLp 2 (fun _ : X ↦ EuclideanSpace ℂ (Fin m))) (x : X) :
    symmetryOpEuclidean χ f x = symmetryOp χ f.ofLp x := by rfl

/-- Operator-level Hilbert-space Laplacian identity `d† ∘ d = (2 |G|) • 𝓛` on
`PiLp 2 (fun _ : X ↦ EuclideanSpace ℂ (Fin m))` when `χ` is unitary. -/
theorem adjoint_comp_groupoidCoboundaryEuclidean [Fintype G] [Fintype X] {m : ℕ}
    (χ : G →* (EuclideanSpace ℂ (Fin m) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin m)))
    (hχ : ∀ (g : G) (v w : EuclideanSpace ℂ (Fin m)), inner ℂ (χ g v) (χ g w) = inner ℂ v w) :
    (groupoidCoboundaryEuclidean (X := X) χ).adjoint.comp (groupoidCoboundaryEuclidean χ) =
      (2 * Fintype.card G : ℂ) • symmetryOpEuclidean χ := by
  ext f : 1; refine ext_inner_right ℂ fun u ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left, smul_apply,
    inner_smul_left]
  have hconj : (starRingEnd ℂ) (2 * (Fintype.card G : ℂ)) = 2 * (Fintype.card G : ℂ) := by
    simp [map_ofNat]
  rw [hconj, PiLp.inner_apply, PiLp.inner_apply]
  exact sum_inner_groupoidCoboundary_eq χ hχ f.ofLp u.ofLp
end GroupoidLaplacian

/-! ### Section 4: Multivariate Torus Fourier Polynomials, Affine Action, and Block Structure -/

section TorusFourierGeneral
variable {d E : Type*} [Fintype d] [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma mFourierCoeff_finset_sum_continuous {ι : Type*} (s : Finset ι)
    (F : ι → UnitAddTorus d → E) (hF : ∀ i ∈ s, Continuous (F i)) (k : d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun z ↦ ∑ i ∈ s, F i z) k =
      ∑ i ∈ s, UnitAddTorus.mFourierCoeff (F i) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  | @insert a s ha ih =>
    have ha_cont : Continuous (F a) := hF a (Finset.mem_insert_self a s)
    have hs_cont : Continuous (fun z ↦ ∑ i ∈ s, F i z) := by
      have : ∀ i ∈ s, Continuous (F i) := fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
      fun_prop
    have hsplit : (fun z ↦ ∑ i ∈ insert a s, F i z) = F a + fun z ↦ ∑ i ∈ s, F i z :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hsplit, UnitAddTorus.mFourierCoeff_add
      (ha_cont.integrable_of_hasCompactSupport (.of_compactSpace _))
      (hs_cont.integrable_of_hasCompactSupport (.of_compactSpace _)),
      ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

/-- Continuous functions on `UnitAddTorus d` valued in a Banach space `E` are uniquely determined
by their multivariate Fourier coefficients `UnitAddTorus.mFourierCoeff`. -/
theorem eq_zero_of_mFourierCoeff_eq_zero [CompleteSpace E] {f : C(UnitAddTorus d, E)}
    (hf : ∀ k : d → ℤ, UnitAddTorus.mFourierCoeff f k = 0) : f = 0 := by
  ext z; by_contra hfz
  obtain ⟨φ, hφz⟩ := SeparatingDual.exists_ne_zero (R := ℂ) hfz
  let g : C(UnitAddTorus d, ℂ) := ⟨fun w ↦ φ (f w), φ.continuous.comp f.continuous⟩
  have hg : UnitAddTorus.mFourierCoeff g = 0 := by
    ext k; simp only [Pi.zero_apply, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    have hsmul : (fun w ↦ UnitAddTorus.mFourier (-k) w • g w) =
        fun w ↦ φ (UnitAddTorus.mFourier (-k) w • f w) := funext fun _ ↦ (map_smul φ _ _).symm
    have hint : Integrable (fun w ↦ UnitAddTorus.mFourier (-k) w • f w) :=
      ((UnitAddTorus.mFourier (-k)).continuous.smul f.continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    rw [hsmul, φ.integral_comp_comm hint, ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      hf k, map_zero]
  have hsum : HasSum (fun _ : d → ℤ ↦ (0 : C(UnitAddTorus d, ℂ))) g := by
    simpa [hg] using UnitAddTorus.hasSum_mFourier_series_of_summable (f := g)
      (by rw [hg]; exact summable_zero)
  exact hφz (congr_arg (· z) (hsum.unique hasSum_zero))

/-- Inverse Fourier transform `𝓕⁻¹` on finitely supported coefficient sequences
`c : (d → ℤ) →₀ E`, mapping `c` to `z ↦ ∑ k ∈ c.support, mFourier k z • c k`. -/
def invFourierFinsupp : ((d → ℤ) →₀ E) →ₗ[ℂ] C(UnitAddTorus d, E) :=
  Finsupp.lsum ℂ fun k : d → ℤ ↦
    { toFun := fun v ↦ ⟨fun z ↦ UnitAddTorus.mFourier k z • v, by fun_prop⟩
      map_add' := fun v₁ v₂ ↦ by ext z; exact smul_add _ _ _
      map_smul' := fun α v ↦ by ext z; exact smul_comm _ α v }
theorem invFourierFinsupp_def (c : (d → ℤ) →₀ E) (z : UnitAddTorus d) :
    invFourierFinsupp c z = ∑ k ∈ c.support, UnitAddTorus.mFourier k z • c k := by
  simp [invFourierFinsupp, Finsupp.lsum, Finsupp.sum, ContinuousMap.sum_apply]
@[simp, grind =]
theorem invFourierFinsupp_apply (c : (d → ℤ) →₀ E) (z : UnitAddTorus d) :
    invFourierFinsupp c z = ∑ k ∈ c.support, UnitAddTorus.mFourier k z • c k :=
  invFourierFinsupp_def c z
/-- Evaluates `invFourierFinsupp` on a single-mode Fourier sequence at `z`. -/
@[grind =]
theorem invFourierFinsupp_single (k : d → ℤ) (v : E) (z : UnitAddTorus d) :
    invFourierFinsupp (Finsupp.single k v) z = UnitAddTorus.mFourier k z • v := by
  simp only [invFourierFinsupp, Finsupp.lsum_single]; rfl

/-- `UnitAddTorus.mFourierCoeff` is a left inverse to `invFourierFinsupp` (`𝓕 (𝓕⁻¹ c) = c`). -/
@[simp, grind =]
theorem mFourierCoeff_invFourierFinsupp [CompleteSpace E] (c : (d → ℤ) →₀ E) (k : d → ℤ) :
    UnitAddTorus.mFourierCoeff (invFourierFinsupp c) k = c k := by
  classical
  have hsum := mFourierCoeff_finset_sum_continuous c.support
    (fun m z ↦ UnitAddTorus.mFourier m z • c m) (fun _ _ ↦ by fun_prop) k
  have hfn : (⇑(invFourierFinsupp c) : UnitAddTorus d → E) =
      fun z ↦ ∑ m ∈ c.support, UnitAddTorus.mFourier m z • c m := funext (invFourierFinsupp_apply c)
  rw [hfn, hsum]
  have hterm : ∀ m : d → ℤ,
      UnitAddTorus.mFourierCoeff (fun z ↦ UnitAddTorus.mFourier m z • c m) k =
        (Pi.single m (1 : ℂ) : (d → ℤ) → ℂ) k • c m := fun m ↦ by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    have hsmul : (fun z ↦ UnitAddTorus.mFourier (-k) z • (UnitAddTorus.mFourier m z • c m)) =
        fun z ↦ (UnitAddTorus.mFourier (-k) z * UnitAddTorus.mFourier m z) • c m :=
      funext fun _ ↦ smul_smul _ _ _
    rw [hsmul, integral_smul_const, ← TauCeti.UnitAddTorus.mFourierCoeff_mFourier m k,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]; rfl
  simp_rw [hterm]
  by_cases hk : k ∈ c.support
  · rw [Finset.sum_eq_single k (fun _ _ hmk ↦ by simp [Pi.single_eq_of_ne (Ne.symm hmk)])
      (fun hnot ↦ (hnot hk).elim)]; simp
  · rw [Finset.sum_eq_zero fun m hm ↦ by simp [Pi.single_eq_of_ne (fun h : k = m ↦ hk (h ▸ hm))]]
    exact (Finsupp.notMem_support_iff.mp hk).symm
end TorusFourierGeneral

section TorusAffineAndFourier

private lemma matrix_map_intCast_mul {d : Type*} [Fintype d] (M N : Matrix d d ℤ) :
    (M * N).map (Int.cast : ℤ → ℝ) = M.map Int.cast * N.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom ℝ)

private lemma matrix_map_intCast_one {d : Type*} [DecidableEq d] :
    (1 : Matrix d d ℤ).map (Int.cast : ℤ → ℝ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

private lemma torusMatVec_mul {d : Type*} [Fintype d] (M N : Matrix d d ℤ)
    (z : UnitAddTorus d) (i : d) :
    (∑ j : d, M i j • ∑ l : d, N j l • z l) = ∑ l : d, (M * N) i l • z l := by
  simp_rw [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

variable {d G : Type*} [Fintype d] [DecidableEq d] [Group G]

/-- Continuous additive automorphism of `UnitAddTorus d` induced by `U : GL(d, ℤ)` via
`(U z) i = ∑ j, U i j • z j`. -/
def torusLinearAut (U : Matrix.GeneralLinearGroup d ℤ) :
    UnitAddTorus d ≃ₜ+ UnitAddTorus d where
  toFun z i := ∑ j : d, U.1 i j • z j
  invFun z i := ∑ j : d, (U⁻¹).1 i j • z j
  left_inv z := by ext i; dsimp only; rw [torusMatVec_mul, Units.inv_mul]; simp [Matrix.one_apply]
  right_inv z := by ext i; dsimp only; rw [torusMatVec_mul, Units.mul_inv]; simp [Matrix.one_apply]
  map_add' z₁ z₂ := by ext i; simp [smul_add, Finset.sum_add_distrib]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem torusLinearAut_def (U : Matrix.GeneralLinearGroup d ℤ) (z : UnitAddTorus d) (i : d) :
    torusLinearAut U z i = ∑ j : d, U.1 i j • z j := by rfl
@[simp, grind =]
theorem torusLinearAut_apply (U : Matrix.GeneralLinearGroup d ℤ) (z : UnitAddTorus d) (i : d) :
    torusLinearAut U z i = ∑ j : d, U.1 i j • z j := by rfl

theorem torusLinearAut_coe (U : Matrix.GeneralLinearGroup d ℤ) (θ : d → ℝ) :
    torusLinearAut U (fun i ↦ (θ i : UnitAddCircle)) =
      fun i ↦ (((U.1.map Int.cast).mulVec θ i : ℝ) : UnitAddCircle) := by
  ext i; rw [torusLinearAut_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, ← zsmul_eq_mul,
    QuotientAddGroup.mk_sum, QuotientAddGroup.mk_zsmul]

@[simp]
theorem torusLinearAut_one :
    torusLinearAut (1 : Matrix.GeneralLinearGroup d ℤ) =
      ContinuousAddEquiv.refl (UnitAddTorus d) := by ext z i; simp [Matrix.one_apply]

theorem torusLinearAut_mul (U V : Matrix.GeneralLinearGroup d ℤ) (z : UnitAddTorus d) :
    torusLinearAut (U * V) z = torusLinearAut U (torusLinearAut V z) := by
  obtain ⟨θ, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
  rw [torusLinearAut_coe, torusLinearAut_coe, torusLinearAut_coe]
  simp only [Units.val_mul, matrix_map_intCast_mul, Matrix.mulVec_mulVec]

@[simp]
theorem torusLinearAut_symm (U : Matrix.GeneralLinearGroup d ℤ) :
    (torusLinearAut U).symm = torusLinearAut U⁻¹ := by rfl

/-- Every integer-matrix torus automorphism `torusLinearAut U` preserves Haar `volume`. -/
theorem measurePreserving_torusLinearAut (U : Matrix.GeneralLinearGroup d ℤ) :
    MeasurePreserving (torusLinearAut U) volume volume := by
  let φ := torusLinearAut U
  have hhaar : (volume.map φ).IsAddHaarMeasure :=
    φ.toAddEquiv.isAddHaarMeasure_map volume φ.continuous φ.symm.continuous
  have hprob : IsProbabilityMeasure (volume.map φ) :=
    (Measure.isProbabilityMeasure_map_iff φ.continuous.aemeasurable).2 inferInstance
  exact ⟨φ.continuous.measurable,
    Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure (volume.map φ) volume⟩

/-- Continuous affine transformation `z ↦ A(g) z + b(g) mod 1` of `UnitAddTorus d`. -/
def torusAffineAction (A : G →* Matrix.GeneralLinearGroup d ℤ) (b : G → d → ℝ) (g : G) :
    UnitAddTorus d ≃ₜ UnitAddTorus d :=
  (torusLinearAut (A g)).toHomeomorph.trans
    (Homeomorph.addRight (fun i ↦ (b g i : UnitAddCircle)))
theorem torusAffineAction_def (A : G →* Matrix.GeneralLinearGroup d ℤ) (b : G → d → ℝ)
    (g : G) (z : UnitAddTorus d) :
    torusAffineAction A b g z = torusLinearAut (A g) z + fun i ↦ (b g i : UnitAddCircle) := by rfl
@[simp, grind =]
theorem torusAffineAction_apply (A : G →* Matrix.GeneralLinearGroup d ℤ) (b : G → d → ℝ)
    (g : G) (z : UnitAddTorus d) :
    torusAffineAction A b g z = torusLinearAut (A g) z + fun i ↦ (b g i : UnitAddCircle) := by rfl

theorem torusAffineAction_coe (A : G →* Matrix.GeneralLinearGroup d ℤ) (b : G → d → ℝ)
    (g : G) (θ : d → ℝ) :
    torusAffineAction A b g (fun i ↦ (θ i : UnitAddCircle)) =
      fun i ↦ ((((A g).1.map Int.cast).mulVec θ i + b g i : ℝ) : UnitAddCircle) := by
  ext i; rw [torusAffineAction_def, Pi.add_apply, torusLinearAut_coe]; simp

theorem torusAffineAction_symm_coe (A : G →* Matrix.GeneralLinearGroup d ℤ) (b : G → d → ℝ)
    (g : G) (θ : d → ℝ) :
    (torusAffineAction A b g).symm (fun i ↦ (θ i : UnitAddCircle)) =
      fun i ↦ ((((A g⁻¹).1.map Int.cast).mulVec (θ - b g) i : ℝ) : UnitAddCircle) := by
  apply (torusAffineAction A b g).injective
  rw [Homeomorph.apply_symm_apply, torusAffineAction_coe]; ext i
  have hmul : ((A g).1.map (Int.cast : ℤ → ℝ)).mulVec
      (((A g⁻¹).1.map (Int.cast : ℤ → ℝ)).mulVec (θ - b g)) = θ - b g := by
    rw [Matrix.mulVec_mulVec, ← matrix_map_intCast_mul, ← Units.val_mul, ← map_mul,
      mul_inv_cancel, map_one, Units.val_one, matrix_map_intCast_one, Matrix.one_mulVec]
  rw [congr_fun hmul i]; simp

/-- Under the mod-1 cocycle condition, `torusAffineAction A b 1 = Homeomorph.refl _`. -/
theorem torusAffineAction_one (A : G →* Matrix.GeneralLinearGroup d ℤ) (b : G → d → ℝ)
    (hb : ∀ g h : G, ∃ m : d → ℤ, ∀ i,
      b (g * h) i = (((A g).1.map Int.cast).mulVec (b h) i + b g i) + (m i : ℝ)) :
    torusAffineAction A b 1 = Homeomorph.refl (UnitAddTorus d) := by
  obtain ⟨m, hm⟩ := hb 1 1
  have hb1 : (fun i : d ↦ (b 1 i : UnitAddCircle)) = 0 := by
    ext i; have hi := hm i
    rw [mul_one, map_one, Units.val_one, matrix_map_intCast_one, Matrix.one_mulVec] at hi
    have hzero : b 1 i = ((-m i : ℤ) : ℝ) := by push_cast; linarith
    rw [hzero]; simp
  ext z i; simp [hb1]

/-- Under the mod-1 cocycle condition, `torusAffineAction` satisfies the left group action law
`torusAffineAction A b (g * h) = (torusAffineAction A b h).trans (torusAffineAction A b g)`. -/
theorem torusAffineAction_mul (A : G →* Matrix.GeneralLinearGroup d ℤ) (b : G → d → ℝ)
    (hb : ∀ g h : G, ∃ m : d → ℤ, ∀ i,
      b (g * h) i = (((A g).1.map Int.cast).mulVec (b h) i + b g i) + (m i : ℝ)) (g h : G) :
    torusAffineAction A b (g * h) =
      (torusAffineAction A b h).trans (torusAffineAction A b g) := by
  ext z : 1; obtain ⟨θ, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
  obtain ⟨m, hm⟩ := hb g h
  simp only [Homeomorph.trans_apply, torusAffineAction_coe]
  rw [TauCeti.UnitAddTorus.coe_eq_coe_iff]; refine ⟨-m, ?_⟩
  have hfun : (fun j : d ↦ (((A h).1.map Int.cast).mulVec θ j + b h j)) =
      ((A h).1.map Int.cast).mulVec θ + b h := rfl
  ext i; rw [hfun]
  simp only [Pi.add_apply, Pi.neg_apply, Int.cast_neg, hm i, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, map_mul, Units.val_mul, matrix_map_intCast_mul]; ring

theorem torusAffineAction_mul_apply (A : G →* Matrix.GeneralLinearGroup d ℤ) (b : G → d → ℝ)
    (hb : ∀ g h : G, ∃ m : d → ℤ, ∀ i,
      b (g * h) i = (((A g).1.map Int.cast).mulVec (b h) i + b g i) + (m i : ℝ))
    (g h : G) (z : UnitAddTorus d) :
    torusAffineAction A b (g * h) z =
      torusAffineAction A b g (torusAffineAction A b h z) :=
  congr_arg (· z) (torusAffineAction_mul A b hb g h)

/-- Bundled `MulAction G (UnitAddTorus d)` constructed from `torusAffineAction A b`. -/
@[instance_reducible]
def torusAffineMulAction (A : G →* Matrix.GeneralLinearGroup d ℤ) (b : G → d → ℝ)
    (hb : ∀ g h : G, ∃ m : d → ℤ, ∀ i,
      b (g * h) i = (((A g).1.map Int.cast).mulVec (b h) i + b g i) + (m i : ℝ)) :
    MulAction G (UnitAddTorus d) where
  smul g z := torusAffineAction A b g z
  one_smul z := congr_arg (· z) (torusAffineAction_one A b hb)
  mul_smul g h z := torusAffineAction_mul_apply A b hb g h z

/-- Every `torusAffineAction A b g` preserves normalized Haar `volume` on `UnitAddTorus d`. -/
theorem measurePreserving_torusAffineAction (A : G →* Matrix.GeneralLinearGroup d ℤ)
    (b : G → d → ℝ) (g : G) :
    MeasurePreserving (torusAffineAction A b g) volume volume :=
  (measurePreserving_add_right volume (fun i ↦ (b g i : UnitAddCircle))).comp
    (measurePreserving_torusLinearAut (A g))

/-- Dual group action `g • k = A(g⁻¹)ᵀ *ᵥ k` on `d → ℤ`. -/
def dualFreqAction (A : G →* Matrix.GeneralLinearGroup d ℤ) (g : G) (k : d → ℤ) : d → ℤ :=
  (A g⁻¹).1ᵀ.mulVec k
theorem dualFreqAction_def (A : G →* Matrix.GeneralLinearGroup d ℤ) (g : G) (k : d → ℤ) :
    dualFreqAction A g k = (A g⁻¹).1ᵀ.mulVec k := by rfl
@[simp, grind =] theorem dualFreqAction_apply (A : G →* Matrix.GeneralLinearGroup d ℤ) (g : G)
    (k : d → ℤ) : dualFreqAction A g k = (A g⁻¹).1ᵀ.mulVec k := by rfl
/-- The identity element acts trivially on Fourier frequencies. -/
@[grind =] theorem dualFreqAction_one (A : G →* Matrix.GeneralLinearGroup d ℤ) (k : d → ℤ) :
    dualFreqAction A 1 k = k := by simp
theorem dualFreqAction_mul (A : G →* Matrix.GeneralLinearGroup d ℤ) (g₁ g₂ : G) (k : d → ℤ) :
    dualFreqAction A (g₁ * g₂) k = dualFreqAction A g₁ (dualFreqAction A g₂ k) := by
  rw [dualFreqAction_def, dualFreqAction_def, dualFreqAction_def, mul_inv_rev, map_mul,
    Units.val_mul, Matrix.transpose_mul, Matrix.mulVec_mulVec]
/-- Bundled `MulAction G (d → ℤ)` on Fourier frequencies via `dualFreqAction A`. -/
@[instance_reducible] def dualFreqMulAction (A : G →* Matrix.GeneralLinearGroup d ℤ) :
    MulAction G (d → ℤ) where
  smul := dualFreqAction A; one_smul := dualFreqAction_one A; mul_smul := dualFreqAction_mul A
/-- Orbit of `k : d → ℤ` under `dualFreqAction A`. -/
def dualFreqOrbit (A : G →* Matrix.GeneralLinearGroup d ℤ) (k : d → ℤ) : Set (d → ℤ) :=
  Set.range (fun g : G ↦ dualFreqAction A g k)
theorem dualFreqOrbit_def (A : G →* Matrix.GeneralLinearGroup d ℤ) (k : d → ℤ) :
    dualFreqOrbit A k = Set.range (fun g : G ↦ dualFreqAction A g k) := by rfl
@[simp, grind =] theorem mem_dualFreqOrbit_iff (A : G →* Matrix.GeneralLinearGroup d ℤ)
    (k m : d → ℤ) : m ∈ dualFreqOrbit A k ↔ ∃ g : G, dualFreqAction A g k = m := Iff.rfl
theorem self_mem_dualFreqOrbit (A : G →* Matrix.GeneralLinearGroup d ℤ) (k : d → ℤ) :
    k ∈ dualFreqOrbit A k := ⟨1, dualFreqAction_one A k⟩
/-- Every orbit of `dualFreqAction A` for a finite group `G` is finite. -/
theorem finite_dualFreqOrbit [Finite G] (A : G →* Matrix.GeneralLinearGroup d ℤ) (k : d → ℤ) :
    (dualFreqOrbit A k).Finite := Set.finite_range _
theorem dualFreqOrbit_invariant (A : G →* Matrix.GeneralLinearGroup d ℤ) (k : d → ℤ)
    (g : G) {m : d → ℤ} (hm : m ∈ dualFreqOrbit A k) :
    dualFreqAction A g m ∈ dualFreqOrbit A k := by
  obtain ⟨h, rfl⟩ := hm; exact ⟨g * h, dualFreqAction_mul A g h k⟩
/-- Orbit equivalence relation on `d → ℤ` induced by `dualFreqAction A`. -/
def dualFreqOrbitSetoid (A : G →* Matrix.GeneralLinearGroup d ℤ) : Setoid (d → ℤ) :=
  @MulAction.orbitRel G (d → ℤ) _ (dualFreqMulAction A)
/-- Quotient type `(d → ℤ) / G` of frequency orbits under `dualFreqAction A`. -/
abbrev DualFreqOrbitQuot (A : G →* Matrix.GeneralLinearGroup d ℤ) : Type _ :=
  Quotient (dualFreqOrbitSetoid A)
/-- Underlying subset of `d → ℤ` corresponding to an orbit class `O : DualFreqOrbitQuot A`. -/
def orbitSet (A : G →* Matrix.GeneralLinearGroup d ℤ) (O : DualFreqOrbitQuot A) : Set (d → ℤ) :=
  Quotient.mk (dualFreqOrbitSetoid A) ⁻¹' {O}
theorem orbitSet_def (A : G →* Matrix.GeneralLinearGroup d ℤ) (O : DualFreqOrbitQuot A) :
    orbitSet A O = Quotient.mk (dualFreqOrbitSetoid A) ⁻¹' {O} := by rfl
@[simp, grind =] theorem mem_orbitSet_iff (A : G →* Matrix.GeneralLinearGroup d ℤ)
    (O : DualFreqOrbitQuot A) (k : d → ℤ) :
    k ∈ orbitSet A O ↔ Quotient.mk (dualFreqOrbitSetoid A) k = O := Iff.rfl
theorem orbitSet_mk_eq_dualFreqOrbit (A : G →* Matrix.GeneralLinearGroup d ℤ) (k : d → ℤ) :
    orbitSet A (Quotient.mk (dualFreqOrbitSetoid A) k) = dualFreqOrbit A k := by
  ext m; rw [mem_orbitSet_iff, Quotient.eq]; exact Iff.rfl
/-- Every orbit fiber `orbitSet A O` is finite when `G` is finite. -/
theorem finite_orbitSet [Finite G] (A : G →* Matrix.GeneralLinearGroup d ℤ)
    (O : DualFreqOrbitQuot A) : (orbitSet A O).Finite := by
  induction O using Quotient.inductionOn with
  | h k => rw [orbitSet_mk_eq_dualFreqOrbit]; exact finite_dualFreqOrbit A k
/-- Every orbit fiber `orbitSet A O` is invariant under `dualFreqAction A`. -/
theorem orbitSet_invariant (A : G →* Matrix.GeneralLinearGroup d ℤ) (O : DualFreqOrbitQuot A)
    (g : G) {k : d → ℤ} (hk : k ∈ orbitSet A O) : dualFreqAction A g k ∈ orbitSet A O := by
  induction O using Quotient.inductionOn with
  | h k₀ => rw [orbitSet_mk_eq_dualFreqOrbit] at hk ⊢; exact dualFreqOrbit_invariant A k₀ g hk
/-- When `G` is finite and `E` is finite-dimensional over `ℂ`, each orbit block
`Finsupp.supported E ℂ (orbitSet A O)` is finite-dimensional over `ℂ`. -/
theorem finiteDimensional_supported_orbitSet [Finite G] {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (A : G →* Matrix.GeneralLinearGroup d ℤ)
    (O : DualFreqOrbitQuot A) :
    FiniteDimensional ℂ (Finsupp.supported E ℂ (orbitSet A O)) := by
  have : Finite (orbitSet A O) := (finite_orbitSet A O).to_subtype
  exact LinearEquiv.finiteDimensional (Finsupp.supportedEquivFinsupp (orbitSet A O)).symm

/-- Pointwise evaluation of `UnitAddTorus.mFourier m` composed with `torusAffineAction A b g`. -/
theorem mFourier_torusAffineAction (A : G →* Matrix.GeneralLinearGroup d ℤ) (b : G → d → ℝ)
    (g : G) (m : d → ℤ) (z : UnitAddTorus d) :
    UnitAddTorus.mFourier m (torusAffineAction A b g z) =
      Complex.exp (2 * Real.pi * I * ∑ i : d, (m i : ℂ) * b g i) *
        UnitAddTorus.mFourier ((A g).1ᵀ.mulVec m) z := by
  obtain ⟨θ, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
  rw [torusAffineAction_coe, TauCeti.UnitAddTorus.mFourier_coe_apply,
    TauCeti.UnitAddTorus.mFourier_coe_apply, ← Complex.exp_add]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply, Int.cast_sum,
    Int.cast_mul, ofReal_add, ofReal_sum, ofReal_mul, ofReal_intCast, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [add_comm]; congr 1; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Action of `torusAffineAction A b g` on vector-valued Fourier coefficients. -/
theorem mFourierCoeff_comp_torusAffineAction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : G →* Matrix.GeneralLinearGroup d ℤ) (b : G → d → ℝ)
    (f : UnitAddTorus d → E) (g : G) (k : d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun z ↦ f (torusAffineAction A b g z)) k =
      Complex.exp (2 * Real.pi * I *
        ((∑ i : d, (k i : ℝ) * ((A g⁻¹).1.map Int.cast).mulVec (b g) i : ℝ) : ℂ)) •
        UnitAddTorus.mFourierCoeff f ((A g⁻¹).1ᵀ.mulVec k) := by
  let e := torusAffineAction A b g
  let M : Matrix d d ℤ := (A g⁻¹).1
  let b' : d → ℝ := (M.map Int.cast).mulVec (b g)
  let phase : ℂ := Complex.exp (2 * Real.pi * I * ((∑ i : d, (k i : ℝ) * b' i : ℝ) : ℂ))
  have hmp := measurePreserving_torusAffineAction A b g
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hphase : phase • (∫ w, UnitAddTorus.mFourier (-(Mᵀ.mulVec k)) w • f w) =
      ∫ w, phase • (UnitAddTorus.mFourier (-(Mᵀ.mulVec k)) w • f w) :=
    (integral_smul phase fun w : UnitAddTorus d ↦
      UnitAddTorus.mFourier (-(Mᵀ.mulVec k)) w • f w).symm
  change (∫ z, UnitAddTorus.mFourier (-k) z • f (e z)) =
    phase • ∫ w, UnitAddTorus.mFourier (-(Mᵀ.mulVec k)) w • f w
  rw [hphase]
  have hchange : (∫ z, UnitAddTorus.mFourier (-k) z • f (e z)) =
      ∫ w, UnitAddTorus.mFourier (-k) (e.symm w) • f w := by
    have hfun : (fun z ↦ UnitAddTorus.mFourier (-k) z • f (e z)) =
        (fun w ↦ UnitAddTorus.mFourier (-k) (e.symm w) • f w) ∘ e := by ext z; simp
    rw [hfun]
    exact hmp.integral_comp e.toMeasurableEquiv.measurableEmbedding
      (fun w : UnitAddTorus d ↦ UnitAddTorus.mFourier (-k) (e.symm w) • f w)
  rw [hchange]; congr 1 with w
  obtain ⟨θ, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe w
  rw [smul_smul]; congr 1; dsimp only [phase]
  rw [show e.symm (fun i ↦ (θ i : UnitAddCircle)) =
      fun i ↦ (((M.map Int.cast).mulVec (θ - b g) i : ℝ) : UnitAddCircle) from
    torusAffineAction_symm_coe A b g θ,
    TauCeti.UnitAddTorus.mFourier_coe_apply, TauCeti.UnitAddTorus.mFourier_coe_apply,
    ← Complex.exp_add, ← mul_add]
  congr 2
  have hb' : ∀ i : d, (b' i : ℂ) = ∑ j : d, (M i j : ℂ) * b g j := fun i ↦ by
    simp [b', Matrix.mulVec, dotProduct]
  have hdiff : ∀ i : d, (((M.map Int.cast).mulVec (θ - b g) i : ℝ) : ℂ) =
      ∑ j : d, (M i j : ℂ) * ((θ j : ℂ) - b g j) := fun i ↦ by
    simp [Matrix.mulVec, dotProduct]
  have htr : ∀ j : d, (((Mᵀ.mulVec k) j : ℤ) : ℂ) = ∑ i : d, (M i j : ℂ) * k i := fun j ↦ by
    simp [Matrix.mulVec, dotProduct]
  simp only [Pi.neg_apply, Int.cast_neg, ofReal_sum, ofReal_mul, ofReal_intCast, hb', hdiff, htr]
  have hlhs : (∑ i : d, -(k i : ℂ) * ∑ j : d, (M i j : ℂ) * ((θ j : ℂ) - b g j)) =
      (∑ i : d, ∑ j : d, (k i : ℂ) * ((M i j : ℂ) * b g j)) +
        ∑ i : d, ∑ j : d, -(k i : ℂ) * ((M i j : ℂ) * θ j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlhs]; congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ (k i : ℂ)).symm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

section FiniteGroup
variable [Fintype G]

/-- Decidability of the frequency orbit relation for a finite group `G`. -/
instance instDecidableRelDualFreqOrbitSetoid (A : G →* Matrix.GeneralLinearGroup d ℤ) :
    DecidableRel (dualFreqOrbitSetoid A).r := fun m k ↦
  decidable_of_iff (∃ g : G, dualFreqAction A g k = m) (by rfl)

section ModuleDualSymmetry
variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- Symmetry operator `𝓛` on `UnitAddTorus d → E` associated to `torusAffineAction A b` and `χ`. -/
def torusSymmetryOp (A : G →* Matrix.GeneralLinearGroup d ℤ) (b : G → d → ℝ)
    (χ : G →* (E ≃ₗ[ℂ] E)) : (UnitAddTorus d → E) →ₗ[ℂ] (UnitAddTorus d → E) where
  toFun h z := h z - (Fintype.card G : ℂ)⁻¹ • ∑ g : G, χ g⁻¹ (h (torusAffineAction A b g z))
  map_add' h₁ h₂ := by ext z; simp [Finset.sum_add_distrib, smul_add, sub_add_sub_comm]
  map_smul' c h := by ext z; simp [Finset.smul_sum, smul_sub, smul_comm (Fintype.card G : ℂ)⁻¹ c]
theorem torusSymmetryOp_def (A : G →* Matrix.GeneralLinearGroup d ℤ) (b : G → d → ℝ)
    (χ : G →* (E ≃ₗ[ℂ] E)) (h : UnitAddTorus d → E) (z : UnitAddTorus d) :
    torusSymmetryOp A b χ h z =
      h z - (Fintype.card G : ℂ)⁻¹ • ∑ g : G, χ g⁻¹ (h (torusAffineAction A b g z)) := by rfl
@[simp, grind =]
theorem torusSymmetryOp_apply (A : G →* Matrix.GeneralLinearGroup d ℤ) (b : G → d → ℝ)
    (χ : G →* (E ≃ₗ[ℂ] E)) (h : UnitAddTorus d → E) (z : UnitAddTorus d) :
    torusSymmetryOp A b χ h z =
      h z - (Fintype.card G : ℂ)⁻¹ • ∑ g : G, χ g⁻¹ (h (torusAffineAction A b g z)) := by rfl

/-- Under the mod-1 cocycle condition, `h ∈ ker (torusSymmetryOp A b χ)` iff `h` is
`χ`-equivariant with respect to `torusAffineAction A b`. -/
theorem mem_ker_torusSymmetryOp_iff (A : G →* Matrix.GeneralLinearGroup d ℤ) (b : G → d → ℝ)
    (hb : ∀ g h : G, ∃ m : d → ℤ, ∀ i,
      b (g * h) i = (((A g).1.map Int.cast).mulVec (b h) i + b g i) + (m i : ℝ))
    (χ : G →* (E ≃ₗ[ℂ] E)) (h : UnitAddTorus d → E) :
    h ∈ LinearMap.ker (torusSymmetryOp A b χ) ↔
      ∀ (g : G) (z : UnitAddTorus d), h (torusAffineAction A b g z) = χ g (h z) := by
  let _ : MulAction G (UnitAddTorus d) := torusAffineMulAction A b hb
  exact mem_ker_symmetryOp_iff (X := UnitAddTorus d) χ h

/-- Dual Fourier symmetry operator `𝓛⋆ : ((d → ℤ) → E) →ₗ[ℂ] ((d → ℤ) → E)`. -/
def dualSymmetryOp (A : G →* Matrix.GeneralLinearGroup d ℤ) (b : G → d → ℝ)
    (χ : G →* (E ≃ₗ[ℂ] E)) : ((d → ℤ) → E) →ₗ[ℂ] ((d → ℤ) → E) where
  toFun c k := c k - (Fintype.card G : ℂ)⁻¹ • ∑ g : G, Complex.exp (2 * Real.pi * I *
    ((∑ i : d, (k i : ℝ) * ((A g⁻¹).1.map Int.cast).mulVec (b g) i : ℝ) : ℂ)) •
    χ g⁻¹ (c ((A g⁻¹).1ᵀ.mulVec k))
  map_add' c₁ c₂ := by ext k; simp [smul_add, Finset.sum_add_distrib, sub_add_sub_comm]
  map_smul' α c := by ext k; simp [Finset.smul_sum, smul_sub, smul_comm _ α]
theorem dualSymmetryOp_def (A : G →* Matrix.GeneralLinearGroup d ℤ) (b : G → d → ℝ)
    (χ : G →* (E ≃ₗ[ℂ] E)) (c : (d → ℤ) → E) (k : d → ℤ) :
    dualSymmetryOp A b χ c k = c k - (Fintype.card G : ℂ)⁻¹ • ∑ g : G,
      Complex.exp (2 * Real.pi * I *
        ((∑ i : d, (k i : ℝ) * ((A g⁻¹).1.map Int.cast).mulVec (b g) i : ℝ) : ℂ)) •
        χ g⁻¹ (c ((A g⁻¹).1ᵀ.mulVec k)) := by rfl
@[simp, grind =]
theorem dualSymmetryOp_apply (A : G →* Matrix.GeneralLinearGroup d ℤ) (b : G → d → ℝ)
    (χ : G →* (E ≃ₗ[ℂ] E)) (c : (d → ℤ) → E) (k : d → ℤ) :
    dualSymmetryOp A b χ c k = c k - (Fintype.card G : ℂ)⁻¹ • ∑ g : G,
      Complex.exp (2 * Real.pi * I *
        ((∑ i : d, (k i : ℝ) * ((A g⁻¹).1.map Int.cast).mulVec (b g) i : ℝ) : ℂ)) •
        χ g⁻¹ (c ((A g⁻¹).1ᵀ.mulVec k)) := by rfl

/-- Restriction of `dualSymmetryOp A b χ` to `((d → ℤ) →₀ E) →ₗ[ℂ] ((d → ℤ) →₀ E)`. -/
def dualSymmetryOpFinsupp (A : G →* Matrix.GeneralLinearGroup d ℤ) (b : G → d → ℝ)
    (χ : G →* (E ≃ₗ[ℂ] E)) : ((d → ℤ) →₀ E) →ₗ[ℂ] ((d → ℤ) →₀ E) :=
  Finsupp.lsum ℂ fun m : d → ℤ ↦
    { toFun := fun v ↦ Finsupp.single m v - (Fintype.card G : ℂ)⁻¹ • ∑ g : G,
        Finsupp.single ((A g).1ᵀ.mulVec m)
          (Complex.exp (2 * Real.pi * I * ∑ i : d, (m i : ℂ) * b g i) • χ g⁻¹ v)
      map_add' := fun v₁ v₂ ↦ by
        simp [Finsupp.single_add, smul_add, Finset.sum_add_distrib, sub_add_sub_comm]
      map_smul' := fun α v ↦ by simp [Finset.smul_sum, smul_sub, smul_comm _ α] }
@[simp, grind =]
theorem dualSymmetryOpFinsupp_apply (A : G →* Matrix.GeneralLinearGroup d ℤ) (b : G → d → ℝ)
    (χ : G →* (E ≃ₗ[ℂ] E)) (c : (d → ℤ) →₀ E) (k : d → ℤ) :
    dualSymmetryOpFinsupp A b χ c k = dualSymmetryOp A b χ c k := by
  have hperm_inv : ∀ (g : G) (q : d → ℤ),
      (A g).1ᵀ.mulVec ((A g⁻¹).1ᵀ.mulVec q) = q ∧
        (A g⁻¹).1ᵀ.mulVec ((A g).1ᵀ.mulVec q) = q := fun g q ↦ by
    constructor <;>
    · rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← Units.val_mul, ← map_mul]; simp
  induction c using Finsupp.induction_linear with
  | zero => simp [dualSymmetryOp]
  | add c₁ c₂ ih₁ ih₂ =>
    have hcoe : ⇑(c₁ + c₂) = ⇑c₁ + ⇑c₂ := rfl
    rw [map_add, Finsupp.add_apply, ih₁, ih₂, hcoe, map_add, Pi.add_apply]
  | single m v =>
    simp only [dualSymmetryOpFinsupp, Finsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk,
      Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, dualSymmetryOp_apply]
    rw [show (∑ g : G, Finsupp.single ((A g).1ᵀ.mulVec m)
          (Complex.exp (2 * Real.pi * I * ∑ i : d, (m i : ℂ) * b g i) • χ g⁻¹ v)) k =
        ∑ g : G, (Finsupp.single ((A g).1ᵀ.mulVec m)
          (Complex.exp (2 * Real.pi * I * ∑ i : d, (m i : ℂ) * b g i) • χ g⁻¹ v)) k from
      map_sum (Finsupp.lapply (R := ℂ) k) _ Finset.univ]
    congr 2
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    by_cases hkm : (A g).1ᵀ.mulVec m = k
    · have hmk : (A g⁻¹).1ᵀ.mulVec k = m := by rw [← hkm, (hperm_inv g m).2]
      rw [hkm, hmk, Finsupp.single_eq_same, Finsupp.single_eq_same]
      congr 1; congr 1
      have hvec : ((A g⁻¹).1.map (Int.cast : ℤ → ℝ)).transpose.mulVec
          (((A g).1.map (Int.cast : ℤ → ℝ)).transpose.mulVec (Int.cast ∘ m)) = Int.cast ∘ m := by
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← matrix_map_intCast_mul,
          ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one,
          matrix_map_intCast_one, Matrix.transpose_one, Matrix.one_mulVec]
      have hdot : (∑ i : d, (m i : ℝ) * b g i) =
          ∑ i : d, (k i : ℝ) * ((A g⁻¹).1.map Int.cast).mulVec (b g) i := by
        have hk_real : (fun i : d ↦ (k i : ℝ)) =
            ((A g).1.map (Int.cast : ℤ → ℝ)).transpose.mulVec (Int.cast ∘ m) := by
          rw [← hkm]; ext i; simp [Matrix.mulVec, dotProduct]
        change dotProduct (Int.cast ∘ m) (b g) =
          dotProduct (fun i : d ↦ (k i : ℝ)) (((A g⁻¹).1.map Int.cast).mulVec (b g))
        rw [hk_real, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hvec]
      congr 1
      simpa [ofReal_sum, ofReal_mul, ofReal_intCast] using congr_arg (Complex.ofReal : ℝ → ℂ) hdot
    · have hmk : m ≠ (A g⁻¹).1ᵀ.mulVec k := fun h ↦ hkm (by rw [h, (hperm_inv g k).1])
      rw [Finsupp.single_eq_of_ne' hkm, Finsupp.single_eq_of_ne' hmk]; simp

@[simp]
theorem coe_dualSymmetryOpFinsupp (A : G →* Matrix.GeneralLinearGroup d ℤ) (b : G → d → ℝ)
    (χ : G →* (E ≃ₗ[ℂ] E)) (c : (d → ℤ) →₀ E) :
    ⇑(dualSymmetryOpFinsupp A b χ c) = dualSymmetryOp A b χ c :=
  funext (dualSymmetryOpFinsupp_apply A b χ c)

/-- Block locality of `dualSymmetryOp` on any `dualFreqAction A`-invariant set `S`. -/
theorem dualSymmetryOp_eq_on_invariant (A : G →* Matrix.GeneralLinearGroup d ℤ) (b : G → d → ℝ)
    (χ : G →* (E ≃ₗ[ℂ] E)) {S : Set (d → ℤ)}
    (hS : ∀ (g : G) {k : d → ℤ}, k ∈ S → dualFreqAction A g k ∈ S)
    {c₁ c₂ : (d → ℤ) → E} (hc : ∀ m ∈ S, c₁ m = c₂ m) {k : d → ℤ} (hk : k ∈ S) :
    dualSymmetryOp A b χ c₁ k = dualSymmetryOp A b χ c₂ k := by
  simp only [dualSymmetryOp_apply, hc k hk]; congr 2
  exact Finset.sum_congr rfl fun g _ ↦ by rw [hc ((A g⁻¹).1ᵀ.mulVec k) (hS g hk)]

/-- Any `dualFreqAction A`-invariant subset `S` defines an invariant submodule
`Finsupp.supported E ℂ S` for `dualSymmetryOpFinsupp A b χ`. -/
theorem dualSymmetryOpFinsupp_mem_supported (A : G →* Matrix.GeneralLinearGroup d ℤ)
    (b : G → d → ℝ) (χ : G →* (E ≃ₗ[ℂ] E)) {S : Set (d → ℤ)}
    (hS : ∀ (g : G) {k : d → ℤ}, k ∈ S → dualFreqAction A g k ∈ S)
    {c : (d → ℤ) →₀ E} (hc : c ∈ Finsupp.supported E ℂ S) :
    dualSymmetryOpFinsupp A b χ c ∈ Finsupp.supported E ℂ S := by
  rw [Finsupp.mem_supported'] at hc ⊢; intro k hk
  rw [dualSymmetryOpFinsupp_apply, dualSymmetryOp_apply, hc k hk, zero_sub, neg_eq_zero]
  have hsum : (∑ g : G,
      Complex.exp (2 * Real.pi * I *
        ((∑ i : d, (k i : ℝ) * ((A g⁻¹).1.map Int.cast).mulVec (b g) i : ℝ) : ℂ)) •
        χ g⁻¹ (c ((A g⁻¹).1ᵀ.mulVec k))) = 0 := by
    refine Finset.sum_eq_zero fun g _ ↦ ?_
    have hnot : (A g⁻¹).1ᵀ.mulVec k ∉ S := fun hmem ↦ hk <| by
      have hmem' := hS g⁻¹ hmem
      rwa [← dualFreqAction_apply, ← dualFreqAction_mul, inv_mul_cancel, dualFreqAction_one]
        at hmem'
    rw [hc _ hnot, map_zero, smul_zero]
  rw [hsum, smul_zero]

/-- Block restriction of `dualSymmetryOpFinsupp A b χ` to `Finsupp.supported E ℂ S`. -/
def dualSymmetryOpRestrict (A : G →* Matrix.GeneralLinearGroup d ℤ) (b : G → d → ℝ)
    (χ : G →* (E ≃ₗ[ℂ] E)) {S : Set (d → ℤ)}
    (hS : ∀ (g : G) {k : d → ℤ}, k ∈ S → dualFreqAction A g k ∈ S) :
    Finsupp.supported E ℂ S →ₗ[ℂ] Finsupp.supported E ℂ S :=
  (dualSymmetryOpFinsupp A b χ).restrict fun _ hc ↦
    dualSymmetryOpFinsupp_mem_supported A b χ hS hc
@[simp, grind =]
theorem coe_dualSymmetryOpRestrict (A : G →* Matrix.GeneralLinearGroup d ℤ) (b : G → d → ℝ)
    (χ : G →* (E ≃ₗ[ℂ] E)) {S : Set (d → ℤ)}
    (hS : ∀ (g : G) {k : d → ℤ}, k ∈ S → dualFreqAction A g k ∈ S)
    (c : Finsupp.supported E ℂ S) :
    (dualSymmetryOpRestrict A b χ hS c : (d → ℤ) →₀ E) = dualSymmetryOpFinsupp A b χ c.1 := by rfl
end ModuleDualSymmetry

private lemma coeLinearMap_orbitSet_bijective (A : G →* Matrix.GeneralLinearGroup d ℤ)
    (E : Type*) [AddCommGroup E] [Module ℂ E] :
    Function.Bijective (DirectSum.coeLinearMap fun O : DualFreqOrbitQuot A ↦
      Finsupp.supported E ℂ (orbitSet A O)) := by
  classical
  constructor
  · intro x y hxy
    have h0 : DirectSum.coeLinearMap
        (fun O : DualFreqOrbitQuot A ↦ Finsupp.supported E ℂ (orbitSet A O)) (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    suffices hzero : x - y = 0 from sub_eq_zero.mp hzero
    set z := x - y; ext O k
    by_cases hk : k ∈ orbitSet A O
    · have hk_eq : Quotient.mk (dualFreqOrbitSetoid A) k = O := hk
      have eval_k := congr_arg (fun f : (d → ℤ) →₀ E ↦ f k) h0
      rw [Finsupp.zero_apply, DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum,
        show (∑ O' ∈ z.support,
            ((z O' : Finsupp.supported E ℂ (orbitSet A O')) : (d → ℤ) →₀ E)) k =
          ∑ O' ∈ z.support,
            ((z O' : Finsupp.supported E ℂ (orbitSet A O')) : (d → ℤ) →₀ E) k from
          map_sum (Finsupp.lapply (R := ℂ) k) _ z.support] at eval_k
      by_cases hO : O ∈ z.support
      · rw [Finset.sum_eq_single O (fun O' _ hOO' ↦
          (Finsupp.mem_supported' ℂ (z O').1).1 (z O').2 k fun hk' ↦ hOO' (hk'.symm.trans hk_eq))
          (fun hnot ↦ (hnot hO).elim)] at eval_k
        exact eval_k
      · simp [DFinsupp.notMem_support_iff.mp hO]
    · exact (Finsupp.mem_supported' ℂ (z O).1).1 (z O).2 k hk
  · intro c
    induction c using Finsupp.induction_linear with
    | zero => exact ⟨0, map_zero _⟩
    | add c₁ c₂ ih₁ ih₂ =>
      obtain ⟨x₁, rfl⟩ := ih₁; obtain ⟨x₂, rfl⟩ := ih₂; exact ⟨x₁ + x₂, map_add _ x₁ x₂⟩
    | single k v =>
      let O := Quotient.mk (dualFreqOrbitSetoid A) k
      exact ⟨DirectSum.lof ℂ (DualFreqOrbitQuot A)
        (fun O' ↦ Finsupp.supported E ℂ (orbitSet A O')) O
        ⟨Finsupp.single k v, Finsupp.single_mem_supported ℂ v rfl⟩, by simp⟩

/-- Direct-sum decomposition `((d → ℤ) →₀ E) ≃ₗ[ℂ] ⨁ O : DualFreqOrbitQuot A,
Finsupp.supported E ℂ (orbitSet A O)` into finite-orbit subspaces. -/
def finsuppEquivOrbitDirectSum (A : G →* Matrix.GeneralLinearGroup d ℤ)
    (E : Type*) [AddCommGroup E] [Module ℂ E] :
    ((d → ℤ) →₀ E) ≃ₗ[ℂ] ⨁ O : DualFreqOrbitQuot A, Finsupp.supported E ℂ (orbitSet A O) :=
  (LinearEquiv.ofBijective
    (DirectSum.coeLinearMap fun O : DualFreqOrbitQuot A ↦ Finsupp.supported E ℂ (orbitSet A O))
    (coeLinearMap_orbitSet_bijective A E)).symm

@[simp]
theorem coeLinearMap_finsuppEquivOrbitDirectSum (A : G →* Matrix.GeneralLinearGroup d ℤ)
    {E : Type*} [AddCommGroup E] [Module ℂ E] (c : (d → ℤ) →₀ E) :
    DirectSum.coeLinearMap (fun O : DualFreqOrbitQuot A ↦ Finsupp.supported E ℂ (orbitSet A O))
      (finsuppEquivOrbitDirectSum A E c) = c :=
  (LinearEquiv.ofBijective
    (DirectSum.coeLinearMap fun O : DualFreqOrbitQuot A ↦ Finsupp.supported E ℂ (orbitSet A O))
    (coeLinearMap_orbitSet_bijective A E)).apply_symm_apply c

/-- Under `finsuppEquivOrbitDirectSum A E`, `dualSymmetryOpFinsupp A b χ` decomposes as
`DirectSum.lmap` of its finite-orbit block restrictions `dualSymmetryOpRestrict`. -/
theorem finsuppEquivOrbitDirectSum_dualSymmetryOpFinsupp {E : Type*} [AddCommGroup E]
    [Module ℂ E] (A : G →* Matrix.GeneralLinearGroup d ℤ) (b : G → d → ℝ)
    (χ : G →* (E ≃ₗ[ℂ] E)) (c : (d → ℤ) →₀ E) :
    finsuppEquivOrbitDirectSum A E (dualSymmetryOpFinsupp A b χ c) =
      DirectSum.lmap (fun O ↦ dualSymmetryOpRestrict A b χ (orbitSet_invariant A O))
        (finsuppEquivOrbitDirectSum A E c) := by
  let ψ := LinearEquiv.ofBijective
    (DirectSum.coeLinearMap fun O : DualFreqOrbitQuot A ↦ Finsupp.supported E ℂ (orbitSet A O))
    (coeLinearMap_orbitSet_bijective A E)
  have hφ : finsuppEquivOrbitDirectSum A E = ψ.symm := rfl
  rw [hφ]; apply ψ.injective; rw [ψ.apply_symm_apply]
  have hcoe : ∀ x, ψ x = DirectSum.coeLinearMap
      (fun O : DualFreqOrbitQuot A ↦ Finsupp.supported E ℂ (orbitSet A O)) x := fun _ ↦ rfl
  set x := ψ.symm c; have hcx : c = ψ x := (ψ.apply_symm_apply c).symm
  rw [hcx, hcoe, hcoe]
  induction x using DirectSum.induction_on with
  | zero => simp
  | of O u => simp
  | add x₁ x₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, map_add, map_add]

/-- For any complex normed space `E`, continuous representation `χ : G →* (E ≃L[ℂ] E)`, and
`h : C(UnitAddTorus d, E)`, `UnitAddTorus.mFourierCoeff` intertwines `torusSymmetryOp` with
`dualSymmetryOp`. -/
theorem mFourierCoeff_torusSymmetryOp_continuousRep {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (A : G →* Matrix.GeneralLinearGroup d ℤ) (b : G → d → ℝ)
    (χ : G →* (E ≃L[ℂ] E)) (h : C(UnitAddTorus d, E)) (k : d → ℤ) :
    UnitAddTorus.mFourierCoeff
        (fun z ↦ h z - (Fintype.card G : ℂ)⁻¹ • ∑ g : G, χ g⁻¹ (h (torusAffineAction A b g z))) k =
      dualSymmetryOp A b (continuousRepToLinearRep χ) (UnitAddTorus.mFourierCoeff h) k := by
  have hcont_term : ∀ g : G, Continuous (fun z ↦ χ g⁻¹ (h (torusAffineAction A b g z))) := by
    intro g; fun_prop
  have hcont_avg : Continuous
      (fun z ↦ -((Fintype.card G : ℂ)⁻¹ • ∑ g : G, χ g⁻¹ (h (torusAffineAction A b g z)))) := by
    fun_prop
  have hsub : (fun z ↦ h z -
        (Fintype.card G : ℂ)⁻¹ • ∑ g : G, χ g⁻¹ (h (torusAffineAction A b g z))) =
      ⇑h + fun z ↦ -((Fintype.card G : ℂ)⁻¹ • ∑ g : G, χ g⁻¹ (h (torusAffineAction A b g z))) :=
    funext fun _ ↦ sub_eq_add_neg _ _
  rw [hsub, UnitAddTorus.mFourierCoeff_add
    (h.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hcont_avg.integrable_of_hasCompactSupport (.of_compactSpace _))]
  have hneg : (fun z ↦ -((Fintype.card G : ℂ)⁻¹ •
      ∑ g : G, χ g⁻¹ (h (torusAffineAction A b g z)))) =
      (-(Fintype.card G : ℂ)⁻¹) • fun z ↦ ∑ g : G, χ g⁻¹ (h (torusAffineAction A b g z)) := by
    ext z; simp [neg_smul]
  rw [hneg, UnitAddTorus.mFourierCoeff_smul,
    mFourierCoeff_finset_sum_continuous Finset.univ _ (fun g _ ↦ hcont_term g), neg_smul,
    ← sub_eq_add_neg, dualSymmetryOp_apply]
  congr 2; refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hcomm : UnitAddTorus.mFourierCoeff (fun z ↦ χ g⁻¹ (h (torusAffineAction A b g z))) k =
      χ g⁻¹ (UnitAddTorus.mFourierCoeff (fun z ↦ h (torusAffineAction A b g z)) k) := by
    simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    have hsmul : (fun z ↦ UnitAddTorus.mFourier (-k) z • χ g⁻¹ (h (torusAffineAction A b g z))) =
        fun z ↦ χ g⁻¹ (UnitAddTorus.mFourier (-k) z • h (torusAffineAction A b g z)) :=
      funext fun _ ↦ (map_smul (χ g⁻¹) _ _).symm
    rw [hsmul, (χ g⁻¹).integral_comp_comm]
  rw [hcomm, mFourierCoeff_comp_torusAffineAction, map_smul]; rfl

/-- For any finite-dimensional complex normed space `E`, `χ : G →* (E ≃ₗ[ℂ] E)`, and
`h : C(UnitAddTorus d, E)`, `UnitAddTorus.mFourierCoeff` intertwines `torusSymmetryOp` with
`dualSymmetryOp`. -/
theorem mFourierCoeff_torusSymmetryOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (A : G →* Matrix.GeneralLinearGroup d ℤ) (b : G → d → ℝ)
    (χ : G →* (E ≃ₗ[ℂ] E)) (h : C(UnitAddTorus d, E)) (k : d → ℤ) :
    UnitAddTorus.mFourierCoeff
        (fun z ↦ h z - (Fintype.card G : ℂ)⁻¹ • ∑ g : G, χ g⁻¹ (h (torusAffineAction A b g z))) k =
      dualSymmetryOp A b χ (UnitAddTorus.mFourierCoeff h) k := by
  rw [← continuousRepToLinearRep_finiteDim χ]
  exact mFourierCoeff_torusSymmetryOp_continuousRep A b (finiteDimRepToContinuousRep χ) h k

/-- Under the mod-1 cocycle condition, `h : C(UnitAddTorus d, E)` into a Banach space `E` is
`χ`-equivariant iff `UnitAddTorus.mFourierCoeff h ∈ ker (dualSymmetryOp A b _)`. -/
theorem torusAffine_equivariant_iff_mFourierCoeff_mem_ker_continuousRep {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A : G →* Matrix.GeneralLinearGroup d ℤ) (b : G → d → ℝ)
    (hb : ∀ g h : G, ∃ m : d → ℤ, ∀ i,
      b (g * h) i = (((A g).1.map Int.cast).mulVec (b h) i + b g i) + (m i : ℝ))
    (χ : G →* (E ≃L[ℂ] E)) (h : C(UnitAddTorus d, E)) :
    (∀ (g : G) (z : UnitAddTorus d), h (torusAffineAction A b g z) = χ g (h z)) ↔
      UnitAddTorus.mFourierCoeff h ∈
        LinearMap.ker (dualSymmetryOp A b (continuousRepToLinearRep χ)) := by
  let Lh : C(UnitAddTorus d, E) :=
    ⟨fun z ↦ h z - (Fintype.card G : ℂ)⁻¹ • ∑ g : G, χ g⁻¹ (h (torusAffineAction A b g z)),
      by fun_prop⟩
  have heqv : (∀ (g : G) (z : UnitAddTorus d), h (torusAffineAction A b g z) = χ g (h z)) ↔
      ⇑h ∈ LinearMap.ker (torusSymmetryOp A b (continuousRepToLinearRep χ)) :=
    (mem_ker_torusSymmetryOp_iff A b hb (continuousRepToLinearRep χ) h).symm
  rw [heqv, LinearMap.mem_ker, LinearMap.mem_ker]
  constructor
  · intro hker; ext k
    rw [Pi.zero_apply, ← mFourierCoeff_torusSymmetryOp_continuousRep A b χ h k]
    have hzero : (fun z ↦ h z -
        (Fintype.card G : ℂ)⁻¹ • ∑ g : G, χ g⁻¹ (h (torusAffineAction A b g z))) = 0 := hker
    rw [hzero]; simp [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  · intro hdual
    have hLh : Lh = 0 := eq_zero_of_mFourierCoeff_eq_zero fun k ↦ by
      change UnitAddTorus.mFourierCoeff (fun z ↦
        h z - (Fintype.card G : ℂ)⁻¹ • ∑ g : G, χ g⁻¹ (h (torusAffineAction A b g z))) k = 0
      rw [mFourierCoeff_torusSymmetryOp_continuousRep A b χ h k]; exact congr_fun hdual k
    exact funext fun z ↦ congr_arg (· z) hLh

/-- Under the mod-1 cocycle condition, `h : C(UnitAddTorus d, E)` into a finite-dimensional
complex normed space `E` is `χ`-equivariant iff `mFourierCoeff h ∈ ker (dualSymmetryOp A b χ)`. -/
theorem torusAffine_equivariant_iff_mFourierCoeff_mem_ker {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (A : G →* Matrix.GeneralLinearGroup d ℤ) (b : G → d → ℝ)
    (hb : ∀ g h : G, ∃ m : d → ℤ, ∀ i,
      b (g * h) i = (((A g).1.map Int.cast).mulVec (b h) i + b g i) + (m i : ℝ))
    (χ : G →* (E ≃ₗ[ℂ] E)) (h : C(UnitAddTorus d, E)) :
    (∀ (g : G) (z : UnitAddTorus d), h (torusAffineAction A b g z) = χ g (h z)) ↔
      UnitAddTorus.mFourierCoeff h ∈ LinearMap.ker (dualSymmetryOp A b χ) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  rw [← continuousRepToLinearRep_finiteDim χ]
  exact torusAffine_equivariant_iff_mFourierCoeff_mem_ker_continuousRep A b hb
    (finiteDimRepToContinuousRep χ) h

/-- Vector-valued Fourier equivariance characterization on `C(UnitAddTorus d, ι → ℂ)`. -/
theorem torusAffine_equivariant_iff_mFourierCoeff_mem_ker_pi {ι : Type*} [Fintype ι]
    (A : G →* Matrix.GeneralLinearGroup d ℤ) (b : G → d → ℝ)
    (hb : ∀ g h : G, ∃ m : d → ℤ, ∀ i,
      b (g * h) i = (((A g).1.map Int.cast).mulVec (b h) i + b g i) + (m i : ℝ))
    (χ : G →* ((ι → ℂ) ≃ₗ[ℂ] (ι → ℂ))) (h : C(UnitAddTorus d, ι → ℂ)) :
    (∀ (g : G) (z : UnitAddTorus d), h (torusAffineAction A b g z) = χ g (h z)) ↔
      UnitAddTorus.mFourierCoeff h ∈ LinearMap.ker (dualSymmetryOp A b χ) :=
  torusAffine_equivariant_iff_mFourierCoeff_mem_ker A b hb χ h

/-- Scalar-valued Fourier equivariance characterization on `C(UnitAddTorus d, ℂ)`. -/
theorem torusAffine_equivariant_iff_mFourierCoeff_mem_ker_complex
    (A : G →* Matrix.GeneralLinearGroup d ℤ) (b : G → d → ℝ)
    (hb : ∀ g h : G, ∃ m : d → ℤ, ∀ i,
      b (g * h) i = (((A g).1.map Int.cast).mulVec (b h) i + b g i) + (m i : ℝ))
    (χ : G →* (ℂ ≃ₗ[ℂ] ℂ)) (h : C(UnitAddTorus d, ℂ)) :
    (∀ (g : G) (z : UnitAddTorus d), h (torusAffineAction A b g z) = χ g (h z)) ↔
      UnitAddTorus.mFourierCoeff h ∈ LinearMap.ker (dualSymmetryOp A b χ) :=
  torusAffine_equivariant_iff_mFourierCoeff_mem_ker A b hb χ h

/-- Trigonometric polynomial intertwining:
`torusSymmetryOp A b χ (invFourierFinsupp c) = invFourierFinsupp (dualSymmetryOpFinsupp A b χ c)`.
-/
theorem torusSymmetryOp_invFourierFinsupp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : G →* Matrix.GeneralLinearGroup d ℤ) (b : G → d → ℝ)
    (χ : G →* (E ≃ₗ[ℂ] E)) (c : (d → ℤ) →₀ E) :
    torusSymmetryOp A b χ (invFourierFinsupp c) =
      ⇑(invFourierFinsupp (dualSymmetryOpFinsupp A b χ c)) := by
  induction c using Finsupp.induction_linear with
  | zero => ext z; simp
  | add c₁ c₂ ih₁ ih₂ =>
    have hadd : ⇑(invFourierFinsupp (c₁ + c₂)) =
        ⇑(invFourierFinsupp c₁) + ⇑(invFourierFinsupp c₂) := by rw [map_add]; rfl
    rw [hadd, map_add, ih₁, ih₂, map_add, map_add]; rfl
  | single m v =>
    ext z; simp only [torusSymmetryOp_apply, invFourierFinsupp_single, map_smul,
      mFourier_torusAffineAction, dualSymmetryOpFinsupp, Finsupp.lsum_single, LinearMap.coe_mk,
      AddHom.coe_mk, map_sub, map_sum, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      ContinuousMap.sum_apply, smul_smul, mul_comm]

/-- Inverse Fourier identity `𝓛⋆ = 𝓕 𝓛 𝓕⁻¹`: for any Banach space `E` and `c : (d → ℤ) →₀ E`,
`mFourierCoeff (torusSymmetryOp A b χ (invFourierFinsupp c)) k = dualSymmetryOp A b χ c k`. -/
theorem mFourierCoeff_torusSymmetryOp_invFourierFinsupp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (A : G →* Matrix.GeneralLinearGroup d ℤ) (b : G → d → ℝ)
    (χ : G →* (E ≃ₗ[ℂ] E)) (c : (d → ℤ) →₀ E) (k : d → ℤ) :
    UnitAddTorus.mFourierCoeff (torusSymmetryOp A b χ (invFourierFinsupp c)) k =
      dualSymmetryOp A b χ c k := by
  rw [torusSymmetryOp_invFourierFinsupp, mFourierCoeff_invFourierFinsupp,
    dualSymmetryOpFinsupp_apply]
end FiniteGroup
end TorusAffineAndFourier
end Papers.arxiv_2411_06215.EquivariantProjection
