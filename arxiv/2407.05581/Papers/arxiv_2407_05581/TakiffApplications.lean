module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liu Shiyuan, Liu Dong, Zhao Yueqiang,
   "Symmetric Biderivations on Complex Semisimple Lie Algebras", arXiv:2407.05581,
   https://arxiv.org/abs/2407.05581v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_05581.FaithfulReduction
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Algebra.Lie.SemiDirect
public import Mathlib.RingTheory.Polynomial.Quotient
public import PaperLib.Algebra.DualNumber.Polynomial
public import TauCeti.Algebra.Lie.Prod
public import TauCeti.Algebra.Lie.SemiDirect.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.Algebra.DualNumber.Basic

/-!
# Applications to Takiff Algebras (`arXiv:2407.05581` §4.3)

Formalizes Section 4.3 of Shiyuan Liu, Dong Liu, and Yueqiang Zhao,
*Symmetric Biderivations on Complex Semisimple Lie Algebras*, `arXiv:2407.05581`
(`main.tex`, lines 597–616), proving that every symmetric
biderivation on the Takiff algebra `g̃ = (ℂ[X] ⧸ Ideal.span {X ^ 2}) ⊗[ℂ] g ≃ DualNumber ℂ ⊗[ℂ] g`
associated to a finite-dimensional complex semisimple Lie algebra `g` is trivial.

## Main declarations

- `Papers.arxiv_2407_05581.takiffPolyQuotAlgEquiv`,
  `Papers.arxiv_2407_05581.takiffPolyQuotEquiv`: canonical `ℂ`-algebra equivalence
  `(ℂ[X] ⧸ Ideal.span {X ^ 2}) ≃ₐ[ℂ] DualNumber ℂ` and induced Lie algebra isomorphism
  `((ℂ[X] ⧸ Ideal.span {X ^ 2}) ⊗[ℂ] g) ≃ₗ⁅ℂ⁆ (DualNumber ℂ ⊗[ℂ] g)`.
- `Papers.arxiv_2407_05581.takiffBaseSubalgebra`, `Papers.arxiv_2407_05581.takiffBaseEquiv`,
  `Papers.arxiv_2407_05581.takiffNilIdeal`, `Papers.arxiv_2407_05581.takiffSemiDirectEquiv`:
  decomposition `DualNumber ℂ ⊗[ℂ] g = g ⋉ (g ⊗ ε)` into the semisimple base subalgebra `1 ⊗ g`
  and the abelian nilpotent ideal `ε ⊗ g`.
- `Papers.arxiv_2407_05581.takiffModuleEquivProdSubalgebra`,
  `Papers.arxiv_2407_05581.isFaithfulModule_takiffBaseSubalgebra`: identification of `g̃` with
  two copies of the adjoint representation and proof that `1 ⊗ g` acts faithfully on `g̃`.
- `Papers.arxiv_2407_05581.symmetric_biderivation_takiff_eq_zero`,
  `Papers.arxiv_2407_05581.symmetric_biderivation_takiff_adjoint_eq_zero`,
  `Papers.arxiv_2407_05581.symmetric_biderivation_takiffPolyQuot_eq_zero`,
  `Papers.arxiv_2407_05581.symmetric_biderivation_takiffPolyQuot_adjoint_eq_zero`: triviality
  of symmetric biderivations on Takiff algebras for finite-dimensional modules and the adjoint
  representation.
- `Papers.arxiv_2407_05581.not_isSemisimple_takiff_sl2`,
  `Papers.arxiv_2407_05581.takiff_sl2_nonsemisimple_witness`: non-vacuity witness showing that
  `DualNumber ℂ ⊗[ℂ] sl (Fin 2) ℂ` is not semisimple yet has no nonzero symmetric biderivations.

## Source correspondence

- Section 4.3 (`main.tex`, lines 597–616):
  - Identification `g ⊗ ℂ[t]/(t^2) ≃ DualNumber ℂ ⊗ g`: `takiffPolyQuotEquiv`
  - Ideal `V = g ⊗ t̄` and semidirect decomposition `g̃ = g ⋉ V`: `takiffBaseSubalgebra`,
    `takiffNilIdeal`, `takiffSemiDirectEquiv`, `takiff_bracket_decompose`
  - Theorem (triviality of symmetric biderivations on `g̃`):
    `symmetric_biderivation_takiff_eq_zero`, `symmetric_biderivation_takiff_adjoint_eq_zero`,
    `symmetric_biderivation_takiffPolyQuot_eq_zero`,
    `symmetric_biderivation_takiffPolyQuot_adjoint_eq_zero`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2407_05581

open LieAlgebra LieModule TauCeti
open scoped Polynomial TensorProduct

/-! ### Truncated polynomial presentation of the Takiff algebra -/

section TruncatedPoly

/-- Canonical `ℂ`-algebra isomorphism `(ℂ[X] ⧸ Ideal.span {X ^ 2}) ≃ₐ[ℂ] DualNumber ℂ`,
reusing `DualNumber.quotientSpanXSqAlgEquiv ℂ`. -/
noncomputable def takiffPolyQuotAlgEquiv :
    (ℂ[X] ⧸ Ideal.span ({Polynomial.X ^ 2} : Set ℂ[X])) ≃ₐ[ℂ] DualNumber ℂ :=
  DualNumber.quotientSpanXSqAlgEquiv ℂ

theorem takiffPolyQuotAlgEquiv_def :
    takiffPolyQuotAlgEquiv = DualNumber.quotientSpanXSqAlgEquiv ℂ := by
  rfl

@[simp, grind =]
theorem takiffPolyQuotAlgEquiv_mk (p : ℂ[X]) :
    takiffPolyQuotAlgEquiv (Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ 2} : Set ℂ[X])) p) =
      Polynomial.aeval (DualNumber.eps : DualNumber ℂ) p := by
  rw [takiffPolyQuotAlgEquiv_def, DualNumber.quotientSpanXSqAlgEquiv_mk]

@[simp, grind =]
theorem takiffPolyQuotAlgEquiv_symm_eps :
    takiffPolyQuotAlgEquiv.symm (DualNumber.eps : DualNumber ℂ) =
      Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ 2} : Set ℂ[X])) Polynomial.X := by
  rw [takiffPolyQuotAlgEquiv_def, DualNumber.quotientSpanXSqAlgEquiv_symm_eps]

@[simp, grind =]
theorem takiffPolyQuotAlgEquiv_symm_inl (c : ℂ) :
    takiffPolyQuotAlgEquiv.symm (TrivSqZeroExt.inl c) =
      Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ 2} : Set ℂ[X])) (Polynomial.C c) := by
  rw [takiffPolyQuotAlgEquiv_def, DualNumber.quotientSpanXSqAlgEquiv_symm_inl]

/-- Canonical `ℂ`-Lie algebra isomorphism between the Takiff algebra
`(ℂ[X] ⧸ Ideal.span {X ^ 2}) ⊗[ℂ] g` and `DualNumber ℂ ⊗[ℂ] g`, induced by
`LieAlgebra.ExtendScalars.map` along `takiffPolyQuotAlgEquiv`. -/
noncomputable def takiffPolyQuotEquiv (g : Type*) [LieRing g] [LieAlgebra ℂ g] :
    ((ℂ[X] ⧸ Ideal.span ({Polynomial.X ^ 2} : Set ℂ[X])) ⊗[ℂ] g) ≃ₗ⁅ℂ⁆
      (DualNumber ℂ ⊗[ℂ] g) :=
  { LieAlgebra.ExtendScalars.map takiffPolyQuotAlgEquiv.toAlgHom (LieHom.id : g →ₗ⁅ℂ⁆ g) with
    invFun :=
      LieAlgebra.ExtendScalars.map takiffPolyQuotAlgEquiv.symm.toAlgHom
        (LieHom.id : g →ₗ⁅ℂ⁆ g)
    left_inv := fun x ↦ by
      change LieAlgebra.ExtendScalars.map takiffPolyQuotAlgEquiv.symm.toAlgHom
          (LieHom.id : g →ₗ⁅ℂ⁆ g)
          (LieAlgebra.ExtendScalars.map takiffPolyQuotAlgEquiv.toAlgHom
            (LieHom.id : g →ₗ⁅ℂ⁆ g) x) = x
      induction x using TensorProduct.inductionOn with
      | tmul a v =>
        rw [LieAlgebra.ExtendScalars.map_apply_tmul, LieAlgebra.ExtendScalars.map_apply_tmul]
        simp
      | add x y hx hy =>
        rw [map_add, map_add, hx, hy]
    right_inv := fun y ↦ by
      change LieAlgebra.ExtendScalars.map takiffPolyQuotAlgEquiv.toAlgHom
          (LieHom.id : g →ₗ⁅ℂ⁆ g)
          (LieAlgebra.ExtendScalars.map takiffPolyQuotAlgEquiv.symm.toAlgHom
            (LieHom.id : g →ₗ⁅ℂ⁆ g) y) = y
      induction y using TensorProduct.inductionOn with
      | tmul z v =>
        rw [LieAlgebra.ExtendScalars.map_apply_tmul, LieAlgebra.ExtendScalars.map_apply_tmul]
        simp
      | add x y hx hy =>
        rw [map_add, map_add, hx, hy] }

@[simp, grind =]
theorem takiffPolyQuotEquiv_tmul (g : Type*) [LieRing g] [LieAlgebra ℂ g]
    (a : ℂ[X] ⧸ Ideal.span ({Polynomial.X ^ 2} : Set ℂ[X])) (x : g) :
    takiffPolyQuotEquiv g (a ⊗ₜ[ℂ] x) = takiffPolyQuotAlgEquiv a ⊗ₜ[ℂ] x := by
  rfl

@[simp, grind =]
theorem takiffPolyQuotEquiv_symm_tmul (g : Type*) [LieRing g] [LieAlgebra ℂ g]
    (z : DualNumber ℂ) (x : g) :
    (takiffPolyQuotEquiv g).symm (z ⊗ₜ[ℂ] x) = takiffPolyQuotAlgEquiv.symm z ⊗ₜ[ℂ] x := by
  rfl

end TruncatedPoly

/-! ### Semidirect decomposition `DualNumber ℂ ⊗[ℂ] g = g ⋉ (g ⊗ ε)` -/

section Decomposition

variable (g : Type*) [LieRing g] [LieAlgebra ℂ g]

/-- The canonical embedding `x ↦ 1 ⊗ₜ x` of `g` into the Takiff algebra `DualNumber ℂ ⊗[ℂ] g`. -/
def takiffBaseHom : g →ₗ⁅ℂ⁆ (DualNumber ℂ ⊗[ℂ] g) where
  toLinearMap := TensorProduct.mk ℂ (DualNumber ℂ) g 1
  map_lie' {x y} := by
    simp [LieAlgebra.ExtendScalars.bracket_tmul]

@[simp, grind =]
theorem takiffBaseHom_apply (x : g) :
    takiffBaseHom g x = (1 : DualNumber ℂ) ⊗ₜ[ℂ] x := by
  rfl

/-- The `ℂ`-linear scalar coordinate map `z ⊗ₜ x ↦ z.fst • x`. -/
def takiffFstMap : (DualNumber ℂ ⊗[ℂ] g) →ₗ[ℂ] g :=
  TensorProduct.lift <|
    LinearMap.mk₂ ℂ (fun (z : DualNumber ℂ) (x : g) ↦ z.fst • x)
      (fun z₁ z₂ x ↦ by simp [add_smul])
      (fun r z x ↦ by simp [smul_smul])
      (fun z x₁ x₂ ↦ by simp [smul_add])
      (fun r z x ↦ by simp [smul_smul, mul_comm])

@[simp, grind =]
theorem takiffFstMap_tmul (z : DualNumber ℂ) (x : g) :
    takiffFstMap g (z ⊗ₜ[ℂ] x) = z.fst • x := by
  rfl

/-- The scalar projection `z ⊗ₜ x ↦ z.fst • x` from `DualNumber ℂ ⊗[ℂ] g` onto `g` as a Lie
algebra homomorphism. -/
def takiffFstHom : (DualNumber ℂ ⊗[ℂ] g) →ₗ⁅ℂ⁆ g where
  toLinearMap := takiffFstMap g
  map_lie' {u v} := by
    change takiffFstMap g ⁅u, v⁆ = ⁅takiffFstMap g u, takiffFstMap g v⁆
    induction u using TensorProduct.inductionOn with
    | tmul z₁ x₁ =>
      induction v using TensorProduct.inductionOn with
      | tmul z₂ x₂ =>
        rw [LieAlgebra.ExtendScalars.bracket_tmul, takiffFstMap_tmul, takiffFstMap_tmul,
          takiffFstMap_tmul]
        simp [smul_lie, lie_smul, smul_smul, mul_comm]
      | add v₁ v₂ hv₁ hv₂ =>
        rw [lie_add, map_add, map_add, lie_add, hv₁, hv₂]
    | add u₁ u₂ hu₁ hu₂ =>
      rw [add_lie, map_add, map_add, add_lie, hu₁, hu₂]

@[simp, grind =]
theorem takiffFstHom_tmul (z : DualNumber ℂ) (x : g) :
    takiffFstHom g (z ⊗ₜ[ℂ] x) = z.fst • x := by
  rfl

theorem takiffFstHom_takiffBaseHom (x : g) :
    takiffFstHom g (takiffBaseHom g x) = x := by
  simp

theorem takiffBaseHom_injective : Function.Injective (takiffBaseHom g) :=
  Function.LeftInverse.injective (takiffFstHom_takiffBaseHom g)

theorem takiffFstHom_surjective : Function.Surjective (takiffFstHom g) :=
  Function.RightInverse.surjective (takiffFstHom_takiffBaseHom g)

/-- The infinitesimal coordinate map `z ⊗ₜ x ↦ z.snd • x` from `DualNumber ℂ ⊗[ℂ] g` to `g`. -/
def takiffSndMap : (DualNumber ℂ ⊗[ℂ] g) →ₗ[ℂ] g :=
  TensorProduct.lift <|
    LinearMap.mk₂ ℂ (fun (z : DualNumber ℂ) (x : g) ↦ z.snd • x)
      (fun z₁ z₂ x ↦ by simp [add_smul])
      (fun r z x ↦ by simp [smul_smul])
      (fun z x₁ x₂ ↦ by simp [smul_add])
      (fun r z x ↦ by simp [smul_smul, mul_comm])

@[simp, grind =]
theorem takiffSndMap_tmul (z : DualNumber ℂ) (x : g) :
    takiffSndMap g (z ⊗ₜ[ℂ] x) = z.snd • x := by
  rfl

theorem takiffSndMap_takiffBaseHom (x : g) :
    takiffSndMap g (takiffBaseHom g x) = 0 := by
  simp

/-- Every element `u` of `DualNumber ℂ ⊗[ℂ] g` decomposes as `1 ⊗ u₁ + ε ⊗ u₂`. -/
theorem takiff_eq_one_tmul_add_eps_tmul (u : DualNumber ℂ ⊗[ℂ] g) :
    u = (1 : DualNumber ℂ) ⊗ₜ[ℂ] takiffFstHom g u +
      DualNumber.eps ⊗ₜ[ℂ] takiffSndMap g u := by
  induction u using TensorProduct.inductionOn with
  | tmul z x =>
    have hz : z = z.fst • (1 : DualNumber ℂ) + z.snd • DualNumber.eps := by
      ext <;> simp
    rw [takiffFstHom_tmul, takiffSndMap_tmul, ← TensorProduct.smul_tmul,
      ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul, ← hz]
  | add u₁ u₂ hu₁ hu₂ =>
    simp only [map_add, TensorProduct.tmul_add]
    conv_lhs => rw [hu₁, hu₂]
    abel

/-- Explicit `ℂ`-linear isomorphism `(DualNumber ℂ ⊗[ℂ] g) ≃ₗ[ℂ] (g × g)` into scalar and
infinitesimal parts. -/
def takiffLinearEquivProd : (DualNumber ℂ ⊗[ℂ] g) ≃ₗ[ℂ] (g × g) where
  toFun u := (takiffFstHom g u, takiffSndMap g u)
  map_add' u v := by simp
  map_smul' c u := by simp
  invFun p := (1 : DualNumber ℂ) ⊗ₜ[ℂ] p.1 + DualNumber.eps ⊗ₜ[ℂ] p.2
  left_inv u := (takiff_eq_one_tmul_add_eps_tmul g u).symm
  right_inv p := by ext <;> simp

@[simp, grind =]
theorem takiffLinearEquivProd_apply (u : DualNumber ℂ ⊗[ℂ] g) :
    takiffLinearEquivProd g u = (takiffFstHom g u, takiffSndMap g u) := by
  rfl

@[simp, grind =]
theorem takiffLinearEquivProd_symm_apply (p : g × g) :
    (takiffLinearEquivProd g).symm p =
      (1 : DualNumber ℂ) ⊗ₜ[ℂ] p.1 + DualNumber.eps ⊗ₜ[ℂ] p.2 := by
  rfl

theorem takiffSndMap_bracket_one_tmul (x : g) (u : DualNumber ℂ ⊗[ℂ] g) :
    takiffSndMap g ⁅(1 : DualNumber ℂ) ⊗ₜ[ℂ] x, u⁆ = ⁅x, takiffSndMap g u⁆ := by
  induction u using TensorProduct.inductionOn with
  | tmul z y =>
    rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, takiffSndMap_tmul, takiffSndMap_tmul,
      lie_smul]
  | add u₁ u₂ hu₁ hu₂ =>
    simp only [lie_add, map_add, hu₁, hu₂]

/-- Under `takiffLinearEquivProd g`, the adjoint action of `1 ⊗ x` is the diagonal adjoint
action on `g × g`. -/
theorem takiffLinearEquivProd_bracket_one_tmul (x : g) (u : DualNumber ℂ ⊗[ℂ] g) :
    takiffLinearEquivProd g ⁅(1 : DualNumber ℂ) ⊗ₜ[ℂ] x, u⁆ =
      ⁅x, takiffLinearEquivProd g u⁆ := by
  ext
  · change takiffFstHom g ⁅takiffBaseHom g x, u⁆ = ⁅x, takiffFstHom g u⁆
    rw [LieHom.map_lie, takiffFstHom_takiffBaseHom]
  · exact takiffSndMap_bracket_one_tmul g x u

/-- The base Lie subalgebra `1 ⊗ g` inside the Takiff algebra `DualNumber ℂ ⊗[ℂ] g`. -/
def takiffBaseSubalgebra : LieSubalgebra ℂ (DualNumber ℂ ⊗[ℂ] g) :=
  (takiffBaseHom g).range

theorem takiffBaseSubalgebra_def :
    takiffBaseSubalgebra g = (takiffBaseHom g).range := by
  rfl

theorem mem_takiffBaseSubalgebra_iff {u : DualNumber ℂ ⊗[ℂ] g} :
    u ∈ takiffBaseSubalgebra g ↔ ∃ x : g, (1 : DualNumber ℂ) ⊗ₜ[ℂ] x = u := by
  rw [takiffBaseSubalgebra_def, LieHom.mem_range]
  simp only [takiffBaseHom_apply]

theorem mem_takiffBaseSubalgebra_iff_snd {u : DualNumber ℂ ⊗[ℂ] g} :
    u ∈ takiffBaseSubalgebra g ↔ takiffSndMap g u = 0 := by
  constructor
  · intro hu
    obtain ⟨x, rfl⟩ := (mem_takiffBaseSubalgebra_iff g).mp hu
    exact takiffSndMap_takiffBaseHom g x
  · intro h
    rw [mem_takiffBaseSubalgebra_iff]
    refine ⟨takiffFstHom g u, ?_⟩
    conv_rhs => rw [takiff_eq_one_tmul_add_eps_tmul g u]
    rw [h, TensorProduct.tmul_zero, add_zero]

/-- Canonical Lie algebra isomorphism `g ≃ₗ⁅ℂ⁆ takiffBaseSubalgebra g`. -/
noncomputable def takiffBaseEquiv : g ≃ₗ⁅ℂ⁆ takiffBaseSubalgebra g :=
  LieHom.equivRangeOfInjective (takiffBaseHom g) (takiffBaseHom_injective g)

@[simp, grind =]
theorem takiffBaseEquiv_apply (x : g) :
    (takiffBaseEquiv g x : DualNumber ℂ ⊗[ℂ] g) = (1 : DualNumber ℂ) ⊗ₜ[ℂ] x := by
  rfl

@[simp, grind =]
theorem takiffBaseEquiv_symm_apply (x : takiffBaseSubalgebra g) :
    (takiffBaseEquiv g).symm x = takiffFstHom g x.1 := by
  rw [LieEquiv.symm_apply_eq]
  ext
  obtain ⟨y, hy⟩ := (mem_takiffBaseSubalgebra_iff g).mp x.2
  rw [takiffBaseEquiv_apply, ← hy, takiffFstHom_tmul]
  simp

/-- A finite-dimensional complex Lie algebra yields a finite-dimensional Takiff algebra
`DualNumber ℂ ⊗[ℂ] g`. -/
theorem finiteDimensional_takiff [FiniteDimensional ℂ g] :
    FiniteDimensional ℂ (DualNumber ℂ ⊗[ℂ] g) := by
  have _inst : FiniteDimensional ℂ (DualNumber ℂ) := TauCeti.dualNumberModuleFinite ℂ
  exact Module.Finite.tensorProduct (R := ℂ) (M := DualNumber ℂ) (N := g)

/-- When `g` is finite-dimensional and semisimple over `ℂ`, its base subalgebra
`takiffBaseSubalgebra g` in `DualNumber ℂ ⊗[ℂ] g` is semisimple. -/
theorem isSemisimple_takiffBaseSubalgebra [FiniteDimensional ℂ g]
    [LieAlgebra.IsSemisimple ℂ g] :
    LieAlgebra.IsSemisimple ℂ (takiffBaseSubalgebra g) := by
  have _instFin : FiniteDimensional ℂ (takiffBaseSubalgebra g) :=
    (takiffBaseEquiv g).toLinearEquiv.finiteDimensional
  have _instKill : LieAlgebra.IsKilling ℂ g := isKilling_of_isSemisimple
  have _instKillSub : LieAlgebra.IsKilling ℂ (takiffBaseSubalgebra g) :=
    LieAlgebra.isKilling_of_equiv (takiffBaseEquiv g)
  exact inferInstance

/-- The nilpotent ideal `V = ε ⊗ g` in the Takiff algebra `DualNumber ℂ ⊗[ℂ] g`, realized as the
kernel of the scalar projection `takiffFstHom g`. -/
def takiffNilIdeal : LieIdeal ℂ (DualNumber ℂ ⊗[ℂ] g) :=
  (takiffFstHom g).ker

theorem takiffNilIdeal_def :
    takiffNilIdeal g = (takiffFstHom g).ker := by
  rfl

theorem mem_takiffNilIdeal_iff {u : DualNumber ℂ ⊗[ℂ] g} :
    u ∈ takiffNilIdeal g ↔ takiffFstHom g u = 0 := by
  rw [takiffNilIdeal_def, LieHom.mem_ker]

theorem eps_tmul_mem_takiffNilIdeal (x : g) :
    DualNumber.eps ⊗ₜ[ℂ] x ∈ takiffNilIdeal g := by
  rw [mem_takiffNilIdeal_iff, takiffFstHom_tmul]
  simp

theorem mem_takiffNilIdeal_iff_exists_eps_tmul {u : DualNumber ℂ ⊗[ℂ] g} :
    u ∈ takiffNilIdeal g ↔ ∃ x : g, DualNumber.eps ⊗ₜ[ℂ] x = u := by
  constructor
  · intro hu
    refine ⟨takiffSndMap g u, ?_⟩
    conv_rhs => rw [takiff_eq_one_tmul_add_eps_tmul g u]
    rw [(mem_takiffNilIdeal_iff g).mp hu, TensorProduct.tmul_zero, zero_add]
  · rintro ⟨x, rfl⟩
    exact eps_tmul_mem_takiffNilIdeal g x

/-- Action of `1 ⊗ x` on `ε ⊗ y` is `[x, y] ⊗ ε` (`main.tex` line 606). -/
private theorem bracket_one_tmul_eps_tmul (x y : g) :
    ⁅(1 : DualNumber ℂ) ⊗ₜ[ℂ] x, (DualNumber.eps : DualNumber ℂ) ⊗ₜ[ℂ] y⁆ =
      (DualNumber.eps : DualNumber ℂ) ⊗ₜ[ℂ] ⁅x, y⁆ := by
  rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul]

/-- The ideal `takiffNilIdeal g` is `ℂ`-linearly isomorphic to `g`, intertwining the adjoint
action of `1 ⊗ x` with `⁅x, ·⁆`. -/
def takiffNilEquiv : ↥(takiffNilIdeal g) ≃ₗ[ℂ] g where
  toFun u := takiffSndMap g u.1
  map_add' u v := by simp
  map_smul' c u := by simp
  invFun x := ⟨DualNumber.eps ⊗ₜ[ℂ] x, eps_tmul_mem_takiffNilIdeal g x⟩
  left_inv u := by
    ext
    conv_rhs => rw [takiff_eq_one_tmul_add_eps_tmul g u.1]
    rw [(mem_takiffNilIdeal_iff g).mp u.2, TensorProduct.tmul_zero, zero_add]
  right_inv x := by simp

@[simp, grind =]
theorem takiffNilEquiv_apply (u : takiffNilIdeal g) :
    takiffNilEquiv g u = takiffSndMap g u.1 := by
  rfl

@[simp, grind =]
theorem takiffNilEquiv_symm_apply (x : g) :
    ((takiffNilEquiv g).symm x : DualNumber ℂ ⊗[ℂ] g) = DualNumber.eps ⊗ₜ[ℂ] x := by
  rfl

theorem takiffNilEquiv_bracket (x : g) (u : takiffNilIdeal g) :
    takiffNilEquiv g ⁅(1 : DualNumber ℂ) ⊗ₜ[ℂ] x, u⁆ = ⁅x, takiffNilEquiv g u⁆ := by
  change takiffSndMap g ⁅(1 : DualNumber ℂ) ⊗ₜ[ℂ] x, u.1⁆ = ⁅x, takiffSndMap g u.1⁆
  exact takiffSndMap_bracket_one_tmul g x u.1

/-- The ideal `takiffNilIdeal g` (`ε ⊗ g`) is abelian. -/
theorem isLieAbelian_takiffNilIdeal : IsLieAbelian (takiffNilIdeal g) := by
  refine ⟨fun u v ↦ ?_⟩
  ext
  change ⁅u.1, v.1⁆ = 0
  obtain ⟨x, hx⟩ := (mem_takiffNilIdeal_iff_exists_eps_tmul g).mp u.2
  obtain ⟨y, hy⟩ := (mem_takiffNilIdeal_iff_exists_eps_tmul g).mp v.2
  rw [← hx, ← hy, LieAlgebra.ExtendScalars.bracket_tmul, DualNumber.eps_mul_eps,
    TensorProduct.zero_tmul]

/-- Complementary decomposition `g̃ = V ⊕ g` as `ℂ`-submodules. -/
theorem isCompl_takiffNilIdeal_takiffBaseSubalgebra :
    IsCompl (takiffNilIdeal g).toSubmodule (takiffBaseSubalgebra g).toSubmodule := by
  refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun u hu ↦ ?_),
    codisjoint_iff.mpr (eq_top_iff.mpr fun u _ ↦ ?_)⟩
  · rcases hu with ⟨hu1, hu2⟩
    have hfst : takiffFstHom g u = 0 := (mem_takiffNilIdeal_iff g).mp hu1
    have hsnd : takiffSndMap g u = 0 := (mem_takiffBaseSubalgebra_iff_snd g).mp hu2
    rw [Submodule.mem_bot]
    calc
      u = (1 : DualNumber ℂ) ⊗ₜ[ℂ] takiffFstHom g u +
            DualNumber.eps ⊗ₜ[ℂ] takiffSndMap g u := takiff_eq_one_tmul_add_eps_tmul g u
      _ = 0 := by simp [hfst, hsnd]
  · refine Submodule.mem_sup.mpr ⟨DualNumber.eps ⊗ₜ[ℂ] takiffSndMap g u,
      eps_tmul_mem_takiffNilIdeal g (takiffSndMap g u),
      (1 : DualNumber ℂ) ⊗ₜ[ℂ] takiffFstHom g u,
      (mem_takiffBaseSubalgebra_iff g).mpr ⟨takiffFstHom g u, rfl⟩, ?_⟩
    rw [add_comm]
    exact (takiff_eq_one_tmul_add_eps_tmul g u).symm

/-- Semidirect-product recognition of the Takiff algebra `g̃ = (ε ⊗ g) ⋊ (1 ⊗ g)` via
`LieIdeal.semiDirectSumEquiv` (`main.tex` lines 600–607). -/
noncomputable def takiffSemiDirectEquiv :
    (↥(takiffNilIdeal g) ⋊⁅(LieIdeal.ad (takiffNilIdeal g)).comp
      (takiffBaseSubalgebra g).incl⁆ ↥(takiffBaseSubalgebra g)) ≃ₗ⁅ℂ⁆
      (DualNumber ℂ ⊗[ℂ] g) :=
  LieIdeal.semiDirectSumEquiv (takiffNilIdeal g) (takiffBaseSubalgebra g)
    (isCompl_takiffNilIdeal_takiffBaseSubalgebra g)

@[simp, grind =]
theorem takiffSemiDirectEquiv_apply
    (z : ↥(takiffNilIdeal g) ⋊⁅(LieIdeal.ad (takiffNilIdeal g)).comp
      (takiffBaseSubalgebra g).incl⁆ ↥(takiffBaseSubalgebra g)) :
    takiffSemiDirectEquiv g z = (z.left : DualNumber ℂ ⊗[ℂ] g) + (z.right : DualNumber ℂ ⊗[ℂ] g) :=
  LieIdeal.semiDirectSumEquiv_apply (takiffNilIdeal g) (takiffBaseSubalgebra g)
    (isCompl_takiffNilIdeal_takiffBaseSubalgebra g) z

theorem takiffSemiDirectEquiv_inl (v : takiffNilIdeal g) :
    takiffSemiDirectEquiv g (LieAlgebra.SemiDirectSum.inl _ v) = (v : DualNumber ℂ ⊗[ℂ] g) :=
  LieIdeal.semiDirectSumEquiv_inl (takiffNilIdeal g) (takiffBaseSubalgebra g)
    (isCompl_takiffNilIdeal_takiffBaseSubalgebra g) v

theorem takiffSemiDirectEquiv_inr (x : takiffBaseSubalgebra g) :
    takiffSemiDirectEquiv g (LieAlgebra.SemiDirectSum.inr _ x) = (x : DualNumber ℂ ⊗[ℂ] g) :=
  LieIdeal.semiDirectSumEquiv_inr (takiffNilIdeal g) (takiffBaseSubalgebra g)
    (isCompl_takiffNilIdeal_takiffBaseSubalgebra g) x

/-- Explicit semidirect bracket `[x + v, y + w] = [x, y] + [x, w] - [y, v]` in
`DualNumber ℂ ⊗[ℂ] g` (`main.tex` line 602). -/
theorem takiff_bracket_decompose (x y : takiffBaseSubalgebra g) (v w : takiffNilIdeal g) :
    ⁅(x : DualNumber ℂ ⊗[ℂ] g) + v, (y : DualNumber ℂ ⊗[ℂ] g) + w⁆ =
      ⁅(x : DualNumber ℂ ⊗[ℂ] g), (y : DualNumber ℂ ⊗[ℂ] g)⁆ +
        ⁅(x : DualNumber ℂ ⊗[ℂ] g), (w : DualNumber ℂ ⊗[ℂ] g)⁆ -
        ⁅(y : DualNumber ℂ ⊗[ℂ] g), (v : DualNumber ℂ ⊗[ℂ] g)⁆ := by
  have hvw : ⁅(v : DualNumber ℂ ⊗[ℂ] g), (w : DualNumber ℂ ⊗[ℂ] g)⁆ = 0 := by
    have h0 := (isLieAbelian_takiffNilIdeal g).trivial v w
    exact congrArg Subtype.val h0
  rw [add_lie, lie_add, lie_add, hvw, add_zero,
    ← lie_skew (v : DualNumber ℂ ⊗[ℂ] g) (y : DualNumber ℂ ⊗[ℂ] g)]
  abel

end Decomposition

/-! ### Faithfulness and triviality of symmetric biderivations (§4.3) -/

section MainTheorem

/-- As a `takiffBaseSubalgebra g`-module, the Takiff algebra `DualNumber ℂ ⊗[ℂ] g` is isomorphic
to `takiffBaseSubalgebra g × takiffBaseSubalgebra g` (`V ⊕ V` in `main.tex` line 615). -/
noncomputable def takiffModuleEquivProdSubalgebra (g : Type*) [LieRing g] [LieAlgebra ℂ g] :
    (DualNumber ℂ ⊗[ℂ] g) ≃ₗ⁅ℂ, takiffBaseSubalgebra g⁆
      (takiffBaseSubalgebra g × takiffBaseSubalgebra g) where
  toFun u := (takiffBaseEquiv g (takiffFstHom g u), takiffBaseEquiv g (takiffSndMap g u))
  map_add' u v := by simp
  map_smul' c u := by simp
  map_lie' {a u} := by
    obtain ⟨x, hx⟩ := (mem_takiffBaseSubalgebra_iff g).mp a.2
    have ha : (a : DualNumber ℂ ⊗[ℂ] g) = (1 : DualNumber ℂ) ⊗ₜ[ℂ] x := hx.symm
    ext <;> simp only [lie_prod_apply, LieSubalgebra.coe_bracket_of_module]
    · change (takiffBaseEquiv g (takiffFstHom g ⁅(a : DualNumber ℂ ⊗[ℂ] g), u⁆) :
        DualNumber ℂ ⊗[ℂ] g) =
          ⁅(a : DualNumber ℂ ⊗[ℂ] g),
            (takiffBaseEquiv g (takiffFstHom g u) : DualNumber ℂ ⊗[ℂ] g)⁆
      rw [ha, ← takiffBaseHom_apply, LieHom.map_lie, takiffFstHom_takiffBaseHom]
      simp [LieAlgebra.ExtendScalars.bracket_tmul]
    · change (takiffBaseEquiv g (takiffSndMap g ⁅(a : DualNumber ℂ ⊗[ℂ] g), u⁆) :
        DualNumber ℂ ⊗[ℂ] g) =
          ⁅(a : DualNumber ℂ ⊗[ℂ] g),
            (takiffBaseEquiv g (takiffSndMap g u) : DualNumber ℂ ⊗[ℂ] g)⁆
      rw [ha, takiffSndMap_bracket_one_tmul]
      simp [LieAlgebra.ExtendScalars.bracket_tmul]
  invFun p :=
    (1 : DualNumber ℂ) ⊗ₜ[ℂ] (takiffBaseEquiv g).symm p.1 +
      DualNumber.eps ⊗ₜ[ℂ] (takiffBaseEquiv g).symm p.2
  left_inv u := by
    simp only [LieEquiv.symm_apply_apply]
    exact (takiff_eq_one_tmul_add_eps_tmul g u).symm
  right_inv p := by
    ext
    · obtain ⟨x, hx⟩ := (mem_takiffBaseSubalgebra_iff g).mp p.1.2
      simp only [takiffFstHom_tmul, map_add, takiffBaseEquiv_symm_apply, ← hx]
      simp
    · obtain ⟨x, hx⟩ := (mem_takiffBaseSubalgebra_iff g).mp p.2.2
      simp only [takiffSndMap_tmul, map_add, takiffBaseEquiv_symm_apply, ← hx]
      simp

@[simp, grind =]
theorem takiffModuleEquivProdSubalgebra_apply (g : Type*) [LieRing g] [LieAlgebra ℂ g]
    (u : DualNumber ℂ ⊗[ℂ] g) :
    takiffModuleEquivProdSubalgebra g u =
      (takiffBaseEquiv g (takiffFstHom g u), takiffBaseEquiv g (takiffSndMap g u)) := by
  rfl

/-- For a finite-dimensional complex semisimple Lie algebra `g`, the base subalgebra
`takiffBaseSubalgebra g` acts faithfully on `DualNumber ℂ ⊗[ℂ] g` (`Z_{g̃}(g) = 0`). -/
theorem isFaithfulModule_takiffBaseSubalgebra
    {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [LieAlgebra.IsSemisimple ℂ g] :
    IsFaithfulModule ℂ (takiffBaseSubalgebra g) (DualNumber ℂ ⊗[ℂ] g) := by
  have _instSemi : LieAlgebra.IsSemisimple ℂ (takiffBaseSubalgebra g) :=
    isSemisimple_takiffBaseSubalgebra g
  have _instTriv : LieAlgebra.HasTrivialRadical ℂ (takiffBaseSubalgebra g) := inferInstance
  have hcent : LieAlgebra.center ℂ (takiffBaseSubalgebra g) = ⊥ :=
    LieAlgebra.center_eq_bot ℂ (takiffBaseSubalgebra g)
  rw [isFaithfulModule_iff]
  intro u hu
  let e := takiffModuleEquivProdSubalgebra g
  have hprod : ∀ x : takiffBaseSubalgebra g, ⁅x, e u⁆ = 0 := fun x ↦ by
    rw [← LieModuleEquiv.coe_toLieModuleHom, ← LieModuleHom.map_lie, hu x, map_zero]
  have h1 : (e u).1 ∈ LieAlgebra.center ℂ (takiffBaseSubalgebra g) := by
    rw [LieModule.mem_maxTrivSubmodule]
    intro x
    exact congrArg Prod.fst (hprod x)
  have h2 : (e u).2 ∈ LieAlgebra.center ℂ (takiffBaseSubalgebra g) := by
    rw [LieModule.mem_maxTrivSubmodule]
    intro x
    exact congrArg Prod.snd (hprod x)
  rw [hcent, LieSubmodule.mem_bot] at h1 h2
  have heu : e u = 0 := Prod.ext h1 h2
  exact e.injective (heu.trans (map_zero e).symm)

/-- **Theorem of Section 4.3 (`main.tex` lines 610–616)**: every symmetric biderivation from the
Takiff algebra `DualNumber ℂ ⊗[ℂ] g` associated to a finite-dimensional complex semisimple Lie
algebra `g` into a finite-dimensional `(DualNumber ℂ ⊗[ℂ] g)`-module `V` is trivial. -/
theorem symmetric_biderivation_takiff_eq_zero
    {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [LieAlgebra.IsSemisimple ℂ g]
    [AddCommGroup V] [Module ℂ V] [LieRingModule (DualNumber ℂ ⊗[ℂ] g) V]
    [LieModule ℂ (DualNumber ℂ ⊗[ℂ] g) V] [FiniteDimensional ℂ V]
    {δ : (DualNumber ℂ ⊗[ℂ] g) →ₗ[ℂ] (DualNumber ℂ ⊗[ℂ] g) →ₗ[ℂ] V}
    (hδ : IsSymmetricBiderivation δ) : δ = 0 := by
  have _instFin : FiniteDimensional ℂ (DualNumber ℂ ⊗[ℂ] g) := finiteDimensional_takiff g
  have _instSemi : LieAlgebra.IsSemisimple ℂ (takiffBaseSubalgebra g) :=
    isSemisimple_takiffBaseSubalgebra g
  exact symmetric_biderivation_eq_zero_of_isFaithfulSubalgebra (takiffBaseSubalgebra g)
    isFaithfulModule_takiffBaseSubalgebra hδ

/-- **Adjoint specialization of Section 4.3**: every symmetric biderivation on the Takiff algebra
`DualNumber ℂ ⊗[ℂ] g` (with `g` finite-dimensional complex semisimple) is zero. -/
theorem symmetric_biderivation_takiff_adjoint_eq_zero
    {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [LieAlgebra.IsSemisimple ℂ g]
    {δ : (DualNumber ℂ ⊗[ℂ] g) →ₗ[ℂ] (DualNumber ℂ ⊗[ℂ] g) →ₗ[ℂ] (DualNumber ℂ ⊗[ℂ] g)}
    (hδ : IsSymmetricBiderivation δ) : δ = 0 := by
  have _instFin : FiniteDimensional ℂ (DualNumber ℂ ⊗[ℂ] g) := finiteDimensional_takiff g
  exact symmetric_biderivation_takiff_eq_zero hδ

/-- Transport of Section 4.3 along `takiffPolyQuotEquiv`: every symmetric biderivation from
`(ℂ[X] ⧸ Ideal.span {X ^ 2}) ⊗[ℂ] g` into a finite-dimensional module `V` vanishes. -/
theorem symmetric_biderivation_takiffPolyQuot_eq_zero
    {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [LieAlgebra.IsSemisimple ℂ g] [AddCommGroup V] [Module ℂ V]
    [LieRingModule ((ℂ[X] ⧸ Ideal.span (Set.singleton (Polynomial.X ^ 2 : ℂ[X]))) ⊗[ℂ] g) V]
    [LieModule ℂ ((ℂ[X] ⧸ Ideal.span (Set.singleton (Polynomial.X ^ 2 : ℂ[X]))) ⊗[ℂ] g) V]
    [FiniteDimensional ℂ V]
    {δ : ((ℂ[X] ⧸ Ideal.span (Set.singleton (Polynomial.X ^ 2 : ℂ[X]))) ⊗[ℂ] g) →ₗ[ℂ]
      ((ℂ[X] ⧸ Ideal.span (Set.singleton (Polynomial.X ^ 2 : ℂ[X]))) ⊗[ℂ] g) →ₗ[ℂ] V}
    (hδ : IsSymmetricBiderivation δ) : δ = 0 := by
  let e := takiffPolyQuotEquiv g
  let _instRing : LieRingModule (DualNumber ℂ ⊗[ℂ] g) V :=
    LieRingModule.compLieHom V e.symm.toLieHom
  let _instMod : LieModule ℂ (DualNumber ℂ ⊗[ℂ] g) V :=
    LieModule.compLieHom V e.symm.toLieHom
  let δ' : (DualNumber ℂ ⊗[ℂ] g) →ₗ[ℂ] (DualNumber ℂ ⊗[ℂ] g) →ₗ[ℂ] V :=
    LinearMap.mk₂ ℂ (fun x y ↦ δ (e.symm x) (e.symm y))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  have hδ' : IsSymmetricBiderivation δ' := by
    rw [isSymmetricBiderivation_iff, isBiderivation_iff] at hδ ⊢
    refine ⟨⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩, fun x y ↦ ?_⟩
    · simp only [δ', LinearMap.mk₂_apply, LieEquiv.map_lie]
      exact hδ.1.1 (e.symm x) (e.symm y) (e.symm z)
    · simp only [δ', LinearMap.mk₂_apply, LieEquiv.map_lie]
      exact hδ.1.2 (e.symm x) (e.symm y) (e.symm z)
    · simp only [δ', LinearMap.mk₂_apply]
      exact hδ.2 (e.symm x) (e.symm y)
  have hzero : δ' = 0 := symmetric_biderivation_takiff_eq_zero (V := V) hδ'
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  have hxy := LinearMap.congr_fun (LinearMap.congr_fun hzero (e x)) (e y)
  simpa [δ'] using hxy

/-- Adjoint specialization of Section 4.3 on the truncated polynomial presentation
`(ℂ[X] ⧸ Ideal.span {X ^ 2}) ⊗[ℂ] g`. -/
theorem symmetric_biderivation_takiffPolyQuot_adjoint_eq_zero
    {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [LieAlgebra.IsSemisimple ℂ g]
    {δ : ((ℂ[X] ⧸ Ideal.span ({Polynomial.X ^ 2} : Set ℂ[X])) ⊗[ℂ] g) →ₗ[ℂ]
      ((ℂ[X] ⧸ Ideal.span ({Polynomial.X ^ 2} : Set ℂ[X])) ⊗[ℂ] g) →ₗ[ℂ]
      ((ℂ[X] ⧸ Ideal.span ({Polynomial.X ^ 2} : Set ℂ[X])) ⊗[ℂ] g)}
    (hδ : IsSymmetricBiderivation δ) : δ = 0 := by
  have _instFinTakiff : FiniteDimensional ℂ (DualNumber ℂ ⊗[ℂ] g) := finiteDimensional_takiff g
  have _instFin : FiniteDimensional ℂ
      ((ℂ[X] ⧸ Ideal.span ({Polynomial.X ^ 2} : Set ℂ[X])) ⊗[ℂ] g) :=
    (takiffPolyQuotEquiv g).toLinearEquiv.symm.finiteDimensional
  exact symmetric_biderivation_takiffPolyQuot_eq_zero hδ

end MainTheorem

/-! ### Non-vacuity witness on `DualNumber ℂ ⊗[ℂ] sl₂(ℂ)` -/

section NonVacuity

/-- For any nontrivial Lie algebra `g`, `takiffNilIdeal g` (`ε ⊗ g`) is nonzero. -/
theorem takiffNilIdeal_ne_bot (g : Type*) [LieRing g] [LieAlgebra ℂ g] [Nontrivial g] :
    takiffNilIdeal g ≠ ⊥ := by
  obtain ⟨x, hx⟩ := exists_ne (0 : g)
  intro hbot
  have hmem : DualNumber.eps ⊗ₜ[ℂ] x ∈ (⊥ : LieIdeal ℂ (DualNumber ℂ ⊗[ℂ] g)) :=
    hbot ▸ eps_tmul_mem_takiffNilIdeal g x
  rw [LieSubmodule.mem_bot] at hmem
  have hsnd := congrArg (takiffSndMap g) hmem
  simp [hx] at hsnd

/-- For any nontrivial Lie algebra `g`, `DualNumber ℂ ⊗[ℂ] g` does not have trivial radical. -/
theorem not_hasTrivialRadical_takiff (g : Type*) [LieRing g] [LieAlgebra ℂ g] [Nontrivial g] :
    ¬ LieAlgebra.HasTrivialRadical ℂ (DualNumber ℂ ⊗[ℂ] g) := by
  intro htriv
  rw [LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals] at htriv
  have hbot : takiffNilIdeal g = ⊥ :=
    htriv (takiffNilIdeal g) (isLieAbelian_takiffNilIdeal g)
  exact takiffNilIdeal_ne_bot g hbot

/-- For any nontrivial Lie algebra `g`, `DualNumber ℂ ⊗[ℂ] g` is not semisimple. -/
theorem not_isSemisimple_takiff (g : Type*) [LieRing g] [LieAlgebra ℂ g] [Nontrivial g] :
    ¬ LieAlgebra.IsSemisimple ℂ (DualNumber ℂ ⊗[ℂ] g) := by
  intro hsemi
  have _instTriv : LieAlgebra.HasTrivialRadical ℂ (DualNumber ℂ ⊗[ℂ] g) := inferInstance
  exact not_hasTrivialRadical_takiff g _instTriv

/-- **Non-vacuity witness**: the Takiff algebra `DualNumber ℂ ⊗[ℂ] sl (Fin 2) ℂ` is not
semisimple (because `takiffNilIdeal` is a nonzero abelian ideal). -/
theorem not_isSemisimple_takiff_sl2 :
    ¬ LieAlgebra.IsSemisimple ℂ
      (DualNumber ℂ ⊗[ℂ] LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) := by
  have hnonab : ¬ IsLieAbelian (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :=
    LieAlgebra.SpecialLinear.sl_non_abelian (Fin 2) ℂ (by decide)
  have _instNontriv : Nontrivial (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) := by
    refine not_subsingleton_iff_nontrivial.mp fun hsub ↦ hnonab ?_
    refine ⟨fun x y ↦ ?_⟩
    rw [Subsingleton.elim x y, lie_self]
  exact not_isSemisimple_takiff (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)

/-- Joint witness on `DualNumber ℂ ⊗[ℂ] sl (Fin 2) ℂ`: it is finite-dimensional and not
semisimple, yet every symmetric biderivation on it vanishes by
`symmetric_biderivation_takiff_adjoint_eq_zero`. -/
theorem takiff_sl2_nonsemisimple_witness :
    let L := DualNumber ℂ ⊗[ℂ] LieAlgebra.SpecialLinear.sl (Fin 2) ℂ
    FiniteDimensional ℂ L ∧ ¬ LieAlgebra.IsSemisimple ℂ L ∧
      ∀ δ : L →ₗ[ℂ] L →ₗ[ℂ] L, IsSymmetricBiderivation δ → δ = 0 := by
  intro L
  have _instKill : LieAlgebra.IsKilling ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :=
    isKilling_sl2C
  have _instSemi : LieAlgebra.IsSemisimple ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :=
    inferInstance
  have _instFin : FiniteDimensional ℂ L :=
    finiteDimensional_takiff (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
  refine ⟨_instFin, not_isSemisimple_takiff_sl2, fun δ hδ ↦ ?_⟩
  exact symmetric_biderivation_takiff_adjoint_eq_zero hδ

end NonVacuity

end Papers.arxiv_2407_05581
