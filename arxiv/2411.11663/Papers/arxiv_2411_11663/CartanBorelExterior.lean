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

public import Papers.arxiv_2411_11663.CliffordCohomology
public import TauCeti.LinearAlgebra.CliffordAlgebra.PBW

import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Papers.arxiv_2411_11663.Examples
import TauCeti.LinearAlgebra.CliffordAlgebra.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic

/-!
# Cartan–Borel Theorem via `gr α` on `(⋀ 𝔭)^𝔨` and `(⋀ 𝔭^*)^𝔨`

This module formalizes, under standard Lean axioms, the Lie derivation action of
`𝔨 = leviSubalgebra n k` on the exterior algebras `⋀ 𝔭` and `⋀ 𝔭^*`, its intertwining with the
adjoint commutator `[α(X), -]` under Chevalley's linear equivalence `CliffordAlgebra.equivExterior`,
the associated graded product compatibility for `extComp`, and the Cartan–Borel algebra isomorphism
`\eqref{thmCB}` (`ℂ[𝔱^*]^{W_𝔨} / I_+ ≃ₐ[ℂ] (⋀ 𝔭)^𝔨 ≃ₐ[ℂ] (⋀ 𝔭^*)^𝔨`) induced by `gr α`.

## Main declarations

- `Papers.arxiv_2411_11663.exteriorDeriv`,
  `Papers.arxiv_2411_11663.exteriorDeriv_ι`,
  `Papers.arxiv_2411_11663.exteriorDeriv_mul`,
  `Papers.arxiv_2411_11663.exteriorDeriv_lie`,
  `Papers.arxiv_2411_11663.exteriorDeriv_contractLeft`.
- `Papers.arxiv_2411_11663.exteriorInvariants`,
  `Papers.arxiv_2411_11663.exteriorDualInvariants`,
  `Papers.arxiv_2411_11663.equivExterior_intertwines_ad`,
  `Papers.arxiv_2411_11663.cliffordInvariantsEquivExteriorInvariants`,
  `Papers.arxiv_2411_11663.finrank_exteriorInvariants`,
  `Papers.arxiv_2411_11663.isotropyBilinEquivDual`,
  `Papers.arxiv_2411_11663.exteriorInvariantsEquivDual`.
- `Papers.arxiv_2411_11663.extComp`,
  `Papers.arxiv_2411_11663.extComp_mul_extComp_eq_extComp_equivExterior`.
- `Papers.arxiv_2411_11663.grAlphaSchur`,
  `Papers.arxiv_2411_11663.grAlphaSchur_wedge_eq_cliffordMul_extComp`,
  `Papers.arxiv_2411_11663.grAlphaSchur_mul`,
  `Papers.arxiv_2411_11663.grAlphaSchurBasis`,
  `Papers.arxiv_2411_11663.schubertRingEquivExteriorInvariants`,
  `Papers.arxiv_2411_11663.cartanBorelAlgEquiv`,
  `Papers.arxiv_2411_11663.cartanBorelDualAlgEquiv`.

## Source correspondence

- `main.tex` (`arXiv:2411.11663v1`):
  - Section 1, `\eqref{thmCB}` (lines 549–556, 574–580, 602–604): `exteriorInvariants`,
    `exteriorDualInvariants`, `exteriorInvariantsEquivDual`, `grAlphaSchur`,
    `grAlphaSchurBasis`, `cartanBorelAlgEquiv`, `cartanBorelDualAlgEquiv`.
  - Section 2, proof of Theorem 1.5 (lines 763–773): `extComp_mul_extComp_eq_extComp_equivExterior`,
    `grAlphaSchur_wedge_eq_cliffordMul_extComp`, `grAlphaSchur_mul`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_11663

open Matrix Module CliffordAlgebra
open scoped DirectSum

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Exterior Algebra Derivations and `𝔨`-Invariants `(⋀ 𝔭)^𝔨`, `(⋀ 𝔭^*)^𝔨` -/

section ExteriorDerivAndInvariants

private def exteriorDerivMat {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] M) : M →ₗ[R] Matrix (Fin 2) (Fin 2) (ExteriorAlgebra R M) where
  toFun m :=
    Matrix.of ![![ExteriorAlgebra.ι R m, ExteriorAlgebra.ι R (f m)], ![0, ExteriorAlgebra.ι R m]]
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [map_add]
  map_smul' r x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [map_smul]

private theorem exteriorDerivMat_mul_self {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] M) (m : M) :
    exteriorDerivMat f m * exteriorDerivMat f m = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [exteriorDerivMat, Matrix.mul_apply, Fin.sum_univ_two, ExteriorAlgebra.ι_add_mul_swap]

private def exteriorDerivLift {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] M) :
    ExteriorAlgebra R M →ₐ[R] Matrix (Fin 2) (Fin 2) (ExteriorAlgebra R M) :=
  ExteriorAlgebra.lift R ⟨exteriorDerivMat f, exteriorDerivMat_mul_self f⟩

private theorem exteriorDerivLift_diag {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] M) (a : ExteriorAlgebra R M) :
    exteriorDerivLift f a 0 0 = a ∧ exteriorDerivLift f a 1 1 = a ∧
      exteriorDerivLift f a 1 0 = 0 := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r =>
    simp [exteriorDerivLift, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply]
  | ι m =>
    simp [exteriorDerivLift, exteriorDerivMat]
  | mul x y hx hy =>
    simp only [map_mul, Matrix.mul_apply, Fin.sum_univ_two, hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1,
      hy.2.2, mul_zero, zero_mul, add_zero, zero_add, and_self]
  | add x y hx hy =>
    simp [map_add, hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2]

/-- Canonical degree-`0` derivation `D_f` on `ExteriorAlgebra R M` extending a linear map
`f : M →ₗ[R] M`. -/
def exteriorDeriv {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (f : M →ₗ[R] M) :
    ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M where
  toFun a := exteriorDerivLift f a 0 1
  map_add' x y := by simp [map_add]
  map_smul' r x := by simp [map_smul]

/-- Evaluates `exteriorDeriv f` on a generator `ExteriorAlgebra.ι R m`. -/
@[simp, grind =] theorem exteriorDeriv_ι {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (f : M →ₗ[R] M) (m : M) :
    exteriorDeriv f (ExteriorAlgebra.ι R m) = ExteriorAlgebra.ι R (f m) := by
  rw [exteriorDeriv, LinearMap.coe_mk, AddHom.coe_mk, exteriorDerivLift,
    ExteriorAlgebra.lift_ι_apply]
  rfl

/-- `exteriorDeriv f` vanishes on scalars `algebraMap R _ r`. -/
@[simp] theorem exteriorDeriv_algebraMap {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (f : M →ₗ[R] M) (r : R) :
    exteriorDeriv f (algebraMap R (ExteriorAlgebra R M) r) = 0 := by
  rw [exteriorDeriv, LinearMap.coe_mk, AddHom.coe_mk, AlgHom.commutes,
    Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply]
  simp

/-- `exteriorDeriv f` vanishes on `1`. -/
@[simp] theorem exteriorDeriv_one {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] M) :
    exteriorDeriv f 1 = 0 := by
  simpa using exteriorDeriv_algebraMap f (1 : R)

/-- Leibniz rule `D_f (a * b) = D_f a * b + a * D_f b` for `exteriorDeriv`. -/
theorem exteriorDeriv_mul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] M) (a b : ExteriorAlgebra R M) :
    exteriorDeriv f (a * b) = exteriorDeriv f a * b + a * exteriorDeriv f b := by
  change exteriorDerivLift f (a * b) 0 1 = _
  rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, (exteriorDerivLift_diag f a).1,
    (exteriorDerivLift_diag f b).2.1, add_comm]
  rfl

/-- Lie-bracket equivariance `D_{[f, g]} = [D_f, D_g]` on `ExteriorAlgebra R M`. -/
theorem exteriorDeriv_lie {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f g : M →ₗ[R] M) (x : ExteriorAlgebra R M) :
    exteriorDeriv ⁅f, g⁆ x =
      exteriorDeriv f (exteriorDeriv g x) - exteriorDeriv g (exteriorDeriv f x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp
  | ι m => simp [Ring.lie_def, mul_apply_eq_comp]
  | mul a b ha hb =>
    simp only [exteriorDeriv_mul, map_add, ha, hb]
    noncomm_ring
  | add a b ha hb =>
    simp only [map_add, ha, hb]
    abel

/-- `exteriorDeriv f` preserves each exterior power `⋀[R]^d M`. -/
theorem exteriorDeriv_mem_exteriorPower {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] M) {d : ℕ} {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^d M) :
    exteriorDeriv f x ∈ ⋀[R]^d M := by
  rw [ExteriorAlgebra.exteriorPower] at hx ⊢
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [exteriorDeriv_algebraMap]
    exact Submodule.zero_mem _
  | add _ _ _ _ _ ih₁ ih₂ =>
    rw [map_add]
    exact add_mem ih₁ ih₂
  | mem_mul _ hm _ _ hx' ih =>
    obtain ⟨m, rfl⟩ := hm
    rw [exteriorDeriv_mul, exteriorDeriv_ι, pow_succ']
    exact add_mem
      (Submodule.mul_mem_mul (LinearMap.mem_range_self _ (f m)) hx')
      (Submodule.mul_mem_mul (LinearMap.mem_range_self _ m) ih)

/-- Commutation of `exteriorDeriv f` with left contraction `d ⌋ z` in `ExteriorAlgebra R M`. -/
theorem exteriorDeriv_contractLeft {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] M) (d : Module.Dual R M) (z : ExteriorAlgebra R M) :
    exteriorDeriv f (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) d z) =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) d (exteriorDeriv f z) -
        CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) (d.comp f) z := by
  induction z using CliffordAlgebra.left_induction with
  | algebraMap r => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel
  | ι_mul z m hz =>
    have hι : ∀ v : M, CliffordAlgebra.ι (0 : QuadraticForm R M) v = ExteriorAlgebra.ι R v :=
      fun _ ↦ rfl
    rw [contractLeft_ι_mul, map_sub, map_smul, exteriorDeriv_mul, hι m, exteriorDeriv_ι,
      ← hι (f m), ← hι m, hz, mul_sub]
    conv_rhs =>
      rw [exteriorDeriv_mul, hι m, exteriorDeriv_ι, ← hι (f m), ← hι m, map_add,
        contractLeft_ι_mul, contractLeft_ι_mul, contractLeft_ι_mul]
    simp only [LinearMap.comp_apply]
    abel

/-- Naturality of `exteriorDeriv` along `ExteriorAlgebra.map`: if `g ∘ₗ f₁ = f₂ ∘ₗ g`, then
`(ExteriorAlgebra.map g) (exteriorDeriv f₁ x) = exteriorDeriv f₂ (ExteriorAlgebra.map g x)`. -/
theorem map_exteriorDeriv {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (g : M →ₗ[R] N) (f₁ : M →ₗ[R] M) (f₂ : N →ₗ[R] N)
    (hg : g.comp f₁ = f₂.comp g) (x : ExteriorAlgebra R M) :
    ExteriorAlgebra.map g (exteriorDeriv f₁ x) = exteriorDeriv f₂ (ExteriorAlgebra.map g x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp [AlgHom.commutes]
  | ι m =>
    simp only [exteriorDeriv_ι, ExteriorAlgebra.map_apply_ι]
    exact congrArg (ExteriorAlgebra.ι R) (LinearMap.congr_fun hg m)
  | mul a b ha hb =>
    simp only [exteriorDeriv_mul, map_add, map_mul, ha, hb]
  | add a b ha hb =>
    simp only [map_add, ha, hb]

/-- Subalgebra `(⋀ 𝔭)^𝔨 ⊆ ⋀ 𝔭` of `𝔨`-invariant exterior multivectors. -/
def exteriorInvariants (n k : ℕ) : Subalgebra ℂ (ExteriorAlgebra ℂ (isotropySubspace n k)) where
  carrier := {x | ∀ X : leviSubalgebra n k,
    exteriorDeriv (isotropyAd n k X : Module.End ℂ (isotropySubspace n k)) x = 0}
  mul_mem' {a b} ha hb X := by rw [exteriorDeriv_mul, ha X, hb X, zero_mul, mul_zero, zero_add]
  one_mem' X := exteriorDeriv_one _
  add_mem' {a b} ha hb X := by rw [map_add, ha X, hb X, zero_add]
  zero_mem' X := map_zero _
  algebraMap_mem' r X := exteriorDeriv_algebraMap _ r

@[simp, grind =] theorem mem_exteriorInvariants_iff {n k : ℕ}
    {x : ExteriorAlgebra ℂ (isotropySubspace n k)} :
    x ∈ exteriorInvariants n k ↔
      ∀ X : leviSubalgebra n k,
        exteriorDeriv (isotropyAd n k X : Module.End ℂ (isotropySubspace n k)) x = 0 := Iff.rfl

/-- Subalgebra `(⋀ 𝔭^*)^𝔨 ⊆ ⋀ 𝔭^*` of `𝔨`-invariant exterior forms under the coadjoint
representation `-(ad_X|_𝔭)^*`. -/
def exteriorDualInvariants (n k : ℕ) :
    Subalgebra ℂ (ExteriorAlgebra ℂ (Module.Dual ℂ (isotropySubspace n k))) where
  carrier := {x | ∀ X : leviSubalgebra n k,
    exteriorDeriv (-(isotropyAd n k X : Module.End ℂ (isotropySubspace n k)).dualMap) x = 0}
  mul_mem' {a b} ha hb X := by rw [exteriorDeriv_mul, ha X, hb X, zero_mul, mul_zero, zero_add]
  one_mem' X := exteriorDeriv_one _
  add_mem' {a b} ha hb X := by rw [map_add, ha X, hb X, zero_add]
  zero_mem' X := map_zero _
  algebraMap_mem' r X := exteriorDeriv_algebraMap _ r

@[simp, grind =] theorem mem_exteriorDualInvariants_iff {n k : ℕ}
    {x : ExteriorAlgebra ℂ (Module.Dual ℂ (isotropySubspace n k))} :
    x ∈ exteriorDualInvariants n k ↔
      ∀ X : leviSubalgebra n k,
        exteriorDeriv (-(isotropyAd n k X : Module.End ℂ (isotropySubspace n k)).dualMap) x =
          0 := Iff.rfl

private theorem associated_neg_comp_isotropyAd {n k : ℕ} (X : leviSubalgebra n k)
    (m : isotropySubspace n k) :
    (QuadraticMap.associated (-isotropyQuadraticForm n k) m).comp
        (isotropyAd n k X : Module.End ℂ (isotropySubspace n k)) =
      -QuadraticMap.associated (-isotropyQuadraticForm n k) (isotropyBracket X m) := by
  ext u
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  apply mul_left_cancel₀ h2
  have hp1 := LinearMap.congr_fun (LinearMap.congr_fun
    (QuadraticMap.two_nsmul_associated ℂ (isotropyQuadraticForm n k)) m) (isotropyBracket X u)
  have hp2 := LinearMap.congr_fun (LinearMap.congr_fun
    (QuadraticMap.two_nsmul_associated ℂ (isotropyQuadraticForm n k)) (isotropyBracket X m)) u
  simp only [LinearMap.smul_apply, nsmul_eq_mul, polarBilin_isotropyQuadraticForm, smul_eq_mul,
    Nat.cast_ofNat] at hp1 hp2
  have hneg : ∀ a b : isotropySubspace n k,
      QuadraticMap.associated (-isotropyQuadraticForm n k) a b =
        -QuadraticMap.associated (isotropyQuadraticForm n k) a b := fun a b ↦ by
    change QuadraticMap.associatedHom ℂ (-isotropyQuadraticForm n k) a b =
      -(QuadraticMap.associatedHom ℂ (isotropyQuadraticForm n k) a b)
    rw [map_neg]
    rfl
  simp only [LinearMap.comp_apply, coe_isotropyAd_apply, LinearMap.neg_apply, hneg]
  rw [mul_neg, mul_neg, mul_neg, hp1, hp2, isotropyBilinForm_isotropyBracket_left]
  ring

/-- Chevalley's linear equivalence `CliffordAlgebra.equivExterior` intertwines the adjoint
commutator `[α(X), -]` on `Cl(𝔭)` with the Lie derivation `D_{ad_X|_𝔭}` on `⋀ 𝔭`. -/
theorem equivExterior_intertwines_ad {n k : ℕ} (X : leviSubalgebra n k)
    (c : CliffordAlgebra (isotropyQuadraticForm n k)) :
    CliffordAlgebra.equivExterior (isotropyQuadraticForm n k) ⁅alphaLie n k X, c⁆ =
      exteriorDeriv (isotropyAd n k X : Module.End ℂ (isotropySubspace n k))
        (CliffordAlgebra.equivExterior (isotropyQuadraticForm n k) c) := by
  let Q := isotropyQuadraticForm n k
  let f : Module.End ℂ (isotropySubspace n k) := isotropyAd n k X
  induction c using CliffordAlgebra.left_induction with
  | algebraMap r =>
    have hcomm : ⁅alphaLie n k X, algebraMap ℂ (CliffordAlgebra Q) r⁆ = 0 := by
      rw [Ring.lie_def, Algebra.commutes, sub_self]
    rw [hcomm, map_zero, CliffordAlgebra.equivExterior_algebraMap, exteriorDeriv_algebraMap]
  | add a b ha hb =>
    rw [lie_add, map_add, map_add, map_add, ha, hb]
  | ι_mul c m hc =>
    have hlie : ⁅alphaLie n k X, ι Q m * c⁆ =
        ι Q (isotropyBracket X m) * c + ι Q m * ⁅alphaLie n k X, c⁆ := by
      simp only [Ring.lie_def]
      have hα := alphaLie_lie_ι n k X m
      rw [Ring.lie_def] at hα
      rw [← hα]
      noncomm_ring
    rw [hlie, map_add, CliffordAlgebra.equivExterior_ι_mul, CliffordAlgebra.equivExterior_ι_mul,
      CliffordAlgebra.equivExterior_ι_mul, hc, map_sub, exteriorDeriv_mul, exteriorDeriv_ι,
      exteriorDeriv_contractLeft, associated_neg_comp_isotropyAd, map_neg]
    simp only [coe_isotropyAd_apply, map_neg, LinearMap.neg_apply, neg_neg]
    abel

/-- Canonical `ℂ`-linear isomorphism `Cl(𝔭)^𝔨 ≃ₗ[ℂ] (⋀ 𝔭)^𝔨` induced by
`CliffordAlgebra.equivExterior`. -/
noncomputable def cliffordInvariantsEquivExteriorInvariants (n k : ℕ) :
    cliffordInvariants n k ≃ₗ[ℂ] exteriorInvariants n k :=
  (CliffordAlgebra.equivExterior (isotropyQuadraticForm n k)).ofSubmodules
    (cliffordInvariants n k).toSubmodule (exteriorInvariants n k).toSubmodule <| by
    ext y
    rw [Submodule.mem_map_equiv, Subalgebra.mem_toSubmodule, Subalgebra.mem_toSubmodule,
      mem_cliffordInvariants_iff_lie_eq_zero, mem_exteriorInvariants_iff]
    refine ⟨fun hc X ↦ ?_, fun hy X ↦ ?_⟩
    · have h := equivExterior_intertwines_ad X
        ((CliffordAlgebra.equivExterior (isotropyQuadraticForm n k)).symm y)
      rw [hc X, map_zero, LinearEquiv.apply_symm_apply] at h
      exact h.symm
    · apply (CliffordAlgebra.equivExterior (isotropyQuadraticForm n k)).injective
      rw [equivExterior_intertwines_ad, LinearEquiv.apply_symm_apply, map_zero]
      exact hy X

@[simp, grind =] theorem coe_cliffordInvariantsEquivExteriorInvariants_apply (n k : ℕ)
    (c : cliffordInvariants n k) :
    (cliffordInvariantsEquivExteriorInvariants n k c :
        ExteriorAlgebra ℂ (isotropySubspace n k)) =
      CliffordAlgebra.equivExterior (isotropyQuadraticForm n k) c.1 := by
  rw [cliffordInvariantsEquivExteriorInvariants, LinearEquiv.ofSubmodules_apply]

/-- Dimension of `(⋀ 𝔭)^𝔨`: `dim_ℂ (⋀ 𝔭)^𝔨 = n.choose k`. -/
@[simp] theorem finrank_exteriorInvariants {n k : ℕ} (hk : k ≤ n) :
    Module.finrank ℂ (exteriorInvariants n k) = n.choose k := by
  rw [← (cliffordInvariantsEquivExteriorInvariants n k).finrank_eq, finrank_cliffordInvariants hk]

/-- Trace-form duality `𝔭 ≃ₗ[ℂ] 𝔭^*` induced by `isotropyBilinForm n k`. -/
noncomputable def isotropyBilinEquivDual (n k : ℕ) :
    isotropySubspace n k ≃ₗ[ℂ] Module.Dual ℂ (isotropySubspace n k) :=
  let hinj : Function.Injective (isotropyBilinForm n k) :=
    LinearMap.ker_eq_bot.mp
      ((LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot).mp (nondegenerate_isotropyBilinForm n k))
  let hfin : Module.finrank ℂ (isotropySubspace n k) =
      Module.finrank ℂ (Module.Dual ℂ (isotropySubspace n k)) :=
    (Subspace.dual_finrank_eq).symm
  LinearEquiv.ofBijective (isotropyBilinForm n k)
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

@[simp, grind =] theorem isotropyBilinEquivDual_apply (n k : ℕ) (Y Z : isotropySubspace n k) :
    isotropyBilinEquivDual n k Y Z = isotropyBilinForm n k Y Z := (rfl)

private theorem isotropyBilinEquivDual_intertwines_ad (n k : ℕ) (X : leviSubalgebra n k) :
    (isotropyBilinEquivDual n k).toLinearMap.comp
        (isotropyAd n k X : Module.End ℂ (isotropySubspace n k)) =
      (-(isotropyAd n k X : Module.End ℂ (isotropySubspace n k)).dualMap).comp
        (isotropyBilinEquivDual n k).toLinearMap := by
  ext Y Z
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, isotropyBilinEquivDual_apply,
    coe_isotropyAd_apply, LinearMap.neg_apply, LinearMap.dualMap_apply]
  exact isotropyBilinForm_isotropyBracket_left X Y Z

private noncomputable def exteriorAlgEquivDual (n k : ℕ) :
    ExteriorAlgebra ℂ (isotropySubspace n k) ≃ₐ[ℂ]
      ExteriorAlgebra ℂ (Module.Dual ℂ (isotropySubspace n k)) :=
  AlgEquiv.ofAlgHom
    (ExteriorAlgebra.map (isotropyBilinEquivDual n k).toLinearMap)
    (ExteriorAlgebra.map (isotropyBilinEquivDual n k).symm.toLinearMap)
    (by
      rw [ExteriorAlgebra.map_comp_map]
      have h : (isotropyBilinEquivDual n k).toLinearMap.comp
          (isotropyBilinEquivDual n k).symm.toLinearMap = LinearMap.id := by
        ext φ v; simp
      rw [h, ExteriorAlgebra.map_id])
    (by
      rw [ExteriorAlgebra.map_comp_map]
      have h : (isotropyBilinEquivDual n k).symm.toLinearMap.comp
          (isotropyBilinEquivDual n k).toLinearMap = LinearMap.id := by
        ext v; simp
      rw [h, ExteriorAlgebra.map_id])

private theorem exteriorAlgEquivDual_apply (n k : ℕ)
    (x : ExteriorAlgebra ℂ (isotropySubspace n k)) :
    exteriorAlgEquivDual n k x =
      ExteriorAlgebra.map (isotropyBilinEquivDual n k).toLinearMap x :=
  rfl

private theorem map_exteriorAlgEquivDual_mem_dualInvariants {n k : ℕ}
    {x : ExteriorAlgebra ℂ (isotropySubspace n k)} (hx : x ∈ exteriorInvariants n k) :
    exteriorAlgEquivDual n k x ∈ exteriorDualInvariants n k := by
  rw [mem_exteriorDualInvariants_iff]
  intro X
  rw [exteriorAlgEquivDual_apply,
    ← map_exteriorDeriv (isotropyBilinEquivDual n k).toLinearMap
      (isotropyAd n k X : Module.End ℂ (isotropySubspace n k))
      (-(isotropyAd n k X : Module.End ℂ (isotropySubspace n k)).dualMap)
      (isotropyBilinEquivDual_intertwines_ad n k X) x,
    (mem_exteriorInvariants_iff.mp hx) X, map_zero]

private theorem symm_exteriorAlgEquivDual_mem_invariants {n k : ℕ}
    {y : ExteriorAlgebra ℂ (Module.Dual ℂ (isotropySubspace n k))}
    (hy : y ∈ exteriorDualInvariants n k) :
    (exteriorAlgEquivDual n k).symm y ∈ exteriorInvariants n k := by
  rw [mem_exteriorInvariants_iff]
  intro X
  apply (exteriorAlgEquivDual n k).injective
  rw [exteriorAlgEquivDual_apply,
    map_exteriorDeriv (isotropyBilinEquivDual n k).toLinearMap
      (isotropyAd n k X : Module.End ℂ (isotropySubspace n k))
      (-(isotropyAd n k X : Module.End ℂ (isotropySubspace n k)).dualMap)
      (isotropyBilinEquivDual_intertwines_ad n k X),
    ← exteriorAlgEquivDual_apply, AlgEquiv.apply_symm_apply, map_zero]
  exact (mem_exteriorDualInvariants_iff.mp hy) X

/-- Algebra isomorphism `(⋀ 𝔭)^𝔨 ≃ₐ[ℂ] (⋀ 𝔭^*)^𝔨` induced by the nondegenerate trace form
`isotropyBilinForm n k`. -/
noncomputable def exteriorInvariantsEquivDual (n k : ℕ) :
    exteriorInvariants n k ≃ₐ[ℂ] exteriorDualInvariants n k where
  toFun x := ⟨exteriorAlgEquivDual n k x.1, map_exteriorAlgEquivDual_mem_dualInvariants x.2⟩
  invFun y := ⟨(exteriorAlgEquivDual n k).symm y.1, symm_exteriorAlgEquivDual_mem_invariants y.2⟩
  left_inv x := Subtype.ext ((exteriorAlgEquivDual n k).symm_apply_apply x.1)
  right_inv y := Subtype.ext ((exteriorAlgEquivDual n k).apply_symm_apply y.1)
  map_mul' x y := Subtype.ext (map_mul (exteriorAlgEquivDual n k) x.1 y.1)
  map_add' x y := Subtype.ext (map_add (exteriorAlgEquivDual n k) x.1 y.1)
  commutes' r := Subtype.ext ((exteriorAlgEquivDual n k).commutes r)

@[simp, grind =] theorem coe_exteriorInvariantsEquivDual_apply (n k : ℕ)
    (x : exteriorInvariants n k) :
    (exteriorInvariantsEquivDual n k x :
        ExteriorAlgebra ℂ (Module.Dual ℂ (isotropySubspace n k))) =
      ExteriorAlgebra.map (isotropyBilinEquivDual n k).toLinearMap x.1 := by
  rw [exteriorInvariantsEquivDual, AlgEquiv.coe_mk, Equiv.coe_fn_mk]
  exact exteriorAlgEquivDual_apply n k x.1

/-- `exteriorInvariantsEquivDual` preserves exterior degree `d`. -/
theorem exteriorInvariantsEquivDual_mem_exteriorPower {n k d : ℕ} {x : exteriorInvariants n k}
    (hx : x.1 ∈ ⋀[ℂ]^d (isotropySubspace n k)) :
    (exteriorInvariantsEquivDual n k x :
        ExteriorAlgebra ℂ (Module.Dual ℂ (isotropySubspace n k))) ∈
      ⋀[ℂ]^d (Module.Dual ℂ (isotropySubspace n k)) := by
  rw [coe_exteriorInvariantsEquivDual_apply]
  generalize x.1 = y at hx ⊢
  rw [ExteriorAlgebra.exteriorPower] at hx ⊢
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [AlgHom.commutes, pow_zero]
    exact Submodule.algebraMap_mem r
  | add _ _ _ _ _ ih₁ ih₂ =>
    rw [map_add]; exact add_mem ih₁ ih₂
  | mem_mul _ hm _ _ _ ih =>
    obtain ⟨m, rfl⟩ := hm
    rw [map_mul, ExteriorAlgebra.map_apply_ι, pow_succ']
    exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) ih

end ExteriorDerivAndInvariants

/-! ### Graded Projections `extComp` and Associated Graded Product Identity -/

section GradedComp

/-- Projection `a_{[d]}` onto the `d`-th homogeneous exterior power `⋀[R]^d M` inside
`ExteriorAlgebra R M`. -/
noncomputable def extComp {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (d : ℕ) :
    ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M :=
  (Submodule.subtype (⋀[R]^d M)).comp
    ((DirectSum.component R ℕ (fun i : ℕ ↦ ⋀[R]^i M) d).comp
      (DirectSum.decomposeLinearEquiv (fun i : ℕ ↦ ⋀[R]^i M)).toLinearMap)

@[grind =] theorem extComp_apply {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (d : ℕ) (x : ExteriorAlgebra R M) :
    extComp d x = ((DirectSum.decompose (fun i : ℕ ↦ ⋀[R]^i M) x d : ⋀[R]^d M) :
      ExteriorAlgebra R M) := by
  rfl

/-- `extComp d x` lies in `⋀[R]^d M`. -/
theorem extComp_mem_exteriorPower {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (d : ℕ) (x : ExteriorAlgebra R M) :
    extComp d x ∈ ⋀[R]^d M :=
  Subtype.prop _

/-- On homogeneous elements `x ∈ ⋀[R]^d M`, `extComp d x = x`. -/
@[simp] theorem extComp_of_mem_exteriorPower {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {d : ℕ} {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^d M) :
    extComp d x = x := by
  rw [extComp_apply, DirectSum.decompose_of_mem_same (fun i : ℕ ↦ ⋀[R]^i M) hx]

/-- On homogeneous elements `x ∈ ⋀[R]^i M` with `i ≠ d`, `extComp d x = 0`. -/
theorem extComp_of_mem_exteriorPower_ne {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {i d : ℕ} (hid : i ≠ d) {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^i M) :
    extComp d x = 0 := by
  rw [extComp_apply, DirectSum.decompose_of_mem_ne (fun j : ℕ ↦ ⋀[R]^j M) hx hid]

/-- Any element of `CliffordAlgebra.filtration (0 : QuadraticForm R M) m` with `m < d` has zero
`d`-th exterior component. -/
theorem extComp_eq_zero_of_mem_filtration_lt {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {m d : ℕ} (hmd : m < d) {x : ExteriorAlgebra R M}
    (hx : x ∈ CliffordAlgebra.filtration (0 : QuadraticForm R M) m) :
    extComp d x = 0 := by
  rw [CliffordAlgebra.filtration_eq_iSup_pow] at hx
  have hle : (⨆ i : {i : ℕ // i ≤ m}, LinearMap.range (ι (0 : QuadraticForm R M)) ^ i.1) ≤
      LinearMap.ker (extComp d : ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M) := by
    refine iSup_le fun ⟨i, him⟩ z hz ↦ ?_
    rw [LinearMap.mem_ker]
    have hne : i ≠ d := Nat.ne_of_lt (lt_of_le_of_lt him hmd)
    exact extComp_of_mem_exteriorPower_ne hne hz
  exact hle hx

private theorem mem_zero_form_filtration_pred_of_extComp_eq_zero {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {m : ℕ} (hm : 1 ≤ m) {x : ExteriorAlgebra R M}
    (hx : x ∈ CliffordAlgebra.filtration (0 : QuadraticForm R M) m) (h0 : extComp m x = 0) :
    x ∈ CliffordAlgebra.filtration (0 : QuadraticForm R M) (m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [CliffordAlgebra.filtration_succ_eq_sup] at hx
  obtain ⟨w, hw, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  have hz' : z ∈ ⋀[R]^(k + 1) M := hz
  have hzw : extComp (k + 1) (w + z) = z := by
    rw [map_add, extComp_eq_zero_of_mem_filtration_lt (Nat.lt_succ_self k) hw,
      extComp_of_mem_exteriorPower hz', zero_add]
  rw [hzw] at h0
  subst h0
  simpa using hw

/-- `exteriorDeriv f` commutes with `extComp d`. -/
theorem exteriorDeriv_extComp {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] M) (d : ℕ) (x : ExteriorAlgebra R M) :
    exteriorDeriv f (extComp d x) = extComp d (exteriorDeriv f x) := by
  induction x using DirectSum.Decomposition.inductionOn (fun i : ℕ ↦ ⋀[R]^i M) with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | @homogeneous i y =>
    by_cases hid : i = d
    · subst hid
      rw [extComp_of_mem_exteriorPower y.2,
        extComp_of_mem_exteriorPower (exteriorDeriv_mem_exteriorPower f y.2)]
    · rw [extComp_of_mem_exteriorPower_ne hid y.2, map_zero,
        extComp_of_mem_exteriorPower_ne hid (exteriorDeriv_mem_exteriorPower f y.2)]

/-- For any `x ∈ CliffordAlgebra.filtration Q d`, the image of `[x]_d` under
`gradedPieceEquivExteriorPower Q d` equals the `d`-th exterior component of `equivExterior Q x`. -/
theorem gradedPieceEquivExteriorPower_eq_extComp {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (Q : QuadraticForm R M) [Invertible (2 : R)] {d : ℕ}
    {x : CliffordAlgebra Q} (hx : x ∈ CliffordAlgebra.filtration Q d) :
    ((CliffordAlgebra.gradedPieceEquivExteriorPower Q d
        (Submodule.Quotient.mk ⟨x, hx⟩) : ⋀[R]^d M) : ExteriorAlgebra R M) =
      extComp d (CliffordAlgebra.equivExterior Q x) := by
  cases d with
  | zero =>
    rw [CliffordAlgebra.filtration_eq_pow, pow_zero] at hx
    obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hx
    have hmk :
        (Submodule.Quotient.mk (⟨algebraMap R (CliffordAlgebra Q) r,
            CliffordAlgebra.algebraMap_mem_filtration Q r 0⟩ :
            CliffordAlgebra.filtration Q 0) :
          TauCeti.Algebra.wordFiltration.GradedPiece (ι Q) 0) =
          TauCeti.Algebra.wordFiltration.gradedAlgebraMap₀ (ι Q) r :=
      TauCeti.Algebra.wordFiltration.mk_algebraMap_eq_gradedAlgebraMap₀ (ι Q) r
    have hmem0 : algebraMap R (ExteriorAlgebra R M) r ∈ ⋀[R]^0 M := by
      rw [ExteriorAlgebra.exteriorPower, pow_zero]
      exact Submodule.algebraMap_mem r
    rw [hmk, CliffordAlgebra.gradedPieceEquivExteriorPower_apply_algebraMap₀,
      CliffordAlgebra.equivExterior_algebraMap, extComp_of_mem_exteriorPower hmem0,
      _root_.exteriorPower.zeroEquiv_symm_apply, SetLike.val_smul,
      _root_.exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_zero_apply,
      Algebra.smul_def, mul_one]
  | succ m =>
    have hpe : ((CliffordAlgebra.gradedPieceEquivExteriorPower Q (m + 1)
        (Submodule.Quotient.mk ⟨x, hx⟩) : ⋀[R]^(m + 1) M) : ExteriorAlgebra R M) =
        ((CliffordAlgebra.filtrationGradedEquiv Q m
          (Submodule.Quotient.mk ⟨x, hx⟩) : ⋀[R]^(m + 1) M) : ExteriorAlgebra R M) := by
      rw [← CliffordAlgebra.associatedGradedEquivExterior_apply_of,
        CliffordAlgebra.associatedGradedEquivExterior_apply_of_succ]
    rw [hpe, CliffordAlgebra.filtrationGradedEquiv_apply_mk]
    have hy : CliffordAlgebra.equivExterior Q x ∈
        CliffordAlgebra.filtration (0 : QuadraticForm R M) (m + 1) :=
      CliffordAlgebra.equivExterior_mem_zero_form_filtration Q hx
    have hy_sup := hy
    rw [CliffordAlgebra.filtration_succ_eq_sup] at hy_sup
    obtain ⟨w, hw, z, hz, hwz⟩ := Submodule.mem_sup.mp hy_sup
    have hz_mem : z ∈ ⋀[R]^(m + 1) M := hz
    have hcomp : extComp (m + 1) (CliffordAlgebra.equivExterior Q x) = z := by
      rw [← hwz, map_add, extComp_eq_zero_of_mem_filtration_lt (Nat.lt_succ_self m) hw,
        extComp_of_mem_exteriorPower hz_mem, zero_add]
    rw [hcomp]
    have hq :
        (Submodule.Quotient.mk ⟨CliffordAlgebra.equivExterior Q x, hy⟩ :
            TauCeti.Algebra.wordFiltration.GradedPiece (ι (0 : QuadraticForm R M)) (m + 1)) =
          Submodule.Quotient.mk
            ⟨z, CliffordAlgebra.ι_range_pow_le_filtration (0 : QuadraticForm R M) (m + 1)
              hz_mem⟩ := by
      rw [Submodule.Quotient.eq, TauCeti.Algebra.wordFiltration.mem_previousRestricted_iff,
        TauCeti.Algebra.wordFiltrationPrevious_succ]
      change CliffordAlgebra.equivExterior Q x - z ∈
        CliffordAlgebra.filtration (0 : QuadraticForm R M) m
      rwa [← hwz, add_sub_cancel_right]
    rw [hq]
    exact congrArg Subtype.val
      (CliffordAlgebra.zeroFormFiltrationQuotientEquivExteriorPower_apply m ⟨z, hz_mem⟩)

/-- **Associated graded Clifford product identity**: for any `a ∈ Cl^{≤ k}(M, Q)` and
`b ∈ Cl^{≤ l}(M, Q)`, `(equivExterior Q a)_{[k]} * (equivExterior Q b)_{[l]} =
(equivExterior Q (a * b))_{[k + l]}`. -/
theorem extComp_mul_extComp_eq_extComp_equivExterior {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (Q : QuadraticForm R M) [Invertible (2 : R)] {k l : ℕ}
    {a b : CliffordAlgebra Q}
    (ha : a ∈ CliffordAlgebra.filtration Q k) (hb : b ∈ CliffordAlgebra.filtration Q l) :
    extComp k (CliffordAlgebra.equivExterior Q a) *
        extComp l (CliffordAlgebra.equivExterior Q b) =
      extComp (k + l) (CliffordAlgebra.equivExterior Q (a * b)) := by
  have hgr := congrArg (CliffordAlgebra.associatedGradedEquivExterior Q)
    (TauCeti.Algebra.wordFiltration.associatedGraded_of_mul_of
      (Submodule.Quotient.mk ⟨a, ha⟩) (Submodule.Quotient.mk ⟨b, hb⟩))
  rw [map_mul, CliffordAlgebra.associatedGradedEquivExterior_apply_of,
    CliffordAlgebra.associatedGradedEquivExterior_apply_of,
    TauCeti.Algebra.wordFiltration.gradedMul_apply_mk,
    CliffordAlgebra.associatedGradedEquivExterior_apply_of,
    gradedPieceEquivExteriorPower_eq_extComp Q ha,
    gradedPieceEquivExteriorPower_eq_extComp Q hb,
    gradedPieceEquivExteriorPower_eq_extComp Q (CliffordAlgebra.mul_mem_filtration Q ha hb)] at hgr
  exact hgr

end GradedComp

/-! ### The Cartan–Borel Theorem via `gr α` -/

section CartanBorel

/-- Top homogeneous exterior projection `extComp d (equivExterior _ c.1)` preserves
`𝔨`-invariance. -/
theorem extComp_equivExterior_mem_invariants {n k : ℕ} (d : ℕ)
    (c : cliffordInvariants n k) :
    extComp d (CliffordAlgebra.equivExterior (isotropyQuadraticForm n k) c.1) ∈
      exteriorInvariants n k := by
  rw [mem_exteriorInvariants_iff]
  intro X
  rw [exteriorDeriv_extComp, ← equivExterior_intertwines_ad,
    (mem_cliffordInvariants_iff_lie_eq_zero.mp c.2) X, map_zero, map_zero]

/-- Top homogeneous exterior component `gr α(s_λ) = (equivExterior (alphaSchur hk lam))_{[2|λ|]}`
inside `(⋀ 𝔭)^𝔨`. -/
noncomputable def grAlphaSchur {n k : ℕ} (hk : k ≤ n) (lam : YoungDiagram.BoxDiagram k (n - k)) :
    exteriorInvariants n k :=
  ⟨extComp (2 * lam.1.card)
      (CliffordAlgebra.equivExterior (isotropyQuadraticForm n k) (alphaSchur hk lam).1),
    extComp_equivExterior_mem_invariants (2 * lam.1.card) (alphaSchur hk lam)⟩

@[simp, grind =] theorem coe_grAlphaSchur {n k : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    (grAlphaSchur hk lam : ExteriorAlgebra ℂ (isotropySubspace n k)) =
      extComp (2 * lam.1.card)
        (CliffordAlgebra.equivExterior (isotropyQuadraticForm n k) (alphaSchur hk lam).1) :=
  (rfl)

/-- Each `grAlphaSchur hk lam` is homogeneous of exterior degree `2 * |λ|`. -/
theorem grAlphaSchur_mem_exteriorPower {n k : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    (grAlphaSchur hk lam : ExteriorAlgebra ℂ (isotropySubspace n k)) ∈
      ⋀[ℂ]^(2 * lam.1.card) (isotropySubspace n k) :=
  extComp_mem_exteriorPower _ _

/-- `grAlphaSchur hk lam` coincides with the associated-graded image of `[alphaSchur hk lam]`
under `CliffordAlgebra.associatedGradedEquivExterior`. -/
theorem grAlphaSchur_eq_associatedGraded {n k : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    (grAlphaSchur hk lam : ExteriorAlgebra ℂ (isotropySubspace n k)) =
      CliffordAlgebra.associatedGradedEquivExterior (isotropyQuadraticForm n k)
        (DirectSum.of (TauCeti.Algebra.wordFiltration.GradedPiece
            (ι (isotropyQuadraticForm n k))) (2 * lam.1.card)
          (Submodule.Quotient.mk ⟨(alphaSchur hk lam).1, alphaSchur_mem_filtration hk lam⟩)) := by
  rw [CliffordAlgebra.associatedGradedEquivExterior_apply_of,
    gradedPieceEquivExteriorPower_eq_extComp _ (alphaSchur_mem_filtration hk lam),
    coe_grAlphaSchur]

@[simp] theorem grAlphaSchur_bot {n k : ℕ} (hk : k ≤ n) :
    grAlphaSchur hk ⟨⊥, YoungDiagram.fitsInBox_bot k (n - k)⟩ = 1 := by
  apply Subtype.ext
  have hfs1 : firstVarsSchur ℂ k (n - k) ⊥ = 1 :=
    Subtype.ext (by rw [coe_firstVarsSchur, TauCeti.diagramSchurPoly_bot, map_one,
      Subalgebra.coe_one])
  have halpha1 : alphaSchur hk ⟨⊥, YoungDiagram.fitsInBox_bot k (n - k)⟩ = 1 := by
    rw [alphaSchur_def, hfs1, map_one]
  rw [coe_grAlphaSchur, halpha1, Subalgebra.coe_one, Subalgebra.coe_one]
  simp only [YoungDiagram.card, YoungDiagram.cells_bot, Finset.card_empty, mul_zero]
  have hone : (1 : ExteriorAlgebra ℂ (isotropySubspace n k)) ∈
      ⋀[ℂ]^0 (isotropySubspace n k) := by
    rw [ExteriorAlgebra.exteriorPower, pow_zero]
    change algebraMap ℂ (ExteriorAlgebra ℂ (isotropySubspace n k)) 1 ∈ (1 : Submodule ℂ _)
    exact Submodule.algebraMap_mem 1
  rw [← map_one (algebraMap ℂ (CliffordAlgebra (isotropyQuadraticForm n k))),
    CliffordAlgebra.equivExterior_algebraMap, map_one, extComp_of_mem_exteriorPower hone]

/-- Top-degree wedge identity for `alphaSchur`:
`gr α(s_λ) ∧ gr α(s_μ) = (equivExterior (α(s_λ) * α(s_μ)))_{[2|λ| + 2|μ|]}`. -/
theorem grAlphaSchur_wedge_eq_cliffordMul_extComp {n k : ℕ} (hk : k ≤ n)
    (lam mu : YoungDiagram.BoxDiagram k (n - k)) :
    grAlphaSchur hk lam * grAlphaSchur hk mu =
      ⟨extComp (2 * lam.1.card + 2 * mu.1.card)
          (CliffordAlgebra.equivExterior (isotropyQuadraticForm n k)
            ((alphaSchur hk lam * alphaSchur hk mu).1)),
        extComp_equivExterior_mem_invariants _ _⟩ := by
  apply Subtype.ext
  dsimp only
  rw [Subalgebra.coe_mul, coe_grAlphaSchur, coe_grAlphaSchur, Subalgebra.coe_mul]
  exact extComp_mul_extComp_eq_extComp_equivExterior (isotropyQuadraticForm n k)
    (alphaSchur_mem_filtration hk lam) (alphaSchur_mem_filtration hk mu)

private theorem map_rat_complex_mem_typeAShiftedIdeal (k m : ℕ)
    (p : weylInvariants ℚ k m)
    (hp : p ∈ typeAShiftedIdeal ℚ k m (weylVector ℚ (k + m))) :
    (⟨MvPolynomial.map (algebraMap ℚ ℂ) p.1, by
        rw [mem_weylInvariants_iff]
        intro w hw
        change MvPolynomial.rename w (MvPolynomial.map (algebraMap ℚ ℂ) p.1) = _
        rw [← MvPolynomial.map_rename, (mem_weylInvariants_iff.mp p.2) w hw]⟩ :
        weylInvariants ℂ k m) ∈
      typeAShiftedIdeal ℂ k m (weylVector ℂ (k + m)) := by
  rw [← ker_typeAOrbitEval_eq_typeAShiftedIdeal ℂ k m (weylVector_injective ℂ (k + m)),
    RingHom.mem_ker]
  rw [← ker_typeAOrbitEval_eq_typeAShiftedIdeal ℚ k m (weylVector_injective ℚ (k + m)),
    RingHom.mem_ker] at hp
  ext σ
  have hpσ := congrFun hp σ
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, typeAOrbitEval_apply,
    Pi.zero_apply] at hpσ ⊢
  have hw : permWeightAction ℂ (k + m) σ.1 (weylVector ℂ (k + m)) =
      fun i ↦ algebraMap ℚ ℂ (permWeightAction ℚ (k + m) σ.1 (weylVector ℚ (k + m)) i) := by
    funext i
    simp [permWeightAction_apply, weylVector_apply]
  rw [hw, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, Algebra.algebraMap_self,
    RingHom.id_comp]
  change MvPolynomial.eval₂ ((algebraMap ℚ ℂ).comp (RingHom.id ℚ))
      (fun i ↦ algebraMap ℚ ℂ (permWeightAction ℚ (k + m) σ.1 (weylVector ℚ (k + m)) i)) p.1 = 0
  rw [← MvPolynomial.hom_eval₂]
  change algebraMap ℚ ℂ
      (MvPolynomial.aeval (permWeightAction ℚ (k + m) σ.1 (weylVector ℚ (k + m))) p.1) = 0
  rw [hpσ, map_zero]

private theorem alphaSchur_mul_expansion {n k : ℕ} (hk : k ≤ n)
    (lam mu : YoungDiagram.BoxDiagram k (n - k)) :
    ∃ c : YoungDiagram.BoxDiagram k (n - k) → ℚ,
      (∀ ν : YoungDiagram.BoxDiagram k (n - k), lam.1.card + mu.1.card < ν.1.card → c ν = 0) ∧
      (∀ ν : YoungDiagram.BoxDiagram k (n - k), ν.1.card = lam.1.card + mu.1.card →
        c ν = (Nat.card (TauCeti.LRTableau lam.1 ν.1 mu.1) : ℚ)) ∧
      alphaSchur hk lam * alphaSchur hk mu =
        ∑ ν : YoungDiagram.BoxDiagram k (n - k), (c ν : ℂ) • alphaSchur hk ν := by
  let hρQ := weylVector_injective ℚ (k + (n - k))
  let bShiftQ := basisQuotientTypeAShiftedIdeal ℚ k (n - k) hρQ
  let c : YoungDiagram.BoxDiagram k (n - k) → ℚ :=
    fun ν ↦ bShiftQ.repr (bShiftQ lam * bShiftQ mu) ν
  obtain ⟨hzero, hschub⟩ := shiftedBasis_mul_degProj_eq_schubertClass_mul k (n - k) hρQ lam mu
  refine ⟨c, hzero, fun ν hcard ↦ ?_, ?_⟩
  · have hlr := hschub.trans (MvPolynomial.schubertClass_mul_schubertClass ℚ lam mu)
    let sb := MvPolynomial.schubertBasis ℚ k (n - k)
    have h1 : (∑ x : YoungDiagram.BoxDiagram k (n - k),
        (if x.1.card = lam.1.card + mu.1.card then c x else 0) • sb x) =
        ∑ x : YoungDiagram.BoxDiagram k (n - k),
          (Nat.card (TauCeti.LRTableau lam.1 x.1 mu.1) : ℚ) • sb x := by
      simpa only [sb, c, bShiftQ, MvPolynomial.schubertBasis_apply] using hlr
    have hcoord := congrArg
      (fun u ↦ ((Finsupp.lapply ν : _ →ₗ[ℚ] ℚ).comp sb.repr.toLinearMap) u) h1
    simp only [map_sum, map_smul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Module.Basis.repr_self, Finsupp.lapply_apply, Finsupp.single_apply, smul_eq_mul,
      mul_boole, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcoord
    simp only [hcard, ↓reduceIte] at hcoord
    exact hcoord
  · have hq : bShiftQ lam * bShiftQ mu = ∑ ν, c ν • bShiftQ ν := (bShiftQ.sum_repr _).symm
    let pQ : weylInvariants ℚ k (n - k) :=
      firstVarsSchur ℚ k (n - k) lam.1 * firstVarsSchur ℚ k (n - k) mu.1 -
        ∑ ν : YoungDiagram.BoxDiagram k (n - k), c ν • firstVarsSchur ℚ k (n - k) ν.1
    have hpQ_mem : pQ ∈ typeAShiftedIdeal ℚ k (n - k) (weylVector ℚ (k + (n - k))) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk ℚ, map_sub, map_mul,
        map_sum]
      simp_rw [map_smul, Ideal.Quotient.mkₐ_eq_mk, ← basisQuotientTypeAShiftedIdeal_apply ℚ k
        (n - k) hρQ]
      rw [hq, sub_self]
    have hpC_mem := map_rat_complex_mem_typeAShiftedIdeal k (n - k) pQ hpQ_mem
    have hmap_schur (κ : YoungDiagram) :
        MvPolynomial.map (algebraMap ℚ ℂ) (firstVarsSchur ℚ k (n - k) κ).1 =
          (firstVarsSchur ℂ k (n - k) κ).1 := by
      rw [coe_firstVarsSchur, coe_firstVarsSchur, MvPolynomial.map_rename,
        ← MvPolynomial.coe_schurSym, ← MvPolynomial.coe_schurSym, MvPolynomial.coe_schurSym,
        MvPolynomial.coe_schurSym, TauCeti.map_diagramSchurPoly]
    have hpC_eq :
        (⟨MvPolynomial.map (algebraMap ℚ ℂ) pQ.1, by
            rw [mem_weylInvariants_iff]; intro w hw
            change MvPolynomial.rename w (MvPolynomial.map (algebraMap ℚ ℂ) pQ.1) = _
            rw [← MvPolynomial.map_rename, (mem_weylInvariants_iff.mp pQ.2) w hw]⟩ :
            weylInvariants ℂ k (n - k)) =
          firstVarsSchur ℂ k (n - k) lam.1 * firstVarsSchur ℂ k (n - k) mu.1 -
            ∑ ν : YoungDiagram.BoxDiagram k (n - k), (c ν : ℂ) • firstVarsSchur ℂ k (n - k) ν.1 :=
      Subtype.ext <| by
        simp only [pQ, Subalgebra.coe_sub, Subalgebra.coe_mul, AddSubmonoidClass.coe_finsetSum,
          SetLike.val_smul, map_sub, map_mul, map_sum, hmap_schur]
        congr 1
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.map_C,
          hmap_schur, Algebra.smul_def, MvPolynomial.algebraMap_eq]
        congr 2
    rw [hpC_eq] at hpC_mem
    have hα0 : alphaWeylHom hk
        (firstVarsSchur ℂ k (n - k) lam.1 * firstVarsSchur ℂ k (n - k) mu.1 -
          ∑ ν, (c ν : ℂ) • firstVarsSchur ℂ k (n - k) ν.1) = 0 := by
      rw [← structureAlgEquiv_mk hk, (Ideal.Quotient.eq_zero_iff_mem).mpr hpC_mem, map_zero]
    rw [map_sub, map_mul, map_sum, sub_eq_zero] at hα0
    rw [alphaSchur_def, alphaSchur_def, hα0]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [map_smul, alphaSchur_def]

/-- **Littlewood–Richardson multiplication rule for `gr α(s_λ)` in `(⋀ 𝔭)^𝔨`**:
`gr α(s_λ) ∧ gr α(s_μ) = ∑_{ν ∈ ℬ(k, n - k)} c_{λ, μ}^ν • gr α(s_ν)`. -/
theorem grAlphaSchur_mul {n k : ℕ} (hk : k ≤ n) (lam mu : YoungDiagram.BoxDiagram k (n - k)) :
    grAlphaSchur hk lam * grAlphaSchur hk mu =
      ∑ ν : YoungDiagram.BoxDiagram k (n - k),
        (Nat.card (TauCeti.LRTableau lam.1 ν.1 mu.1) : ℂ) • grAlphaSchur hk ν := by
  obtain ⟨c, hzero, hlr, hmul⟩ := alphaSchur_mul_expansion hk lam mu
  apply Subtype.ext
  rw [grAlphaSchur_wedge_eq_cliffordMul_extComp]
  dsimp only
  rw [hmul, AddSubmonoidClass.coe_finsetSum, map_sum, map_sum, AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [SetLike.val_smul, map_smul, map_smul, SetLike.val_smul]
  rcases Nat.lt_trichotomy ν.1.card (lam.1.card + mu.1.card) with hlt | heq | hgt
  · have hzero' : (Nat.card (TauCeti.LRTableau lam.1 ν.1 mu.1) : ℂ) = 0 := by
      have : IsEmpty (TauCeti.LRTableau lam.1 ν.1 mu.1) :=
        TauCeti.isEmpty_lrTableau_of_card_ne (by omega)
      simp [Nat.card_of_isEmpty]
    have hfilt : CliffordAlgebra.equivExterior (isotropyQuadraticForm n k) (alphaSchur hk ν).1 ∈
        CliffordAlgebra.filtration (0 : QuadraticForm ℂ (isotropySubspace n k))
          (2 * ν.1.card) :=
      CliffordAlgebra.equivExterior_mem_zero_form_filtration _ (alphaSchur_mem_filtration hk ν)
    rw [extComp_eq_zero_of_mem_filtration_lt (by omega) hfilt, smul_zero, hzero', zero_smul]
  · rw [hlr ν heq, coe_grAlphaSchur, heq, Nat.mul_add, Rat.cast_natCast]
  · rw [hzero ν hgt, Rat.cast_zero, zero_smul]
    have hzero' : (Nat.card (TauCeti.LRTableau lam.1 ν.1 mu.1) : ℂ) = 0 := by
      have : IsEmpty (TauCeti.LRTableau lam.1 ν.1 mu.1) :=
        TauCeti.isEmpty_lrTableau_of_card_ne (by omega)
      simp [Nat.card_of_isEmpty]
    rw [hzero', zero_smul]

private theorem linearIndependent_grAlphaSchur {n k : ℕ} (hk : k ≤ n) :
    LinearIndependent ℂ (grAlphaSchur hk) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc lam
  have hcard0 : ∀ μ : YoungDiagram, μ.card = 0 ↔ μ = ⊥ := fun μ ↦ by
    rw [YoungDiagram.card, Finset.card_eq_zero]
    exact ⟨fun h ↦ by
        ext p
        rw [h, YoungDiagram.cells_bot],
      fun h ↦ by rw [h, YoungDiagram.cells_bot]⟩
  have hd_sum : ∀ d : ℕ, ∑ mu ∈ Finset.univ.filter
      (fun mu : YoungDiagram.BoxDiagram k (n - k) ↦ mu.1.card = d),
      c mu • grAlphaSchur hk mu = 0 := fun d ↦ by
    apply Subtype.ext
    rw [ZeroMemClass.coe_zero, AddSubmonoidClass.coe_finsetSum]
    have hc' := congrArg (fun u : exteriorInvariants n k ↦ extComp (2 * d) u.1) hc
    rw [ZeroMemClass.coe_zero, map_zero, AddSubmonoidClass.coe_finsetSum, map_sum] at hc'
    rw [← hc', Finset.sum_filter]
    refine Finset.sum_congr rfl fun mu _ ↦ ?_
    rw [SetLike.val_smul, map_smul, coe_grAlphaSchur]
    split_ifs with heq
    · rw [heq, extComp_of_mem_exteriorPower (extComp_mem_exteriorPower _ _)]
    · rw [extComp_of_mem_exteriorPower_ne (by omega) (extComp_mem_exteriorPower _ _), smul_zero]
  have hd_zero := hd_sum lam.1.card
  rcases Nat.eq_zero_or_pos lam.1.card with h0 | hpos
  · have hbot : lam = ⟨⊥, YoungDiagram.fitsInBox_bot k (n - k)⟩ := by
      apply Subtype.ext; exact (hcard0 _).mp h0
    subst hbot
    have hfilt : Finset.univ.filter
        (fun mu : YoungDiagram.BoxDiagram k (n - k) ↦ mu.1.card = 0) =
        {⟨⊥, YoungDiagram.fitsInBox_bot k (n - k)⟩} := by
      ext mu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Subtype.ext_iff, hcard0]
    rw [(hcard0 _).mpr rfl, hfilt, Finset.sum_singleton, grAlphaSchur_bot] at hd_zero
    have h1 : (1 : exteriorInvariants n k) ≠ 0 := one_ne_zero
    exact (smul_eq_zero.mp hd_zero).resolve_right h1
  · let S_d := Finset.univ.filter (fun mu : YoungDiagram.BoxDiagram k (n - k) ↦ mu.1.card =
        lam.1.card)
    let x : cliffordInvariants n k := ∑ mu ∈ S_d, c mu • alphaSchur hk mu
    have hx_2d : (x : CliffordAlgebra (isotropyQuadraticForm n k)) ∈
        CliffordAlgebra.filtration (isotropyQuadraticForm n k) (2 * lam.1.card) := by
      rw [AddSubmonoidClass.coe_finsetSum]
      refine Submodule.sum_mem _ fun mu hmu ↦ ?_
      rw [SetLike.val_smul, ← (Finset.mem_filter.mp hmu).2]
      exact Submodule.smul_mem _ _ (alphaSchur_mem_filtration hk mu)
    have hx_ext : extComp (2 * lam.1.card)
        (CliffordAlgebra.equivExterior (isotropyQuadraticForm n k) x.1) = 0 := by
      have h1 := congrArg Subtype.val hd_zero
      rw [ZeroMemClass.coe_zero, AddSubmonoidClass.coe_finsetSum] at h1
      dsimp only [x]
      rw [AddSubmonoidClass.coe_finsetSum, map_sum, map_sum, ← h1]
      refine Finset.sum_congr rfl fun mu hmu ↦ ?_
      rw [SetLike.val_smul, map_smul, map_smul, SetLike.val_smul, coe_grAlphaSchur,
        (Finset.mem_filter.mp hmu).2]
    have hx_pred0 : CliffordAlgebra.equivExterior (isotropyQuadraticForm n k) x.1 ∈
        CliffordAlgebra.filtration (0 : QuadraticForm ℂ (isotropySubspace n k))
          (2 * lam.1.card - 1) :=
      mem_zero_form_filtration_pred_of_extComp_eq_zero (by omega)
        (CliffordAlgebra.equivExterior_mem_zero_form_filtration _ hx_2d) hx_ext
    have hx_pred : (x : CliffordAlgebra (isotropyQuadraticForm n k)) ∈
        CliffordAlgebra.filtration (isotropyQuadraticForm n k) (2 * (lam.1.card - 1) + 1) := by
      have hrew : 2 * (lam.1.card - 1) + 1 = 2 * lam.1.card - 1 := by omega
      rw [hrew]
      simpa only [LinearEquiv.symm_apply_apply] using
        CliffordAlgebra.equivExterior_symm_mem_filtration (isotropyQuadraticForm n k) hx_pred0
    have hx_even : (x : CliffordAlgebra (isotropyQuadraticForm n k)) ∈
        CliffordAlgebra.filtration (isotropyQuadraticForm n k) (2 * (lam.1.card - 1)) := by
      have hm : (x : CliffordAlgebra (isotropyQuadraticForm n k)) ∈
          CliffordAlgebra.filtration (isotropyQuadraticForm n k) (2 * (lam.1.card - 1) + 1) ⊓
            (cliffordInvariants n k).toSubmodule := ⟨hx_pred, x.2⟩
      rw [cliffordInvariants_inf_filtration_two_mul_add_one hk (lam.1.card - 1)] at hm
      exact hm.1
    have hrepr := (mem_filtration_two_mul_iff_alphaSchurBasis_repr hk x).mp hx_even lam
      (by omega)
    have hx_repr : (alphaSchurBasis hk).repr x lam = c lam := by
      dsimp only [x]
      change ((Finsupp.lapply lam : _ →ₗ[ℂ] ℂ).comp (alphaSchurBasis hk).repr.toLinearMap)
        (∑ mu ∈ S_d, c mu • alphaSchur hk mu) = c lam
      rw [map_sum, Finset.sum_eq_single lam]
      · simp [← alphaSchurBasis_apply]
      · intro mu _ hne
        simp [← alphaSchurBasis_apply, hne.symm]
      · intro hnot
        exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ lam, rfl⟩))
    exact hx_repr.symm.trans hrepr

/-- Basis `{gr α(s_λ) | λ ∈ ℬ(k, n - k)}` of `(⋀ 𝔭)^𝔨`, with `gr α(s_λ) ∈ ⋀^{2|λ|} 𝔭`. -/
noncomputable def grAlphaSchurBasis {n k : ℕ} (hk : k ≤ n) :
    Module.Basis (YoungDiagram.BoxDiagram k (n - k)) ℂ (exteriorInvariants n k) :=
  let _ : Nonempty (YoungDiagram.BoxDiagram k (n - k)) :=
    ⟨⟨⊥, YoungDiagram.fitsInBox_bot k (n - k)⟩⟩
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_grAlphaSchur hk) (by
    rw [YoungDiagram.BoxDiagram.card_boxDiagram, finrank_exteriorInvariants hk,
      Nat.add_sub_of_le hk])

@[simp, grind =] theorem grAlphaSchurBasis_apply {n k : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    grAlphaSchurBasis hk lam = grAlphaSchur hk lam := by
  simp [grAlphaSchurBasis]

/-- Graded `ℂ`-algebra isomorphism `SchubertRing ℂ k (n - k) ≃ₐ[ℂ] (⋀ 𝔭)^𝔨` sending
`σ_λ` to `gr α(s_λ)`. -/
noncomputable def schubertRingEquivExteriorInvariants {n k : ℕ} (hk : k ≤ n) :
    MvPolynomial.SchubertRing ℂ k (n - k) ≃ₐ[ℂ] exteriorInvariants n k :=
  let sb := MvPolynomial.schubertBasis ℂ k (n - k)
  let gb := grAlphaSchurBasis hk
  let e : MvPolynomial.SchubertRing ℂ k (n - k) ≃ₗ[ℂ] exteriorInvariants n k :=
    sb.equiv gb (Equiv.refl _)
  AlgEquiv.ofLinearEquiv e
    (by
      change e 1 = 1
      have h1 : (1 : MvPolynomial.SchubertRing ℂ k (n - k)) =
          sb ⟨⊥, YoungDiagram.fitsInBox_bot k (n - k)⟩ := by
        simp [sb, MvPolynomial.schubertBasis_apply, MvPolynomial.schubertClass_bot]
      rw [h1]
      dsimp only [e]
      rw [Module.Basis.equiv_apply, Equiv.refl_apply, grAlphaSchurBasis_apply, grAlphaSchur_bot])
    (fun x y ↦ by
      let L : MvPolynomial.SchubertRing ℂ k (n - k) →ₗ[ℂ] exteriorInvariants n k :=
        e.toLinearMap
      have hbasis : ∀ (lam mu : YoungDiagram.BoxDiagram k (n - k)),
          L (sb lam * sb mu) = L (sb lam) * L (sb mu) := fun lam mu ↦ by
        have hm := MvPolynomial.schubertClass_mul_schubertClass ℂ lam mu
        simp only [← MvPolynomial.schubertBasis_apply ℂ k (n - k)] at hm
        change sb lam * sb mu = _ at hm
        rw [hm, map_sum]
        have he_lam : L (sb lam) = grAlphaSchur hk lam := by
          change e (sb lam) = _
          dsimp only [e]
          rw [Module.Basis.equiv_apply, Equiv.refl_apply, grAlphaSchurBasis_apply]
        have he_mu : L (sb mu) = grAlphaSchur hk mu := by
          change e (sb mu) = _
          dsimp only [e]
          rw [Module.Basis.equiv_apply, Equiv.refl_apply, grAlphaSchurBasis_apply]
        rw [he_lam, he_mu, grAlphaSchur_mul]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [map_smul, show L (sb ν) = grAlphaSchur hk ν by
          change e (sb ν) = _
          dsimp only [e]
          rw [Module.Basis.equiv_apply, Equiv.refl_apply, grAlphaSchurBasis_apply]]
      change L (x * y) = L x * L y
      rw [← sb.sum_repr x, ← sb.sum_repr y, Finset.sum_mul, map_sum]
      conv_rhs => rw [map_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun lam _ ↦ ?_
      rw [Finset.mul_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun mu _ ↦ ?_
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, map_smul, map_smul, map_smul, map_smul,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hbasis lam mu])

@[simp, grind =] theorem schubertRingEquivExteriorInvariants_schubertClass {n k : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    schubertRingEquivExteriorInvariants hk (MvPolynomial.schubertClass ℂ k (n - k) lam.1) =
      grAlphaSchur hk lam := by
  rw [← MvPolynomial.schubertBasis_apply ℂ k (n - k) lam]
  change ((MvPolynomial.schubertBasis ℂ k (n - k)).equiv (grAlphaSchurBasis hk) (Equiv.refl _))
      (MvPolynomial.schubertBasis ℂ k (n - k) lam) = _
  rw [Module.Basis.equiv_apply, Equiv.refl_apply, grAlphaSchurBasis_apply]

/-- **Cartan–Borel theorem (`\eqref{thmCB}`) on `(⋀ 𝔭)^𝔨`**: algebra isomorphism
`ℂ[𝔱^*]^{W_𝔨} / I_+ ≃ₐ[ℂ] (⋀ 𝔭)^𝔨` induced by `gr α`, sending `[s_λ]` to `gr α(s_λ)`. -/
noncomputable def cartanBorelAlgEquiv {n k : ℕ} (hk : k ≤ n) :
    (weylInvariants ℂ k (n - k) ⧸ typeAPositiveIdeal ℂ k (n - k)) ≃ₐ[ℂ]
      exteriorInvariants n k :=
  (typeAPositiveQuotientEquivSchubert ℂ k (n - k)).trans
    (schubertRingEquivExteriorInvariants hk)

@[simp, grind =] theorem cartanBorelAlgEquiv_mk_firstVarsSchur {n k : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    cartanBorelAlgEquiv hk
        (Ideal.Quotient.mk (typeAPositiveIdeal ℂ k (n - k)) (firstVarsSchur ℂ k (n - k) lam.1)) =
      grAlphaSchur hk lam := by
  rw [cartanBorelAlgEquiv, AlgEquiv.trans_apply,
    typeAPositiveQuotientEquivSchubert_mk_firstVarsSchur,
    schubertRingEquivExteriorInvariants_schubertClass]

/-- **Cartan–Borel theorem (`\eqref{thmCB}`) on `(⋀ 𝔭^*)^𝔨`**: algebra isomorphism
`ℂ[𝔱^*]^{W_𝔨} / I_+ ≃ₐ[ℂ] (⋀ 𝔭^*)^𝔨` modeling the de Rham cohomology ring of
`U(n) / (U(k) × U(n - k)) ≃ₜ Gr(k, ℂ^n)`. -/
noncomputable def cartanBorelDualAlgEquiv {n k : ℕ} (hk : k ≤ n) :
    (weylInvariants ℂ k (n - k) ⧸ typeAPositiveIdeal ℂ k (n - k)) ≃ₐ[ℂ]
      exteriorDualInvariants n k :=
  (cartanBorelAlgEquiv hk).trans (exteriorInvariantsEquivDual n k)

@[simp, grind =] theorem cartanBorelDualAlgEquiv_mk_firstVarsSchur {n k : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    cartanBorelDualAlgEquiv hk
        (Ideal.Quotient.mk (typeAPositiveIdeal ℂ k (n - k)) (firstVarsSchur ℂ k (n - k) lam.1)) =
      exteriorInvariantsEquivDual n k (grAlphaSchur hk lam) := by
  rw [cartanBorelDualAlgEquiv, AlgEquiv.trans_apply, cartanBorelAlgEquiv_mk_firstVarsSchur]

end CartanBorel

end Papers.arxiv_2411_11663
