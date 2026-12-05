module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dali Zangurashvili, "The criteria for the
   uniqueness of a weight homomorphism of a baric algebra", arXiv:2412.04612,
   https://arxiv.org/abs/2412.04612v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.BaricAlgebra
public import PaperLib.LinearAlgebra.Matrix.StochasticGroup
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Papers.arxiv_2412_04612.EtheringtonCriteria

/-!
# Weight Homomorphisms, Semi-Natural Bases, and Transition Matrices

This module formalizes Section 3 of Dali Zangurashvili, *"The criteria for the uniqueness of a
weight homomorphism of a baric algebra"* (`arXiv:2412.04612`), relating semi-natural bases,
Etherington's system, transition matrices in `GL_n(K)`, and the row-stochastic subgroup `RS_n(K)`.

## Main declarations

* `Papers.arxiv_2412_04612.transitionMatrix`,
  `Papers.arxiv_2412_04612.basisOfTransitionMatrix`: transition matrix `M = (σ_{ik})` from a
  basis `e` to a basis `f` (`f i = ∑ k, σ i k • e k`) and basis realization of `M ∈ GL_n(K)`.
* `Papers.arxiv_2412_04612.proposition_3_1`: `e` is semi-natural iff the row-sum vector
  `M.val *ᵥ 1` solves Etherington's system with respect to `f`.
* `Papers.arxiv_2412_04612.lemma_3_2`: surjectivity of `M ↦ M.val *ᵥ 1` from `GL_n(K)` onto
  `K^n \ {0}` for `n ≥ 1`.
* `Papers.arxiv_2412_04612.lemma_3_3_rowStochastic`,
  `Papers.arxiv_2412_04612.lemma_3_3_colStochastic`: subgroup structure of `RS_n(K)` and
  `CS_n(K)` inside `GL_n(K)`.
* `Papers.arxiv_2412_04612.theorem_3_4`: characterization of unique weight homomorphism via
  row-stochasticity of transition matrices between semi-natural bases.

## Source correspondence

* `main.tex` (`arXiv:2412.04612`), Section 3:
  - Transition matrix definition (lines 232–236) -> `transitionMatrix`,
    `basisOfTransitionMatrix`
  - Proposition 3.1 (lines 238–281) -> `proposition_3_1`
  - Lemma 3.2 (lines 283–304) -> `lemma_3_2`
  - Lemma 3.3 (lines 308–310) -> `lemma_3_3_rowStochastic`, `lemma_3_3_colStochastic`
  - Theorem 3.4 (lines 312–328) -> `theorem_3_4`

## Formalization Notes

None in Section 3.
-/

public section

namespace Papers.arxiv_2412_04612

open scoped Matrix

section TransitionMatrix

variable {ι K A : Type*} [Fintype ι] [DecidableEq ι] [Field K]
  [AddCommGroup A] [Module K A]

/-- The transition matrix `M = (σ_{ik}) ∈ GL_ι(K)` from a basis `e` to a basis `f`, defined by
`f i = ∑ k, σ i k • e k` (`σ i k = e.repr (f i) k = (e.toMatrix f)ᵀ i k`). -/
@[expose] noncomputable def transitionMatrix (e f : Module.Basis ι K A) :
    Matrix.GeneralLinearGroup ι K :=
  { val := (e.toMatrix f)ᵀ
    inv := (f.toMatrix e)ᵀ
    val_inv := by
      rw [← Matrix.transpose_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.transpose_one]
    inv_val := by
      rw [← Matrix.transpose_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.transpose_one] }

@[simp]
lemma transitionMatrix_apply (e f : Module.Basis ι K A) (i k : ι) :
    (transitionMatrix e f).val i k = e.repr (f i) k :=
  rfl

@[simp]
lemma inv_transitionMatrix_apply (e f : Module.Basis ι K A) (i k : ι) :
    ((transitionMatrix e f)⁻¹).val i k = f.repr (e i) k :=
  rfl

lemma inv_transitionMatrix (e f : Module.Basis ι K A) :
    (transitionMatrix e f)⁻¹ = transitionMatrix f e := by
  ext i k
  rfl

lemma basis_eq_sum_transitionMatrix (e f : Module.Basis ι K A) (i : ι) :
    f i = ∑ k : ι, (transitionMatrix e f).val i k • e k := by
  conv_lhs => rw [← e.sum_repr (f i)]
  rfl

lemma basis_eq_sum_inv_transitionMatrix (e f : Module.Basis ι K A) (i : ι) :
    e i = ∑ k : ι, ((transitionMatrix e f)⁻¹).val i k • f k := by
  rw [inv_transitionMatrix]
  exact basis_eq_sum_transitionMatrix f e i

@[simp]
lemma transitionMatrix_self (e : Module.Basis ι K A) :
    transitionMatrix e e = 1 := by
  ext i k
  simp [transitionMatrix, Module.Basis.toMatrix_self]

lemma transitionMatrix_trans (e f g : Module.Basis ι K A) :
    transitionMatrix e g = transitionMatrix f g * transitionMatrix e f := by
  ext i k
  have hg : g i = ∑ j : ι, f.repr (g i) j • f j := (f.sum_repr (g i)).symm
  calc
    (transitionMatrix e g).val i k = e.repr (g i) k := rfl
    _ = e.repr (∑ j : ι, f.repr (g i) j • f j) k := by rw [← hg]
    _ = ∑ j : ι, f.repr (g i) j * e.repr (f j) k := by
          rw [map_sum]
          simp [map_smul, smul_eq_mul]
    _ = ∑ j : ι, (transitionMatrix f g).val i j * (transitionMatrix e f).val j k := rfl
    _ = (transitionMatrix f g * transitionMatrix e f).val i k := by
          simp [Units.val_mul, Matrix.mul_apply]

private noncomputable def basisChangeEquiv (f : Module.Basis ι K A)
    (M : Matrix.GeneralLinearGroup ι K) : A ≃ₗ[K] A :=
  LinearEquiv.ofLinearMap
    (f.constr K (fun i => ∑ k : ι, (M⁻¹).val i k • f k))
    (f.constr K (fun i => ∑ k : ι, M.val i k • f k))
    (f.ext fun i => by
      simp only [LinearMap.comp_apply, Module.Basis.constr_basis, map_sum, map_smul,
        LinearMap.id_apply, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      calc
        ∑ j : ι, ∑ k : ι, (M.val i k * (M⁻¹).val k j) • f j
            = ∑ j : ι, (M.val * (M⁻¹).val) i j • f j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← Finset.sum_smul, Matrix.mul_apply]
        _ = ∑ j : ι, (1 : Matrix ι ι K) i j • f j := by
              rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        _ = f i := by simp [Matrix.one_apply])
    (f.ext fun i => by
      simp only [LinearMap.comp_apply, Module.Basis.constr_basis, map_sum, map_smul,
        LinearMap.id_apply, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      calc
        ∑ j : ι, ∑ k : ι, ((M⁻¹).val i k * M.val k j) • f j
            = ∑ j : ι, ((M⁻¹).val * M.val) i j • f j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← Finset.sum_smul, Matrix.mul_apply]
        _ = ∑ j : ι, (1 : Matrix ι ι K) i j • f j := by
              rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        _ = f i := by simp [Matrix.one_apply])

/-- Given a basis `f` of `A` and `M ∈ GL_ι(K)`, the basis `e` of `A` whose transition matrix to
`f` is `M` (explicitly `e i = ∑ k, (M⁻¹).val i k • f k`). -/
noncomputable def basisOfTransitionMatrix (f : Module.Basis ι K A)
    (M : Matrix.GeneralLinearGroup ι K) : Module.Basis ι K A :=
  f.map (basisChangeEquiv f M)

lemma basisOfTransitionMatrix_apply (f : Module.Basis ι K A)
    (M : Matrix.GeneralLinearGroup ι K) (i : ι) :
    basisOfTransitionMatrix f M i = ∑ k : ι, (M⁻¹).val i k • f k := by
  simp [basisOfTransitionMatrix, basisChangeEquiv]

@[simp]
lemma transitionMatrix_basisOfTransitionMatrix (f : Module.Basis ι K A)
    (M : Matrix.GeneralLinearGroup ι K) :
    transitionMatrix (basisOfTransitionMatrix f M) f = M := by
  ext i k
  have hfi : f i = ∑ j : ι, M.val i j • basisOfTransitionMatrix f M j := by
    calc
      f i = ∑ l : ι, (1 : Matrix ι ι K) i l • f l := by simp [Matrix.one_apply]
      _ = ∑ l : ι, (M.val * (M⁻¹).val) i l • f l := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      _ = ∑ j : ι, M.val i j • (∑ l : ι, (M⁻¹).val j l • f l) := by
            simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
            rw [Finset.sum_comm]
      _ = ∑ j : ι, M.val i j • basisOfTransitionMatrix f M j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [basisOfTransitionMatrix_apply]
  rw [transitionMatrix_apply, hfi, map_sum]
  simp [Module.Basis.repr_self, Finsupp.single_apply]

lemma basisOfTransitionMatrix_transitionMatrix (e f : Module.Basis ι K A) :
    basisOfTransitionMatrix f (transitionMatrix e f) = e := by
  ext i
  rw [basisOfTransitionMatrix_apply, ← basis_eq_sum_inv_transitionMatrix e f i]

end TransitionMatrix

section Section3Results

variable {ι K A : Type*} [Fintype ι] [DecidableEq ι] [Field K]
  [NonUnitalNonAssocRing A] [Module K A] [SMulCommClass K A A] [IsScalarTower K A A]

omit [DecidableEq ι] in
private lemma sum_swap_right {M : Type*} [AddCommMonoid M]
    (f : ι → ι → ι → M) :
    (∑ k : ι, ∑ l : ι, ∑ m : ι, f k l m) = ∑ m : ι, ∑ k : ι, ∑ l : ι, f k l m := by
  calc
    (∑ k : ι, ∑ l : ι, ∑ m : ι, f k l m)
        = ∑ k : ι, ∑ m : ι, ∑ l : ι, f k l m :=
          Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ m : ι, ∑ k : ι, ∑ l : ι, f k l m := Finset.sum_comm

private lemma sum_mul_structureConstants_eq (e f : Module.Basis ι K A) (i j : ι) :
    ∑ k : ι, ∑ l : ι,
      (transitionMatrix e f).val i k * (transitionMatrix e f).val j l *
        (∑ m : ι, e.structureConstants k l m) =
      ∑ m : ι, f.structureConstants i j m * ((transitionMatrix e f).val *ᵥ 1) m := by
  have h1 : f i * f j =
      ∑ m : ι,
        (∑ k : ι, ∑ l : ι,
          (transitionMatrix e f).val i k * (transitionMatrix e f).val j l *
            e.structureConstants k l m) • e m := by
    conv_lhs =>
      rw [basis_eq_sum_transitionMatrix e f i, basis_eq_sum_transitionMatrix e f j]
    simp only [Finset.sum_mul]
    calc
      ∑ k : ι, ((transitionMatrix e f).val i k • e k) *
          ∑ l : ι, (transitionMatrix e f).val j l • e l
          = ∑ k : ι, ∑ l : ι,
              ((transitionMatrix e f).val i k * (transitionMatrix e f).val j l) • (e k * e l) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [Finset.mul_sum, smul_mul_smul_comm]
      _ = ∑ k : ι, ∑ l : ι, ∑ m : ι,
            ((transitionMatrix e f).val i k * (transitionMatrix e f).val j l *
              e.structureConstants k l m) • e m := by
            refine Finset.sum_congr rfl fun k _ =>
              Finset.sum_congr rfl fun l _ => ?_
            rw [e.mul_eq_sum_structureConstants k l, Finset.smul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [smul_smul]
      _ = ∑ m : ι,
            (∑ k : ι, ∑ l : ι,
              (transitionMatrix e f).val i k * (transitionMatrix e f).val j l *
                e.structureConstants k l m) • e m := by
            rw [sum_swap_right]
            refine Finset.sum_congr rfl fun m _ => ?_
            simp only [Finset.sum_smul]
  have h2 : f i * f j =
      ∑ p : ι, (∑ m : ι, f.structureConstants i j m * (transitionMatrix e f).val m p) • e p := by
    rw [f.mul_eq_sum_structureConstants i j]
    calc
      ∑ m : ι, f.structureConstants i j m • f m
          = ∑ m : ι, f.structureConstants i j m •
              ∑ p : ι, (transitionMatrix e f).val m p • e p := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [basis_eq_sum_transitionMatrix e f m]
      _ = ∑ p : ι,
            (∑ m : ι, f.structureConstants i j m * (transitionMatrix e f).val m p) • e p := by
            simp only [Finset.smul_sum, smul_smul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_smul]
  have hcoeff : ∀ p : ι,
      ∑ k : ι, ∑ l : ι,
        (transitionMatrix e f).val i k * (transitionMatrix e f).val j l *
          e.structureConstants k l p =
        ∑ m : ι, f.structureConstants i j m * (transitionMatrix e f).val m p := by
    intro p
    have heq := congrArg (fun a => e.repr a p) (h1.symm.trans h2)
    simpa [map_sum, map_smul, Module.Basis.repr_self, Finsupp.single_apply] using heq
  calc
    ∑ k : ι, ∑ l : ι,
        (transitionMatrix e f).val i k * (transitionMatrix e f).val j l *
          (∑ m : ι, e.structureConstants k l m)
        = ∑ m : ι, ∑ k : ι, ∑ l : ι,
            (transitionMatrix e f).val i k * (transitionMatrix e f).val j l *
              e.structureConstants k l m := by
          simp only [Finset.mul_sum]
          exact sum_swap_right _
    _ = ∑ p : ι, ∑ m : ι, f.structureConstants i j m * (transitionMatrix e f).val m p := by
          refine Finset.sum_congr rfl fun p _ => hcoeff p
    _ = ∑ m : ι, f.structureConstants i j m * ((transitionMatrix e f).val *ᵥ 1) m := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          simp [Matrix.mulVec, dotProduct, Finset.mul_sum]

/-- **Proposition 3.1**: Let `e` and `f` be finite bases of `A`, and let `M` be the transition
matrix from `e` to `f`. Then `e` is semi-natural if and only if `α = M.val *ᵥ 1` is a solution of
Etherington's system with respect to `f`. -/
theorem proposition_3_1 (e f : Module.Basis ι K A) :
    e.IsSemiNatural ↔
      let α : ι → K := (transitionMatrix e f).val *ᵥ 1
      ∀ i j : ι, α i * α j = ∑ k : ι, f.structureConstants i j k * α k := by
  dsimp only
  have hα_apply : ∀ i : ι, ((transitionMatrix e f).val *ᵥ 1) i =
      ∑ k : ι, (transitionMatrix e f).val i k := fun i => by
    simp [Matrix.mulVec, dotProduct]
  constructor
  · intro he i j
    rw [← sum_mul_structureConstants_eq e f i j]
    simp only [(Module.Basis.isSemiNatural_iff e).mp he, mul_one, hα_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Finset.mul_sum]
  · intro hsol
    have hRα : ∀ i : ι,
        ∑ k : ι, ((transitionMatrix e f)⁻¹).val i k * ((transitionMatrix e f).val *ᵥ 1) k = 1 := by
      intro i
      calc
        ∑ k : ι, ((transitionMatrix e f)⁻¹).val i k * ((transitionMatrix e f).val *ᵥ 1) k
            = ∑ k : ι, ((transitionMatrix e f)⁻¹).val i k *
                ∑ p : ι, (transitionMatrix e f).val k p := by
              refine Finset.sum_congr rfl fun k _ => by rw [hα_apply]
        _ = ∑ p : ι, (((transitionMatrix e f)⁻¹).val * (transitionMatrix e f).val) i p := by
              simp only [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Matrix.mul_apply]
        _ = ∑ p : ι, (1 : Matrix ι ι K) i p := by
              rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        _ = 1 := by simp [Matrix.one_apply]
    rw [Module.Basis.isSemiNatural_iff]
    intro i j
    have hcoeff_fe : ∀ m : ι,
        ∑ k : ι, ∑ l : ι,
          ((transitionMatrix e f)⁻¹).val i k * ((transitionMatrix e f)⁻¹).val j l *
            f.structureConstants k l m =
          ∑ p : ι, e.structureConstants i j p * ((transitionMatrix e f)⁻¹).val p m := by
      intro m
      have h1 : e i * e j =
          ∑ p : ι,
            (∑ k : ι, ∑ l : ι,
              ((transitionMatrix e f)⁻¹).val i k * ((transitionMatrix e f)⁻¹).val j l *
                f.structureConstants k l p) • f p := by
        conv_lhs =>
          rw [basis_eq_sum_inv_transitionMatrix e f i,
            basis_eq_sum_inv_transitionMatrix e f j]
        simp only [Finset.sum_mul]
        calc
          ∑ k : ι, (((transitionMatrix e f)⁻¹).val i k • f k) *
              ∑ l : ι, ((transitionMatrix e f)⁻¹).val j l • f l
              = ∑ k : ι, ∑ l : ι,
                  (((transitionMatrix e f)⁻¹).val i k * ((transitionMatrix e f)⁻¹).val j l) •
                    (f k * f l) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                simp only [Finset.mul_sum, smul_mul_smul_comm]
          _ = ∑ k : ι, ∑ l : ι, ∑ p : ι,
                (((transitionMatrix e f)⁻¹).val i k * ((transitionMatrix e f)⁻¹).val j l *
                  f.structureConstants k l p) • f p := by
                refine Finset.sum_congr rfl fun k _ =>
                  Finset.sum_congr rfl fun l _ => ?_
                rw [f.mul_eq_sum_structureConstants k l, Finset.smul_sum]
                refine Finset.sum_congr rfl fun p _ => ?_
                rw [smul_smul]
          _ = ∑ p : ι,
                (∑ k : ι, ∑ l : ι,
                  ((transitionMatrix e f)⁻¹).val i k * ((transitionMatrix e f)⁻¹).val j l *
                    f.structureConstants k l p) • f p := by
                rw [sum_swap_right]
                refine Finset.sum_congr rfl fun p _ => ?_
                simp only [Finset.sum_smul]
      have h2 : e i * e j =
          ∑ m' : ι,
            (∑ p : ι, e.structureConstants i j p * ((transitionMatrix e f)⁻¹).val p m') • f m' := by
        rw [e.mul_eq_sum_structureConstants i j]
        calc
          ∑ p : ι, e.structureConstants i j p • e p
              = ∑ p : ι, e.structureConstants i j p •
                  ∑ m' : ι, ((transitionMatrix e f)⁻¹).val p m' • f m' := by
                refine Finset.sum_congr rfl fun p _ => ?_
                rw [basis_eq_sum_inv_transitionMatrix e f p]
          _ = ∑ m' : ι,
                (∑ p : ι, e.structureConstants i j p * ((transitionMatrix e f)⁻¹).val p m') •
                  f m' := by
                simp only [Finset.smul_sum, smul_smul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun m' _ => ?_
                rw [Finset.sum_smul]
      have heq := congrArg (fun a => f.repr a m) (h1.symm.trans h2)
      simpa [map_sum, map_smul, Module.Basis.repr_self, Finsupp.single_apply] using heq
    have h_one : (1 : K) = ∑ p : ι, e.structureConstants i j p := by
      calc
        (1 : K)
            = (∑ k : ι, ((transitionMatrix e f)⁻¹).val i k * ((transitionMatrix e f).val *ᵥ 1) k) *
                (∑ l : ι,
                  ((transitionMatrix e f)⁻¹).val j l * ((transitionMatrix e f).val *ᵥ 1) l) := by
              rw [hRα i, hRα j, mul_one]
        _ = ∑ k : ι, ∑ l : ι,
              ((transitionMatrix e f)⁻¹).val i k * ((transitionMatrix e f)⁻¹).val j l *
                (((transitionMatrix e f).val *ᵥ 1) k * ((transitionMatrix e f).val *ᵥ 1) l) := by
              simp only [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => ?_
              simp only [Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => by ring
        _ = ∑ k : ι, ∑ l : ι,
              ((transitionMatrix e f)⁻¹).val i k * ((transitionMatrix e f)⁻¹).val j l *
                (∑ m : ι, f.structureConstants k l m * ((transitionMatrix e f).val *ᵥ 1) m) := by
              refine Finset.sum_congr rfl fun k _ =>
                Finset.sum_congr rfl fun l _ => by rw [hsol k l]
        _ = ∑ k : ι, ∑ l : ι, ∑ m : ι,
              ((transitionMatrix e f)⁻¹).val i k * ((transitionMatrix e f)⁻¹).val j l *
                f.structureConstants k l m * ((transitionMatrix e f).val *ᵥ 1) m := by
              refine Finset.sum_congr rfl fun k _ =>
                Finset.sum_congr rfl fun l _ => ?_
              simp only [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ => by ring
        _ = ∑ m : ι,
              (∑ k : ι, ∑ l : ι,
                ((transitionMatrix e f)⁻¹).val i k * ((transitionMatrix e f)⁻¹).val j l *
                  f.structureConstants k l m) *
                ((transitionMatrix e f).val *ᵥ 1) m := by
              rw [sum_swap_right]
              refine Finset.sum_congr rfl fun m _ => ?_
              simp only [Finset.sum_mul]
        _ = ∑ m : ι,
              (∑ p : ι, e.structureConstants i j p * ((transitionMatrix e f)⁻¹).val p m) *
                ((transitionMatrix e f).val *ᵥ 1) m := by
              refine Finset.sum_congr rfl fun m _ => by rw [hcoeff_fe m]
        _ = ∑ p : ι, e.structureConstants i j p *
              (∑ m : ι,
                ((transitionMatrix e f)⁻¹).val p m * ((transitionMatrix e f).val *ᵥ 1) m) := by
              simp only [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p _ => ?_
              refine Finset.sum_congr rfl fun m _ => by ring
        _ = ∑ p : ι, e.structureConstants i j p := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [hRα p, mul_one]
    exact h_one.symm

/-- **Lemma 3.2**: For any tuple `α : ι → K` over a nonempty finite index type `ι`, there exists
an invertible matrix `M ∈ GL_ι(K)` whose row sums equal `α` if and only if `α ≠ 0`. -/
lemma lemma_3_2 [Nonempty ι] (α : ι → K) :
    (∃ M : Matrix.GeneralLinearGroup ι K, ∀ i : ι, ∑ k : ι, M.val i k = α i) ↔ α ≠ 0 := by
  simpa [funext_iff, Matrix.mulVec, dotProduct] using Matrix.exists_gl_mulVec_one_eq α

/-- **Lemma 3.3 (Row stochastic subgroup)**: The invertible row-stochastic matrices form a
subgroup `Matrix.rowSumOneSubgroup ι K` of `Matrix.GeneralLinearGroup ι K`. -/
lemma lemma_3_3_rowStochastic :
    (1 : Matrix.GeneralLinearGroup ι K) ∈ Matrix.rowSumOneSubgroup ι K ∧
      (∀ M N : Matrix.GeneralLinearGroup ι K,
        M ∈ Matrix.rowSumOneSubgroup ι K → N ∈ Matrix.rowSumOneSubgroup ι K →
          M * N ∈ Matrix.rowSumOneSubgroup ι K) ∧
      (∀ M : Matrix.GeneralLinearGroup ι K,
        M ∈ Matrix.rowSumOneSubgroup ι K → M⁻¹ ∈ Matrix.rowSumOneSubgroup ι K) :=
  ⟨(Matrix.rowSumOneSubgroup ι K).one_mem,
    fun _ _ hM hN => (Matrix.rowSumOneSubgroup ι K).mul_mem hM hN,
    fun _ hM => (Matrix.rowSumOneSubgroup ι K).inv_mem hM⟩

/-- **Lemma 3.3 (Column stochastic subgroup)**: The invertible column-stochastic matrices form a
subgroup `Matrix.colSumOneSubgroup ι K` of `Matrix.GeneralLinearGroup ι K`. -/
lemma lemma_3_3_colStochastic :
    (1 : Matrix.GeneralLinearGroup ι K) ∈ Matrix.colSumOneSubgroup ι K ∧
      (∀ M N : Matrix.GeneralLinearGroup ι K,
        M ∈ Matrix.colSumOneSubgroup ι K → N ∈ Matrix.colSumOneSubgroup ι K →
          M * N ∈ Matrix.colSumOneSubgroup ι K) ∧
      (∀ M : Matrix.GeneralLinearGroup ι K,
        M ∈ Matrix.colSumOneSubgroup ι K → M⁻¹ ∈ Matrix.colSumOneSubgroup ι K) :=
  ⟨(Matrix.colSumOneSubgroup ι K).one_mem,
    fun _ _ hM hN => (Matrix.colSumOneSubgroup ι K).mul_mem hM hN,
    fun _ hM => (Matrix.colSumOneSubgroup ι K).inv_mem hM⟩

/-- **Theorem 3.4**: Let `A` be a baric algebra and `e` be a semi-natural basis of `A`. The
following conditions are equivalent:
(i) `A` has a unique weight homomorphism;
(ii) the transition matrix from any semi-natural basis `e'` to `e` is row stochastic;
(iii) the transition matrix from any semi-natural basis `e'` to any semi-natural basis `e''` is
row stochastic. -/
theorem theorem_3_4 (e : Module.Basis ι K A) (hbaric : NonAssocRing.IsBaric K A)
    (_he : e.IsSemiNatural) :
    List.TFAE
      [∃! ω : A →ₙₐ[K] K, ω ≠ 0,
       ∀ e' : Module.Basis ι K A, e'.IsSemiNatural →
         transitionMatrix e' e ∈ Matrix.rowSumOneSubgroup ι K,
       ∀ e' e'' : Module.Basis ι K A, e'.IsSemiNatural → e''.IsSemiNatural →
         transitionMatrix e' e'' ∈ Matrix.rowSumOneSubgroup ι K] := by
  have hne : Nonempty ι := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    obtain ⟨ω, hω⟩ := (NonAssocRing.isBaric_iff K A).mp hbaric
    apply hω
    ext a
    rw [← e.sum_repr a, map_sum, NonUnitalAlgHom.zero_apply]
    simp
  tfae_have 1 → 3 := by
    rintro ⟨ω, hω, huniq⟩ e' e'' he' he''
    have hsol : ∀ i j : ι,
        ((transitionMatrix e' e'').val *ᵥ 1) i * ((transitionMatrix e' e'').val *ᵥ 1) j =
          ∑ k : ι, e''.structureConstants i j k * ((transitionMatrix e' e'').val *ᵥ 1) k :=
      (proposition_3_1 e' e'').mp he'
    have hne0 : (transitionMatrix e' e'').val *ᵥ 1 ≠ 0 :=
      (lemma_3_2 _).mp ⟨transitionMatrix e' e'', fun i => by simp [Matrix.mulVec, dotProduct]⟩
    have hmem₁ : (transitionMatrix e' e'').val *ᵥ 1 ∈ e''.etheringtonSolutions :=
      Module.Basis.mem_etheringtonSolutions.mpr ⟨hne0, hsol⟩
    have hmem₂ : (fun _ : ι => (1 : K)) ∈ e''.etheringtonSolutions :=
      (lemma_2_5 e'').mp he''
    obtain ⟨x₀, _, hx₀_uniq⟩ := (theorem_2_6 e'').mp ⟨ω, hω, huniq⟩
    have heq : (transitionMatrix e' e'').val *ᵥ 1 = (fun _ : ι => (1 : K)) :=
      (hx₀_uniq _ hmem₁).trans (hx₀_uniq _ hmem₂).symm
    exact Matrix.mem_rowSumOneSubgroup.mpr heq
  tfae_have 3 → 2 := fun h3 e' he' => h3 e' e he' _he
  tfae_have 2 → 1 := by
    intro h2
    rw [theorem_2_6 e]
    refine ⟨fun _ : ι => (1 : K), (lemma_2_5 e).mp _he, fun α hα => ?_⟩
    have hα_ne : α ≠ 0 := (Module.Basis.mem_etheringtonSolutions.mp hα).1
    obtain ⟨M, hM⟩ := (lemma_3_2 α).mpr hα_ne
    have hM_mulVec : M.val *ᵥ 1 = α := by
      ext i
      simpa [Matrix.mulVec, dotProduct] using hM i
    let e' := basisOfTransitionMatrix e M
    have he'_sn : e'.IsSemiNatural := by
      rw [proposition_3_1 e' e, transitionMatrix_basisOfTransitionMatrix, hM_mulVec]
      exact (Module.Basis.mem_etheringtonSolutions.mp hα).2
    have hM_rs : M ∈ Matrix.rowSumOneSubgroup ι K := by
      simpa [e'] using h2 e' he'_sn
    rw [← hM_mulVec]
    exact Matrix.mem_rowSumOneSubgroup.mp hM_rs
  tfae_finish

end Section3Results

end Papers.arxiv_2412_04612
