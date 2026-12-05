module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Shestakov, Zerui Zhang, "An Anick type
   wild automorphism of free Poisson algebras", arXiv:2407.04919,
   https://arxiv.org/abs/2407.04919. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_04919.CohnMatrix
public import Papers.arxiv_2407_04919.TameAutomorphisms
public import Papers.arxiv_2407_04919.JacobianChainRule

import PaperLib.Algebra.KTheory.Determinant.LocalEuclidean
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Elementary `E₂` Factorization of Tame Conjugates and Theorem 4.2 / Corollary 4.3

This module establishes the full, unconditional statements of Theorem 4.2 and
Corollary 4.3 in Section 4 of Shestakov and Zhang
(`arXiv:2407.04919`):

- **Univariate `k[M]` projection and `H = 0` specialization**: proves that for every `g ∈ P_3`,
  `η^e(π_3^e(∂g/∂x_3))` equals `polyToEnvM k (derivative (etaPoly k g))`, so the third column of
  `η^e(J(ψ))` is invariant under setting `H_{x_3} = 0`.
- **Euclidean `E₂` reduction over `k[M]`**: proves that any `SL₂(k[M, H])`-matrix of the form
  `I₂ + u vᵀ` whose column vector `u` lies in `k[M]^2` belongs to `E₂(P{x_3}^e)`.
- **Unconditional Theorem 4.2 (`isElemMatrix2_etaEnv_jacobianMatrix2_conj`)**: for every
  elementary automorphism `φ = σ(i, 1, f)` with `f ∈ Ker(π_3)` and every `ψ ∈ TA(P_3)`, we
  have `η^e(J_2(ψ φ ψ⁻¹)) ∈ E₂(P{x_3}^e)`. The proof proceeds by decomposing
  `η^e(J(ψ)) = A₀(ψ) * Q(ψ)` with `A₀(ψ) ∈ GL₃(k[M])` and `topLeft2 Q(ψ) ∈ E₂(P{x_3}^e)` along a
  tame factorization of `ψ`, bypassing the non-commutative diagram `\eta ∘ \overline{ψ_1}` in the
  source text (`not_exists_eta_comm_elemZero_varTwo`).
- **Unconditional Corollary 4.3 (`isElemMatrix2_etaEnv_jacobianMatrix2`)**: for every
  `φ ∈ TA(P_3)` satisfying `overline φ = id`, `η^e(J_2(φ)) ∈ E₂(P{x_3}^e)`.

All declarations are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2407_04919

open Poisson EnvelopingAlgebra
open scoped Matrix

section MatrixHelpers

/-- Explicit constructor for a `3 × 3` matrix over `R`. -/
@[expose] def mat3 {R : Type*} (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a00 | 0, 1 => a01 | 0, 2 => a02
    | 1, 0 => a10 | 1, 1 => a11 | 1, 2 => a12
    | 2, 0 => a20 | 2, 1 => a21 | 2, 2 => a22

@[simp]
theorem mat3_00 {R : Type*} (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 0 0 = a00 := rfl

@[simp]
theorem mat3_01 {R : Type*} (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 0 1 = a01 := rfl

@[simp]
theorem mat3_02 {R : Type*} (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 0 2 = a02 := rfl

@[simp]
theorem mat3_10 {R : Type*} (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 1 0 = a10 := rfl

@[simp]
theorem mat3_11 {R : Type*} (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 1 1 = a11 := rfl

@[simp]
theorem mat3_12 {R : Type*} (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 1 2 = a12 := rfl

@[simp]
theorem mat3_20 {R : Type*} (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 2 0 = a20 := rfl

@[simp]
theorem mat3_21 {R : Type*} (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 2 1 = a21 := rfl

@[simp]
theorem mat3_22 {R : Type*} (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 2 2 = a22 := rfl

theorem mat3_mul {R : Type*} [Semiring R]
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 b00 b01 b02 b10 b11 b12 b20 b21 b22 : R) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 * mat3 b00 b01 b02 b10 b11 b12 b20 b21 b22 =
      mat3
        (a00 * b00 + a01 * b10 + a02 * b20) (a00 * b01 + a01 * b11 + a02 * b21)
        (a00 * b02 + a01 * b12 + a02 * b22) (a10 * b00 + a11 * b10 + a12 * b20)
        (a10 * b01 + a11 * b11 + a12 * b21) (a10 * b02 + a11 * b12 + a12 * b22)
        (a20 * b00 + a21 * b10 + a22 * b20) (a20 * b01 + a21 * b11 + a22 * b21)
        (a20 * b02 + a21 * b12 + a22 * b22) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [mat3, Matrix.mul_apply, Fin.sum_univ_three, add_assoc]

theorem mat3_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    (mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22).map f =
      mat3 (f a00) (f a01) (f a02) (f a10) (f a11) (f a12) (f a20) (f a21) (f a22) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Extraction of the top-left `2 × 2` submatrix of a `3 × 3` matrix. -/
@[expose] def topLeft2 {R : Type*} (M : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ M i.castSucc j.castSucc

@[simp]
theorem topLeft2_mat3 {R : Type*} (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    topLeft2 (mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22) = mat2 a00 a01 a10 a11 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem topLeft2_jacobianMatrix {k : Type*} [Field k]
    (φ : FreePoissonAlgebra k (Fin 3) →ₐ[k] FreePoissonAlgebra k (Fin 3)) :
    topLeft2 (jacobianMatrix φ) = jacobianMatrix2 φ := rfl

theorem topLeft2_map {R S : Type*} (f : R → S) (M : Matrix (Fin 3) (Fin 3) R) :
    topLeft2 (M.map f) = (topLeft2 M).map f := rfl

private lemma topLeft2_mul_lowerTri {R : Type*} [Semiring R]
    (A B : Matrix (Fin 3) (Fin 3) R) (hA02 : A 0 2 = 0) (hA12 : A 1 2 = 0) :
    topLeft2 (A * B) = topLeft2 A * topLeft2 B := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [topLeft2, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, hA02, hA12]

/-- Coercion of `IsPoissonAlgHom` from `freePoissonBracketN` to `FreePoissonAlgebra.bracket`. -/
theorem isPoissonAlgHom_to_free {k : Type*} [Field k] {n : ℕ}
    {f : FreePoissonN k n →ₐ[k] FreePoissonN k n}
    (hf : LinearMap.IsPoissonAlgHom (freePoissonBracketN k n) (freePoissonBracketN k n) f) :
    LinearMap.IsPoissonAlgHom (FreePoissonAlgebra.bracket k (Fin n))
      (FreePoissonAlgebra.bracket k (Fin n)) f := by
  rw [LinearMap.isPoissonAlgHom_iff] at hf ⊢
  intro a b; simpa only [freePoissonBracketN_apply] using hf a b

/-- Compatibility between `inducedPolyAlgHom` and `inducedPolyAut`. -/
theorem inducedPolyAlgHom_toAlgHom_eq {k : Type*} [Field k] {n : ℕ}
    (φ : PoissonAut k n) :
    inducedPolyAlgHom φ.toAlgEquiv.toAlgHom = (inducedPolyAut φ).toAlgHom := by
  apply MvPolynomial.algHom_ext; intro j
  rw [inducedPolyAlgHom_X, ← freePoissonVar_def, PoissonAut.coe_toAlgEquiv_toAlgHom,
    ← abelianizeN_def, ← inducedPolyAut_abelianizeN, abelianizeN_var, polyVar_def]
  rfl

private lemma mem_range_map_of_mem_freePoissonSubalgebraWithout {k : Type*} [Field k]
    (j : Fin 3) {g : FreePoissonN k 3} (hg : g ∈ freePoissonSubalgebraWithout k j) :
    g ∈ Set.range (FreePoissonAlgebra.map (R := k)
      (Subtype.val : {r : Fin 3 // r ≠ j} → Fin 3)) := by
  let ψj : PoissonEnd k 3 := PoissonEnd.ofTuple fun r ↦ if r = j then 0 else freePoissonVar k r
  have hψg : ψj g = g := ψj.apply_eq_self_of_mem_without (fun r hr ↦ by simp [ψj, hr]) hg
  let ρj : FreePoissonN k 3 →ₐ[k] FreePoissonAlgebra k {r : Fin 3 // r ≠ j} :=
    FreePoissonAlgebra.lift (FreePoissonAlgebra.isPoissonBracket_bracket k {r : Fin 3 // r ≠ j})
      fun r ↦ if hr : r = j then 0 else FreePoissonAlgebra.of k ⟨r, hr⟩
  let incl : FreePoissonAlgebra k {r : Fin 3 // r ≠ j} →ₐ[k] FreePoissonAlgebra k (Fin 3) :=
    FreePoissonAlgebra.map (Subtype.val : {r : Fin 3 // r ≠ j} → Fin 3)
  have hcomp : incl.comp ρj = ψj.toAlgHom := by
    refine FreePoissonAlgebra.poissonAlgHom_ext
      (FreePoissonAlgebra.isPoissonBracket_bracket k (Fin 3))
      ((FreePoissonAlgebra.isPoissonAlgHom_map _).comp
        (FreePoissonAlgebra.isPoissonAlgHom_lift _ _))
      (isPoissonAlgHom_to_free ψj.isPoissonAlgHom) fun r ↦ ?_
    simp only [AlgHom.comp_apply, ρj, FreePoissonAlgebra.lift_of, ψj, PoissonEnd.coe_toAlgHom]
    rw [← freePoissonVar_def, PoissonEnd.ofTuple_apply_var]
    split_ifs with hr <;> simp [incl, freePoissonVar_def]
  exact ⟨ρj g, by simpa [hψg] using AlgHom.congr_fun hcomp g⟩

end MatrixHelpers

section UnivariatePolynomialSection

private noncomputable def polyOneToFree (k : Type*) [Field k] :
    Polynomial k →ₐ[k] FreePoissonOne k :=
  Polynomial.aeval (FreePoissonAlgebra.of k ())

private noncomputable def polyToEnvM (k : Type*) [Field k] :
    Polynomial k →ₐ[k] FreePoissonOneEnv k :=
  Polynomial.aeval (mulMap k (FreePoissonAlgebra.bracket k Unit)
    (FreePoissonAlgebra.of k ()))

private noncomputable def envEvalHZero (k : Type*) [Field k] :
    FreePoissonOneEnv k →ₐ[k] Polynomial k :=
  (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial k)]).comp
    (freePoissonOneEquiv k).toAlgHom

@[simp]
private lemma polyToEnvM_X (k : Type*) [Field k] :
    polyToEnvM k Polynomial.X =
      mulMap k (FreePoissonAlgebra.bracket k Unit) (FreePoissonAlgebra.of k ()) :=
  Polynomial.aeval_X _

@[simp]
private lemma envEvalHZero_mulMap_of (k : Type*) [Field k] :
    envEvalHZero k
        (mulMap k (FreePoissonAlgebra.bracket k Unit) (FreePoissonAlgebra.of k ())) =
      Polynomial.X := by
  simp [envEvalHZero, freePoissonOneEquiv_mulMap_of]

@[simp]
private lemma envEvalHZero_hamMap_of (k : Type*) [Field k] :
    envEvalHZero k
        (hamMap k (FreePoissonAlgebra.bracket k Unit) (FreePoissonAlgebra.of k ())) =
      0 := by
  simp [envEvalHZero, freePoissonOneEquiv_hamMap_of]

private lemma envEvalHZero_comp_polyToEnvM (k : Type*) [Field k] :
    (envEvalHZero k).comp (polyToEnvM k) = AlgHom.id k (Polynomial k) := by
  apply Polynomial.algHom_ext
  simp

private lemma envEvalHZero_polyToEnvM (k : Type*) [Field k] (p : Polynomial k) :
    envEvalHZero k (polyToEnvM k p) = p :=
  AlgHom.congr_fun (envEvalHZero_comp_polyToEnvM k) p

private lemma mulMap_polyOneToFree (k : Type*) [Field k] (p : Polynomial k) :
    mulMap k (FreePoissonAlgebra.bracket k Unit) (polyOneToFree k p) =
      polyToEnvM k p := by
  let B := FreePoissonAlgebra.bracket k Unit
  let mHom : FreePoissonOne k →ₐ[k] FreePoissonOneEnv k :=
    { toFun := mulMap k B
      map_one' := mulMap_one k B
      map_mul' := fun a b ↦ (mulMap_mul k B a b).symm
      map_zero' := (mulMap k B).map_zero
      map_add' := fun a b ↦ (mulMap k B).map_add a b
      commutes' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, mulMap_one, Algebra.algebraMap_eq_smul_one] }
  have hcomp : mHom.comp (polyOneToFree k) = polyToEnvM k := by
    apply Polynomial.algHom_ext
    simp [mHom, polyOneToFree, polyToEnvM, B]
  exact AlgHom.congr_fun hcomp p

private lemma hamMap_polyOneToFree (k : Type*) [Field k] (p : Polynomial k) :
    hamMap k (FreePoissonAlgebra.bracket k Unit) (polyOneToFree k p) =
      polyToEnvM k (Polynomial.derivative p) *
        hamMap k (FreePoissonAlgebra.bracket k Unit) (FreePoissonAlgebra.of k ()) := by
  let B := FreePoissonAlgebra.bracket k Unit
  let H := hamMap k B (FreePoissonAlgebra.of k ())
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, add_mul, ihp, ihq]
  | monomial n a =>
    have hXp : ∀ m : ℕ,
        hamMap k B (polyOneToFree k (Polynomial.X ^ m)) =
          polyToEnvM k (Polynomial.derivative (Polynomial.X ^ m)) * H := by
      intro m
      induction m with
      | zero =>
        simp [polyOneToFree, hamMap_one]
      | succ m ihm =>
        have hder : Polynomial.derivative (Polynomial.X ^ (m + 1) : Polynomial k) =
            Polynomial.C ((m : k) + 1) * Polynomial.X ^ m := by
          rw [Polynomial.derivative_X_pow]
          simp
        rw [hder]
        conv_lhs =>
          rw [pow_succ, map_mul, hamMap_mul, ihm, mulMap_polyOneToFree, mulMap_polyOneToFree]
        have hX : hamMap k B (polyOneToFree k Polynomial.X) = H := by
          simp [polyOneToFree, H]
        rw [hX]
        cases m with
        | zero => simp [polyToEnvM]
        | succ m =>
          have hderm : Polynomial.derivative (Polynomial.X ^ (m + 1) : Polynomial k) =
              Polynomial.C ((m : k) + 1) * Polynomial.X ^ m := by
            rw [Polynomial.derivative_X_pow]
            simp
          rw [hderm, pow_succ]
          simp only [map_mul, map_add, map_one, polyToEnvM_X, Nat.cast_add, Nat.cast_one]
          ring
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, hamMap_mul]
    have hCa : hamMap k B (polyOneToFree k (Polynomial.C a)) = 0 := by
      simp [polyOneToFree, Algebra.algebraMap_eq_smul_one, hamMap_one]
    have hCa_mul : mulMap k B (polyOneToFree k (Polynomial.C a)) =
        algebraMap k (FreePoissonOneEnv k) a := by
      rw [mulMap_polyOneToFree]
      simp [polyToEnvM]
    rw [hCa, mul_zero, zero_add, hXp, hCa_mul, Algebra.algebraMap_eq_smul_one, smul_one_mul,
      Polynomial.derivative_C_mul]
    simp only [polyToEnvM, map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
      one_mul, smul_mul_assoc, H, B]

private noncomputable def etaPoly (k : Type*) [Field k] :
    FreePoissonN k 3 →ₐ[k] Polynomial k :=
  (MvPolynomial.aeval ![0, 0, Polynomial.X]).comp (abelianizeN k 3)

@[simp]
private lemma etaPoly_of (k : Type*) [Field k] (j : Fin 3) :
    etaPoly k (FreePoissonAlgebra.of k j) = if j = 2 then Polynomial.X else 0 := by
  simp only [etaPoly, AlgHom.comp_apply, ← freePoissonVar_def, abelianizeN_var, polyVar_def,
    MvPolynomial.aeval_X]
  fin_cases j <;> rfl

private lemma polyOneToFree_etaPoly (k : Type*) [Field k] (g : FreePoissonN k 3) :
    polyOneToFree k (etaPoly k g) = etaHom k (abelianizeN k 3 g) := by
  have hcomp : (polyOneToFree k).comp (MvPolynomial.aeval ![0, 0, Polynomial.X]) = etaHom k := by
    apply MvPolynomial.algHom_ext; intro j
    fin_cases j <;> simp [polyOneToFree, etaHom_X_zero, etaHom_X_one, etaHom_X_two]
  change ((polyOneToFree k).comp (MvPolynomial.aeval ![0, 0, Polynomial.X]))
    (abelianizeN k 3 g) = etaHom k (abelianizeN k 3 g)
  rw [hcomp]

/-- Structural identity for the third column: for every `g ∈ P_3`,
`η^e(π_3^e(∂g/∂x_3)) = ι((η(π_3(g)))') ∈ k[M]`, with zero `H_{x_3}`-dependence. -/
private lemma etaEnv_abelianizeEnv_foxDeriv_two_eq (k : Type*) [Field k]
    (g : FreePoissonN k 3) :
    etaEnv k (abelianizeEnv k 3 (foxDeriv k 2 g)) =
      polyToEnvM k (Polynomial.derivative (etaPoly k g)) := by
  induction g using FreePoissonAlgebra.induction with
  | algebraMap r =>
    rw [foxDeriv_algebraMap, map_zero, map_zero, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one, Polynomial.derivative_smul, Polynomial.derivative_one,
      smul_zero, map_zero]
  | of j =>
    rw [foxDeriv_of, etaPoly_of]
    fin_cases j <;> simp
  | add g₁ g₂ ih₁ ih₂ =>
    simp only [map_add, ih₁, ih₂]
  | mul g₁ g₂ ih₁ ih₂ =>
    rw [foxDeriv_mul, map_add, map_add, map_mul, map_mul, map_mul, map_mul,
      abelianizeEnv_mulMap, abelianizeEnv_mulMap, etaEnv_mulMap, etaEnv_mulMap,
      ← abelianizeN_def, ← polyOneToFree_etaPoly, ← polyOneToFree_etaPoly,
      mulMap_polyOneToFree, mulMap_polyOneToFree, ih₁, ih₂, map_mul, Polynomial.derivative_mul,
      map_add, map_mul, map_mul]
    ring
  | bracket g₁ g₂ ih₁ ih₂ =>
    have hbr : abelianizeN k 3 (FreePoissonAlgebra.bracket k (Fin 3) g₁ g₂) = 0 := by
      have h := (LinearMap.isPoissonAlgHom_iff _ _ _).mp
        (isPoissonAlgHom_abelianizeN (k := k) (n := 3)) g₁ g₂
      simpa [freePoissonBracketN_apply] using h
    have heta0 : etaPoly k (FreePoissonAlgebra.bracket k (Fin 3) g₁ g₂) = 0 := by
      dsimp only [etaPoly]
      rw [AlgHom.comp_apply, hbr, map_zero]
    rw [heta0, Polynomial.derivative_zero, map_zero, foxDeriv_bracket, map_sub, map_sub,
      map_mul, map_mul, map_mul, map_mul, abelianizeEnv_hamMap, abelianizeEnv_hamMap,
      etaEnv_hamMap, etaEnv_hamMap, ← abelianizeN_def, ← polyOneToFree_etaPoly,
      ← polyOneToFree_etaPoly, hamMap_polyOneToFree, hamMap_polyOneToFree, ih₁, ih₂]
    ring

/-- Every entry in the third column of `η^e(J(φ))` lies in `Set.range (polyToEnvM k)` and is
therefore fixed by `(polyToEnvM k) ∘ (envEvalHZero k)`. -/
private lemma envEvalHZero_etaEnv_jacobianMatrix_col_two (k : Type*) [Field k]
    (φ : FreePoissonAlgebra k (Fin 3) →ₐ[k] FreePoissonAlgebra k (Fin 3)) (p : Fin 3) :
    polyToEnvM k (envEvalHZero k (((jacobianMatrix φ).map (etaEnv k)) p 2)) =
      ((jacobianMatrix φ).map (etaEnv k)) p 2 := by
  simp only [Matrix.map_apply, jacobianMatrix_apply]
  rw [etaEnv_abelianizeEnv_foxDeriv_two_eq, envEvalHZero_polyToEnvM]

end UnivariatePolynomialSection

section EuclideanReductionE2

private lemma freePoissonOneEnv_mul_eq_zero {k : Type*} [Field k]
    {x y : FreePoissonOneEnv k} (hxy : x * y = 0) : x = 0 ∨ y = 0 := by
  have h0 : (freePoissonOneEquiv k) x * (freePoissonOneEquiv k) y = 0 := by
    rw [← map_mul, hxy, map_zero]
  rcases mul_eq_zero.mp h0 with hx | hy
  · exact Or.inl ((freePoissonOneEquiv k).injective (hx.trans (map_zero _).symm))
  · exact Or.inr ((freePoissonOneEquiv k).injective (hy.trans (map_zero _).symm))

private lemma isElemMatrix2_inv {R : Type*} [Ring R]
    {M N : Matrix (Fin 2) (Fin 2) R} (hM : IsElemMatrix2 M)
    (hMN : M * N = 1) (hNM : N * M = 1) : IsElemMatrix2 N := by
  rcases hM with ⟨g, hg, rfl⟩
  refine ⟨g⁻¹, (TauCeti.elementarySubgroup (Fin 2) R).inv_mem hg, ?_⟩
  have hleft : ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) *
      (g : Matrix (Fin 2) (Fin 2) R) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  calc ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)
      = ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) * (g * N) := by
          rw [hMN, mul_one]
    _ = (((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) *
          (g : Matrix (Fin 2) (Fin 2) R)) * N := by rw [Matrix.mul_assoc]
    _ = N := by rw [hleft, Matrix.one_mul]

private lemma isElemMatrix2_conj_iff {R : Type*} [Ring R]
    {U Uinv M : Matrix (Fin 2) (Fin 2) R} (hU : IsElemMatrix2 U)
    (hUUinv : U * Uinv = 1) (hUinvU : Uinv * U = 1) :
    IsElemMatrix2 (U * M * Uinv) → IsElemMatrix2 M := by
  intro hconj
  have hUinv : IsElemMatrix2 Uinv := isElemMatrix2_inv hU hUUinv hUinvU
  have heq : M = Uinv * (U * M * Uinv) * U := by
    calc M = (Uinv * U) * M * (Uinv * U) := by rw [hUinvU, Matrix.one_mul, Matrix.mul_one]
      _ = Uinv * (U * M * Uinv) * U := by simp only [Matrix.mul_assoc]
  rw [heq]
  exact isElemMatrix2_mul (isElemMatrix2_mul hUinv hconj) hU

private lemma exists_elementarySubgroup_mulVec_snd_eq_zero
    {R : Type*} [EuclideanDomain R] (a b : R) :
    ∃ g ∈ TauCeti.elementarySubgroup (Fin 2) R,
      ((g : Matrix (Fin 2) (Fin 2) R) *ᵥ ![a, b]) 1 = 0 := by
  classical
  by_cases hb : b = 0
  · subst hb
    exact ⟨1, (TauCeti.elementarySubgroup (Fin 2) R).one_mem, by simp⟩
  · let d : R := EuclideanDomain.gcd a b
    have hd_ne : d ≠ 0 :=
      fun hd0 ↦ hb (zero_dvd_iff.mp (hd0 ▸ EuclideanDomain.gcd_dvd_right a b))
    rcases EuclideanDomain.gcd_dvd_left a b with ⟨a', ha'⟩
    rcases EuclideanDomain.gcd_dvd_right a b with ⟨b', hb'⟩
    let u : R := EuclideanDomain.gcdA a b
    let v : R := EuclideanDomain.gcdB a b
    have hgcd_ab : d = a * u + b * v := EuclideanDomain.gcd_eq_gcd_ab a b
    have hmul_bez : d * (a' * u + b' * v) = d * 1 := by
      calc d * (a' * u + b' * v) = (d * a') * u + (d * b') * v := by ring
        _ = a * u + b * v := by rw [← ha', ← hb']
        _ = d := hgcd_ab.symm
        _ = d * 1 := (mul_one d).symm
    have hbez : u * a' - v * (-b') = 1 := by
      have h1 : a' * u + b' * v = 1 := mul_left_cancel₀ hd_ne hmul_bez
      linear_combination h1
    let g : Matrix.GeneralLinearGroup (Fin 2) R :=
      { val := mat2 u v (-b') a'
        inv := mat2 a' (-v) b' u
        val_inv := by
          rw [mat2_mul]
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [mul_neg, mul_comm] <;> linear_combination hbez
        inv_val := by
          rw [mat2_mul]
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [mul_neg, mul_comm] <;> linear_combination hbez }
    have hdet : Matrix.GeneralLinearGroup.det g = 1 := by
      apply Units.ext
      change g.val.det = 1
      rw [Matrix.det_fin_two]
      simp only [g, mat2_00, mat2_11, mat2_01, mat2_10]
      exact hbez
    refine ⟨g, TauCeti.mem_elementarySubgroup_of_euclideanDomain_of_det_eq_one hdet, ?_⟩
    simp only [g, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, mat2_10, mat2_11,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    calc (-b') * a + a' * b = (-b') * (d * a') + a' * (d * b') := by rw [← ha', ← hb']
      _ = 0 := by ring

private lemma isElemMatrix2_one_add_vec_mul_row_of_range_polyToEnvM {k : Type*} [Field k]
    {B : Matrix (Fin 2) (Fin 2) (FreePoissonOneEnv k)}
    (hdet : B.det = 1)
    {p₀ p₁ : Polynomial k} {r₀ r₁ : FreePoissonOneEnv k}
    (hB : B = 1 + Matrix.of fun i j ↦
      (![polyToEnvM k p₀, polyToEnvM k p₁] i) * (![r₀, r₁] j)) :
    IsElemMatrix2 B := by
  rcases exists_elementarySubgroup_mulVec_snd_eq_zero p₀ p₁ with ⟨g₀, hg₀, hzero⟩
  let f : Polynomial k →+* FreePoissonOneEnv k := (polyToEnvM k).toRingHom
  let g : Matrix.GeneralLinearGroup (Fin 2) (FreePoissonOneEnv k) :=
    Matrix.GeneralLinearGroup.map f g₀
  have hg_mem : g ∈ TauCeti.elementarySubgroup (Fin 2) (FreePoissonOneEnv k) :=
    map_mem_elementarySubgroup f hg₀
  let ginv : Matrix.GeneralLinearGroup (Fin 2) (FreePoissonOneEnv k) := g⁻¹
  let U : Matrix (Fin 2) (Fin 2) (FreePoissonOneEnv k) := g
  let Uinv : Matrix (Fin 2) (Fin 2) (FreePoissonOneEnv k) := ginv
  have hU_elem : IsElemMatrix2 U := ⟨g, hg_mem, rfl⟩
  have hUUinv : U * Uinv = 1 := by
    change (g : Matrix (Fin 2) (Fin 2) (FreePoissonOneEnv k)) *
      (ginv : Matrix (Fin 2) (Fin 2) (FreePoissonOneEnv k)) = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hUinvU : Uinv * U = 1 := by
    change (ginv : Matrix (Fin 2) (Fin 2) (FreePoissonOneEnv k)) *
      (g : Matrix (Fin 2) (Fin 2) (FreePoissonOneEnv k)) = 1
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  refine isElemMatrix2_conj_iff hU_elem hUUinv hUinvU ?_
  have hU_vec_snd : (U *ᵥ ![polyToEnvM k p₀, polyToEnvM k p₁]) 1 = 0 := by
    have hmap_vec :
        (U *ᵥ ![polyToEnvM k p₀, polyToEnvM k p₁]) 1 =
          f (((g₀ : Matrix (Fin 2) (Fin 2) (Polynomial k)) *ᵥ ![p₀, p₁]) 1) := by
      have hmat : U = (g₀ : Matrix (Fin 2) (Fin 2) (Polynomial k)).map f := rfl
      rw [hmat]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, map_add, map_mul,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      rfl
    rw [hmap_vec, hzero, map_zero]
  let r' : Fin 2 → FreePoissonOneEnv k := Uinv.transpose *ᵥ ![r₀, r₁]
  have hconj_eq :
      U * B * Uinv = 1 + Matrix.of fun i j ↦
        ((U *ᵥ ![polyToEnvM k p₀, polyToEnvM k p₁]) i) * (r' j) := by
    have h1 : U * (1 : Matrix (Fin 2) (Fin 2) (FreePoissonOneEnv k)) * Uinv = 1 := by
      rw [Matrix.mul_one, hUUinv]
    rw [hB, Matrix.mul_add, Matrix.add_mul, h1]
    congr 1
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, r']
    ring
  have hdet_conj : (U * B * Uinv).det = 1 := by
    rw [Matrix.det_mul, Matrix.det_mul, hdet, mul_one]
    rw [← Matrix.det_mul, hUUinv, Matrix.det_one]
  have h10 : (U * B * Uinv) 1 0 = 0 := by
    rw [hconj_eq]; simp [hU_vec_snd]
  have h11 : (U * B * Uinv) 1 1 = 1 := by
    rw [hconj_eq]; simp [hU_vec_snd]
  have h00 : (U * B * Uinv) 0 0 = 1 := by
    have hd := hdet_conj
    rw [Matrix.det_fin_two, h10, h11, mul_one, mul_zero, sub_zero] at hd
    exact hd
  have hmat : U * B * Uinv = mat2 1 ((U * B * Uinv) 0 1) 0 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h10, h11]
  rw [hmat]
  exact isElemMatrix2_transvection_zero_one _

end EuclideanReductionE2

section UnconditionalTheorem42

private lemma elemRowMatrix_inv {R : Type*} [CommRing R] (j : Fin 3) (α : Rˣ)
    (row : Fin 3 → R) :
    let E : Matrix (Fin 3) (Fin 3) R :=
      Matrix.of fun p q ↦
        if p = j then (if q = j then (α : R) else row q) else (if p = q then 1 else 0)
    let Einv : Matrix (Fin 3) (Fin 3) R :=
      Matrix.of fun p q ↦
        if p = j then (if q = j then ((α⁻¹ : Rˣ) : R) else -(((α⁻¹ : Rˣ) : R) * row q))
        else (if p = q then 1 else 0)
    Einv * E = 1 ∧ E * Einv = 1 := by
  intro E Einv
  fin_cases j <;> constructor <;>
  · ext p q
    fin_cases p <;> fin_cases q <;>
      simp [E, Einv, Matrix.mul_apply, Fin.sum_univ_three, mul_neg, ← mul_assoc]

private lemma exists_list_prod_elemPoissonAut_of_mem_tame {k : Type*} [Field k]
    {ψ : PoissonAut k 3} (hψ : ψ ∈ tamePoissonSubgroup k 3) :
    ∃ L : List (PoissonAut k 3),
      (∀ θ ∈ L, ∃ (j : Fin 3) (α : kˣ) (g : FreePoissonN k 3)
        (hg : g ∈ freePoissonSubalgebraWithout k j), θ = elemPoissonAut j α g hg) ∧
      ψ = L.prod := by
  rcases tamePoissonSubgroup_three_normal_form hψ with ⟨L, hL, rfl⟩
  refine ⟨L, fun θ hθ ↦ ?_, rfl⟩
  rcases hL θ hθ with ⟨α, g, hg, rfl⟩ | rfl | rfl
  · exact ⟨0, α, g, hg, rfl⟩
  · exact ⟨1, 1, _, _, rfl⟩
  · exact ⟨2, 1, _, _, rfl⟩

private lemma etaEnv_jacobianMatrix_elem_entries {k : Type*} [Field k]
    (j : Fin 3) (α : kˣ) {g : FreePoissonN k 3} (hg : g ∈ freePoissonSubalgebraWithout k j)
    (f : PolyEnv k 3 →+* FreePoissonOneEnv k) (hf_alg : ∀ c : k, f (algebraMap k _ c) = c • 1)
    (p q : Fin 3) :
    ((jacobianMatrix (elemPoissonAut j α g hg).toAlgEquiv.toAlgHom).map f) p q =
      if p = j then
        (if q = j then ((α : k) • (1 : FreePoissonOneEnv k))
         else f (abelianizeEnv k 3 (foxDeriv k q g)))
      else (if p = q then 1 else 0) := by
  have hgj : foxDeriv k j g = 0 :=
    foxDeriv_eq_zero_of_mem_range_map j (mem_range_map_of_mem_freePoissonSubalgebraWithout j hg)
  rw [Matrix.map_apply, jacobianMatrix_apply, PoissonAut.coe_toAlgEquiv_toAlgHom,
    ← freePoissonVar_def]
  by_cases hpj : p = j
  · subst hpj
    by_cases hqj : q = p
    · subst hqj
      rw [elemPoissonAut_apply_self, map_add, map_smul, freePoissonVar_def, foxDeriv_of]
      simp only [↓reduceIte, hgj, add_zero]
      rw [← Algebra.algebraMap_eq_smul_one, AlgHom.commutes, hf_alg]
    · have hqp : p ≠ q := Ne.symm hqj
      rw [elemPoissonAut_apply_self, map_add, map_smul, freePoissonVar_def, foxDeriv_of]
      simp [hqp, hqj]
  · rw [elemPoissonAut_apply_ne _ _ _ _ hpj, freePoissonVar_def, foxDeriv_of]
    by_cases hpq : p = q
    · subst hpq; simp [hpj]
    · simp [hpj, hpq]

private lemma matrix_map_etaEnv_mul {k : Type*} [Field k] {m n p : Type*} [Fintype n]
    (A : Matrix m n (PolyEnv k 3)) (B : Matrix n p (PolyEnv k 3)) :
    (A * B).map (etaEnv k) = A.map (etaEnv k) * B.map (etaEnv k) := by
  ext i j; simp [Matrix.mul_apply, map_sum, map_mul]

private lemma etaEnv_jacobianMatrix_mul_symm {k : Type*} [Field k] (ψ : PoissonAut k 3) :
    (jacobianMatrix ψ.toAlgEquiv.toAlgHom).map (etaEnv k) *
      ((jacobianMatrix ψ.toAlgEquiv.symm.toAlgHom).map
        (polyEnvMapOfAlgHom (inducedPolyAlgHom ψ.toAlgEquiv.toAlgHom))).map (etaEnv k) = 1 := by
  rw [← matrix_map_etaEnv_mul,
    jacobianMatrix_mul_map_symm (isPoissonAlgHom_to_free ψ.isPoissonAlgHom)]
  ext p q; simp [Matrix.one_apply]

private lemma etaEnv_map_symm_mul_jacobianMatrix {k : Type*} [Field k] (ψ : PoissonAut k 3) :
    ((jacobianMatrix ψ.toAlgEquiv.symm.toAlgHom).map
        (polyEnvMapOfAlgHom (inducedPolyAlgHom ψ.toAlgEquiv.toAlgHom))).map (etaEnv k) *
      (jacobianMatrix ψ.toAlgEquiv.toAlgHom).map (etaEnv k) = 1 := by
  rw [← matrix_map_etaEnv_mul,
    map_symm_mul_jacobianMatrix (isPoissonAlgHom_to_free ψ.isPoissonAlgHom)]
  ext p q; simp [Matrix.one_apply]

private lemma sum_fin3_ite_pair {R : Type*} [AddCommMonoid R] {p q : Fin 3} (hpq : p ≠ q)
    (a b : R) :
    (∑ t : Fin 3, if t = p then a else if t = q then b else 0) = a + b := by
  fin_cases p <;> fin_cases q <;> simp_all [Fin.sum_univ_three, add_comm]

private lemma etaEnv_jacobianMatrix_tame_factorization_step {k : Type*} [Field k]
    (ψL : PoissonAut k 3)
    (ih :
      let A := (jacobianMatrix ψL.toAlgEquiv.toAlgHom).map (etaEnv k)
      let A₀ := (A.map (envEvalHZero k)).map (polyToEnvM k)
      ∃ (A₀inv Q : Matrix (Fin 3) (Fin 3) (FreePoissonOneEnv k)),
        (∀ p q, A₀inv p q ∈ Set.range (polyToEnvM k)) ∧
        A₀inv * A₀ = 1 ∧
        A₀ * A₀inv = 1 ∧
        A = A₀ * Q ∧
        Q 0 2 = 0 ∧
        Q 1 2 = 0 ∧
        Q 2 2 = 1 ∧
        IsElemMatrix2 (topLeft2 Q))
    (j : Fin 3) (α : kˣ) (g : FreePoissonN k 3) (hg : g ∈ freePoissonSubalgebraWithout k j) :
    let ψ' := ψL * elemPoissonAut j α g hg
    let A' := (jacobianMatrix ψ'.toAlgEquiv.toAlgHom).map (etaEnv k)
    let A₀' := (A'.map (envEvalHZero k)).map (polyToEnvM k)
    ∃ (A₀inv' Q' : Matrix (Fin 3) (Fin 3) (FreePoissonOneEnv k)),
      (∀ p q, A₀inv' p q ∈ Set.range (polyToEnvM k)) ∧
      A₀inv' * A₀' = 1 ∧
      A₀' * A₀inv' = 1 ∧
      A' = A₀' * Q' ∧
      Q' 0 2 = 0 ∧
      Q' 1 2 = 0 ∧
      Q' 2 2 = 1 ∧
      IsElemMatrix2 (topLeft2 Q') := by
  rcases ih with ⟨A₀inv, Q, hrange, hinvL, hinvR, hfactor, hQ02, hQ12, hQ22, hQ_elem⟩
  let A := (jacobianMatrix ψL.toAlgEquiv.toAlgHom).map (etaEnv k)
  let A₀ := (A.map (envEvalHZero k)).map (polyToEnvM k)
  let σ : PolyEnv k 3 →+* FreePoissonOneEnv k :=
    ((etaEnv k).comp (polyEnvMapOfAlgHom (inducedPolyAlgHom ψL.toAlgEquiv.toAlgHom))).toRingHom
  have hσ_alg : ∀ c : k, σ (algebraMap k _ c) = c • 1 := fun c ↦ by
    change ((etaEnv k).comp (polyEnvMapOfAlgHom (inducedPolyAlgHom ψL.toAlgEquiv.toAlgHom)))
      (algebraMap k _ c) = c • 1
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  let S := (jacobianMatrix (elemPoissonAut j α g hg).toAlgEquiv.toAlgHom).map σ
  let S₀ := (S.map (envEvalHZero k)).map (polyToEnvM k)
  have hcomp_alg : (ψL * elemPoissonAut j α g hg).toAlgEquiv.toAlgHom =
      ψL.toAlgEquiv.toAlgHom.comp (elemPoissonAut j α g hg).toAlgEquiv.toAlgHom := rfl
  let A' := (jacobianMatrix (ψL * elemPoissonAut j α g hg).toAlgEquiv.toAlgHom).map (etaEnv k)
  let A₀' := (A'.map (envEvalHZero k)).map (polyToEnvM k)
  have hA'_eq : A' = S * A := by
    dsimp only [A', A, S]
    rw [hcomp_alg, jacobianMatrix_comp (isPoissonAlgHom_to_free ψL.isPoissonAlgHom)]
    ext p q
    simp only [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_three, map_add, map_mul]
    rfl
  have hA₀'_eq : A₀' = S₀ * A₀ := by
    dsimp only [A₀', A₀, S₀]
    rw [hA'_eq]
    ext p q; simp [Matrix.mul_apply, Fin.sum_univ_three, map_add, map_mul]
  let αEnv : (FreePoissonOneEnv k)ˣ :=
    { val := (α : k) • 1
      inv := ((α⁻¹ : kˣ) : k) • 1
      val_inv := by rw [smul_mul_assoc, mul_smul_comm, smul_smul, Units.mul_inv, one_smul, one_mul]
      inv_val := by
        rw [smul_mul_assoc, mul_smul_comm, smul_smul, Units.inv_mul, one_smul, one_mul] }
  let row₀ : Fin 3 → FreePoissonOneEnv k := fun q ↦ if q = j then 0 else S₀ j q
  let S₀inv : Matrix (Fin 3) (Fin 3) (FreePoissonOneEnv k) :=
    Matrix.of fun p q ↦
      if p = j then (if q = j then ((αEnv⁻¹ : (FreePoissonOneEnv k)ˣ) : FreePoissonOneEnv k)
        else -(((αEnv⁻¹ : (FreePoissonOneEnv k)ˣ) : FreePoissonOneEnv k) * row₀ q))
      else (if p = q then 1 else 0)
  have hS_entries : ∀ p q : Fin 3, S p q =
      if p = j then (if q = j then (αEnv : FreePoissonOneEnv k)
        else σ (abelianizeEnv k 3 (foxDeriv k q g)))
      else (if p = q then 1 else 0) :=
    fun p q ↦ etaEnv_jacobianMatrix_elem_entries j α hg σ hσ_alg p q
  have hS₀_entries : ∀ p q : Fin 3, S₀ p q =
      if p = j then (if q = j then (αEnv : FreePoissonOneEnv k) else row₀ q)
      else (if p = q then 1 else 0) := by
    intro p q
    dsimp only [S₀, row₀]
    rw [Matrix.map_apply, Matrix.map_apply, hS_entries]
    by_cases hpj : p = j
    · subst hpj
      by_cases hqj : q = p
      · subst hqj; simp [αEnv]
      · simp [hqj, hS_entries]
    · by_cases hpq : p = q
      · subst hpq; simp [hpj]
      · simp [hpj, hpq]
  have hS₀_eq : S₀ = Matrix.of (fun p q ↦
      if p = j then (if q = j then (αEnv : FreePoissonOneEnv k) else row₀ q)
      else (if p = q then 1 else 0)) := by
    ext p q; exact hS₀_entries p q
  have hS₀_invs := elemRowMatrix_inv j αEnv row₀
  have hS₀invL : S₀inv * S₀ = 1 := by simpa [hS₀_eq, S₀inv] using hS₀_invs.1
  have hS₀invR : S₀ * S₀inv = 1 := by simpa [hS₀_eq, S₀inv] using hS₀_invs.2
  let v : Fin 3 → FreePoissonOneEnv k := fun q ↦
    if q = j then 0
    else ((αEnv⁻¹ : (FreePoissonOneEnv k)ˣ) : FreePoissonOneEnv k) * (S j q - S₀ j q)
  have hS₀invS : S₀inv * S = 1 + Matrix.of (fun p q ↦ (if p = j then 1 else 0) * v q) := by
    ext p q
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, S₀inv]
    by_cases hpj : p = j
    · subst hpj
      simp only [↓reduceIte, one_mul]
      by_cases hqp : q = p
      · subst hqp
        have hsum : ∀ t : Fin 3,
            (if t = q then ((αEnv⁻¹ : (FreePoissonOneEnv k)ˣ) : FreePoissonOneEnv k)
              else -(((αEnv⁻¹ : (FreePoissonOneEnv k)ˣ) : FreePoissonOneEnv k) * row₀ t)) *
              S t q = if t = q then 1 else 0 := by
          intro t
          by_cases htq : t = q
          · subst htq; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hS_entries]; simp
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h htq), hS_entries]; simp [htq]
        simp_rw [hsum]
        simp [v]
      · have hqp' : p ≠ q := Ne.symm hqp
        have hsum : ∀ t : Fin 3,
            (if t = p then ((αEnv⁻¹ : (FreePoissonOneEnv k)ˣ) : FreePoissonOneEnv k)
              else -(((αEnv⁻¹ : (FreePoissonOneEnv k)ˣ) : FreePoissonOneEnv k) * row₀ t)) *
              S t q =
            if t = p then ((αEnv⁻¹ : (FreePoissonOneEnv k)ˣ) : FreePoissonOneEnv k) * S p q
            else (if t = q then
              -(((αEnv⁻¹ : (FreePoissonOneEnv k)ˣ) : FreePoissonOneEnv k) * row₀ q) else 0) := by
          intro t
          by_cases htp : t = p
          · subst htp; simp
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h htp), hS_entries t q,
              ite_eq_right_iff.mpr (fun h ↦ absurd h htp)]
            by_cases htq : t = q
            · rw [htq]; simp [hqp]
            · simp [htp, htq]
        simp_rw [hsum]
        rw [sum_fin3_ite_pair hqp']
        simp only [hqp, hqp', ↓reduceIte, v, row₀, sub_eq_add_neg, mul_add, mul_neg]
        ring
    · simp only [hpj, ↓reduceIte, zero_mul, add_zero]
      have hsum : ∀ t : Fin 3,
          (if p = t then (1 : FreePoissonOneEnv k) else 0) * S t q =
            if t = p then S p q else 0 := by
        intro t
        by_cases htp : t = p
        · subst htp; simp
        · simp [htp, Ne.symm htp]
      simp_rw [hsum]
      simp [Finset.sum_ite_eq', hS_entries p q, hpj]
  let A₀inv' : Matrix (Fin 3) (Fin 3) (FreePoissonOneEnv k) := A₀inv * S₀inv
  let Mmat : Matrix (Fin 3) (Fin 3) (FreePoissonOneEnv k) := A₀inv * (S₀inv * S) * A₀
  let Q' : Matrix (Fin 3) (Fin 3) (FreePoissonOneEnv k) := Mmat * Q
  have hrange' : ∀ p q, A₀inv' p q ∈ Set.range (polyToEnvM k) := by
    intro p q
    dsimp only [A₀inv', Matrix.mul_apply]
    have hS₀_rng : ∀ r s, S₀inv r s ∈ Set.range (polyToEnvM k) := by
      intro r s
      dsimp only [S₀inv, Matrix.of_apply]
      by_cases hrj : r = j
      · subst hrj
        by_cases hsj : s = r
        · subst hsj
          refine ⟨Polynomial.C ((α⁻¹ : kˣ) : k), ?_⟩
          rw [polyToEnvM, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
          simp [αEnv]
        · simp only [↓reduceIte, hsj]
          have hrs : row₀ s ∈ Set.range (polyToEnvM k) := by
            dsimp only [row₀]
            simp only [hsj, ↓reduceIte]
            exact ⟨envEvalHZero k (S r s), rfl⟩
          rcases hrs with ⟨p_s, hp_s⟩
          refine ⟨-(Polynomial.C ((α⁻¹ : kˣ) : k) * p_s), ?_⟩
          rw [map_neg, map_mul, polyToEnvM, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
            ← polyToEnvM, hp_s]
          simp [αEnv]
      · simp only [hrj, ↓reduceIte]
        by_cases hrs : r = s
        · subst hrs; exact ⟨1, by simp⟩
        · exact ⟨0, by simp [hrs]⟩
    refine Subring.sum_mem (polyToEnvM k).toRingHom.range fun t _ ↦
      Subring.mul_mem _ (hrange p t) (hS₀_rng t q)
  have hinvL' : A₀inv' * A₀' = 1 := by
    calc A₀inv' * A₀' = (A₀inv * S₀inv) * (S₀ * A₀) := by rw [hA₀'_eq]
      _ = A₀inv * (S₀inv * S₀) * A₀ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hS₀invL, Matrix.mul_one, hinvL]
  have hinvR' : A₀' * A₀inv' = 1 := by
    calc A₀' * A₀inv' = (S₀ * A₀) * (A₀inv * S₀inv) := by rw [hA₀'_eq]
      _ = S₀ * (A₀ * A₀inv) * S₀inv := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hinvR, Matrix.mul_one, hS₀invR]
  have hfactor' : A' = A₀' * Q' := by
    symm
    calc A₀' * Q' = (S₀ * A₀) * ((A₀inv * (S₀inv * S) * A₀) * Q) := by rw [hA₀'_eq]
      _ = S₀ * (A₀ * A₀inv) * (S₀inv * S) * (A₀ * Q) := by simp only [Matrix.mul_assoc]
      _ = (S₀ * S₀inv) * (S * A) := by
            rw [hinvR, Matrix.mul_one, ← hfactor]; dsimp only [A]; simp only [Matrix.mul_assoc]
      _ = A' := by rw [hS₀invR, Matrix.one_mul, ← hA'_eq]
  have hcol2_eq : ∀ p : Fin 3, A₀' p 2 = A' p 2 :=
    fun p ↦ envEvalHZero_etaEnv_jacobianMatrix_col_two k _ p
  have hQ'_col2 : ∀ p : Fin 3, Q' p 2 = if p = 2 then 1 else 0 := by
    intro p
    have hQ'eq : Q' = A₀inv' * A' := by
      calc Q' = (A₀inv' * A₀') * Q' := by rw [hinvL', Matrix.one_mul]
        _ = A₀inv' * (A₀' * Q') := by rw [Matrix.mul_assoc]
        _ = A₀inv' * A' := by rw [← hfactor']
    rw [hQ'eq, Matrix.mul_apply]
    simp_rw [← hcol2_eq]
    change (A₀inv' * A₀') p 2 = _
    rw [hinvL', Matrix.one_apply]
  have hQ'02 : Q' 0 2 = 0 := by simpa using hQ'_col2 0
  have hQ'12 : Q' 1 2 = 0 := by simpa using hQ'_col2 1
  have hQ'22 : Q' 2 2 = 1 := by simpa using hQ'_col2 2
  have hM_col2 : ∀ p : Fin 3, Mmat p 2 = if p = 2 then 1 else 0 := by
    intro p
    have hmq : (Mmat * Q) p 2 = Mmat p 2 := by
      rw [Matrix.mul_apply, Fin.sum_univ_three, hQ02, hQ12, hQ22]
      simp
    rw [← hmq]
    exact hQ'_col2 p
  let c : Fin 3 → FreePoissonOneEnv k := fun p ↦ A₀inv p j
  let r : Fin 3 → FreePoissonOneEnv k := fun q ↦ ∑ t : Fin 3, v t * A₀ t q
  have hM_rank1 : Mmat = 1 + Matrix.of (fun p q ↦ c p * r q) := by
    dsimp only [Mmat]
    rw [hS₀invS, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hinvL]
    congr 1
    ext p q
    simp only [Matrix.mul_apply, Matrix.of_apply, c, r]
    have hsum_j : ∀ t : Fin 3,
        (∑ x : Fin 3, A₀inv p x * ((if x = j then (1 : FreePoissonOneEnv k) else 0) * v t)) =
          A₀inv p j * v t := fun t ↦ by
      rw [Finset.sum_eq_single j (fun x _ hx ↦ by simp [hx]) (fun h ↦ absurd (Finset.mem_univ j) h)]
      simp
    simp_rw [hsum_j]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ by ring
  have hc_ne : ∃ p : Fin 3, c p ≠ 0 := by
    by_contra hc0
    push Not at hc0
    have hej : (A₀ * A₀inv) j j = 1 := by rw [hinvR, Matrix.one_apply_eq]
    rw [Matrix.mul_apply] at hej
    have hsum0 : ∑ t : Fin 3, A₀ j t * c t = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by simp [hc0 t]
    change ∑ t : Fin 3, A₀ j t * c t = 1 at hej
    rw [hsum0] at hej
    have h1 : (0 : FreePoissonOneEnv k) = 1 := hej
    have h2 := congrArg (freePoissonOneEquiv k) h1
    simp at h2
  have hr2 : r 2 = 0 := by
    rcases hc_ne with ⟨p₀, hp₀⟩
    have hMp₀2 : Mmat p₀ 2 = if p₀ = 2 then 1 else 0 := hM_col2 p₀
    rw [hM_rank1, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply] at hMp₀2
    have hzero : c p₀ * r 2 = 0 := by
      by_cases hp₀2 : p₀ = 2
      · subst hp₀2
        simp only [↓reduceIte] at hMp₀2
        exact add_left_cancel (hMp₀2.trans (add_zero 1).symm)
      · simp only [hp₀2, ↓reduceIte, zero_add] at hMp₀2
        exact hMp₀2
    exact (freePoissonOneEnv_mul_eq_zero hzero).resolve_left hp₀
  have hcr_sum : c 0 * r 0 + c 1 * r 1 = 0 := by
    have hsum : ∑ p : Fin 3, c p * r p = 0 := by
      have h1 : ∑ p : Fin 3, c p * r p = ∑ t : Fin 3, v t * (A₀ * A₀inv) t j := by
        simp only [r, Matrix.mul_apply]
        calc ∑ p : Fin 3, c p * ∑ t : Fin 3, v t * A₀ t p
            = ∑ p : Fin 3, ∑ t : Fin 3, v t * (A₀ t p * c p) := by
                refine Finset.sum_congr rfl fun p _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun t _ ↦ ?_
                ring
          _ = ∑ t : Fin 3, v t * ∑ p : Fin 3, A₀ t p * A₀inv p j := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun t _ ↦ by rw [← Finset.mul_sum]
      rw [h1, hinvR]
      simp [Matrix.one_apply, v]
    rw [Fin.sum_univ_three, hr2, mul_zero, add_zero] at hsum
    exact hsum
  have hdet_M : (topLeft2 Mmat).det = 1 := by
    rw [hM_rank1, Matrix.det_fin_two]
    simp only [topLeft2, Matrix.of_apply, Matrix.add_apply, Matrix.one_apply, Fin.castSucc_zero,
      Fin.castSucc_one, Fin.reduceEq, ↓reduceIte, zero_add]
    have hcalc : (1 + c 0 * r 0) * (1 + c 1 * r 1) - c 0 * r 1 * (c 1 * r 0) =
        1 + (c 0 * r 0 + c 1 * r 1) := by ring
    rw [hcalc, hcr_sum, add_zero]
  rcases hrange 0 j with ⟨p₀, hp₀⟩
  rcases hrange 1 j with ⟨p₁, hp₁⟩
  have hM_elem : IsElemMatrix2 (topLeft2 Mmat) := by
    refine isElemMatrix2_one_add_vec_mul_row_of_range_polyToEnvM hdet_M
      (p₀ := p₀) (p₁ := p₁) (r₀ := r 0) (r₁ := r 1) ?_
    rw [hM_rank1]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [topLeft2, c, ← hp₀, ← hp₁]
  have hQ'_elem : IsElemMatrix2 (topLeft2 Q') := by
    dsimp only [Q']
    rw [topLeft2_mul_lowerTri _ _ (hM_col2 0) (hM_col2 1)]
    exact isElemMatrix2_mul hM_elem hQ_elem
  exact ⟨A₀inv', Q', hrange', hinvL', hinvR', hfactor', hQ'02, hQ'12, hQ'22, hQ'_elem⟩

private lemma etaEnv_jacobianMatrix_tame_factorization_list {k : Type*} [Field k]
    (L : List (PoissonAut k 3))
    (hL : ∀ θ ∈ L, ∃ (j : Fin 3) (α : kˣ) (g : FreePoissonN k 3)
      (hg : g ∈ freePoissonSubalgebraWithout k j), θ = elemPoissonAut j α g hg) :
    let A := (jacobianMatrix L.prod.toAlgEquiv.toAlgHom).map (etaEnv k)
    let A₀ := (A.map (envEvalHZero k)).map (polyToEnvM k)
    ∃ (A₀inv Q : Matrix (Fin 3) (Fin 3) (FreePoissonOneEnv k)),
      (∀ p q, A₀inv p q ∈ Set.range (polyToEnvM k)) ∧
      A₀inv * A₀ = 1 ∧
      A₀ * A₀inv = 1 ∧
      A = A₀ * Q ∧
      Q 0 2 = 0 ∧
      Q 1 2 = 0 ∧
      Q 2 2 = 1 ∧
      IsElemMatrix2 (topLeft2 Q) := by
  induction L using List.reverseRecOn with
  | nil =>
    simp only [List.prod_nil]
    have hA1 : (jacobianMatrix (1 : PoissonAut k 3).toAlgEquiv.toAlgHom).map (etaEnv k) = 1 := by
      ext p q; fin_cases p <;> fin_cases q <;> simp [jacobianMatrix_apply]
    have hA01 : ((1 : Matrix (Fin 3) (Fin 3) (FreePoissonOneEnv k)).map (envEvalHZero k)).map
        (polyToEnvM k) = 1 := by
      ext p q; fin_cases p <;> fin_cases q <;> simp
    refine ⟨1, 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p q
      by_cases hpq : p = q
      · subst hpq; exact ⟨1, by simp⟩
      · exact ⟨0, by simp [hpq]⟩
    · rw [hA1, hA01, Matrix.one_mul]
    · rw [hA1, hA01, Matrix.one_mul]
    · rw [hA1, hA01, Matrix.one_mul]
    · simp
    · simp
    · simp
    · have htop : topLeft2 (1 : Matrix (Fin 3) (Fin 3) (FreePoissonOneEnv k)) = 1 := by
        ext p q; fin_cases p <;> fin_cases q <;> simp [topLeft2]
      rw [htop]
      exact isElemMatrix2_one _
  | append_singleton M θ ih =>
    have hM_list : ∀ y ∈ M, ∃ (j : Fin 3) (α : kˣ) (g : FreePoissonN k 3)
        (hg : g ∈ freePoissonSubalgebraWithout k j), y = elemPoissonAut j α g hg :=
      fun y hy ↦ hL y (List.mem_append_left _ hy)
    rcases hL θ (List.mem_append_right _ List.mem_cons_self) with ⟨j, α, g, hg, rfl⟩
    rw [List.prod_append, List.prod_singleton]
    exact etaEnv_jacobianMatrix_tame_factorization_step M.prod (ih hM_list) j α g hg

private theorem etaEnv_jacobianMatrix_tame_factorization {k : Type*} [Field k]
    {ψ : PoissonAut k 3} (hψ : ψ ∈ tamePoissonSubgroup k 3) :
    let A := (jacobianMatrix ψ.toAlgEquiv.toAlgHom).map (etaEnv k)
    let A₀ := (A.map (envEvalHZero k)).map (polyToEnvM k)
    ∃ (A₀inv Q : Matrix (Fin 3) (Fin 3) (FreePoissonOneEnv k)),
      (∀ p q, A₀inv p q ∈ Set.range (polyToEnvM k)) ∧
      A₀inv * A₀ = 1 ∧
      A₀ * A₀inv = 1 ∧
      A = A₀ * Q ∧
      Q 0 2 = 0 ∧
      Q 1 2 = 0 ∧
      Q 2 2 = 1 ∧
      IsElemMatrix2 (topLeft2 Q) := by
  rcases exists_list_prod_elemPoissonAut_of_mem_tame hψ with ⟨L, hL, rfl⟩
  exact etaEnv_jacobianMatrix_tame_factorization_list L hL

private lemma topLeft2_one_add {R : Type*} [One R] [Zero R] [Add R]
    (M : Matrix (Fin 3) (Fin 3) R) :
    topLeft2 (1 + M) = 1 + topLeft2 M := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [topLeft2]

private lemma isElemMatrix2_topLeft2_conj_elem_rank1 {k : Type*} [Field k] (i : Fin 3)
    (A A₀ Ainv A₀inv Q B : Matrix (Fin 3) (Fin 3) (FreePoissonOneEnv k))
    (w : Fin 3 → FreePoissonOneEnv k)
    (hAAinv : A * Ainv = 1) (hAinvA : Ainv * A = 1)
    (hrange : ∀ p q, A₀inv p q ∈ Set.range (polyToEnvM k))
    (hinvL : A₀inv * A₀ = 1) (_ : A₀ * A₀inv = 1) (hfactor : A = A₀ * Q)
    (hQ02 : Q 0 2 = 0) (hQ12 : Q 1 2 = 0) (hQ22 : Q 2 2 = 1)
    (hQ_elem : IsElemMatrix2 (topLeft2 Q))
    (hB_rank1 : B = 1 + Matrix.of (fun p q ↦ Ainv p i * (∑ t : Fin 3, w t * A t q)))
    (hdet_B : (topLeft2 B).det = 1) :
    IsElemMatrix2 (topLeft2 B) := by
  let Qinv : Matrix (Fin 3) (Fin 3) (FreePoissonOneEnv k) := Ainv * A₀
  have hQinv_mul : Qinv * Q = 1 := by
    calc Qinv * Q = Ainv * (A₀ * Q) := by rw [Matrix.mul_assoc]
      _ = Ainv * A := by rw [← hfactor]
      _ = 1 := hAinvA
  have hQ_mul_inv : Q * Qinv = 1 := by
    calc Q * Qinv = (A₀inv * A₀) * Q * (Ainv * A₀) := by rw [hinvL, Matrix.one_mul]
      _ = A₀inv * ((A₀ * Q) * Ainv) * A₀ := by simp only [Matrix.mul_assoc]
      _ = A₀inv * (A * Ainv) * A₀ := by rw [← hfactor]
      _ = 1 := by rw [hAAinv, Matrix.mul_one, hinvL]
  have hQinv_col2 : ∀ p : Fin 3, Qinv p 2 = if p = 2 then 1 else 0 := by
    intro p
    have hcol := congrArg (fun M : Matrix (Fin 3) (Fin 3) (FreePoissonOneEnv k) ↦ M p 2) hQinv_mul
    rw [Matrix.mul_apply, Fin.sum_univ_three, hQ02, hQ12, hQ22] at hcol
    simpa [Matrix.one_apply, eq_comm] using hcol
  have htopQinv : topLeft2 Qinv * topLeft2 Q = 1 := by
    rw [← topLeft2_mul_lowerTri _ _ (hQinv_col2 0) (hQinv_col2 1), hQinv_mul]
    ext p q; fin_cases p <;> fin_cases q <;> simp [topLeft2]
  have htopQ_inv : topLeft2 Q * topLeft2 Qinv = 1 := by
    rw [← topLeft2_mul_lowerTri _ _ hQ02 hQ12, hQ_mul_inv]
    ext p q; fin_cases p <;> fin_cases q <;> simp [topLeft2]
  let U : Matrix (Fin 2) (Fin 2) (FreePoissonOneEnv k) := topLeft2 Q
  let Uinv : Matrix (Fin 2) (Fin 2) (FreePoissonOneEnv k) := topLeft2 Qinv
  refine isElemMatrix2_conj_iff hQ_elem htopQ_inv htopQinv ?_
  let r' : Fin 2 → FreePoissonOneEnv k := fun q ↦
    ∑ s : Fin 2, (∑ t : Fin 3, w t * A t s.castSucc) * Uinv s q
  have hconj_eq :
      U * topLeft2 B * Uinv = 1 + Matrix.of (fun p q ↦ A₀inv p.castSucc i * r' q) := by
    have hAinv_top : ∀ p : Fin 2,
        ∑ s : Fin 2, U p s * Ainv s.castSucc i = A₀inv p.castSucc i := by
      intro p
      have hmul : Q * Ainv = A₀inv := by
        calc Q * Ainv = (A₀inv * A₀) * Q * Ainv := by rw [hinvL, Matrix.one_mul]
          _ = A₀inv * ((A₀ * Q) * Ainv) := by simp only [Matrix.mul_assoc]
          _ = A₀inv := by rw [← hfactor, hAAinv, Matrix.mul_one]
      have hent :=
        congrArg (fun M : Matrix (Fin 3) (Fin 3) (FreePoissonOneEnv k) ↦ M p.castSucc i) hmul
      rw [Matrix.mul_apply, Fin.sum_univ_three] at hent
      have h02' : Q p.castSucc 2 = 0 := by fin_cases p <;> simp [hQ02, hQ12]
      rw [h02', zero_mul, add_zero] at hent
      simpa [U, topLeft2, Fin.sum_univ_two] using hent
    rw [hB_rank1, topLeft2_one_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, htopQ_inv]
    congr 1
    ext p q
    simp only [Matrix.mul_apply, Matrix.of_apply, topLeft2, Fin.sum_univ_two, Fin.castSucc_zero,
      Fin.castSucc_one, r']
    have hl : (U p 0 * (Ainv 0 i * (∑ t : Fin 3, w t * A t 0)) +
          U p 1 * (Ainv 1 i * (∑ t : Fin 3, w t * A t 0))) * Uinv 0 q +
        (U p 0 * (Ainv 0 i * (∑ t : Fin 3, w t * A t 1)) +
          U p 1 * (Ainv 1 i * (∑ t : Fin 3, w t * A t 1))) * Uinv 1 q =
        (U p 0 * Ainv 0 i + U p 1 * Ainv 1 i) *
          ((∑ t : Fin 3, w t * A t 0) * Uinv 0 q + (∑ t : Fin 3, w t * A t 1) * Uinv 1 q) := by
      ring
    rw [hl]
    have hp := hAinv_top p
    simp only [Fin.sum_univ_two, Fin.castSucc_zero, Fin.castSucc_one] at hp
    rw [hp]
  have hdet_conj : (U * topLeft2 B * Uinv).det = 1 := by
    rw [Matrix.det_mul, Matrix.det_mul, hdet_B, mul_one, ← Matrix.det_mul, htopQ_inv,
      Matrix.det_one]
  rcases hrange 0 i with ⟨p₀, hp₀⟩
  rcases hrange 1 i with ⟨p₁, hp₁⟩
  refine isElemMatrix2_one_add_vec_mul_row_of_range_polyToEnvM hdet_conj
    (p₀ := p₀) (p₁ := p₁) (r₀ := r' 0) (r₁ := r' 1) ?_
  rw [hconj_eq]
  ext a b; fin_cases a <;> fin_cases b <;> simp [← hp₀, ← hp₁]

private lemma elemPoissonAut_toAlgHom_eq_elemPoissonHom {k : Type*} [Field k] {n : ℕ}
    (i : Fin n) (α : k) (u : kˣ) (hα : (u : k) = α) (f : FreePoissonN k n)
    (hf : f ∈ freePoissonSubalgebraWithout k i) :
    (elemPoissonAut i u f hf).toAlgEquiv.toAlgHom = elemPoissonHom i α f := by
  refine FreePoissonAlgebra.poissonAlgHom_ext
    (FreePoissonAlgebra.isPoissonBracket_bracket k (Fin n))
    (isPoissonAlgHom_to_free (elemPoissonAut i u f hf).isPoissonAlgHom)
    (isPoissonAlgHom_elemPoissonHom i α f) fun j ↦ ?_
  rw [PoissonAut.coe_toAlgEquiv_toAlgHom, ← freePoissonVar_def]
  by_cases hji : j = i
  · subst hji
    rw [elemPoissonAut_apply_self, freePoissonVar_def, hα, elemPoissonHom_of]
    simp
  · rw [elemPoissonAut_apply_ne _ _ _ _ hji, freePoissonVar_def, elemPoissonHom_of]
    simp [hji]

/-- **Theorem 4.2**: for every elementary automorphism `φ = σ(i, 1, f)` of `P_3`
with `f ∈ Ker(π_3)` and every tame automorphism `ψ ∈ TA(P_3)`, the `2 × 2` Jacobian block
`η^e(J_2(ψ φ ψ⁻¹))` belongs to `E₂(P{x_3}^e)`. -/
theorem isElemMatrix2_etaEnv_jacobianMatrix2_conj
    {k : Type*} [Field k] (i : Fin 3) {f : FreePoissonN k 3}
    (hf : f ∈ freePoissonSubalgebraWithout k i)
    (hf_ker : f ∈ RingHom.ker (abelianizeN k 3))
    {ψ : PoissonAut k 3} (hψ : ψ ∈ tamePoissonSubgroup k 3) :
    IsElemMatrix2
      ((jacobianMatrix2 (ψ * elemPoissonAut i 1 f hf * ψ⁻¹).toAlgEquiv.toAlgHom).map
        (etaEnv k)) := by
  let φ := elemPoissonAut i 1 f hf
  let γ := ψ * φ * ψ⁻¹
  have hbar_φ : inducedPolyAlgHom φ.toAlgEquiv.toAlgHom =
      AlgHom.id k (MvPolynomial (Fin 3) k) := by
    rw [inducedPolyAlgHom_toAlgHom_eq, inducedPolyAut_elemPoissonAut_eq_one_of_mem_ker i hf hf_ker]
    ext p; rfl
  have hconj_alg : γ.toAlgEquiv.toAlgHom =
      ψ.toAlgEquiv.toAlgHom.comp (φ.toAlgEquiv.toAlgHom.comp ψ.toAlgEquiv.symm.toAlgHom) := rfl
  let A := (jacobianMatrix ψ.toAlgEquiv.toAlgHom).map (etaEnv k)
  let A₀ := (A.map (envEvalHZero k)).map (polyToEnvM k)
  let Ainv := ((jacobianMatrix ψ.toAlgEquiv.symm.toAlgHom).map
    (polyEnvMapOfAlgHom (inducedPolyAlgHom ψ.toAlgEquiv.toAlgHom))).map (etaEnv k)
  have hAAinv : A * Ainv = 1 := etaEnv_jacobianMatrix_mul_symm ψ
  have hAinvA : Ainv * A = 1 := etaEnv_map_symm_mul_jacobianMatrix ψ
  rcases etaEnv_jacobianMatrix_tame_factorization hψ with
    ⟨A₀inv, Q, hrange, hinvL, hinvR, hfactor, hQ02, hQ12, hQ22, hQ_elem⟩
  let σ : PolyEnv k 3 →+* FreePoissonOneEnv k :=
    ((etaEnv k).comp (polyEnvMapOfAlgHom (inducedPolyAlgHom ψ.toAlgEquiv.toAlgHom))).toRingHom
  have hσ_alg : ∀ c : k, σ (algebraMap k _ c) = c • 1 := fun c ↦ by
    change ((etaEnv k).comp (polyEnvMapOfAlgHom (inducedPolyAlgHom ψ.toAlgEquiv.toAlgHom)))
      (algebraMap k _ c) = c • 1
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  let N := (jacobianMatrix φ.toAlgEquiv.toAlgHom).map σ
  let w : Fin 3 → FreePoissonOneEnv k :=
    fun q ↦ if q = i then 0 else σ (abelianizeEnv k 3 (foxDeriv k q f))
  have hN_eq : N = 1 + Matrix.of (fun p q ↦ (if p = i then 1 else 0) * w q) := by
    ext p q
    have hent := etaEnv_jacobianMatrix_elem_entries i 1 hf σ hσ_alg p q
    dsimp only [N, φ]
    rw [hent, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
    by_cases hpi : p = i
    · subst hpi
      by_cases hqi : q = p
      · subst hqi; simp [w]
      · simp [hqi, Ne.symm hqi, w]
    · simp [hpi]
  let B := (jacobianMatrix γ.toAlgEquiv.toAlgHom).map (etaEnv k)
  have hB_eq : B = Ainv * N * A := by
    dsimp only [B, Ainv, N, A]
    rw [hconj_alg, jacobianMatrix_conj_eq (isPoissonAlgHom_to_free φ.isPoissonAlgHom) hbar_φ
      (isPoissonAlgHom_to_free ψ.isPoissonAlgHom)]
    ext p q
    simp only [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_three, map_add, map_mul]
    rfl
  have hB_rank1 : B = 1 + Matrix.of (fun p q ↦ Ainv p i * (∑ t : Fin 3, w t * A t q)) := by
    rw [hB_eq, hN_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hAinvA]
    congr 1
    ext p q
    simp only [Matrix.mul_apply, Matrix.of_apply]
    have hsum_i : ∀ t : Fin 3,
        (∑ x : Fin 3, Ainv p x * ((if x = i then (1 : FreePoissonOneEnv k) else 0) * w t)) =
          Ainv p i * w t := fun t ↦ by
      rw [Finset.sum_eq_single i (fun x _ hx ↦ by simp [hx]) (fun h ↦ absurd (Finset.mem_univ i) h)]
      simp
    simp_rw [hsum_i]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ by ring
  have htopB : (jacobianMatrix2 γ.toAlgEquiv.toAlgHom).map (etaEnv k) = topLeft2 B := by
    rw [← topLeft2_jacobianMatrix, ← topLeft2_map]
  have hdet_B : (topLeft2 B).det = 1 := by
    rw [← htopB, hconj_alg, elemPoissonAut_toAlgHom_eq_elemPoissonHom i 1 1 rfl f hf]
    exact det_etaEnv_jacobianMatrix2_conj_elem i (by simpa only [← abelianizeN_def] using hf_ker)
      (mem_range_map_of_mem_freePoissonSubalgebraWithout i hf)
      (isPoissonAlgHom_to_free ψ.isPoissonAlgHom)
  rw [show (jacobianMatrix2
        (ψ * elemPoissonAut i 1 f hf * ψ⁻¹).toAlgEquiv.toAlgHom).map (etaEnv k) =
      topLeft2 B from htopB]
  exact isElemMatrix2_topLeft2_conj_elem_rank1 i A A₀ Ainv A₀inv Q B w hAAinv hAinvA hrange hinvL
    hinvR hfactor hQ02 hQ12 hQ22 hQ_elem hB_rank1 hdet_B

/-- **Corollary 4.3**: for every tame automorphism `φ ∈ TA(P_3)` satisfying
`overline φ = id`, the matrix `η^e(J_2(φ))` belongs to `E₂(P{x_3}^e)`. -/
theorem isElemMatrix2_etaEnv_jacobianMatrix2
    {k : Type*} [Field k] {φ : PoissonAut k 3}
    (hφ : φ ∈ tamePoissonSubgroup k 3) (hbar : inducedPolyAut φ = 1) :
    IsElemMatrix2 ((jacobianMatrix2 φ.toAlgEquiv.toAlgHom).map (etaEnv k)) := by
  rcases exists_prod_conj_of_mem_tame_of_inducedPolyAut_eq_one hφ hbar with ⟨L, hL, rfl⟩
  have hprod :
      ∀ M : List (PoissonAut k 3),
        (∀ θ ∈ M,
          ∃ (ψ : PoissonAut k 3) (_ : ψ ∈ tamePoissonSubgroup k 3)
            (i : Fin 3) (f : FreePoissonN k 3)
            (hf : f ∈ freePoissonSubalgebraWithout k i)
            (_ : f ∈ RingHom.ker (abelianizeN k 3)),
            θ = ψ * elemPoissonAut i 1 f hf * ψ⁻¹) →
        inducedPolyAut M.prod = 1 ∧
          IsElemMatrix2 ((jacobianMatrix2 M.prod.toAlgEquiv.toAlgHom).map (etaEnv k)) := by
    intro M
    induction M with
    | nil =>
      intro _
      refine ⟨map_one _, ?_⟩
      simp only [List.prod_nil]
      have h1 : (jacobianMatrix2 (1 : PoissonAut k 3).toAlgEquiv.toAlgHom).map (etaEnv k) = 1 := by
        rw [← topLeft2_jacobianMatrix]
        ext p q; fin_cases p <;> fin_cases q <;> simp [topLeft2, jacobianMatrix_apply]
      rw [h1]; exact isElemMatrix2_one _
    | cons θ M' ih =>
      intro hM
      rcases hM θ List.mem_cons_self with ⟨ψ, hψ, i, f, hf, hker, rfl⟩
      rcases ih (fun η hη ↦ hM η (List.mem_cons_of_mem _ hη)) with ⟨hbarM', hJM'⟩
      let γ := ψ * elemPoissonAut i 1 f hf * ψ⁻¹
      have hbarθ : inducedPolyAut γ = 1 := by
        simp [γ, map_mul, map_inv, inducedPolyAut_elemPoissonAut_eq_one_of_mem_ker i hf hker]
      have hJθ := isElemMatrix2_etaEnv_jacobianMatrix2_conj i hf hker hψ
      refine ⟨by rw [List.prod_cons, map_mul, hbarθ, hbarM', mul_one], ?_⟩
      have hcomp : (γ :: M').prod.toAlgEquiv.toAlgHom =
          γ.toAlgEquiv.toAlgHom.comp M'.prod.toAlgEquiv.toAlgHom := AlgHom.ext fun _ ↦ rfl
      have hbarθ_alg : inducedPolyAlgHom γ.toAlgEquiv.toAlgHom =
          AlgHom.id k (MvPolynomial (Fin 3) k) := by
        rw [inducedPolyAlgHom_toAlgHom_eq, hbarθ]; ext p; rfl
      have hbarM'_alg : inducedPolyAlgHom M'.prod.toAlgEquiv.toAlgHom =
          AlgHom.id k (MvPolynomial (Fin 3) k) := by
        rw [inducedPolyAlgHom_toAlgHom_eq, hbarM']; ext p; rfl
      change IsElemMatrix2 ((topLeft2 (jacobianMatrix _)).map (etaEnv k))
      rw [← topLeft2_map, hcomp, jacobianMatrix_comp (isPoissonAlgHom_to_free γ.isPoissonAlgHom),
        hbarθ_alg, polyEnvMapOfAlgHom_id]
      have hmap_id : (jacobianMatrix M'.prod.toAlgEquiv.toAlgHom).map (AlgHom.id k (PolyEnv k 3)) =
          jacobianMatrix M'.prod.toAlgEquiv.toAlgHom := by ext p q; simp
      rw [hmap_id]
      have hcol := etaEnv_jacobianMatrix_col_two hbarM'_alg
      have h02 : ((jacobianMatrix M'.prod.toAlgEquiv.toAlgHom).map (etaEnv k)) 0 2 = 0 := by
        simpa using hcol 0
      have h12 : ((jacobianMatrix M'.prod.toAlgEquiv.toAlgHom).map (etaEnv k)) 1 2 = 0 := by
        simpa using hcol 1
      have hmap_mul : ((jacobianMatrix M'.prod.toAlgEquiv.toAlgHom) *
            jacobianMatrix γ.toAlgEquiv.toAlgHom).map (etaEnv k) =
          (jacobianMatrix M'.prod.toAlgEquiv.toAlgHom).map (etaEnv k) *
            (jacobianMatrix γ.toAlgEquiv.toAlgHom).map (etaEnv k) :=
        matrix_map_etaEnv_mul _ _
      rw [hmap_mul, topLeft2_mul_lowerTri _ _ h02 h12, topLeft2_map, topLeft2_jacobianMatrix,
        topLeft2_map, topLeft2_jacobianMatrix]
      exact isElemMatrix2_mul hJM' hJθ
  exact (hprod L hL).2

/-- Counterexample to the intermediate commutative-diagram claim (`main.tex` lines 562–573) in the
source proof of Theorem 4.2: for `ψ₁ = σ(0, 1, x_2)`, there is no `k`-algebra endomorphism `τ` of
`P{x_3}` making `τ ∘ η = η ∘ overline(ψ₁)` commute. -/
theorem not_exists_eta_comm_elemZero_varTwo (k : Type*) [Field k] :
    ¬ ∃ τ : FreePoissonOne k →ₐ[k] FreePoissonOne k,
      τ.comp (etaHom k) =
        (etaHom k).comp (inducedPolyAut
          (elemPoissonAut 0 (1 : kˣ) (freePoissonVar k 2)
            (freePoissonVar_mem_freePoissonSubalgebraWithout (by decide)))).toAlgHom := by
  rintro ⟨τ, hτ⟩
  have h0 := AlgHom.congr_fun hτ (MvPolynomial.X 0)
  rw [AlgHom.comp_apply, etaHom_X_zero, map_zero, AlgHom.comp_apply, ← polyVar_def,
    inducedPolyAut_elemPoissonAut, AlgEquiv.coe_toAlgHom, elemPolyAut_apply_self,
    abelianizeN_var, Units.val_one, one_smul, map_add, polyVar_def, polyVar_def, etaHom_X_zero,
    etaHom_X_two, zero_add] at h0
  have hne : FreePoissonAlgebra.of k () ≠ (0 : FreePoissonOne k) := by
    intro hz
    have h1 := congrArg (FreePoissonAlgebra.abelianize (R := k) (X := Unit)) hz
    simp only [FreePoissonAlgebra.abelianize_of, map_zero] at h1
    exact MvPolynomial.X_ne_zero () h1
  exact hne h0.symm

end UnconditionalTheorem42

end Papers.arxiv_2407_04919
