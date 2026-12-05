module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianshui Ma, Feiyan Song, "Admissible
   Yang-Baxter equation for Nijenhuis perm algebras", arXiv:2410.07496,
   https://arxiv.org/abs/2410.07496, DOI: https://doi.org/10.5802/jolt.1436. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.PermAlgebra.YangBaxter
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Classification of Two-Dimensional Quasitriangular Noncommutative Perm Bialgebras

Formalization of the two-dimensional noncommutative perm algebra and quasitriangular perm
bialgebra classification over an arbitrary field `K` (`NijPermBialgs.tex`, Section 2.5),
building on `PaperLib.Algebra.NonAssociative.PermAlgebra.YangBaxter` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_07496.twoDimMulA`, `Papers.arxiv_2410_07496.twoDimMulB`,
  `Papers.arxiv_2410_07496.twoDimMulC`, `Papers.arxiv_2410_07496.twoDimMulD`:
  the four two-dimensional multiplication tables `(a)-(d)`.
- `Papers.arxiv_2410_07496.not_isAssociative_twoDimMulB`,
  `Papers.arxiv_2410_07496.not_isPermMul_twoDimMulB`,
  `Papers.arxiv_2410_07496.isPermYBESolution_twoDimMulB_snd`,
  `Papers.arxiv_2410_07496.not_isAssociative_twoDimMulD`,
  `Papers.arxiv_2410_07496.not_isPermMul_twoDimMulD`,
  `Papers.arxiv_2410_07496.isPermYBESolution_twoDimMulD_fst`: associativity counterexamples
  for tables `(b)` and `(d)` over every field `K`, and stated PYBE checks.
- `Papers.arxiv_2410_07496.twoDimSymmTensor`,
  `Papers.arxiv_2410_07496.isSymmTensor_iff_exists_twoDimSymmTensor`,
  `Papers.arxiv_2410_07496.isPermYBESolution_twoDimMulA_iff`,
  `Papers.arxiv_2410_07496.isPermYBESolution_symm_twoDimMulA_iff`,
  `Papers.arxiv_2410_07496.coboundaryComul_twoDimMulA_twoDimSymmTensor`: symmetric PYBE
  solution and coboundary perm bialgebra classification on `twoDimMulA K`.
- `Papers.arxiv_2410_07496.twoDimSwapEquiv`,
  `Papers.arxiv_2410_07496.twoDimSwapEquiv_map_twoDimMulC`,
  `Papers.arxiv_2410_07496.isPermYBESolution_twoDimMulC_iff`,
  `Papers.arxiv_2410_07496.twoDimMulC_omitted_solution_witness`,
  `Papers.arxiv_2410_07496.coboundaryComul_twoDimMulC_fst`,
  `Papers.arxiv_2410_07496.coboundaryComul_twoDimMulC_fst_ne_paper`,
  `Papers.arxiv_2410_07496.coboundaryComul_twoDimMulC_snd`: isomorphism `(c) ≃ (a)`, full
  PYBE classification on `(c)`, omitted-family witness, and coboundary sign verification.
- `Papers.arxiv_2410_07496.twoDim_noncomm_perm_iso_twoDimMulA`: every two-dimensional
  noncommutative perm algebra over any field `K` is isomorphic to `twoDimMulA K`.
- `Papers.arxiv_2410_07496.remark_hou_sign`: sign verification for `r = e₂ ⊗ e₂` on `(a)`.

## Source correspondence

- `NijPermBialgs.tex` (`arXiv:2410.07496`):
  - `\label{thm:gu}` (lines 857-967): `twoDimMulA`, `twoDimMulB`, `twoDimMulC`, `twoDimMulD`,
    `isSymmTensor_iff_exists_twoDimSymmTensor`, `isPermYBESolution_twoDimMulA_iff`,
    `isPermYBESolution_symm_twoDimMulA_iff`, `coboundaryComul_twoDimMulA_twoDimSymmTensor`,
    `twoDimSwapEquiv`, `twoDimSwapEquiv_map_twoDimMulC`, `isPermYBESolution_twoDimMulC_iff`,
    `coboundaryComul_twoDimMulC_fst`, `coboundaryComul_twoDimMulC_snd`,
    `twoDim_noncomm_perm_iso_twoDimMulA`.
  - Remark (lines 969-970): `remark_hou_sign`.

## Formalization Notes

- Tables `(b)` (`twoDimMulB`) and `(d)` (`twoDimMulD`) in `\label{thm:gu}` fail associativity
  over every field `K`; every 2D noncommutative perm algebra over `K` is isomorphic to `(a)`.
- Table `(c)` (`twoDimMulC`) is isomorphic to `(a)` via `twoDimSwapEquiv`, so its symmetric PYBE
  solutions form the full family `κ² = λν` (`twoDimMulC_omitted_solution_witness`).
- For `r = λ e₁ ⊗ e₁` on `(c)`, `coboundaryComul (twoDimMulC K) r e₂ = -λ e₁ ⊗ e₁`,
  refuting the missing minus sign in line 925 when `2 ≠ 0` in `K`.
-/

public section

namespace Papers.arxiv_2410_07496

open PermAlgebra
open scoped TensorProduct

/-! ### 1. Four Multiplication Tables on `K × K` -/

section Tables

/-- Two-dimensional multiplication `(a)`: `e₁ · e₁ = e₁`, `e₂ · e₁ = e₂`, `_ · e₂ = 0`. -/
def twoDimMulA (K : Type*) [CommRing K] : (K × K) →ₗ[K] (K × K) →ₗ[K] (K × K) :=
  rightProjPermMul K

/-- Definitional unfolding of `twoDimMulA`. -/
theorem twoDimMulA_def (K : Type*) [CommRing K] :
    twoDimMulA K = rightProjPermMul K := by rfl

/-- Evaluation formula for `twoDimMulA`. -/
@[simp, grind =]
theorem twoDimMulA_apply (K : Type*) [CommRing K] (x y : K × K) :
    twoDimMulA K x y = (x.1 * y.1, x.2 * y.1) := by
  simp only [twoDimMulA_def, rightProjPermMul_apply]

/-- Basis multiplication table for `twoDimMulA`. -/
theorem twoDimMulA_basis_table (K : Type*) [CommRing K] :
    twoDimMulA K (1, 0) (1, 0) = (1, 0) ∧ twoDimMulA K (1, 0) (0, 1) = 0 ∧
      twoDimMulA K (0, 1) (1, 0) = (0, 1) ∧ twoDimMulA K (0, 1) (0, 1) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp

/-- `twoDimMulA K` is a perm multiplication over any commutative ring `K`. -/
theorem isPermMul_twoDimMulA (K : Type*) [CommRing K] :
    LinearMap.IsPermMul (twoDimMulA K) :=
  isPermMul_rightProjPermMul K

/-- Two-dimensional multiplication `(b)`:
`e₁ · e₁ = e₁ + e₂`, `e₂ · e₁ = e₂`, `_ · e₂ = 0`. -/
def twoDimMulB (K : Type*) [CommRing K] : (K × K) →ₗ[K] (K × K) →ₗ[K] (K × K) :=
  LinearMap.mk₂ K (fun x y ↦ (x.1 * y.1, (x.1 + x.2) * y.1))
    (fun _ _ _ ↦ by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring)
    (fun _ _ _ ↦ by ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring)
    (fun _ _ _ ↦ by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring)
    (fun _ _ _ ↦ by ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring)

/-- Definitional unfolding of `twoDimMulB`. -/
theorem twoDimMulB_def (K : Type*) [CommRing K] :
    twoDimMulB K = LinearMap.mk₂ K (fun x y : K × K ↦ (x.1 * y.1, (x.1 + x.2) * y.1))
      (fun _ _ _ ↦ by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring)
      (fun _ _ _ ↦ by ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring)
      (fun _ _ _ ↦ by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring)
      (fun _ _ _ ↦ by ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring) := by
  rfl

/-- Evaluation formula for `twoDimMulB`. -/
@[simp, grind =]
theorem twoDimMulB_apply (K : Type*) [CommRing K] (x y : K × K) :
    twoDimMulB K x y = (x.1 * y.1, (x.1 + x.2) * y.1) := by rfl

/-- Basis multiplication table for `twoDimMulB`. -/
theorem twoDimMulB_basis_table (K : Type*) [CommRing K] :
    twoDimMulB K (1, 0) (1, 0) = (1, 1) ∧ twoDimMulB K (1, 0) (0, 1) = 0 ∧
      twoDimMulB K (0, 1) (1, 0) = (0, 1) ∧ twoDimMulB K (0, 1) (0, 1) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp

/-- Two-dimensional multiplication `(c)`:
`e₁ · e₂ = e₁`, `e₂ · e₂ = e₂`, `_ · e₁ = 0`. -/
def twoDimMulC (K : Type*) [CommRing K] : (K × K) →ₗ[K] (K × K) →ₗ[K] (K × K) :=
  LinearMap.mk₂ K (fun x y ↦ (x.1 * y.2, x.2 * y.2))
    (fun _ _ _ ↦ by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring)
    (fun _ _ _ ↦ by ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring)
    (fun _ _ _ ↦ by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring)
    (fun _ _ _ ↦ by ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring)

/-- Definitional unfolding of `twoDimMulC`. -/
theorem twoDimMulC_def (K : Type*) [CommRing K] :
    twoDimMulC K = LinearMap.mk₂ K (fun x y : K × K ↦ (x.1 * y.2, x.2 * y.2))
      (fun _ _ _ ↦ by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring)
      (fun _ _ _ ↦ by ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring)
      (fun _ _ _ ↦ by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring)
      (fun _ _ _ ↦ by ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring) := by
  rfl

/-- Evaluation formula for `twoDimMulC`. -/
@[simp, grind =]
theorem twoDimMulC_apply (K : Type*) [CommRing K] (x y : K × K) :
    twoDimMulC K x y = (x.1 * y.2, x.2 * y.2) := by rfl

/-- Basis multiplication table for `twoDimMulC`. -/
theorem twoDimMulC_basis_table (K : Type*) [CommRing K] :
    twoDimMulC K (1, 0) (1, 0) = 0 ∧ twoDimMulC K (1, 0) (0, 1) = (1, 0) ∧
      twoDimMulC K (0, 1) (1, 0) = 0 ∧ twoDimMulC K (0, 1) (0, 1) = (0, 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp

/-- `twoDimMulC K` is a perm multiplication over any commutative ring `K`. -/
theorem isPermMul_twoDimMulC (K : Type*) [CommRing K] :
    LinearMap.IsPermMul (twoDimMulC K) :=
  LinearMap.isPermMul_iff.mpr
    ⟨fun x y z ↦ by ext <;> simp [mul_assoc],
     fun x y z ↦ by ext <;> simp [mul_comm]⟩

/-- Two-dimensional multiplication `(d)`:
`e₁ · e₂ = e₁`, `e₂ · e₂ = e₁ + e₂`, `_ · e₁ = 0`. -/
def twoDimMulD (K : Type*) [CommRing K] : (K × K) →ₗ[K] (K × K) →ₗ[K] (K × K) :=
  LinearMap.mk₂ K (fun x y ↦ ((x.1 + x.2) * y.2, x.2 * y.2))
    (fun _ _ _ ↦ by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring)
    (fun _ _ _ ↦ by ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring)
    (fun _ _ _ ↦ by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring)
    (fun _ _ _ ↦ by ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring)

/-- Definitional unfolding of `twoDimMulD`. -/
theorem twoDimMulD_def (K : Type*) [CommRing K] :
    twoDimMulD K = LinearMap.mk₂ K (fun x y : K × K ↦ ((x.1 + x.2) * y.2, x.2 * y.2))
      (fun _ _ _ ↦ by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring)
      (fun _ _ _ ↦ by ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring)
      (fun _ _ _ ↦ by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring)
      (fun _ _ _ ↦ by ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring) := by
  rfl

/-- Evaluation formula for `twoDimMulD`. -/
@[simp, grind =]
theorem twoDimMulD_apply (K : Type*) [CommRing K] (x y : K × K) :
    twoDimMulD K x y = ((x.1 + x.2) * y.2, x.2 * y.2) := by rfl

/-- Basis multiplication table for `twoDimMulD`. -/
theorem twoDimMulD_basis_table (K : Type*) [CommRing K] :
    twoDimMulD K (1, 0) (1, 0) = 0 ∧ twoDimMulD K (1, 0) (0, 1) = (1, 0) ∧
      twoDimMulD K (0, 1) (1, 0) = 0 ∧ twoDimMulD K (0, 1) (0, 1) = (1, 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp

end Tables

/-! ### 2. Non-Perm Counterexamples and Stated Solutions for `(b)` and `(d)` -/

section CounterexamplesBD

private lemma coboundaryComul_add {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (m : A →ₗ[R] A →ₗ[R] A) (r₁ r₂ : A ⊗[R] A) (x : A) :
    coboundaryComul m (r₁ + r₂) x = coboundaryComul m r₁ x + coboundaryComul m r₂ x := by
  simp only [coboundaryComul_apply, map_add]; abel

private lemma coboundaryComul_smul {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (m : A →ₗ[R] A →ₗ[R] A) (c : R) (r : A ⊗[R] A) (x : A) :
    coboundaryComul m (c • r) x = c • coboundaryComul m r x := by
  simp only [coboundaryComul_apply, map_smul, smul_add, smul_sub]

/-- Explicit associator witness `(e₁ · e₁) · e₁ - e₁ · (e₁ · e₁) = (0, 1)` for `twoDimMulB K`.
-/
theorem twoDimMulB_assoc_counterexample (K : Type*) [Field K] :
    twoDimMulB K (twoDimMulB K (1, 0) (1, 0)) (1, 0) -
      twoDimMulB K (1, 0) (twoDimMulB K (1, 0) (1, 0)) = (0, 1) := by
  ext <;> simp only [Prod.fst_sub, Prod.snd_sub, twoDimMulB_apply] <;> ring

/-- `twoDimMulB K` fails associativity over every field `K` (including characteristic `2`). -/
theorem not_isAssociative_twoDimMulB (K : Type*) [Field K] :
    ¬ LinearMap.IsAssociative (twoDimMulB K) := by
  intro h
  have hs := congrArg Prod.snd (sub_eq_zero.mpr (h (1, 0) (1, 0) (1, 0)))
  rw [twoDimMulB_assoc_counterexample K] at hs
  exact one_ne_zero hs

/-- `twoDimMulB K` is not a perm multiplication over any field `K`. -/
theorem not_isPermMul_twoDimMulB (K : Type*) [Field K] :
    ¬ LinearMap.IsPermMul (twoDimMulB K) :=
  fun h ↦ not_isAssociative_twoDimMulB K h.isAssociative

/-- For `twoDimMulB K`, `r = λ e₂ ⊗ e₂` formally satisfies `permYBETensor (twoDimMulB K) r = 0`.
-/
theorem isPermYBESolution_twoDimMulB_snd (K : Type*) [Field K] (lam : K) :
    IsPermYBESolution (twoDimMulB K) (lam • (((0, 1) : K × K) ⊗ₜ[K] (0, 1))) := by
  have hz : ((0 : K), (0 : K)) = 0 := rfl
  rw [isPermYBESolution_iff, permYBETensor_def]
  simp only [map_smul, LinearMap.smul_apply, leg13Mul12_tmul, leg13Mul23_tmul, leg23Mul12_tmul,
    leg12Mul23_tmul, twoDimMulB_apply, mul_zero, hz, TensorProduct.zero_tmul,
    TensorProduct.tmul_zero, smul_zero, sub_self, add_zero]

/-- Coboundary formulas for `r = λ e₂ ⊗ e₂` on `twoDimMulB K`. -/
theorem coboundaryComul_twoDimMulB_snd (K : Type*) [Field K] (lam : K) :
    coboundaryComul (twoDimMulB K) (lam • (((0, 1) : K × K) ⊗ₜ[K] (0, 1))) (1, 0) =
        -(lam • (((0, 1) : K × K) ⊗ₜ[K] (0, 1))) ∧
      coboundaryComul (twoDimMulB K) (lam • (((0, 1) : K × K) ⊗ₜ[K] (0, 1))) (0, 1) = 0 := by
  have hz : ((0 : K), (0 : K)) = 0 := rfl
  refine ⟨?_, ?_⟩
  · rw [coboundaryComul_smul, coboundaryComul_tmul]
    simp only [twoDimMulB_apply, mul_zero, add_zero, zero_add, mul_one, hz,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, zero_sub, smul_neg]
  · rw [coboundaryComul_smul, coboundaryComul_tmul]
    simp only [twoDimMulB_apply, mul_zero, hz, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
      add_zero, sub_self, smul_zero]

/-- Explicit associator witness `(e₂ · e₂) · e₂ - e₂ · (e₂ · e₂) = (1, 0)` for `twoDimMulD K`.
-/
theorem twoDimMulD_assoc_counterexample (K : Type*) [Field K] :
    twoDimMulD K (twoDimMulD K (0, 1) (0, 1)) (0, 1) -
      twoDimMulD K (0, 1) (twoDimMulD K (0, 1) (0, 1)) = (1, 0) := by
  ext <;> simp only [Prod.fst_sub, Prod.snd_sub, twoDimMulD_apply] <;> ring

/-- `twoDimMulD K` fails associativity over every field `K` (including characteristic `2`). -/
theorem not_isAssociative_twoDimMulD (K : Type*) [Field K] :
    ¬ LinearMap.IsAssociative (twoDimMulD K) := by
  intro h
  have hf := congrArg Prod.fst (sub_eq_zero.mpr (h (0, 1) (0, 1) (0, 1)))
  rw [twoDimMulD_assoc_counterexample K] at hf
  exact one_ne_zero hf

/-- `twoDimMulD K` is not a perm multiplication over any field `K`. -/
theorem not_isPermMul_twoDimMulD (K : Type*) [Field K] :
    ¬ LinearMap.IsPermMul (twoDimMulD K) :=
  fun h ↦ not_isAssociative_twoDimMulD K h.isAssociative

/-- For `twoDimMulD K`, `r = λ e₁ ⊗ e₁` formally satisfies `permYBETensor (twoDimMulD K) r = 0`.
-/
theorem isPermYBESolution_twoDimMulD_fst (K : Type*) [Field K] (lam : K) :
    IsPermYBESolution (twoDimMulD K) (lam • (((1, 0) : K × K) ⊗ₜ[K] (1, 0))) := by
  have hz : ((0 : K), (0 : K)) = 0 := rfl
  rw [isPermYBESolution_iff, permYBETensor_def]
  simp only [map_smul, LinearMap.smul_apply, leg13Mul12_tmul, leg13Mul23_tmul, leg23Mul12_tmul,
    leg12Mul23_tmul, twoDimMulD_apply, mul_zero, hz, TensorProduct.zero_tmul,
    TensorProduct.tmul_zero, smul_zero, sub_self, add_zero]

/-- Coboundary formulas for `r = λ e₁ ⊗ e₁` on `twoDimMulD K`. -/
theorem coboundaryComul_twoDimMulD_fst (K : Type*) [Field K] (lam : K) :
    coboundaryComul (twoDimMulD K) (lam • (((1, 0) : K × K) ⊗ₜ[K] (1, 0))) (1, 0) = 0 ∧
      coboundaryComul (twoDimMulD K) (lam • (((1, 0) : K × K) ⊗ₜ[K] (1, 0))) (0, 1) =
        -(lam • (((1, 0) : K × K) ⊗ₜ[K] (1, 0))) := by
  have hz : ((0 : K), (0 : K)) = 0 := rfl
  refine ⟨?_, ?_⟩
  · rw [coboundaryComul_smul, coboundaryComul_tmul]
    simp only [twoDimMulD_apply, mul_zero, hz, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
      add_zero, sub_self, smul_zero]
  · rw [coboundaryComul_smul, coboundaryComul_tmul]
    simp only [twoDimMulD_apply, mul_zero, add_zero, zero_add, mul_one, hz,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, zero_sub, smul_neg]

end CounterexamplesBD

/-! ### 3. Symmetric Tensors and PYBE Classification on `twoDimMulA` -/

section ClassifA

private lemma dual_prod_eq {K : Type*} [CommRing K] (ξ : Module.Dual K (K × K)) :
    ξ = ξ (1, 0) • LinearMap.fst K K K + ξ (0, 1) • LinearMap.snd K K K := by
  refine LinearMap.ext fun p ↦ ?_
  have hp : p = p.1 • (1, 0) + p.2 • (0, 1) := by ext <;> simp
  conv_lhs => rw [hp]
  simp only [map_add, map_smul, smul_eq_mul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.fst_apply, LinearMap.snd_apply]
  ring

/-- General symmetric tensor
`λ (e₁ ⊗ e₁) + κ (e₁ ⊗ e₂ + e₂ ⊗ e₁) + ν (e₂ ⊗ e₂)` in `(K × K) ⊗[K] (K × K)`. -/
def twoDimSymmTensor {K : Type*} [CommRing K] (lam kap nu : K) :
    (K × K) ⊗[K] (K × K) :=
  lam • (((1, 0) : K × K) ⊗ₜ[K] (1, 0)) +
    kap • (((1, 0) : K × K) ⊗ₜ[K] (0, 1) + ((0, 1) : K × K) ⊗ₜ[K] (1, 0)) +
    nu • (((0, 1) : K × K) ⊗ₜ[K] (0, 1))

/-- Definitional unfolding of `twoDimSymmTensor`. -/
theorem twoDimSymmTensor_def {K : Type*} [CommRing K] (lam kap nu : K) :
    twoDimSymmTensor lam kap nu =
      lam • (((1, 0) : K × K) ⊗ₜ[K] (1, 0)) +
        kap • (((1, 0) : K × K) ⊗ₜ[K] (0, 1) + ((0, 1) : K × K) ⊗ₜ[K] (1, 0)) +
        nu • (((0, 1) : K × K) ⊗ₜ[K] (0, 1)) := by rfl

/-- Every `twoDimSymmTensor lam kap nu` is symmetric. -/
theorem isSymmTensor_twoDimSymmTensor {K : Type*} [CommRing K] (lam kap nu : K) :
    IsSymmTensor (twoDimSymmTensor lam kap nu) := by
  rw [isSymmTensor_iff, twoDimSymmTensor_def]
  simp only [map_add, map_smul, TensorProduct.comm_tmul]
  rw [add_comm (((0, 1) : K × K) ⊗ₜ[K] (1, 0))]

private lemma dualDistrib_twoDimSymmTensor_eval {K : Type*} [CommRing K]
    (lam kap nu : K) (ξ η : Module.Dual K (K × K)) :
    TensorProduct.dualDistrib K (K × K) (K × K) (ξ ⊗ₜ[K] η) (twoDimSymmTensor lam kap nu) =
      ξ (1, 0) * η (1, 0) * lam +
        (ξ (1, 0) * η (0, 1) + ξ (0, 1) * η (1, 0)) * kap +
        ξ (0, 1) * η (0, 1) * nu := by
  simp only [twoDimSymmTensor_def, map_add, map_smul, TensorProduct.dualDistrib_apply,
    smul_eq_mul]
  ring

private lemma dualDistrib_comm_swap {K : Type*} [CommRing K] (ξ η : Module.Dual K (K × K))
    (r : (K × K) ⊗[K] (K × K)) :
    TensorProduct.dualDistrib K (K × K) (K × K) (ξ ⊗ₜ[K] η) (TensorProduct.comm K _ _ r) =
      TensorProduct.dualDistrib K (K × K) (K × K) (η ⊗ₜ[K] ξ) r := by
  induction r using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [TensorProduct.comm_tmul, TensorProduct.dualDistrib_apply, mul_comm]
  | add u v hu hv => simp only [map_add, hu, hv]

/-- Equality of `twoDimSymmTensor` elements reduces to coordinate equality. -/
theorem twoDimSymmTensor_eq_iff {K : Type*} [CommRing K] {lam kap nu lam' kap' nu' : K} :
    twoDimSymmTensor lam kap nu = twoDimSymmTensor lam' kap' nu' ↔
      lam = lam' ∧ kap = kap' ∧ nu = nu' := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ by rw [h1, h2, h3]⟩
  have h1 := congrArg (TensorProduct.dualDistrib K (K × K) (K × K)
    (LinearMap.fst K K K ⊗ₜ[K] LinearMap.fst K K K)) h
  have h2 := congrArg (TensorProduct.dualDistrib K (K × K) (K × K)
    (LinearMap.fst K K K ⊗ₜ[K] LinearMap.snd K K K)) h
  have h3 := congrArg (TensorProduct.dualDistrib K (K × K) (K × K)
    (LinearMap.snd K K K ⊗ₜ[K] LinearMap.snd K K K)) h
  simp only [dualDistrib_twoDimSymmTensor_eval, LinearMap.fst_apply, LinearMap.snd_apply,
    mul_one, mul_zero, one_mul, zero_mul, add_zero, zero_add] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- Classification of symmetric tensors in `(K × K) ⊗[K] (K × K)`. -/
theorem isSymmTensor_iff_exists_twoDimSymmTensor {K : Type*} [CommRing K]
    (r : (K × K) ⊗[K] (K × K)) :
    IsSymmTensor r ↔ ∃ lam kap nu : K, r = twoDimSymmTensor lam kap nu := by
  refine ⟨fun hr ↦ ?_, fun ⟨lam, kap, nu, h⟩ ↦ h ▸ isSymmTensor_twoDimSymmTensor lam kap nu⟩
  let lam := TensorProduct.dualDistrib K (K × K) (K × K)
    (LinearMap.fst K K K ⊗ₜ[K] LinearMap.fst K K K) r
  let kap := TensorProduct.dualDistrib K (K × K) (K × K)
    (LinearMap.fst K K K ⊗ₜ[K] LinearMap.snd K K K) r
  let nu := TensorProduct.dualDistrib K (K × K) (K × K)
    (LinearMap.snd K K K ⊗ₜ[K] LinearMap.snd K K K) r
  refine ⟨lam, kap, nu, tensor_eq_of_dualDistrib_eq fun ξ η ↦ ?_⟩
  have hS : TensorProduct.comm K (K × K) (K × K) r = r := isSymmTensor_iff.mp hr
  have hSwap : TensorProduct.dualDistrib K (K × K) (K × K)
      (LinearMap.snd K K K ⊗ₜ[K] LinearMap.fst K K K) r = kap := by
    conv_lhs => rw [← hS, dualDistrib_comm_swap]
  have hξ := dual_prod_eq ξ; have hη := dual_prod_eq η
  conv_lhs => rw [hξ, hη]
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    hSwap, dualDistrib_twoDimSymmTensor_eval, smul_eq_mul]
  dsimp only [lam, kap, nu]
  ring

/-- Unique-coordinate classification of symmetric tensors in `(K × K) ⊗[K] (K × K)`. -/
theorem isSymmTensor_iff_existsUnique_twoDimSymmTensor {K : Type*} [CommRing K]
    (r : (K × K) ⊗[K] (K × K)) :
    IsSymmTensor r ↔ ∃! p : K × K × K, r = twoDimSymmTensor p.1 p.2.1 p.2.2 := by
  rw [isSymmTensor_iff_exists_twoDimSymmTensor]
  refine ⟨fun ⟨lam, kap, nu, h⟩ ↦ ⟨(lam, kap, nu), h, fun ⟨l', k', n'⟩ h' ↦ ?_⟩,
    fun ⟨p, h, _⟩ ↦ ⟨p.1, p.2.1, p.2.2, h⟩⟩
  obtain ⟨hl, hk, hn⟩ := twoDimSymmTensor_eq_iff.mp (h.symm.trans h')
  exact Prod.ext hl.symm (Prod.ext hk.symm hn.symm)

/-- Action of `tensorSharp (twoDimSymmTensor lam kap nu)` on `LinearMap.fst K K K`. -/
@[simp, grind =]
theorem tensorSharp_twoDimSymmTensor_fst {K : Type*} [CommRing K] (lam kap nu : K) :
    tensorSharp (twoDimSymmTensor lam kap nu) (LinearMap.fst K K K) = (lam, kap) := by
  ext <;> simp [twoDimSymmTensor_def]

/-- Action of `tensorSharp (twoDimSymmTensor lam kap nu)` on `LinearMap.snd K K K`. -/
@[simp, grind =]
theorem tensorSharp_twoDimSymmTensor_snd {K : Type*} [CommRing K] (lam kap nu : K) :
    tensorSharp (twoDimSymmTensor lam kap nu) (LinearMap.snd K K K) = (kap, nu) := by
  ext <;> simp [twoDimSymmTensor_def]

private lemma tensorSharp_twoDimSymmTensor_apply {K : Type*} [CommRing K] (lam kap nu : K)
    (ξ : Module.Dual K (K × K)) :
    tensorSharp (twoDimSymmTensor lam kap nu) ξ =
      (ξ (1, 0) * lam + ξ (0, 1) * kap, ξ (1, 0) * kap + ξ (0, 1) * nu) := by
  conv_lhs => rw [dual_prod_eq ξ]
  ext <;> simp only [map_add, map_smul, tensorSharp_twoDimSymmTensor_fst,
    tensorSharp_twoDimSymmTensor_snd, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]

private lemma dualAction_twoDimMulA_eq {K : Type*} [CommRing K] (a : K × K) :
    dualAction (rightMul (twoDimMulA K)) a (LinearMap.fst K K K) =
        a.1 • LinearMap.fst K K K ∧
      dualAction (rightMul (twoDimMulA K)) a (LinearMap.snd K K K) =
        a.1 • LinearMap.snd K K K ∧
      dualAction (rightMul (twoDimMulA K) - leftMul (twoDimMulA K)) a
        (LinearMap.fst K K K) = 0 ∧
      dualAction (rightMul (twoDimMulA K) - leftMul (twoDimMulA K)) a
        (LinearMap.snd K K K) =
        a.1 • LinearMap.snd K K K - a.2 • LinearMap.fst K K K := by
  refine ⟨LinearMap.ext fun y ↦ ?_, LinearMap.ext fun y ↦ ?_,
    LinearMap.ext fun y ↦ ?_, LinearMap.ext fun y ↦ ?_⟩ <;>
  · simp only [dualAction_apply, LinearMap.sub_apply, rightMul_apply, leftMul_apply,
      twoDimMulA_apply, Prod.fst_sub, Prod.snd_sub, LinearMap.fst_apply, LinearMap.snd_apply,
      LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul]
    ring

/-- Classification of PYBE solutions among `twoDimSymmTensor lam kap nu` for `twoDimMulA K`. -/
theorem isPermYBESolution_twoDimMulA_iff {K : Type*} [Field K] (lam kap nu : K) :
    IsPermYBESolution (twoDimMulA K) (twoDimSymmTensor lam kap nu) ↔ kap * kap = lam * nu := by
  let m := twoDimMulA K
  let r := twoDimSymmTensor lam kap nu
  have hSymm : IsSymmTensor r := isSymmTensor_twoDimSymmTensor lam kap nu
  rw [isPermYBESolution_iff_isOOperator hSymm, isOOperator_iff]
  refine ⟨fun h ↦ ?_, fun h u v ↦ ?_⟩
  · have hfs := congrArg Prod.snd (h (LinearMap.fst K K K) (LinearMap.snd K K K))
    have hD1 := dualAction_twoDimMulA_eq (tensorSharp r (LinearMap.fst K K K))
    have hD2 := dualAction_twoDimMulA_eq (tensorSharp r (LinearMap.snd K K K))
    simp only [r] at hfs hD1 hD2
    rw [hD1.2.2.2, hD2.1] at hfs
    simp only [tensorSharp_twoDimSymmTensor_fst, tensorSharp_twoDimSymmTensor_snd,
      twoDimMulA_apply, map_add, map_sub, map_smul] at hfs
    ring_nf at hfs ⊢; exact hfs
  · have hD1 := dualAction_twoDimMulA_eq (tensorSharp r u)
    have hD2 := dualAction_twoDimMulA_eq (tensorSharp r v)
    have hl : dualAction (rightMul m - leftMul m) (tensorSharp r u) v =
        v (0, 1) • ((tensorSharp r u).1 • LinearMap.snd K K K -
          (tensorSharp r u).2 • LinearMap.fst K K K) := by
      conv_lhs => rw [dual_prod_eq v]
      simp only [m, r] at hD1 ⊢
      simp only [map_add, map_smul, hD1.2.2.1, hD1.2.2.2, smul_zero, zero_add]
    have hr : dualAction (rightMul m) (tensorSharp r v) u =
        u (1, 0) • ((tensorSharp r v).1 • LinearMap.fst K K K) +
          u (0, 1) • ((tensorSharp r v).1 • LinearMap.snd K K K) := by
      conv_lhs => rw [dual_prod_eq u]
      simp only [m, r] at hD2 ⊢; simp only [map_add, map_smul, hD2.1, hD2.2.1]
    change m (tensorSharp r u) (tensorSharp r v) =
      tensorSharp r (dualAction (rightMul m - leftMul m) (tensorSharp r u) v +
        dualAction (rightMul m) (tensorSharp r v) u)
    rw [hl, hr]
    simp only [m, r, twoDimMulA_apply, map_add, map_sub, map_smul,
      tensorSharp_twoDimSymmTensor_apply, LinearMap.fst_apply, LinearMap.snd_apply]
    ext
    · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
      rw [← sub_eq_zero]
      trans (-(u (0, 1) * v (0, 1))) * (kap * kap - lam * nu)
      · ring
      · rw [h, sub_self, mul_zero]
    · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
      rw [← sub_eq_zero]
      trans (u (1, 0) * v (0, 1)) * (kap * kap - lam * nu)
      · ring
      · rw [h, sub_self, mul_zero]

/-- Full classification of symmetric PYBE solutions on `twoDimMulA K`. -/
theorem isPermYBESolution_symm_twoDimMulA_iff {K : Type*} [Field K]
    (r : (K × K) ⊗[K] (K × K)) :
    IsSymmTensor r ∧ IsPermYBESolution (twoDimMulA K) r ↔
      ∃ lam kap nu : K, r = twoDimSymmTensor lam kap nu ∧ kap * kap = lam * nu := by
  refine ⟨fun ⟨hSymm, hSol⟩ ↦ ?_, fun ⟨lam, kap, nu, hr, h⟩ ↦ ?_⟩
  · obtain ⟨lam, kap, nu, rfl⟩ := (isSymmTensor_iff_exists_twoDimSymmTensor r).mp hSymm
    exact ⟨lam, kap, nu, rfl, (isPermYBESolution_twoDimMulA_iff lam kap nu).mp hSol⟩
  · subst hr
    exact ⟨isSymmTensor_twoDimSymmTensor lam kap nu,
      (isPermYBESolution_twoDimMulA_iff lam kap nu).mpr h⟩

/-- Any parameter triple with `κ² = λν` induces a coboundary perm bialgebra on `twoDimMulA K`.
-/
theorem isBialgebra_coboundaryComul_twoDimMulA {K : Type*} [Field K] {lam kap nu : K}
    (h : kap * kap = lam * nu) :
    IsBialgebra (twoDimMulA K)
      (coboundaryComul (twoDimMulA K) (twoDimSymmTensor lam kap nu)) :=
  ((isPermYBESolution_twoDimMulA_iff lam kap nu).mpr h).isBialgebra_coboundaryComul
    (isPermMul_twoDimMulA K) (isSymmTensor_twoDimSymmTensor lam kap nu)

/-- Exact coboundary comultiplication formulas on `twoDimMulA K` for
`twoDimSymmTensor lam kap nu`. -/
theorem coboundaryComul_twoDimMulA_twoDimSymmTensor {K : Type*} [CommRing K]
    (lam kap nu : K) :
    coboundaryComul (twoDimMulA K) (twoDimSymmTensor lam kap nu) (1, 0) =
        lam • (((1, 0) : K × K) ⊗ₜ[K] (1, 0)) - nu • (((0, 1) : K × K) ⊗ₜ[K] (0, 1)) ∧
      coboundaryComul (twoDimMulA K) (twoDimSymmTensor lam kap nu) (0, 1) =
        lam • (((0, 1) : K × K) ⊗ₜ[K] (1, 0) + ((1, 0) : K × K) ⊗ₜ[K] (0, 1)) +
          (2 * kap) • (((0, 1) : K × K) ⊗ₜ[K] (0, 1)) := by
  have hz : ((0 : K), (0 : K)) = 0 := rfl
  refine ⟨?_, ?_⟩
  · simp only [twoDimSymmTensor_def, coboundaryComul_add, coboundaryComul_smul,
      coboundaryComul_tmul, twoDimMulA_apply, mul_one, mul_zero, hz, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, add_zero, zero_add, sub_self, smul_zero, zero_sub, smul_neg,
      add_sub_cancel_right]
    rw [sub_eq_add_neg]
  · simp only [twoDimSymmTensor_def, coboundaryComul_add, coboundaryComul_smul,
      coboundaryComul_tmul, twoDimMulA_apply, mul_one, mul_zero, hz, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, add_zero, zero_add, sub_zero, smul_zero]
    rw [two_mul kap, add_smul, smul_add, smul_add]

end ClassifA

/-! ### 4. Swap Isomorphism, Classification on `twoDimMulC`, and Sign Verification -/

section ClassifC

/-- Coordinate-swap linear equivalence `(x₁, x₂) ↦ (x₂, x₁)` on `K × K`. -/
def twoDimSwapEquiv (K : Type*) [CommRing K] : (K × K) ≃ₗ[K] (K × K) where
  toFun := Prod.swap
  invFun := Prod.swap
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `twoDimSwapEquiv`. -/
theorem twoDimSwapEquiv_def (K : Type*) [CommRing K] :
    twoDimSwapEquiv K =
      { toFun := Prod.swap
        invFun := Prod.swap
        left_inv := fun x ↦ by cases x; rfl
        right_inv := fun x ↦ by cases x; rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } := by rfl

/-- Evaluation of `twoDimSwapEquiv`. -/
@[simp, grind =]
theorem twoDimSwapEquiv_apply (K : Type*) [CommRing K] (x : K × K) :
    twoDimSwapEquiv K x = (x.2, x.1) := by rfl

/-- Evaluation of `(twoDimSwapEquiv K).symm`. -/
@[simp, grind =]
theorem twoDimSwapEquiv_symm_apply (K : Type*) [CommRing K] (x : K × K) :
    (twoDimSwapEquiv K).symm x = (x.2, x.1) := by rfl

/-- `twoDimSwapEquiv K` is an algebra isomorphism from `twoDimMulC K` to `twoDimMulA K`. -/
theorem twoDimSwapEquiv_map_twoDimMulC (K : Type*) [CommRing K] (x y : K × K) :
    twoDimSwapEquiv K (twoDimMulC K x y) =
      twoDimMulA K (twoDimSwapEquiv K x) (twoDimSwapEquiv K y) := by
  ext <;> simp

/-- `twoDimSwapEquiv K` is an algebra isomorphism from `twoDimMulD K` to `twoDimMulB K`. -/
theorem twoDimSwapEquiv_map_twoDimMulD (K : Type*) [CommRing K] (x y : K × K) :
    twoDimSwapEquiv K (twoDimMulD K x y) =
      twoDimMulB K (twoDimSwapEquiv K x) (twoDimSwapEquiv K y) := by
  ext <;> simp [add_comm]

/-- `twoDimSwapEquiv K` maps `twoDimSymmTensor lam kap nu` to `twoDimSymmTensor nu kap lam`. -/
theorem twoDimSwapEquiv_tensor_twoDimSymmTensor (K : Type*) [CommRing K] (lam kap nu : K) :
    TensorProduct.map (twoDimSwapEquiv K).toLinearMap (twoDimSwapEquiv K).toLinearMap
        (twoDimSymmTensor lam kap nu) =
      twoDimSymmTensor nu kap lam := by
  simp only [twoDimSymmTensor_def, map_add, map_smul, TensorProduct.map_tmul,
    LinearEquiv.coe_toLinearMap, twoDimSwapEquiv_apply]
  rw [add_comm (((0, 1) : K × K) ⊗ₜ[K] (1, 0)) (((1, 0) : K × K) ⊗ₜ[K] (0, 1))]
  abel

private lemma tensor2_bilin_equiv {R A B : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (F₁ : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A))
    (F₂ : (B ⊗[R] B) →ₗ[R] (B ⊗[R] B) →ₗ[R] B ⊗[R] (B ⊗[R] B))
    (E2 : A ⊗[R] A ≃ₗ[R] B ⊗[R] B) (E3 : A ⊗[R] (A ⊗[R] A) ≃ₗ[R] B ⊗[R] (B ⊗[R] B))
    (ht : ∀ a b c d : A, E3 (F₁ (a ⊗ₜ b) (c ⊗ₜ d)) = F₂ (E2 (a ⊗ₜ b)) (E2 (c ⊗ₜ d)))
    (r₁ r₂ : A ⊗[R] A) : E3 (F₁ r₁ r₂) = F₂ (E2 r₁) (E2 r₂) := by
  induction r₁ using TensorProduct.inductionOn with
  | tmul a b => induction r₂ using TensorProduct.inductionOn with
    | tmul c d => exact ht a b c d
    | add u v hu hv => simp only [map_add, hu, hv]
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]

private lemma isPermYBESolution_iff_of_equiv {R A B : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    {mA : A →ₗ[R] A →ₗ[R] A} {mB : B →ₗ[R] B →ₗ[R] B}
    (e : A ≃ₗ[R] B) (hm : ∀ x y : A, e (mA x y) = mB (e x) (e y)) (r : A ⊗[R] A) :
    IsPermYBESolution mA r ↔
      IsPermYBESolution mB (TensorProduct.map e.toLinearMap e.toLinearMap r) := by
  let E2 := TensorProduct.congr e e
  let E3 := TensorProduct.congr e E2
  have h1 := tensor2_bilin_equiv (leg13Mul12 mA) (leg13Mul12 mB) E2 E3
    (fun a b c d ↦ by simp only [E2, E3, TensorProduct.congr_tmul, leg13Mul12_tmul, hm]) r r
  have h2 := tensor2_bilin_equiv (leg13Mul23 mA) (leg13Mul23 mB) E2 E3
    (fun a b c d ↦ by simp only [E2, E3, TensorProduct.congr_tmul, leg13Mul23_tmul, hm]) r r
  have h3 := tensor2_bilin_equiv (leg23Mul12 mA) (leg23Mul12 mB) E2 E3
    (fun a b c d ↦ by simp only [E2, E3, TensorProduct.congr_tmul, leg23Mul12_tmul, hm]) r r
  have h4 := tensor2_bilin_equiv (leg12Mul23 mA) (leg12Mul23 mB) E2 E3
    (fun a b c d ↦ by simp only [E2, E3, TensorProduct.congr_tmul, leg12Mul23_tmul, hm]) r r
  have hP : E3 (permYBETensor mA r) = permYBETensor mB (E2 r) := by
    simp only [permYBETensor_def, map_sub, map_add, h1, h2, h3, h4]
  have hE2 : E2 r = TensorProduct.map e.toLinearMap e.toLinearMap r := rfl
  rw [isPermYBESolution_iff, isPermYBESolution_iff, ← hE2, ← hP]
  refine ⟨fun h ↦ by rw [h, map_zero], fun h ↦ E3.injective (by simpa only [map_zero] using h)⟩

/-- Classification of PYBE solutions among `twoDimSymmTensor lam kap nu` for `twoDimMulC K`. -/
theorem isPermYBESolution_twoDimMulC_iff {K : Type*} [Field K] (lam kap nu : K) :
    IsPermYBESolution (twoDimMulC K) (twoDimSymmTensor lam kap nu) ↔ kap * kap = lam * nu := by
  rw [isPermYBESolution_iff_of_equiv (twoDimSwapEquiv K) (twoDimSwapEquiv_map_twoDimMulC K),
    twoDimSwapEquiv_tensor_twoDimSymmTensor, isPermYBESolution_twoDimMulA_iff, mul_comm nu lam]

/-- Full classification of symmetric PYBE solutions on `twoDimMulC K`. -/
theorem isPermYBESolution_symm_twoDimMulC_iff {K : Type*} [Field K]
    (r : (K × K) ⊗[K] (K × K)) :
    IsSymmTensor r ∧ IsPermYBESolution (twoDimMulC K) r ↔
      ∃ lam kap nu : K, r = twoDimSymmTensor lam kap nu ∧ kap * kap = lam * nu := by
  refine ⟨fun ⟨hSymm, hSol⟩ ↦ ?_, fun ⟨lam, kap, nu, hr, h⟩ ↦ ?_⟩
  · obtain ⟨lam, kap, nu, rfl⟩ := (isSymmTensor_iff_exists_twoDimSymmTensor r).mp hSymm
    exact ⟨lam, kap, nu, rfl, (isPermYBESolution_twoDimMulC_iff lam kap nu).mp hSol⟩
  · subst hr
    exact ⟨isSymmTensor_twoDimSymmTensor lam kap nu,
      (isPermYBESolution_twoDimMulC_iff lam kap nu).mpr h⟩

/-- Any parameter triple with `κ² = λν` induces a coboundary perm bialgebra on `twoDimMulC K`.
-/
theorem isBialgebra_coboundaryComul_twoDimMulC {K : Type*} [Field K] {lam kap nu : K}
    (h : kap * kap = lam * nu) :
    IsBialgebra (twoDimMulC K)
      (coboundaryComul (twoDimMulC K) (twoDimSymmTensor lam kap nu)) :=
  ((isPermYBESolution_twoDimMulC_iff lam kap nu).mpr h).isBialgebra_coboundaryComul
    (isPermMul_twoDimMulC K) (isSymmTensor_twoDimSymmTensor lam kap nu)

/-- Witness to the omitted `κ ≠ 0` family of symmetric PYBE solutions on `twoDimMulC K`:
`r = e₁ ⊗ e₁ + (e₁ ⊗ e₂ + e₂ ⊗ e₁) + e₂ ⊗ e₂` solves the PYBE and defines a coboundary perm
bialgebra, yet is neither `λ e₁ ⊗ e₁` nor `λ e₂ ⊗ e₂`. -/
theorem twoDimMulC_omitted_solution_witness (K : Type*) [Field K] :
    let r := twoDimSymmTensor (1 : K) 1 1
    IsSymmTensor r ∧ IsPermYBESolution (twoDimMulC K) r ∧
      IsBialgebra (twoDimMulC K) (coboundaryComul (twoDimMulC K) r) ∧
      (¬ ∃ lam : K, r = lam • (((1, 0) : K × K) ⊗ₜ[K] (1, 0))) ∧
      (¬ ∃ lam : K, r = lam • (((0, 1) : K × K) ⊗ₜ[K] (0, 1))) := by
  intro r
  have hNot1 : ¬ ∃ lam : K, r = lam • (((1, 0) : K × K) ⊗ₜ[K] (1, 0)) := by
    rintro ⟨lam, hlam⟩
    have h0 := congrArg (TensorProduct.dualDistrib K (K × K) (K × K)
      (LinearMap.fst K K K ⊗ₜ[K] LinearMap.snd K K K)) hlam
    simp only [r, dualDistrib_twoDimSymmTensor_eval, map_smul, TensorProduct.dualDistrib_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, smul_eq_mul] at h0
    norm_num at h0
  have hNot2 : ¬ ∃ lam : K, r = lam • (((0, 1) : K × K) ⊗ₜ[K] (0, 1)) := by
    rintro ⟨lam, hlam⟩
    have h0 := congrArg (TensorProduct.dualDistrib K (K × K) (K × K)
      (LinearMap.fst K K K ⊗ₜ[K] LinearMap.snd K K K)) hlam
    simp only [r, dualDistrib_twoDimSymmTensor_eval, map_smul, TensorProduct.dualDistrib_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, smul_eq_mul] at h0
    norm_num at h0
  exact ⟨isSymmTensor_twoDimSymmTensor 1 1 1,
    (isPermYBESolution_twoDimMulC_iff (1 : K) 1 1).mpr rfl,
    isBialgebra_coboundaryComul_twoDimMulC (K := K) rfl, hNot1, hNot2⟩

/-- Exact coboundary comultiplication formulas on `twoDimMulC K` for
`twoDimSymmTensor lam kap nu`. -/
theorem coboundaryComul_twoDimMulC_twoDimSymmTensor {K : Type*} [CommRing K]
    (lam kap nu : K) :
    coboundaryComul (twoDimMulC K) (twoDimSymmTensor lam kap nu) (1, 0) =
        (2 * kap) • (((1, 0) : K × K) ⊗ₜ[K] (1, 0)) +
          nu • (((1, 0) : K × K) ⊗ₜ[K] (0, 1) + ((0, 1) : K × K) ⊗ₜ[K] (1, 0)) ∧
      coboundaryComul (twoDimMulC K) (twoDimSymmTensor lam kap nu) (0, 1) =
        nu • (((0, 1) : K × K) ⊗ₜ[K] (0, 1)) -
          lam • (((1, 0) : K × K) ⊗ₜ[K] (1, 0)) := by
  have hz : ((0 : K), (0 : K)) = 0 := rfl
  refine ⟨?_, ?_⟩
  · simp only [twoDimSymmTensor_def, coboundaryComul_add, coboundaryComul_smul,
      coboundaryComul_tmul, twoDimMulC_apply, mul_one, mul_zero, hz, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, add_zero, zero_add, sub_zero, smul_zero]
    rw [two_mul kap, add_smul, smul_add]
  · simp only [twoDimSymmTensor_def, coboundaryComul_add, coboundaryComul_smul,
      coboundaryComul_tmul, twoDimMulC_apply, mul_one, mul_zero, hz, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, add_zero, zero_add, sub_self, smul_zero, zero_sub, smul_neg,
      add_sub_cancel_right]
    rw [sub_eq_add_neg, add_comm]

/-- Exact coboundary comultiplication for `r = λ e₁ ⊗ e₁` on `twoDimMulC K`:
`Δ_r(e₁) = 0` and `Δ_r(e₂) = -λ e₁ ⊗ e₁`. -/
theorem coboundaryComul_twoDimMulC_fst {K : Type*} [CommRing K] (lam : K) :
    coboundaryComul (twoDimMulC K) (lam • (((1, 0) : K × K) ⊗ₜ[K] (1, 0))) (1, 0) = 0 ∧
      coboundaryComul (twoDimMulC K) (lam • (((1, 0) : K × K) ⊗ₜ[K] (1, 0))) (0, 1) =
        -(lam • (((1, 0) : K × K) ⊗ₜ[K] (1, 0))) := by
  have hz : ((0 : K), (0 : K)) = 0 := rfl
  refine ⟨?_, ?_⟩
  · rw [coboundaryComul_smul, coboundaryComul_tmul]
    simp only [twoDimMulC_apply, mul_zero, hz, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
      add_zero, sub_self, smul_zero]
  · rw [coboundaryComul_smul, coboundaryComul_tmul]
    simp only [twoDimMulC_apply, mul_zero, add_zero, mul_one, hz, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, zero_sub, smul_neg]

/-- Over any field `K` with `(2 : K) ≠ 0`,
`coboundaryComul (twoDimMulC K) (e₁ ⊗ e₁) e₂ ≠ e₁ ⊗ e₁`. -/
theorem coboundaryComul_twoDimMulC_fst_ne_paper {K : Type*} [Field K] (hchar : (2 : K) ≠ 0) :
    coboundaryComul (twoDimMulC K) (((1, 0) : K × K) ⊗ₜ[K] (1, 0)) (0, 1) ≠
      ((1, 0) : K × K) ⊗ₜ[K] (1, 0) := by
  have hEq := (coboundaryComul_twoDimMulC_fst (1 : K)).2
  simp only [one_smul] at hEq
  intro hContra
  rw [hEq] at hContra
  have hPair := congrArg (TensorProduct.dualDistrib K (K × K) (K × K)
    (LinearMap.fst K K K ⊗ₜ[K] LinearMap.fst K K K)) hContra
  simp only [map_neg, TensorProduct.dualDistrib_apply, LinearMap.fst_apply, mul_one] at hPair
  apply hchar
  rw [← one_add_one_eq_two]
  exact eq_neg_iff_add_eq_zero.mp hPair.symm

/-- Exact coboundary comultiplication for `r = λ e₂ ⊗ e₂` on `twoDimMulC K`:
`Δ_r(e₁) = λ (e₁ ⊗ e₂ + e₂ ⊗ e₁)` and `Δ_r(e₂) = λ e₂ ⊗ e₂`. -/
theorem coboundaryComul_twoDimMulC_snd {K : Type*} [CommRing K] (lam : K) :
    coboundaryComul (twoDimMulC K) (lam • (((0, 1) : K × K) ⊗ₜ[K] (0, 1))) (1, 0) =
        lam • (((1, 0) : K × K) ⊗ₜ[K] (0, 1) + ((0, 1) : K × K) ⊗ₜ[K] (1, 0)) ∧
      coboundaryComul (twoDimMulC K) (lam • (((0, 1) : K × K) ⊗ₜ[K] (0, 1))) (0, 1) =
        lam • (((0, 1) : K × K) ⊗ₜ[K] (0, 1)) := by
  have hz : ((0 : K), (0 : K)) = 0 := rfl
  refine ⟨?_, ?_⟩
  · rw [coboundaryComul_smul, coboundaryComul_tmul]
    simp only [twoDimMulC_apply, mul_zero, mul_one, hz, TensorProduct.tmul_zero, sub_zero]
  · rw [coboundaryComul_smul, coboundaryComul_tmul]
    simp only [twoDimMulC_apply, mul_one, add_sub_cancel_right]

end ClassifC

/-! ### 5. Classification of Two-Dimensional Noncommutative Perm Algebras -/

section TwoDimClassification

/-- Over any field `K`, every two-dimensional noncommutative perm algebra `(g, mul)` is
isomorphic to `(K × K, twoDimMulA K)`. -/
theorem twoDim_noncomm_perm_iso_twoDimMulA {K g : Type*} [Field K] [AddCommGroup g] [Module K g]
    (hdim : Module.finrank K g = 2) {mul : g →ₗ[K] g →ₗ[K] g} (hmul : LinearMap.IsPermMul mul)
    (hnoncomm : ∃ x y : g, mul x y ≠ mul y x) :
    ∃ e : g ≃ₗ[K] K × K, ∀ x y : g, e (mul x y) = twoDimMulA K (e x) (e y) := by
  rcases hnoncomm with ⟨x₀, y₀, hxy₀⟩
  let c : g := mul x₀ y₀ - mul y₀ x₀
  have hc0 : c ≠ 0 := sub_ne_zero.mpr hxy₀
  have hzc : ∀ z : g, mul z c = 0 := fun z ↦ by
    simp only [c, map_sub, hmul.mul_right_comm z x₀ y₀, sub_self]
  have hcc : mul c c = 0 := hzc c
  have hRank : Module.rank K g = 2 :=
    (Module.rank_eq_ofNat_iff_finrank_eq_ofNat 2).mpr hdim
  have h2le : ((2 : ℕ) : Cardinal) ≤ Module.rank K g := by rw [hRank]; norm_num
  obtain ⟨v, hv⟩ := Module.le_rank_iff.mp h2le
  have hb_exists : ∃ b : g, ∀ t : K, t • c ≠ b := by
    by_contra hAll
    push Not at hAll
    obtain ⟨a₀, ha₀⟩ := hAll (v 0)
    obtain ⟨a₁, ha₁⟩ := hAll (v 1)
    let f : Fin 2 → K := ![a₁, -a₀]
    have hsum : ∑ i : Fin 2, f i • v i = 0 := by
      rw [Fin.sum_univ_two]
      simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, ← ha₀, ← ha₁, smul_smul, neg_mul]
      rw [mul_comm a₁ a₀, neg_smul, add_neg_cancel]
    have hf := (Fintype.linearIndependent_iff.mp hv) f hsum 0
    simp only [f, Matrix.cons_val_zero] at hf
    have h0 := (Fintype.linearIndependent_iff.mp hv) f hsum 1
    simp only [f, Matrix.cons_val_one, Matrix.cons_val_zero] at h0
    have hv0 : v 0 = 0 := by rw [← ha₀, neg_eq_zero.mp h0, zero_smul]
    exact hv.ne_zero 0 hv0
  obtain ⟨b, hb⟩ := hb_exists
  have hbc_li : LinearIndependent K ![b, c] := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    rw [Fin.sum_univ_two] at hf
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hf
    have hf0 : f 0 = 0 := by
      by_contra hnz
      apply hb (-(f 0)⁻¹ * f 1)
      calc (-(f 0)⁻¹ * f 1) • c
          = (f 0)⁻¹ • (-(f 1 • c)) := by rw [neg_mul, neg_smul, smul_neg, mul_smul]
        _ = (f 0)⁻¹ • (f 0 • b) := by rw [← eq_neg_of_add_eq_zero_left hf]
        _ = b := by rw [smul_smul, inv_mul_cancel₀ hnz, one_smul]
    have hf1 : f 1 = 0 := by
      rw [hf0, zero_smul, zero_add] at hf
      exact (smul_eq_zero.mp hf).resolve_right hc0
    intro i
    fin_cases i <;> assumption
  have hbc_span : ∀ z : g, ∃ x₁ x₂ : K, x₁ • b + x₂ • c = z := by
    intro z
    by_contra hNo
    push Not at hNo
    have h3 : LinearIndependent K ![b, c, z] := by
      rw [Fintype.linearIndependent_iff]
      intro f hf
      rw [Fin.sum_univ_three] at hf
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hf
      have hf2 : f 2 = 0 := by
        by_contra hnz
        apply hNo (-(f 2)⁻¹ * f 0) (-(f 2)⁻¹ * f 1)
        have hlin : f 0 • b + f 1 • c = -(f 2 • z) := eq_neg_of_add_eq_zero_left hf
        calc (-(f 2)⁻¹ * f 0) • b + (-(f 2)⁻¹ * f 1) • c
            = (f 2)⁻¹ • (-(f 0 • b + f 1 • c)) := by
                simp only [neg_mul, neg_smul, mul_smul, smul_neg, smul_add, neg_add]
          _ = (f 2)⁻¹ • (f 2 • z) := by rw [hlin, neg_neg]
          _ = z := by rw [smul_smul, inv_mul_cancel₀ hnz, one_smul]
      rw [hf2, zero_smul, add_zero] at hf
      have hf01 := (Fintype.linearIndependent_iff.mp hbc_li) ![f 0, f 1] (by
        rw [Fin.sum_univ_two]
        simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using hf)
      intro i
      fin_cases i
      · exact hf01 0
      · exact hf01 1
      · exact hf2
    have hLe3 : ((3 : ℕ) : Cardinal) ≤ Module.rank K g :=
      Module.le_rank_iff.mpr ⟨![b, c, z], h3⟩
    rw [hRank] at hLe3
    norm_num at hLe3
  have hbc_unique : ∀ {x₁ x₂ y₁ y₂ : K},
      x₁ • b + x₂ • c = y₁ • b + y₂ • c → x₁ = y₁ ∧ x₂ = y₂ := by
    intro x₁ x₂ y₁ y₂ hEq
    have hsub : (x₁ - y₁) • b + (x₂ - y₂) • c = 0 := by
      simp only [sub_smul]
      rw [sub_add_sub_comm, hEq, sub_self]
    have h0 := (Fintype.linearIndependent_iff.mp hbc_li) ![x₁ - y₁, x₂ - y₂] (by
      rw [Fin.sum_univ_two]
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using hsub)
    exact ⟨sub_eq_zero.mp (h0 0), sub_eq_zero.mp (h0 1)⟩
  obtain ⟨α, δ, hcb_eq⟩ := hbc_span (mul c b)
  have hα0 : α = 0 := by
    have hccb : mul c (mul c b) = 0 := by
      rw [← hmul.mul_assoc, hcc, map_zero, LinearMap.zero_apply]
    have hcalc : (α * α) • b + (α * δ) • c = (0 : K) • b + (0 : K) • c := by
      calc (α * α) • b + (α * δ) • c
          = α • (α • b + δ • c) := by simp only [smul_add, smul_smul]
        _ = α • mul c b + δ • mul c c := by rw [← hcb_eq, hcc, smul_zero, add_zero]
        _ = mul c (α • b + δ • c) := by simp only [map_add, map_smul]
        _ = mul c (mul c b) := by rw [hcb_eq]
        _ = (0 : K) • b + (0 : K) • c := by rw [hccb, zero_smul, zero_smul, add_zero]
    have hα2 : α * α = 0 := (hbc_unique hcalc).1
    exact mul_self_eq_zero.mp hα2
  have hcb : mul c b = δ • c := by rw [← hcb_eq, hα0, zero_smul, zero_add]
  have hδ0 : δ ≠ 0 := by
    intro hδz
    have hcb0 : mul c b = 0 := by rw [hcb, hδz, zero_smul]
    apply hxy₀
    obtain ⟨x₁, x₂, hx⟩ := hbc_span x₀
    obtain ⟨y₁, y₂, hy⟩ := hbc_span y₀
    rw [← hx, ← hy]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hzc b, hcc, hcb0,
      smul_zero, add_zero, smul_smul]
    rw [mul_comm x₁ y₁]
  obtain ⟨γ, β, hbb_eq⟩ := hbc_span (mul b b)
  have hγδ : γ = δ := by
    have hass : mul (mul c b) b = mul c (mul b b) := hmul.mul_assoc c b b
    rw [hcb, ← hbb_eq] at hass
    simp only [map_add, map_smul, LinearMap.smul_apply, hcb, hcc,
      smul_zero, add_zero, smul_smul] at hass
    have hcEq : (δ * δ - γ * δ) • c = 0 := by
      rw [sub_smul, hass, sub_self]
    have hsub0 : δ * δ - γ * δ = 0 := (smul_eq_zero.mp hcEq).resolve_right hc0
    exact mul_right_cancel₀ hδ0 (sub_eq_zero.mp hsub0).symm
  have hbb_mid : mul b b = δ • b + β • c := by rw [← hbb_eq, hγδ]
  have hβ0 : β = 0 := by
    have hass : mul (mul b b) b = mul b (mul b b) := hmul.mul_assoc b b b
    rw [hbb_mid] at hass
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hbb_mid, hcb,
      hzc b, smul_zero, add_zero, smul_add, smul_smul] at hass
    have hsub : (β * δ) • c = 0 := by
      have h1 : (δ * δ) • b + (δ * β + β * δ) • c = (δ * δ) • b + (δ * β) • c := by
        rw [add_assoc, ← add_smul] at hass
        exact hass
      have h2 := (hbc_unique h1).2
      rw [← sub_eq_zero, add_sub_cancel_left] at h2
      rw [h2, zero_smul]
    exact (mul_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hc0)).resolve_right hδ0
  have hbb : mul b b = δ • b := by rw [hbb_mid, hβ0, zero_smul, add_zero]
  let e₁ : g := δ⁻¹ • b
  have he11 : mul e₁ e₁ = e₁ := by
    simp only [e₁, map_smul, LinearMap.smul_apply, hbb, smul_smul]
    rw [inv_mul_cancel₀ hδ0, mul_one]
  have he12 : mul e₁ c = 0 := hzc e₁
  have he21 : mul c e₁ = c := by
    simp only [e₁, map_smul, hcb, smul_smul, inv_mul_cancel₀ hδ0, one_smul]
  let inv : (K × K) →ₗ[K] g :=
    { toFun := fun p ↦ p.1 • e₁ + p.2 • c
      map_add' := fun p q ↦ by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
      map_smul' := fun t p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_add, smul_smul,
          RingHom.id_apply] }
  have hBij : Function.Bijective inv := by
    refine ⟨fun p q hpq ↦ ?_, fun z ↦ ?_⟩
    · have hpq' : (p.1 * δ⁻¹) • b + p.2 • c = (q.1 * δ⁻¹) • b + q.2 • c := by
        simpa only [inv, e₁, LinearMap.coe_mk, AddHom.coe_mk, smul_smul] using hpq
      obtain ⟨h1, h2⟩ := hbc_unique hpq'
      exact Prod.ext (mul_right_cancel₀ (inv_ne_zero hδ0) h1) h2
    · obtain ⟨x₁, x₂, hx⟩ := hbc_span z
      refine ⟨(x₁ * δ, x₂), ?_⟩
      simp only [inv, e₁, LinearMap.coe_mk, AddHom.coe_mk, smul_smul]
      rw [mul_assoc, mul_inv_cancel₀ hδ0, mul_one, hx]
  let eIso : g ≃ₗ[K] K × K := (LinearEquiv.ofBijective inv hBij).symm
  refine ⟨eIso, fun x y ↦ ?_⟩
  have hx : (eIso x).1 • e₁ + (eIso x).2 • c = x :=
    (LinearEquiv.ofBijective inv hBij).apply_symm_apply x
  have hy : (eIso y).1 • e₁ + (eIso y).2 • c = y :=
    (LinearEquiv.ofBijective inv hBij).apply_symm_apply y
  have hmul_xy : mul x y = inv (twoDimMulA K (eIso x) (eIso y)) := by
    conv_lhs => rw [← hx, ← hy]
    simp only [inv, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, he11, he12, he21, hcc, smul_zero, add_zero, twoDimMulA_apply]
    rw [smul_add, smul_smul (eIso y).1 (eIso x).1 e₁, smul_smul (eIso y).1 (eIso x).2 c,
      mul_comm (eIso y).1 (eIso x).1, mul_comm (eIso y).1 (eIso x).2]
  rw [hmul_xy]
  exact (LinearEquiv.ofBijective inv hBij).symm_apply_apply _

end TwoDimClassification

/-! ### 6. Remark on the Missing Sign in Hou's Example -/

section Remark

/-- For `twoDimMulA K` and `r = e₂ ⊗ e₂` (`λ = 0, ν = 1, κ = 0`), the coboundary comultiplication
satisfies `Δ_r(e₁) = -e₂ ⊗ e₂` and `Δ_r(e₂) = 0`. -/
theorem remark_hou_sign (K : Type*) [CommRing K] :
    let r : (K × K) ⊗[K] (K × K) := ((0, 1) : K × K) ⊗ₜ[K] (0, 1)
    coboundaryComul (twoDimMulA K) r (1, 0) = -(((0, 1) : K × K) ⊗ₜ[K] (0, 1)) ∧
      coboundaryComul (twoDimMulA K) r (0, 1) = 0 := by
  intro r
  have hr : r = twoDimSymmTensor (0 : K) 0 1 := by
    simp only [r, twoDimSymmTensor_def, zero_smul, one_smul, zero_add]
  rw [hr]
  simpa only [zero_smul, one_smul, zero_sub, mul_zero, add_zero] using
    coboundaryComul_twoDimMulA_twoDimSymmTensor (0 : K) 0 1

/-- Over any field `K` with `(2 : K) ≠ 0`, `coboundaryComul (twoDimMulA K) (e₂ ⊗ e₂) e₁ ≠ e₂ ⊗ e₂`.
-/
theorem remark_hou_sign_ne (K : Type*) [Field K] (hchar : (2 : K) ≠ 0) :
    coboundaryComul (twoDimMulA K) (((0, 1) : K × K) ⊗ₜ[K] (0, 1)) (1, 0) ≠
      ((0, 1) : K × K) ⊗ₜ[K] (0, 1) := by
  rw [(remark_hou_sign K).1]
  intro hContra
  have hPair := congrArg (TensorProduct.dualDistrib K (K × K) (K × K)
    (LinearMap.snd K K K ⊗ₜ[K] LinearMap.snd K K K)) hContra
  simp only [map_neg, TensorProduct.dualDistrib_apply, LinearMap.snd_apply, mul_one] at hPair
  apply hchar
  rw [← one_add_one_eq_two]
  exact eq_neg_iff_add_eq_zero.mp hPair.symm

end Remark

end Papers.arxiv_2410_07496

end
