module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Deng, Zhen-hua Jiang, Omar K. Matar,
   Chao Yan, "On the convection boundedness of numerical schemes across discontinuities",
   arXiv:2411.06152, https://arxiv.org/abs/2411.06152v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06152.Criterion
public import PaperLib.NumericalAnalysis.FiniteVolume.TENO
public import Mathlib.Algebra.Polynomial.Eval.Degree

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Fifth-Order WENO Definitions, Polynomial Exactness, and Smoothness Indicators

Definitions, polynomial exactness, finite-stencil locality, and constant consistency for fifth-order
WENO schemes (`WENOJS5` and `WENOZ5`) in Section 3.2 of Xi Deng, Zhen-hua Jiang, Omar K. Matar, and
Chao Yan, *"On the convection boundedness of numerical schemes across discontinuities"*
(`arXiv:2411.06152v1`):

1. **Fifth-order WENO candidate reconstructions, ideal weights, and smoothness indicators**:
   three-point stencil reconstructions `weno5StencilRecon`, optimal linear weights
   `weno5IdealWeights` summing to `1` (`sum_weno5IdealWeights`, `weno5IdealWeights_pos`),
   exactness on polynomials of degree at most `4` (`weno5_linear_exact_monomial`,
   `weno5_linear_exact_poly`, `weno5_linear_exact_poly_cellAverageInt`), and Jiang–Shu smoothness
   indicators `weno5Smoothness` with nonnegativity and constant annihilation.
2. **WENOJS5 and WENOZ5 nonlinear weights and reconstructions**:
   `wenoJS5Weights`, `wenoJS5Recon`, `wenoZ5Tau`, `wenoZ5RawWeight`, `wenoZ5Weights`, and
   `wenoZ5Recon`, together with five-point finite-stencil locality (`hasFiniteStencil_wenoJS5Recon`,
   `hasFiniteStencil_wenoZ5Recon`) and constant consistency for `0 < ε`
   (`isConstantConsistent_wenoJS5Recon`, `isConstantConsistent_wenoZ5Recon`).

## Main declarations

- `Papers.arxiv_2411_06152`: `weno5StencilRecon`, `weno5StencilRecon_def`,
  `weno5StencilRecon_zero`, `weno5StencilRecon_one`, `weno5StencilRecon_two`,
  `weno5StencilRecon_const`, `weno5StencilRecon_affine`, `weno5IdealWeights`,
  `weno5IdealWeights_def`, `weno5IdealWeights_zero`, `weno5IdealWeights_one`,
  `weno5IdealWeights_two`, `sum_weno5IdealWeights`, `weno5IdealWeights_pos`,
  `weno5IdealWeights_nonneg`, `weno5_linear_exact_monomial`, `weno5_linear_exact_poly`,
  `weno5_linear_exact_poly_cellAverageInt`, `weno5Smoothness`, `weno5Smoothness_def`,
  `weno5Smoothness_zero`, `weno5Smoothness_one`, `weno5Smoothness_two`, `weno5Smoothness_nonneg`,
  `weno5Smoothness_const`, `weno5Smoothness_affine`, `wenoJS5Weights`, `wenoJS5Weights_def`,
  `wenoJS5Recon`, `wenoJS5Recon_def`, `wenoZ5Tau`, `wenoZ5Tau_def`, `wenoZ5RawWeight`,
  `wenoZ5RawWeight_def`, `wenoZ5Weights`, `wenoZ5Weights_def`, `wenoZ5Recon`, `wenoZ5Recon_def`,
  `hasFiniteStencil_wenoJS5Recon`, `hasFiniteStencil_wenoZ5Recon`,
  `isConstantConsistent_wenoJS5Recon`, `isConstantConsistent_wenoZ5Recon`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.06152v1`), Section 3.2:
- Fifth-order WENO candidate stencil reconstructions and smoothness indicators:
  `weno5StencilRecon`, `weno5IdealWeights`, `sum_weno5IdealWeights`, `weno5IdealWeights_pos`,
  `weno5_linear_exact_monomial`, `weno5_linear_exact_poly`, `weno5Smoothness`,
  `weno5Smoothness_nonneg`, `weno5Smoothness_const`.
- WENOJS5 and WENOZ5 weights and reconstructions: `wenoJS5Weights`, `wenoJS5Recon`, `wenoZ5Tau`,
  `wenoZ5RawWeight`, `wenoZ5Weights`, `wenoZ5Recon`, `hasFiniteStencil_wenoJS5Recon`,
  `hasFiniteStencil_wenoZ5Recon`, `isConstantConsistent_wenoJS5Recon`,
  `isConstantConsistent_wenoZ5Recon`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_06152

open NumericalAnalysis.FiniteVolume

/-! ### 1. Fifth-Order WENO Stencil Reconstructions & Smoothness Indicators -/

section FifthOrderWENO

/-- Candidate three-point stencil reconstructions at right cell interface $i + 1/2$ for fifth-order
WENO schemes. -/
@[expose] noncomputable def weno5StencilRecon (φ : ℤ → ℝ) (i : ℤ) : Fin 3 → ℝ :=
  ![(1 / 3 : ℝ) * φ (i - 2) - (7 / 6 : ℝ) * φ (i - 1) + (11 / 6 : ℝ) * φ i,
    -(1 / 6 : ℝ) * φ (i - 1) + (5 / 6 : ℝ) * φ i + (1 / 3 : ℝ) * φ (i + 1),
    (1 / 3 : ℝ) * φ i + (5 / 6 : ℝ) * φ (i + 1) - (1 / 6 : ℝ) * φ (i + 2)]

theorem weno5StencilRecon_def (φ : ℤ → ℝ) (i : ℤ) :
    weno5StencilRecon φ i =
      ![(1 / 3 : ℝ) * φ (i - 2) - (7 / 6 : ℝ) * φ (i - 1) + (11 / 6 : ℝ) * φ i,
        -(1 / 6 : ℝ) * φ (i - 1) + (5 / 6 : ℝ) * φ i + (1 / 3 : ℝ) * φ (i + 1),
        (1 / 3 : ℝ) * φ i + (5 / 6 : ℝ) * φ (i + 1) - (1 / 6 : ℝ) * φ (i + 2)] := rfl

@[simp, grind =]
theorem weno5StencilRecon_zero (φ : ℤ → ℝ) (i : ℤ) :
    weno5StencilRecon φ i 0 =
      (1 / 3 : ℝ) * φ (i - 2) - (7 / 6 : ℝ) * φ (i - 1) + (11 / 6 : ℝ) * φ i := rfl

@[simp, grind =]
theorem weno5StencilRecon_one (φ : ℤ → ℝ) (i : ℤ) :
    weno5StencilRecon φ i 1 =
      -(1 / 6 : ℝ) * φ (i - 1) + (5 / 6 : ℝ) * φ i + (1 / 3 : ℝ) * φ (i + 1) := rfl

@[simp, grind =]
theorem weno5StencilRecon_two (φ : ℤ → ℝ) (i : ℤ) :
    weno5StencilRecon φ i 2 =
      (1 / 3 : ℝ) * φ i + (5 / 6 : ℝ) * φ (i + 1) - (1 / 6 : ℝ) * φ (i + 2) := rfl

private lemma fin3_eq (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  rcases k with ⟨_ | _ | _ | k, hk⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

/-- Each candidate three-point stencil reconstruction reproduces constant cell averages. -/
theorem weno5StencilRecon_const (v : ℝ) (i : ℤ) (k : Fin 3) :
    weno5StencilRecon (fun _ ↦ v) i k = v := by
  rcases fin3_eq k with rfl | rfl | rfl <;>
    simp only [weno5StencilRecon_zero, weno5StencilRecon_one, weno5StencilRecon_two] <;> ring

/-- Affine equivariance of each candidate three-point stencil reconstruction. -/
theorem weno5StencilRecon_affine (a b : ℝ) (φ : ℤ → ℝ) (i : ℤ) (k : Fin 3) :
    weno5StencilRecon (fun j ↦ a * φ j + b) i k = a * weno5StencilRecon φ i k + b := by
  rcases fin3_eq k with rfl | rfl | rfl <;>
    simp only [weno5StencilRecon_zero, weno5StencilRecon_one, weno5StencilRecon_two] <;> ring

private lemma weno5StencilRecon_finset_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (f : ι → ℤ → ℝ) (i : ℤ) (k : Fin 3) :
    weno5StencilRecon (fun j ↦ ∑ m ∈ s, c m * f m j) i k =
      ∑ m ∈ s, c m * weno5StencilRecon (f m) i k := by
  rcases fin3_eq k with rfl | rfl | rfl <;>
    simp only [weno5StencilRecon_zero, weno5StencilRecon_one, weno5StencilRecon_two,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib] <;>
    exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- Optimal linear weights $(d_0, d_1, d_2) = (1/10, 6/10, 3/10)$ for fifth-order WENO
reconstruction. -/
@[expose] noncomputable def weno5IdealWeights : Fin 3 → ℝ := ![1 / 10, 6 / 10, 3 / 10]

theorem weno5IdealWeights_def :
    weno5IdealWeights = ![1 / 10, 6 / 10, 3 / 10] := rfl

@[simp, grind =]
theorem weno5IdealWeights_zero : weno5IdealWeights 0 = 1 / 10 := rfl

@[simp, grind =]
theorem weno5IdealWeights_one : weno5IdealWeights 1 = 6 / 10 := rfl

@[simp, grind =]
theorem weno5IdealWeights_two : weno5IdealWeights 2 = 3 / 10 := rfl

/-- The optimal fifth-order WENO linear weights sum to `1`. -/
theorem sum_weno5IdealWeights : ∑ k : Fin 3, weno5IdealWeights k = 1 := by
  simp only [Fin.sum_univ_three, weno5IdealWeights_zero, weno5IdealWeights_one,
    weno5IdealWeights_two]
  norm_num

/-- Every optimal fifth-order WENO linear weight is strictly positive. -/
theorem weno5IdealWeights_pos (k : Fin 3) : 0 < weno5IdealWeights k := by
  fin_cases k <;> norm_num

/-- Every optimal fifth-order WENO linear weight is nonnegative. -/
theorem weno5IdealWeights_nonneg (k : Fin 3) : 0 ≤ weno5IdealWeights k :=
  (weno5IdealWeights_pos k).le

/-- Fifth-order monomial exactness: the ideal-weight combination of `weno5StencilRecon` applied to
cell averages of $x^m$ over $[j - 1/2, j + 1/2]$ reproduces $(i + 1/2)^m$ identically for every
degree $m \le 4$. -/
theorem weno5_linear_exact_monomial {m : ℕ} (hm : m ≤ 4) (i : ℤ) :
    ∑ k : Fin 3, weno5IdealWeights k *
        weno5StencilRecon
          (fun j : ℤ ↦ ∫ x in ((j : ℝ) - 1 / 2)..((j : ℝ) + 1 / 2), x ^ m) i k =
      ((i : ℝ) + 1 / 2) ^ m := by
  have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases hm_cases with rfl | rfl | rfl | rfl | rfl <;>
    · simp only [Fin.sum_univ_three, weno5IdealWeights_zero, weno5IdealWeights_one,
        weno5IdealWeights_two, weno5StencilRecon_zero, weno5StencilRecon_one,
        weno5StencilRecon_two, integral_pow]
      push_cast
      ring

/-- Fifth-order polynomial exactness: the ideal-weight combination of `weno5StencilRecon` applied to
cell averages of any polynomial `P : Polynomial ℝ` of degree at most `4` over $[j - 1/2, j + 1/2]$
reproduces `P.eval ((i : ℝ) + 1 / 2)` identically. -/
theorem weno5_linear_exact_poly {P : Polynomial ℝ} (hP : P.natDegree ≤ 4) (i : ℤ) :
    ∑ k : Fin 3, weno5IdealWeights k *
        weno5StencilRecon
          (fun j : ℤ ↦ ∫ x in ((j : ℝ) - 1 / 2)..((j : ℝ) + 1 / 2), P.eval x) i k =
      P.eval ((i : ℝ) + 1 / 2) := by
  have hdeg : P.natDegree < 5 := by omega
  have havg : ∀ j : ℤ,
      (∫ x in ((j : ℝ) - 1 / 2)..((j : ℝ) + 1 / 2), P.eval x) =
        ∑ m ∈ Finset.range 5,
          P.coeff m * ∫ x in ((j : ℝ) - 1 / 2)..((j : ℝ) + 1 / 2), x ^ m := by
    intro j
    have hfun : (fun x : ℝ ↦ P.eval x) =
        fun x : ℝ ↦ ∑ m ∈ Finset.range 5, P.coeff m * x ^ m :=
      funext fun x ↦ Polynomial.eval_eq_sum_range' hdeg x
    rw [hfun, intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl fun m _ ↦ intervalIntegral.integral_const_mul _ _
    · intro m _
      exact (continuous_const.mul (continuous_pow m)).intervalIntegrable _ _
  simp_rw [havg, weno5StencilRecon_finset_sum, Finset.mul_sum]
  rw [Finset.sum_comm, Polynomial.eval_eq_sum_range' hdeg]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmul :
      (∑ x : Fin 3, weno5IdealWeights x *
        (P.coeff m *
          weno5StencilRecon (fun j : ℤ ↦ ∫ x in ((j : ℝ) - 1 / 2)..((j : ℝ) + 1 / 2), x ^ m)
            i x)) =
      P.coeff m * ∑ x : Fin 3, weno5IdealWeights x *
        weno5StencilRecon (fun j : ℤ ↦ ∫ x in ((j : ℝ) - 1 / 2)..((j : ℝ) + 1 / 2), x ^ m)
          i x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hmul, weno5_linear_exact_monomial (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]

/-- Fifth-order polynomial exactness on arbitrary uniform finite-volume grids of nonzero cell width
`h`: the ideal-weight combination of `weno5StencilRecon` applied to `cellAverageInt h P.eval`
reconstructs `P.eval (cellRightEdge h i)` identically whenever `P.natDegree ≤ 4`. -/
theorem weno5_linear_exact_poly_cellAverageInt {h : ℝ} (hh : h ≠ 0)
    {P : Polynomial ℝ} (hP : P.natDegree ≤ 4) (i : ℤ) :
    ∑ k : Fin 3, weno5IdealWeights k *
        weno5StencilRecon (cellAverageInt h (fun x ↦ P.eval x)) i k =
      P.eval (cellRightEdge h i) := by
  let Q : Polynomial ℝ := P.comp (Polynomial.C h * Polynomial.X)
  have hQdeg : Q.natDegree ≤ 4 := by
    refine le_trans Polynomial.natDegree_comp_le ?_
    have hlin : (Polynomial.C h * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_mul_le).trans (by simp)
    nlinarith
  have havg : cellAverageInt h (fun x ↦ P.eval x) =
      fun j : ℤ ↦ ∫ y in ((j : ℝ) - 1 / 2)..((j : ℝ) + 1 / 2), Q.eval y := by
    ext j
    rw [cellAverageInt_def, cellLeftEdge_def, cellRightEdge_def, smul_eq_mul]
    have hcomp :
        (∫ x in (((j : ℝ) - 1 / 2) * h)..(((j : ℝ) + 1 / 2) * h), P.eval x) =
          h * ∫ y in ((j : ℝ) - 1 / 2)..((j : ℝ) + 1 / 2), P.eval (y * h) := by
      rw [intervalIntegral.integral_comp_mul_right (fun x ↦ P.eval x) hh, smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hh, one_mul]
    rw [hcomp, ← mul_assoc, inv_mul_cancel₀ hh, one_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    simp only [Q, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, mul_comm]
  rw [havg, weno5_linear_exact_poly hQdeg i]
  dsimp only [Q]
  rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    cellRightEdge_def, mul_comm]

/-- Jiang–Shu local smoothness indicators $(IS_0, IS_1, IS_2)$ for the three five-point WENO
candidate stencils around cell `i`. -/
@[expose] noncomputable def weno5Smoothness (φ : ℤ → ℝ) (i : ℤ) : Fin 3 → ℝ :=
  ![(13 / 12 : ℝ) * (φ (i - 2) - 2 * φ (i - 1) + φ i) ^ 2 +
      (1 / 4 : ℝ) * (φ (i - 2) - 4 * φ (i - 1) + 3 * φ i) ^ 2,
    (13 / 12 : ℝ) * (φ (i - 1) - 2 * φ i + φ (i + 1)) ^ 2 +
      (1 / 4 : ℝ) * (φ (i - 1) - φ (i + 1)) ^ 2,
    (13 / 12 : ℝ) * (φ i - 2 * φ (i + 1) + φ (i + 2)) ^ 2 +
      (1 / 4 : ℝ) * (3 * φ i - 4 * φ (i + 1) + φ (i + 2)) ^ 2]

theorem weno5Smoothness_def (φ : ℤ → ℝ) (i : ℤ) :
    weno5Smoothness φ i =
      ![(13 / 12 : ℝ) * (φ (i - 2) - 2 * φ (i - 1) + φ i) ^ 2 +
          (1 / 4 : ℝ) * (φ (i - 2) - 4 * φ (i - 1) + 3 * φ i) ^ 2,
        (13 / 12 : ℝ) * (φ (i - 1) - 2 * φ i + φ (i + 1)) ^ 2 +
          (1 / 4 : ℝ) * (φ (i - 1) - φ (i + 1)) ^ 2,
        (13 / 12 : ℝ) * (φ i - 2 * φ (i + 1) + φ (i + 2)) ^ 2 +
          (1 / 4 : ℝ) * (3 * φ i - 4 * φ (i + 1) + φ (i + 2)) ^ 2] := rfl

@[simp, grind =]
theorem weno5Smoothness_zero (φ : ℤ → ℝ) (i : ℤ) :
    weno5Smoothness φ i 0 =
      (13 / 12 : ℝ) * (φ (i - 2) - 2 * φ (i - 1) + φ i) ^ 2 +
        (1 / 4 : ℝ) * (φ (i - 2) - 4 * φ (i - 1) + 3 * φ i) ^ 2 := rfl

@[simp, grind =]
theorem weno5Smoothness_one (φ : ℤ → ℝ) (i : ℤ) :
    weno5Smoothness φ i 1 =
      (13 / 12 : ℝ) * (φ (i - 1) - 2 * φ i + φ (i + 1)) ^ 2 +
        (1 / 4 : ℝ) * (φ (i - 1) - φ (i + 1)) ^ 2 := rfl

@[simp, grind =]
theorem weno5Smoothness_two (φ : ℤ → ℝ) (i : ℤ) :
    weno5Smoothness φ i 2 =
      (13 / 12 : ℝ) * (φ i - 2 * φ (i + 1) + φ (i + 2)) ^ 2 +
        (1 / 4 : ℝ) * (3 * φ i - 4 * φ (i + 1) + φ (i + 2)) ^ 2 := rfl

/-- Every fifth-order WENO smoothness indicator is nonnegative. -/
theorem weno5Smoothness_nonneg (φ : ℤ → ℝ) (i : ℤ) (k : Fin 3) :
    0 ≤ weno5Smoothness φ i k := by
  rcases fin3_eq k with rfl | rfl | rfl <;>
    simp only [weno5Smoothness_zero, weno5Smoothness_one, weno5Smoothness_two] <;> positivity

/-- All three fifth-order WENO smoothness indicators vanish on any spatially constant profile. -/
theorem weno5Smoothness_const (v : ℝ) (i : ℤ) (k : Fin 3) :
    weno5Smoothness (fun _ ↦ v) i k = 0 := by
  rcases fin3_eq k with rfl | rfl | rfl <;>
    simp only [weno5Smoothness_zero, weno5Smoothness_one, weno5Smoothness_two] <;> ring

/-- Quadratic homogeneity and shift invariance of `weno5Smoothness` under affine
transformations. -/
theorem weno5Smoothness_affine (a b : ℝ) (φ : ℤ → ℝ) (i : ℤ) (k : Fin 3) :
    weno5Smoothness (fun j ↦ a * φ j + b) i k = a ^ 2 * weno5Smoothness φ i k := by
  rcases fin3_eq k with rfl | rfl | rfl <;>
    simp only [weno5Smoothness_zero, weno5Smoothness_one, weno5Smoothness_two] <;> ring

end FifthOrderWENO

/-! ### 2. WENOJS5 and WENOZ5 Weights and Reconstructions -/

section WENOJS5AndZ5

/-- Normalized Jiang–Shu fifth-order WENO weights (`WENOJS5`) with regularization parameter `ε`. -/
@[expose] noncomputable def wenoJS5Weights (ε : ℝ) (φ : ℤ → ℝ) (i : ℤ) : Fin 3 → ℝ :=
  fun k ↦ wenoJSWeight 2 ε weno5IdealWeights (weno5Smoothness φ i) k

theorem wenoJS5Weights_def (ε : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    wenoJS5Weights ε φ i =
      fun k ↦ wenoJSWeight 2 ε weno5IdealWeights (weno5Smoothness φ i) k := rfl

/-- Fifth-order Jiang–Shu WENO interface reconstruction (`WENOJS5`) at cell interface
$i + 1/2$. -/
@[expose] noncomputable def wenoJS5Recon (ε : ℝ) (φ : ℤ → ℝ) (i : ℤ) : ℝ :=
  ∑ k : Fin 3, wenoJS5Weights ε φ i k * weno5StencilRecon φ i k

theorem wenoJS5Recon_def (ε : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    wenoJS5Recon ε φ i = ∑ k : Fin 3, wenoJS5Weights ε φ i k * weno5StencilRecon φ i k := rfl

/-- Global fifth-order WENO-Z smoothness difference indicator $\tau_5 = |IS_0 - IS_2|$. -/
@[expose] noncomputable def wenoZ5Tau (φ : ℤ → ℝ) (i : ℤ) : ℝ :=
  |weno5Smoothness φ i 0 - weno5Smoothness φ i 2|

theorem wenoZ5Tau_def (φ : ℤ → ℝ) (i : ℤ) :
    wenoZ5Tau φ i = |weno5Smoothness φ i 0 - weno5Smoothness φ i 2| := rfl

/-- Unnormalized WENO-Z nonlinear weight
$\alpha_k = d_k (1 + (\tau_5 / (IS_k + \varepsilon))^2)$. -/
@[expose] noncomputable def wenoZ5RawWeight (ε : ℝ) (φ : ℤ → ℝ) (i : ℤ) (k : Fin 3) : ℝ :=
  weno5IdealWeights k * (1 + (wenoZ5Tau φ i / (weno5Smoothness φ i k + ε)) ^ 2)

theorem wenoZ5RawWeight_def (ε : ℝ) (φ : ℤ → ℝ) (i : ℤ) (k : Fin 3) :
    wenoZ5RawWeight ε φ i k =
      weno5IdealWeights k * (1 + (wenoZ5Tau φ i / (weno5Smoothness φ i k + ε)) ^ 2) := rfl

/-- Normalized WENO-Z nonlinear weights (`WENOZ5`). -/
@[expose] noncomputable def wenoZ5Weights (ε : ℝ) (φ : ℤ → ℝ) (i : ℤ) (k : Fin 3) : ℝ :=
  wenoZ5RawWeight ε φ i k / ∑ l : Fin 3, wenoZ5RawWeight ε φ i l

theorem wenoZ5Weights_def (ε : ℝ) (φ : ℤ → ℝ) (i : ℤ) (k : Fin 3) :
    wenoZ5Weights ε φ i k =
      wenoZ5RawWeight ε φ i k / ∑ l : Fin 3, wenoZ5RawWeight ε φ i l := rfl

/-- Fifth-order WENO-Z interface reconstruction (`WENOZ5`) at cell interface $i + 1/2$. -/
@[expose] noncomputable def wenoZ5Recon (ε : ℝ) (φ : ℤ → ℝ) (i : ℤ) : ℝ :=
  ∑ k : Fin 3, wenoZ5Weights ε φ i k * weno5StencilRecon φ i k

theorem wenoZ5Recon_def (ε : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    wenoZ5Recon ε φ i = ∑ k : Fin 3, wenoZ5Weights ε φ i k * weno5StencilRecon φ i k := rfl

private lemma weno5StencilRecon_eq_of_Icc {φ ψ : ℤ → ℝ} {j : ℤ}
    (h : ∀ k ∈ Finset.Icc (-2 : ℤ) 2, φ (j + k) = ψ (j + k)) :
    weno5StencilRecon φ j = weno5StencilRecon ψ j := by
  have hm2 : φ (j - 2) = ψ (j - 2) := by rw [sub_eq_add_neg]; exact h (-2) (by decide)
  have hm1 : φ (j - 1) = ψ (j - 1) := by rw [sub_eq_add_neg]; exact h (-1) (by decide)
  have h0 : φ j = ψ j := by rw [← add_zero j]; exact h 0 (by decide)
  have hp1 : φ (j + 1) = ψ (j + 1) := h 1 (by decide)
  have hp2 : φ (j + 2) = ψ (j + 2) := h 2 (by decide)
  ext k
  rcases fin3_eq k with rfl | rfl | rfl
  · rw [weno5StencilRecon_zero, weno5StencilRecon_zero, hm2, hm1, h0]
  · rw [weno5StencilRecon_one, weno5StencilRecon_one, hm1, h0, hp1]
  · rw [weno5StencilRecon_two, weno5StencilRecon_two, h0, hp1, hp2]

private lemma weno5Smoothness_eq_of_Icc {φ ψ : ℤ → ℝ} {j : ℤ}
    (h : ∀ k ∈ Finset.Icc (-2 : ℤ) 2, φ (j + k) = ψ (j + k)) :
    weno5Smoothness φ j = weno5Smoothness ψ j := by
  have hm2 : φ (j - 2) = ψ (j - 2) := by rw [sub_eq_add_neg]; exact h (-2) (by decide)
  have hm1 : φ (j - 1) = ψ (j - 1) := by rw [sub_eq_add_neg]; exact h (-1) (by decide)
  have h0 : φ j = ψ j := by rw [← add_zero j]; exact h 0 (by decide)
  have hp1 : φ (j + 1) = ψ (j + 1) := h 1 (by decide)
  have hp2 : φ (j + 2) = ψ (j + 2) := h 2 (by decide)
  ext k
  rcases fin3_eq k with rfl | rfl | rfl
  · rw [weno5Smoothness_zero, weno5Smoothness_zero, hm2, hm1, h0]
  · rw [weno5Smoothness_one, weno5Smoothness_one, hm1, h0, hp1]
  · rw [weno5Smoothness_two, weno5Smoothness_two, h0, hp1, hp2]

/-- `wenoJS5Recon ε` uses the symmetric five-cell stencil `Finset.Icc (-2 : ℤ) 2`. -/
theorem hasFiniteStencil_wenoJS5Recon (ε : ℝ) :
    HasFiniteStencil (Finset.Icc (-2 : ℤ) 2) (wenoJS5Recon ε) := by
  rw [hasFiniteStencil_iff]
  intro φ ψ j h
  rw [wenoJS5Recon_def, wenoJS5Recon_def, wenoJS5Weights_def, wenoJS5Weights_def,
    weno5StencilRecon_eq_of_Icc h, weno5Smoothness_eq_of_Icc h]

/-- `wenoZ5Recon ε` uses the symmetric five-cell stencil `Finset.Icc (-2 : ℤ) 2`. -/
theorem hasFiniteStencil_wenoZ5Recon (ε : ℝ) :
    HasFiniteStencil (Finset.Icc (-2 : ℤ) 2) (wenoZ5Recon ε) := by
  rw [hasFiniteStencil_iff]
  intro φ ψ j h
  have hS : weno5Smoothness φ j = weno5Smoothness ψ j := weno5Smoothness_eq_of_Icc h
  have hT : wenoZ5Tau φ j = wenoZ5Tau ψ j := by rw [wenoZ5Tau_def, wenoZ5Tau_def, hS]
  have hW : wenoZ5Weights ε φ j = wenoZ5Weights ε ψ j := by
    ext k
    simp only [wenoZ5Weights_def, wenoZ5RawWeight_def, hS, hT]
  rw [wenoZ5Recon_def, wenoZ5Recon_def, hW, weno5StencilRecon_eq_of_Icc h]

/-- `wenoJS5Recon ε` is constant-consistent whenever `0 < ε`. -/
theorem isConstantConsistent_wenoJS5Recon {ε : ℝ} (hε : 0 < ε) :
    IsConstantConsistent (wenoJS5Recon ε) := by
  rw [isConstantConsistent_iff]
  intro v j
  have hw : ∀ k : Fin 3, wenoJS5Weights ε (fun _ ↦ v) j k = weno5IdealWeights k := fun k ↦ by
    rw [wenoJS5Weights_def]
    exact wenoJSWeight_of_const_si 2 (c := 0) (by linarith) sum_weno5IdealWeights
      (weno5Smoothness_const v j) k
  rw [wenoJS5Recon_def]
  simp only [hw, weno5StencilRecon_const, ← Finset.sum_mul, sum_weno5IdealWeights, one_mul]

/-- `wenoZ5Recon ε` is constant-consistent whenever `0 < ε`. -/
theorem isConstantConsistent_wenoZ5Recon {ε : ℝ} (hε : 0 < ε) :
    IsConstantConsistent (wenoZ5Recon ε) := by
  rw [isConstantConsistent_iff]
  intro v j
  have htau : wenoZ5Tau (fun _ ↦ v) j = 0 := by
    rw [wenoZ5Tau_def, weno5Smoothness_const, weno5Smoothness_const, sub_self, abs_zero]
  have hraw : ∀ k : Fin 3, wenoZ5RawWeight ε (fun _ ↦ v) j k = weno5IdealWeights k := fun k ↦ by
    rw [wenoZ5RawWeight_def, weno5Smoothness_const, htau]
    have hε0 : (0 : ℝ) + ε ≠ 0 := by linarith
    field_simp [hε0]
    ring
  have hw : ∀ k : Fin 3, wenoZ5Weights ε (fun _ ↦ v) j k = weno5IdealWeights k := fun k ↦ by
    rw [wenoZ5Weights_def, hraw k]
    simp only [hraw, sum_weno5IdealWeights, div_one]
  rw [wenoZ5Recon_def]
  simp only [hw, weno5StencilRecon_const, ← Finset.sum_mul, sum_weno5IdealWeights, one_mul]

end WENOJS5AndZ5

end Papers.arxiv_2411_06152
