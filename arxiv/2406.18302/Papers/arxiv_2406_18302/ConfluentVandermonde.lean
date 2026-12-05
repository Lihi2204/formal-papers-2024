module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tran Duc Anh, "Rank of the derivative of
   the projection to symmetrized polydisc", arXiv:2406.18302 (v1),
   https://arxiv.org/abs/2406.18302v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18302.Defs
public import PaperLib.Analysis.Calculus.HermiteGenocchi.DividedDifference
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import PaperLib.Analysis.Calculus.HermiteGenocchi.Regularity
import PaperLib.LinearAlgebra.Determinant.VandermondeDividedDiff
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Derivative Coefficient Vectors, Divided Differences, and Confluent Vandermonde Independence

Formalizes the polynomial derivative-vector pairing, divided-difference limits, confluent
Vandermonde determinant identity, and Hermite linear independence used in Tran Duc Anh,
*Rank of the derivative of the projection to symmetrized polydisc* (`arXiv:2406.18302v1`,
Section 2.4.1, lines 187–208):

1. **Derivative coefficient vectors**:
   `derivVec n t = (-t^{n-1}, t^{n-2}, ..., (-1)^n)`, the exact identity
   `eval_polyOfVector_eq_pow_add_dotProduct : (polyOfVector w).eval t = t^n + derivVec n t ⬝ᵥ w`,
   and its `k`-th derivative with respect to `t`, `iteratedDeriv_eval_polyOfVector`.
2. **Standard Vandermonde and divided-difference limit**:
   `det_matrix_of_derivVec`, the divided-difference row identity
   `det_matrix_of_derivVec_eq_sub_mul_dividedDiff`, `tendsto_dividedDiffTwo_derivVec`
   (`v[λ₁, λ₂] → v'(λ₁)`), and the higher-order Lagrange divided-difference limits
   `tendsto_factorial_smul_dividedDiffVec_derivVec`,
   `tendsto_factorial_smul_dividedDiffVec_derivVec_complex`, and
   `tendsto_factorial_smul_dividedDiffVec_derivVec_pinned`.
3. **Confluent Vandermonde determinant and Hermite linear independence**:
   exact determinant formulas `det_confluentPowerMatrix` and `det_confluentDerivVecMatrix`
   (including line 205's single-multiplicity specialization
   `det_confluentDerivVecMatrix_single_mult`), yielding `linearIndependent_iteratedDeriv_derivVec`.

## Main declarations

* `Papers.arxiv_2406_18302.derivVec`,
  `Papers.arxiv_2406_18302.eval_polyOfVector_eq_pow_add_dotProduct`,
  `Papers.arxiv_2406_18302.iteratedDeriv_eval_polyOfVector`.
* `Papers.arxiv_2406_18302.det_matrix_of_derivVec`,
  `Papers.arxiv_2406_18302.dividedDiffTwo_derivVec`,
  `Papers.arxiv_2406_18302.tendsto_dividedDiffTwo_derivVec`,
  `Papers.arxiv_2406_18302.tendsto_factorial_smul_dividedDiffVec_derivVec`,
  `Papers.arxiv_2406_18302.tendsto_factorial_smul_dividedDiffVec_derivVec_complex`,
  `Papers.arxiv_2406_18302.tendsto_factorial_smul_dividedDiffVec_derivVec_pinned`.
* `Papers.arxiv_2406_18302.confluentDerivVecMatrix`,
  `Papers.arxiv_2406_18302.det_confluentDerivVecMatrix`,
  `Papers.arxiv_2406_18302.det_confluentDerivVecMatrix_single_mult`,
  `Papers.arxiv_2406_18302.linearIndependent_iteratedDeriv_derivVec`.

## Source correspondence

* Section 2.4.1 (`main.tex`, lines 187, 195–208):
  `derivVec`, `iteratedDeriv_eval_polyOfVector`, `det_matrix_of_derivVec`,
  `dividedDiffTwo_derivVec`, `tendsto_dividedDiffTwo_derivVec`,
  `tendsto_factorial_smul_dividedDiffVec_derivVec`,
  `tendsto_factorial_smul_dividedDiffVec_derivVec_pinned`, `det_confluentDerivVecMatrix`,
  `det_confluentDerivVecMatrix_single_mult`, `linearIndependent_iteratedDeriv_derivVec`.

## Formalization Notes

* Line 187 writes `P^{(k)}_{[\varphi(\zeta)]}(\lambda) = v^{(k)}(\lambda) \cdot \varphi(\zeta)`,
  omitting the `(t^n)^{(k)}(\lambda)` term from `t^n` in `P_{[v]}(t)`.
  `iteratedDeriv_eval_polyOfVector` states the exact identity including that term.
* Lines 203 and 205 omit the multiplicity exponent `k + 1` on `(\lambda_j - \lambda_1)` in the
  confluent Vandermonde determinant product. `det_confluentDerivVecMatrix` and
  `det_confluentDerivVecMatrix_single_mult` prove the exact formula.
-/

public section

namespace Papers.arxiv_2406_18302

open scoped Matrix ContDiff Topology BigOperators

/-! ### 1. Derivative coefficient vector `v(t)` and `P_{[w]}(t)` pairing -/

section DerivVec

/-- The coefficient vector `v(t) = (-t^{n-1}, t^{n-2}, ..., (-1)^n) ∈ ℂ^n` pairing with
`w ∈ ℂ^n` in `P_{[w]}(t) = t^n + v(t) ⬝ᵥ w`. -/
def derivVec (n : ℕ) (t : ℂ) : Fin n → ℂ :=
  fun j ↦ (-1 : ℂ) ^ (j.1 + 1) * t ^ (n - (j.1 + 1))

/-- Definitional expansion of `derivVec`. -/
theorem derivVec_def (n : ℕ) (t : ℂ) :
    derivVec n t = fun j ↦ (-1 : ℂ) ^ (j.1 + 1) * t ^ (n - (j.1 + 1)) := by rfl

/-- Coordinate evaluation of `derivVec n t` at `j : Fin n`. -/
@[simp]
theorem derivVec_apply (n : ℕ) (t : ℂ) (j : Fin n) :
    derivVec n t j = (-1 : ℂ) ^ (j.1 + 1) * t ^ (n - (j.1 + 1)) := by rfl

/-- Each coordinate of `derivVec n` is smooth (`C^ω`). -/
theorem contDiff_derivVec_apply (n : ℕ) (j : Fin n) {r : ℕ∞ω} :
    ContDiff ℂ r (fun t : ℂ ↦ derivVec n t j) := by
  exact contDiff_const.mul (contDiff_id.pow (n - (j.1 + 1)))

/-- `derivVec n : ℂ → Fin n → ℂ` is smooth (`C^ω`). -/
theorem contDiff_derivVec (n : ℕ) {r : ℕ∞ω} :
    ContDiff ℂ r (derivVec n) :=
  contDiff_pi.mpr fun j ↦ contDiff_derivVec_apply n j

/-- `derivVec n` is `ℂ`-differentiable everywhere. -/
theorem differentiable_derivVec (n : ℕ) :
    Differentiable ℂ (derivVec n) :=
  (contDiff_derivVec n (r := (1 : ℕ))).differentiable one_ne_zero

/-- Iterated derivatives of `derivVec n` commute with coordinate evaluation. -/
theorem iteratedDeriv_derivVec_apply (n k : ℕ) (t : ℂ) (j : Fin n) :
    iteratedDeriv k (derivVec n) t j = iteratedDeriv k (fun s ↦ derivVec n s j) t := by
  induction k generalizing t j with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv k (derivVec n) =
        fun s j' ↦ iteratedDeriv k (fun u ↦ derivVec n u j') s := by
      ext s j'
      exact ih s j'
    have hdiff : ∀ j' : Fin n,
        DifferentiableAt ℂ (fun s ↦ iteratedDeriv k (fun u ↦ derivVec n u j') s) t :=
      fun j' ↦ ((contDiff_derivVec_apply n j' (r := (k + 1 : ℕ))).differentiable_iteratedDeriv
        k (by exact_mod_cast Nat.lt_succ_self k)) t
    rw [hfun, (hasDerivAt_pi.mpr fun j' ↦ (hdiff j').hasDerivAt).deriv]

/-- Explicit entrywise formula for the `k`-th derivative of `derivVec n`. -/
theorem iteratedDeriv_derivVec_eq (n k : ℕ) (t : ℂ) (j : Fin n) :
    iteratedDeriv k (derivVec n) t j =
      (-1 : ℂ) ^ (j.1 + 1) * iteratedDeriv k (fun s : ℂ ↦ s ^ (n - (j.1 + 1))) t := by
  rw [iteratedDeriv_derivVec_apply]
  change iteratedDeriv k (fun s ↦ (-1 : ℂ) ^ (j.1 + 1) * s ^ (n - (j.1 + 1))) t = _
  rw [iteratedDeriv_const_mul_field]

/-- Exact formula `P_{[w]}(t) = t^n + v(t) ⬝ᵥ w`. -/
theorem eval_polyOfVector_eq_pow_add_dotProduct {n : ℕ} (w : Fin n → ℂ) (t : ℂ) :
    (polyOfVector w).eval t = t ^ n + derivVec n t ⬝ᵥ w := by
  rw [eval_polyOfVector, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [derivVec_apply]
  ring

/-- Exact `k`-th derivative formula
`P_{[w]}^{(k)}(t) = (t^n)^{(k)} + v^{(k)}(t) ⬝ᵥ w`. -/
theorem iteratedDeriv_eval_polyOfVector {n : ℕ} (w : Fin n → ℂ) (k : ℕ) (t : ℂ) :
    iteratedDeriv k (fun s ↦ (polyOfVector w).eval s) t =
      iteratedDeriv k (fun s : ℂ ↦ s ^ n) t + iteratedDeriv k (derivVec n) t ⬝ᵥ w := by
  have heq : (fun s ↦ (polyOfVector w).eval s) =
      (fun s : ℂ ↦ s ^ n) + fun s ↦ ∑ j : Fin n, derivVec n s j * w j := by
    ext s
    rw [eval_polyOfVector_eq_pow_add_dotProduct, Pi.add_apply, dotProduct]
  have hf : ContDiffAt ℂ k (fun s : ℂ ↦ s ^ n) t :=
    (contDiff_id.pow n : ContDiff ℂ k (fun s : ℂ ↦ s ^ n)).contDiffAt
  have hg : ContDiffAt ℂ k (fun s ↦ ∑ j : Fin n, derivVec n s j * w j) t :=
    (ContDiff.sum fun j _ ↦ (contDiff_derivVec_apply n j).mul contDiff_const).contDiffAt
  rw [heq, iteratedDeriv_add hf hg]
  congr 1
  rw [iteratedDeriv_fun_sum fun j _ ↦ ((contDiff_derivVec_apply n j).mul contDiff_const).contDiffAt,
    dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedDeriv_mul_const_field, iteratedDeriv_derivVec_apply]

end DerivVec

/-! ### 2. Standard Vandermonde determinant and divided-difference limits -/

section DividedDifferences

private lemma choose_two_add_mul_succ_div_two (n : ℕ) :
    n.choose 2 + n * (n + 1) / 2 = n ^ 2 := by
  rw [Nat.choose_two_right]
  have h1 : 2 ∣ n * (n - 1) := even_iff_two_dvd.mp (Nat.even_mul_pred_self n)
  have h2 : 2 ∣ n * (n + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self n)
  rcases h1 with ⟨a, ha⟩
  rcases h2 with ⟨b, hb⟩
  have hsum : 2 * (a + b) = 2 * n ^ 2 := by
    rw [mul_add, ← ha, ← hb]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring
  have hab : a + b = n ^ 2 := Nat.eq_of_mul_eq_mul_left (by decide) hsum
  rw [ha, hb, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
  exact hab

private lemma prod_neg_one_pow_succ_fin (n : ℕ) :
    ∏ j : Fin n, (-1 : ℂ) ^ (j.1 + 1) = (-1 : ℂ) ^ (n * (n + 1) / 2) := by
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k), Finset.sum_range_id]
  have h1 : 2 ∣ n * (n - 1) := even_iff_two_dvd.mp (Nat.even_mul_pred_self n)
  have h2 : 2 ∣ n * (n + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self n)
  rcases h1 with ⟨a, ha⟩
  rcases h2 with ⟨b, hb⟩
  rw [ha, hb, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
  have hsum : 2 * (a + n) = 2 * b := by
    rw [mul_add, ← ha, ← hb]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring
  exact Nat.eq_of_mul_eq_mul_left (by decide) hsum

/-- Vandermonde determinant identity for the row matrix formed by `derivVec n (t i)`. -/
theorem det_matrix_of_derivVec (n : ℕ) (t : Fin n → ℂ) :
    (Matrix.of fun i : Fin n ↦ derivVec n (t i)).det =
      (-1 : ℂ) ^ (n ^ 2) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (t j - t i) := by
  have hmat :
      (Matrix.of fun i : Fin n ↦ derivVec n (t i)) =
        ((Matrix.vandermonde t).submatrix id Fin.revPerm) *
          Matrix.diagonal (fun j : Fin n ↦ (-1 : ℂ) ^ (j.1 + 1)) := by
    ext i j
    simp only [Matrix.mul_diagonal, Matrix.submatrix_apply, id_eq, Matrix.of_apply,
      Matrix.vandermonde_apply, derivVec_apply, Fin.revPerm_apply, Fin.val_rev]
    rw [mul_comm]
  rw [hmat, Matrix.det_mul, Matrix.det_permute', Matrix.det_diagonal, Fin.sign_revPerm,
    Matrix.det_vandermonde, prod_neg_one_pow_succ_fin]
  push_cast
  calc
    (-1 : ℂ) ^ n.choose 2 * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (t j - t i)) *
        (-1 : ℂ) ^ (n * (n + 1) / 2)
      = ((-1 : ℂ) ^ n.choose 2 * (-1 : ℂ) ^ (n * (n + 1) / 2)) *
          ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (t j - t i) := by ring
    _ = (-1 : ℂ) ^ (n.choose 2 + n * (n + 1) / 2) *
          ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (t j - t i) := by rw [← pow_add]
    _ = (-1 : ℂ) ^ (n ^ 2) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (t j - t i) := by
          rw [choose_two_add_mul_succ_div_two]

/-- First-order divided difference `v[a, b] = (b - a)⁻¹ • (v(b) - v(a))` of `derivVec n`. -/
noncomputable def dividedDiffTwo_derivVec (n : ℕ) (a b : ℂ) : Fin n → ℂ :=
  (b - a)⁻¹ • (derivVec n b - derivVec n a)

/-- Definitional expansion of `dividedDiffTwo_derivVec`. -/
theorem dividedDiffTwo_derivVec_def (n : ℕ) (a b : ℂ) :
    dividedDiffTwo_derivVec n a b = (b - a)⁻¹ • (derivVec n b - derivVec n a) := by rfl

/-- `dividedDiffTwo_derivVec n a b` agrees with `Lagrange.dividedDiffVec ![a, b]`. -/
theorem dividedDiffTwo_derivVec_eq_dividedDiffVec (n : ℕ) (a b : ℂ) :
    dividedDiffTwo_derivVec n a b = Lagrange.dividedDiffVec ![a, b] (derivVec n) := by
  have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [dividedDiffTwo_derivVec, Lagrange.dividedDiffVec_apply, Fin.sum_univ_two, he0, he1]
  simp only [Finset.prod_singleton, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have hneg : (a - b)⁻¹ = -(b - a)⁻¹ := by rw [← inv_neg, neg_sub]
  rw [hneg, neg_smul, smul_sub, add_comm, ← sub_eq_add_neg]

/-- Divided-difference row-operation determinant identity:
`det [v(t₀), v(t₁), v(t₂), ...] = (t₁ - t₀) * det [v(t₀), v[t₀, t₁], v(t₂), ...]`. -/
theorem det_matrix_of_derivVec_eq_sub_mul_dividedDiff {m : ℕ} (t : Fin (m + 2) → ℂ) :
    (Matrix.of fun i : Fin (m + 2) ↦ derivVec (m + 2) (t i)).det =
      (t 1 - t 0) *
        (Matrix.of (Function.update (fun i : Fin (m + 2) ↦ derivVec (m + 2) (t i)) 1
          (dividedDiffTwo_derivVec (m + 2) (t 0) (t 1)))).det := by
  let M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ :=
    Matrix.of fun i ↦ derivVec (m + 2) (t i)
  by_cases h01 : t 1 - t 0 = 0
  · have ht : t 0 = t 1 := (sub_eq_zero.mp h01).symm
    have hdet0 : M.det = 0 :=
      Matrix.det_zero_of_row_eq Fin.zero_ne_one (funext fun j ↦ by simp [M, ht])
    rw [hdet0, h01, zero_mul]
  · have hrow : (M.updateRow 1 (M 1 - M 0)).det = M.det := by
      have hlin : M.updateRow 1 (M 1 - M 0) = M.updateRow 1 (M 1 + (-1 : ℂ) • M 0) := by
        ext i j
        simp [sub_eq_add_neg]
      rw [hlin, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
      have hdup : (M.updateRow 1 (M 0)).det = 0 :=
        Matrix.det_zero_of_row_eq Fin.zero_ne_one (funext fun j ↦ by simp)
      have hself : M.updateRow 1 (M 1) = M := Matrix.updateRow_eq_self M 1
      rw [hdup, mul_zero, add_zero, hself]
    have hscale :
        Matrix.of (Function.update (fun i : Fin (m + 2) ↦ derivVec (m + 2) (t i)) 1
            (dividedDiffTwo_derivVec (m + 2) (t 0) (t 1))) =
          M.updateRow 1 ((t 1 - t 0)⁻¹ • (M 1 - M 0)) := by
      ext i j
      by_cases hi : i = 1
      · subst hi
        simp [M, dividedDiffTwo_derivVec]
      · simp [M, hi]
    rw [hscale, Matrix.det_updateRow_smul, hrow, ← mul_assoc, mul_inv_cancel₀ h01, one_mul]

/-- Limit of the first divided difference `v[a, b] → v'(a)` as `b → a` (`b ≠ a`). -/
theorem tendsto_dividedDiffTwo_derivVec (n : ℕ) (a : ℂ) :
    Filter.Tendsto (fun b ↦ dividedDiffTwo_derivVec n a b) (𝓝[≠] a)
      (𝓝 (deriv (derivVec n) a)) := by
  have hd : HasDerivAt (derivVec n) (deriv (derivVec n) a) a :=
    (differentiable_derivVec n a).hasDerivAt
  have hs : dividedDiffTwo_derivVec n a = slope (derivVec n) a := by
    ext b j
    simp [dividedDiffTwo_derivVec, slope_def_module]
  rw [hs]
  exact hasDerivAt_iff_tendsto_slope.mp hd

/-- Higher-order divided-difference limit along uniform real steps `h ↦ a + i * h`:
for any `k : ℕ`, `k! • v[a, a + h, ..., a + k h] → v^{(k)}(a)` as `h → 0` (`h ≠ 0`). -/
theorem tendsto_factorial_smul_dividedDiffVec_derivVec (n k : ℕ) (a : ℂ) :
    Filter.Tendsto
      (fun h : ℝ ↦
        (k.factorial : ℂ) •
          Lagrange.dividedDiffVec (fun i : Fin (k + 1) ↦ a + (i.1 : ℂ) * (h : ℂ)) (derivVec n))
      (𝓝[≠] (0 : ℝ)) (𝓝 (iteratedDeriv k (derivVec n) a)) := by
  let g : ℝ → Fin n → ℂ := fun s ↦ derivVec n (a + (s : ℂ))
  have hg_top : ContDiff ℝ (⊤ : ℕ∞ω) g :=
    ((contDiff_derivVec n (r := ⊤)).restrict_scalars ℝ).comp
      (contDiff_const.add Complex.ofRealCLM.contDiff)
  have hg_cd : ContDiff ℝ k g := hg_top.of_le le_top
  have hderiv_eq : iteratedDeriv k g 0 = iteratedDeriv k (derivVec n) a := by
    have hcomp : ∀ r : ℕ,
        iteratedDeriv r g = fun s : ℝ ↦ iteratedDeriv r (derivVec n) (a + (s : ℂ)) := by
      intro r
      induction r with
      | zero => rfl
      | succ r ihr =>
        funext s
        rw [iteratedDeriv_succ, iteratedDeriv_succ, ihr]
        have hd : HasDerivAt (fun t : ℂ ↦ iteratedDeriv r (derivVec n) t)
            (deriv (iteratedDeriv r (derivVec n)) (a + (s : ℂ))) (a + (s : ℂ)) :=
          ((contDiff_derivVec n (r := ⊤)).differentiable_iteratedDeriv r (by simp)
            (a + (s : ℂ))).hasDerivAt
        have h1 : HasDerivAt (fun u : ℝ ↦ a + (u : ℂ)) (1 : ℂ) s := by
          simpa using ((Complex.ofRealCLM.hasFDerivAt (x := s)).hasDerivAt).const_add a
        simpa [Function.comp_def] using
          ((hd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s h1).deriv
    simpa using congrFun (hcomp k) 0
  have heq_ev : ∀ᶠ h : ℝ in 𝓝[≠] 0,
      (k.factorial : ℂ) •
          Lagrange.dividedDiffVec (fun i : Fin (k + 1) ↦ a + (i.1 : ℂ) * (h : ℂ))
            (derivVec n) =
        (k.factorial : ℝ) •
          Lagrange.hermiteGenocchi k g (fun i : Fin (k + 1) ↦ (i.1 : ℝ) * h) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 : h ≠ 0 := hh
    have hx_inj : Function.Injective (fun i : Fin (k + 1) ↦ (i.1 : ℝ) * h) := fun i j hij ↦ by
      have := mul_right_cancel₀ hh0 hij
      exact Fin.ext (by exact_mod_cast this)
    have hdv_eq :
        Lagrange.dividedDiffVec (fun i : Fin (k + 1) ↦ a + (i.1 : ℂ) * (h : ℂ)) (derivVec n) =
          Lagrange.dividedDiffVec (fun i : Fin (k + 1) ↦ (i.1 : ℝ) * h) g := by
      rw [Lagrange.dividedDiffVec_apply, Lagrange.dividedDiffVec_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hprod :
          (∏ j ∈ Finset.univ.erase i,
              (a + (i.1 : ℂ) * (h : ℂ) - (a + (j.1 : ℂ) * (h : ℂ)))⁻¹) =
            ((∏ j ∈ Finset.univ.erase i, ((i.1 : ℝ) * h - (j.1 : ℝ) * h)⁻¹ : ℝ) : ℂ) := by
        push_cast
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        ring_nf
      rw [hprod]
      change ((∏ j ∈ Finset.univ.erase i, ((i.1 : ℝ) * h - (j.1 : ℝ) * h)⁻¹ : ℝ) : ℂ) •
          derivVec n (a + (i.1 : ℂ) * (h : ℂ)) =
        (∏ j ∈ Finset.univ.erase i, ((i.1 : ℝ) * h - (j.1 : ℝ) * h)⁻¹) •
          derivVec n (a + (((i.1 : ℝ) * h : ℝ) : ℂ))
      rw [Complex.coe_smul]
      simp [Complex.ofReal_mul]
    rw [hdv_eq, Lagrange.dividedDiffVec_eq_hermiteGenocchi_of_contDiff hg_cd hx_inj,
      ← Complex.coe_smul]
    simp [Nat.cast_smul_eq_nsmul]
  have hcont : Filter.Tendsto
      (fun h : ℝ ↦
        (k.factorial : ℝ) • Lagrange.hermiteGenocchi k g (fun i : Fin (k + 1) ↦ (i.1 : ℝ) * h))
      (𝓝 0)
      (𝓝 ((k.factorial : ℝ) • Lagrange.hermiteGenocchi k g (fun _ : Fin (k + 1) ↦ 0))) := by
    have hcd : ContDiff ℝ (0 : ℕ∞) (Lagrange.hermiteGenocchi k g) :=
      Lagrange.contDiff_hermiteGenocchi (k := (0 : ℕ∞)) (hg_top.of_le le_top)
    have hcont0 : Continuous (fun h : ℝ ↦
        (k.factorial : ℝ) •
          Lagrange.hermiteGenocchi k g (fun i : Fin (k + 1) ↦ (i.1 : ℝ) * h)) :=
      (hcd.continuous.comp (continuous_pi fun i ↦ continuous_const.mul continuous_id)).const_smul
        (k.factorial : ℝ)
    simpa using hcont0.tendsto 0
  rw [Lagrange.hermiteGenocchi_const_nodes, smul_inv_smul₀ (by positivity), hderiv_eq] at hcont
  exact (hcont.mono_left nhdsWithin_le_nhds).congr' (heq_ev.mono fun _ h ↦ h.symm)

end DividedDifferences

/-! ### 3. Confluent Vandermonde determinant and Hermite linear independence -/

section ConfluentVandermonde

private lemma completeHomog_Iic_const {R : Type*} [CommRing R] (a : ℕ) (c : R) (d : ℕ) :
    Finset.completeHomog (Finset.Iic a) (fun _ ↦ c) d = ((a + d).choose d : R) * c ^ d := by
  induction a generalizing d with
  | zero =>
    have hIic : Finset.Iic 0 = ({0} : Finset ℕ) := by ext x; simp
    rw [hIic, Finset.completeHomog_singleton, zero_add, Nat.choose_self, Nat.cast_one, one_mul]
  | succ a iha =>
    induction d with
    | zero => simp
    | succ d ihd =>
      have hnot : a + 1 ∉ Finset.Iic a := by simp
      have hins : insert (a + 1) (Finset.Iic a) = Finset.Iic (a + 1) := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_Iic]
        omega
      rw [← hins, Finset.completeHomog_insert_succ hnot, iha (d + 1), hins, ihd]
      have hchoose : (a + 1 + (d + 1)).choose (d + 1) =
          (a + (d + 1)).choose (d + 1) + (a + 1 + d).choose d := by
        rw [show a + 1 + (d + 1) = (a + d + 1) + 1 by omega, Nat.choose_succ_succ,
          show a + (d + 1) = a + d + 1 by omega, show a + 1 + d = a + d + 1 by omega, add_comm]
      push_cast [hchoose]
      ring

private lemma factorial_mul_choose_sub_eq_descFactorial (a j : ℕ) (haj : a ≤ j) :
    a.factorial * (a + (j - a)).choose (j - a) = j.descFactorial a := by
  rw [show a + (j - a) = j by omega, Nat.choose_symm haj, mul_comm,
    Nat.descFactorial_eq_factorial_mul_choose, mul_comm]

private lemma continuous_completeHomog_finset {m : ℕ} (s : Finset (Fin m)) (d : ℕ) :
    Continuous (fun x : Fin m → ℂ ↦ Finset.completeHomog s x d) := by
  induction s using Finset.induction_on generalizing d with
  | empty =>
    cases d with
    | zero =>
      simp only [Finset.completeHomog_zero]
      exact continuous_const
    | succ d =>
      simp only [Finset.completeHomog_empty_succ]
      exact continuous_const
  | insert i s hi ihs =>
    induction d with
    | zero =>
      simp only [Finset.completeHomog_zero]
      exact continuous_const
    | succ d ihd =>
      simp_rw [Finset.completeHomog_insert_succ hi]
      exact (ihs (d + 1)).add ((continuous_apply i).mul ihd)

/-- Multivariable complex divided-difference limit: as pairwise distinct nodes
`x : Fin (k + 1) → ℂ` tend to `(a, ..., a)`, `k! • v[x₀, ..., xₖ] → v^{(k)}(a)`. -/
theorem tendsto_factorial_smul_dividedDiffVec_derivVec_complex (n k : ℕ) (a : ℂ) :
    Filter.Tendsto
      (fun x : Fin (k + 1) → ℂ ↦ (k.factorial : ℂ) • Lagrange.dividedDiffVec x (derivVec n))
      (𝓝[{x : Fin (k + 1) → ℂ | Function.Injective x}] (fun _ ↦ a))
      (𝓝 (iteratedDeriv k (derivVec n) a)) := by
  let P : (Fin (k + 1) → ℂ) → Fin n → ℂ := fun x j ↦
    if k ≤ n - (j.1 + 1) then
      (-1 : ℂ) ^ (j.1 + 1) * (k.factorial : ℂ) *
        Finset.completeHomog (Finset.univ : Finset (Fin (k + 1))) x (n - (j.1 + 1) - k)
    else 0
  have hP_cont : Continuous P := by
    refine continuous_pi fun j ↦ ?_
    dsimp only [P]
    split_ifs
    · exact continuous_const.mul (continuous_completeHomog_finset _ _)
    · exact continuous_const
  have hP_val : P (fun _ ↦ a) = iteratedDeriv k (derivVec n) a := by
    ext j
    dsimp only [P]
    rw [iteratedDeriv_derivVec_eq, iteratedDeriv_pow]
    have himg : (Finset.univ : Finset (Fin (k + 1))).map ⟨Fin.val, Fin.val_injective⟩ =
        Finset.Iic k := by
      ext m
      simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
        Finset.mem_Iic]
      exact ⟨fun ⟨b, hb⟩ ↦ hb ▸ Nat.lt_succ_iff.mp b.isLt,
        fun hm ↦ ⟨⟨m, Nat.lt_succ_of_le hm⟩, rfl⟩⟩
    split_ifs with hk
    · have hch :
          Finset.completeHomog (Finset.univ : Finset (Fin (k + 1))) (fun _ ↦ a)
              (n - (j.1 + 1) - k) =
            ((k + (n - (j.1 + 1) - k)).choose (n - (j.1 + 1) - k) : ℂ) *
              a ^ (n - (j.1 + 1) - k) := by
        change Finset.completeHomog (Finset.univ : Finset (Fin (k + 1)))
            ((fun _ : ℕ ↦ a) ∘ (⟨Fin.val, Fin.val_injective⟩ : Fin (k + 1) ↪ ℕ))
            (n - (j.1 + 1) - k) = _
        rw [← Finset.completeHomog_map, himg]
        exact completeHomog_Iic_const k a (n - (j.1 + 1) - k)
      rw [hch]
      have hdesc :
          ((k.factorial : ℂ) * ((k + (n - (j.1 + 1) - k)).choose (n - (j.1 + 1) - k) : ℂ)) =
            ((n - (j.1 + 1)).descFactorial k : ℂ) := by
        exact_mod_cast factorial_mul_choose_sub_eq_descFactorial k (n - (j.1 + 1)) hk
      calc
        (-1 : ℂ) ^ (j.1 + 1) * (k.factorial : ℂ) *
            (((k + (n - (j.1 + 1) - k)).choose (n - (j.1 + 1) - k) : ℂ) *
              a ^ (n - (j.1 + 1) - k))
          = (-1 : ℂ) ^ (j.1 + 1) *
              (((k.factorial : ℂ) *
                ((k + (n - (j.1 + 1) - k)).choose (n - (j.1 + 1) - k) : ℂ)) *
                a ^ (n - (j.1 + 1) - k)) := by ring
        _ = (-1 : ℂ) ^ (j.1 + 1) *
              (((n - (j.1 + 1)).descFactorial k : ℂ) * a ^ (n - (j.1 + 1) - k)) := by
              rw [hdesc]
    · have hdesc0 : (n - (j.1 + 1)).descFactorial k = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hk)
      simp [hdesc0]
  have heq_ev :
      ∀ᶠ x : Fin (k + 1) → ℂ in 𝓝[{x | Function.Injective x}] (fun _ ↦ a),
        (k.factorial : ℂ) • Lagrange.dividedDiffVec x (derivVec n) = P x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx_inj : Function.Injective x := hx
    ext j
    rw [Pi.smul_apply, Lagrange.dividedDiffVec_apply, Finset.sum_apply, smul_eq_mul]
    have hdd :
        (∑ i : Fin (k + 1),
            ((∏ l ∈ Finset.univ.erase i, (x i - x l)⁻¹) • derivVec n (x i)) j) =
          (-1 : ℂ) ^ (j.1 + 1) *
            Finset.dividedDiffEval Finset.univ x (fun t ↦ t ^ (n - (j.1 + 1))) := by
      rw [Finset.dividedDiffEval_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.smul_apply, derivVec_apply, smul_eq_mul, div_eq_mul_inv, Finset.prod_inv_distrib]
      ring
    rw [hdd, Finset.dividedDiffEval_pow Finset.univ_nonempty hx_inj.injOn (n - (j.1 + 1))]
    have hcard : ((Finset.univ : Finset (Fin (k + 1))).card : ℤ) = (k : ℤ) + 1 := by simp
    rw [hcard]
    dsimp only [P]
    split_ifs with hk
    · rw [Finset.extCompleteHomog_of_nonneg (by omega)]
      have htoNat : ((n - (j.1 + 1) : ℕ) - ((k : ℤ) + 1) + 1).toNat = n - (j.1 + 1) - k := by
        omega
      rw [htoNat]
      ring
    · rw [Finset.extCompleteHomog_of_neg_card_lt_of_lt_zero (by omega) (by omega)]
      ring
  have htend : Filter.Tendsto P
      (𝓝[{x : Fin (k + 1) → ℂ | Function.Injective x}] (fun _ ↦ a))
      (𝓝 (iteratedDeriv k (derivVec n) a)) := by
    rw [← hP_val]
    exact (hP_cont.tendsto (fun _ ↦ a)).mono_left nhdsWithin_le_nhds
  exact htend.congr' (heq_ev.mono fun _ h ↦ h.symm)

/-- Pinned-node complex multivariable divided-difference limit:
with `λ₁ = a` fixed and distinct `(λ₂, ..., λ_{k+1}) → (a, ..., a)` in `ℂ`,
`k! • v[λ₁, λ₂, ..., λ_{k+1}] → v^{(k)}(a)`. -/
theorem tendsto_factorial_smul_dividedDiffVec_derivVec_pinned (n k : ℕ) (a : ℂ) :
    Filter.Tendsto
      (fun x : Fin (k + 1) → ℂ ↦ (k.factorial : ℂ) • Lagrange.dividedDiffVec x (derivVec n))
      (𝓝[{x : Fin (k + 1) → ℂ | x 0 = a ∧ Function.Injective x}] (fun _ ↦ a))
      (𝓝 (iteratedDeriv k (derivVec n) a)) := by
  exact (tendsto_factorial_smul_dividedDiffVec_derivVec_complex n k a).mono_left
    (nhdsWithin_mono _ fun _ hx ↦ hx.2)

private lemma finSigmaFinEquiv_lt_iff {q n : ℕ} {r : Fin q → ℕ} (hsum : ∑ p, r p = n)
    (x y : Σ p : Fin q, Fin (r p)) :
    (finSigmaFinEquiv.trans (finCongr hsum)) x < (finSigmaFinEquiv.trans (finCongr hsum)) y ↔
      x.1 < y.1 ∨ (x.1 = y.1 ∧ (x.2 : ℕ) < (y.2 : ℕ)) := by
  have hval : ∀ (u : Fin q) (a : Fin (r u)),
      (finSigmaFinEquiv ⟨u, a⟩ : ℕ) = (∑ k ∈ Finset.univ.filter (· < u), r k) + a.1 := by
    intro u a
    rw [finSigmaFinEquiv_apply]
    congr 1
    refine Finset.sum_bij (fun (i : Fin u.1) _ ↦ Fin.castLE u.2.le i) ?_ ?_ ?_ ?_
    · intro i _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr i.isLt⟩
    · intro _ _ _ _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro k hk
      exact ⟨⟨k.1, Fin.lt_def.mp (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro _ _
      rfl
  rcases x with ⟨p₁, a₁⟩
  rcases y with ⟨p₂, a₂⟩
  dsimp only
  change (finSigmaFinEquiv ⟨p₁, a₁⟩).1 < (finSigmaFinEquiv ⟨p₂, a₂⟩).1 ↔
    p₁ < p₂ ∨ (p₁ = p₂ ∧ (a₁ : ℕ) < (a₂ : ℕ))
  rw [hval p₁ a₁, hval p₂ a₂]
  have hp : ∀ (u₁ u₂ : Fin q) (b₁ : Fin (r u₁)),
      u₁ < u₂ → (∑ k ∈ Finset.univ.filter (· < u₁), r k) + b₁.1 <
        ∑ k ∈ Finset.univ.filter (· < u₂), r k := by
    intro u₁ u₂ b₁ hu
    have hsub : insert u₁ (Finset.univ.filter (· < u₁)) ⊆ Finset.univ.filter (· < u₂) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      rcases hk with rfl | hk
      · exact hu
      · exact hk.trans hu
    have hunot : u₁ ∉ Finset.univ.filter (· < u₁) := by simp
    have hle := Finset.sum_le_sum_of_subset (f := r) hsub
    rw [Finset.sum_insert hunot] at hle
    have hb := b₁.isLt
    omega
  constructor
  · intro hlt
    rcases lt_trichotomy p₁ p₂ with h | rfl | h
    · exact Or.inl h
    · exact Or.inr ⟨rfl, Nat.lt_of_add_lt_add_left hlt⟩
    · have hge := hp p₂ p₁ a₂ h
      omega
  · rintro (h | ⟨rfl, ha⟩)
    · have := hp p₁ p₂ a₁ h
      omega
    · omega

/-- The confluent Vandermonde matrix in monomial powers `(t^j)^{(a)}(μ_p)` ordered by
`finSigmaFinEquiv.trans (finCongr hsum)`. -/
noncomputable def confluentPowerMatrix {q n : ℕ} (r : Fin q → ℕ) (μ : Fin q → ℂ)
    (hsum : ∑ p, r p = n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun row j ↦
    let idx := (finSigmaFinEquiv.trans (finCongr hsum)).symm row
    iteratedDeriv idx.2.1 (fun t : ℂ ↦ t ^ j.1) (μ idx.1)

/-- Definitional expansion of `confluentPowerMatrix`. -/
theorem confluentPowerMatrix_def {q n : ℕ} (r : Fin q → ℕ) (μ : Fin q → ℂ)
    (hsum : ∑ p, r p = n) :
    confluentPowerMatrix r μ hsum =
      Matrix.of fun row j ↦
        let idx := (finSigmaFinEquiv.trans (finCongr hsum)).symm row
        iteratedDeriv idx.2.1 (fun t : ℂ ↦ t ^ j.1) (μ idx.1) := by rfl

/-- Entry evaluation of `confluentPowerMatrix`. -/
@[simp]
theorem confluentPowerMatrix_apply {q n : ℕ} (r : Fin q → ℕ) (μ : Fin q → ℂ)
    (hsum : ∑ p, r p = n) (row j : Fin n) :
    confluentPowerMatrix r μ hsum row j =
      iteratedDeriv ((finSigmaFinEquiv.trans (finCongr hsum)).symm row).2.1
        (fun t : ℂ ↦ t ^ j.1) (μ ((finSigmaFinEquiv.trans (finCongr hsum)).symm row).1) := by rfl

/-- The confluent Vandermonde matrix `[v^{(a)}(μ_p)]` of derivative coefficient vectors
ordered by `finSigmaFinEquiv.trans (finCongr hsum)`. -/
noncomputable def confluentDerivVecMatrix {q n : ℕ} (r : Fin q → ℕ) (μ : Fin q → ℂ)
    (hsum : ∑ p, r p = n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun row j ↦
    let idx := (finSigmaFinEquiv.trans (finCongr hsum)).symm row
    iteratedDeriv idx.2.1 (derivVec n) (μ idx.1) j

/-- Definitional expansion of `confluentDerivVecMatrix`. -/
theorem confluentDerivVecMatrix_def {q n : ℕ} (r : Fin q → ℕ) (μ : Fin q → ℂ)
    (hsum : ∑ p, r p = n) :
    confluentDerivVecMatrix r μ hsum =
      Matrix.of fun row j ↦
        let idx := (finSigmaFinEquiv.trans (finCongr hsum)).symm row
        iteratedDeriv idx.2.1 (derivVec n) (μ idx.1) j := by rfl

/-- Entry evaluation of `confluentDerivVecMatrix`. -/
@[simp]
theorem confluentDerivVecMatrix_apply {q n : ℕ} (r : Fin q → ℕ) (μ : Fin q → ℂ)
    (hsum : ∑ p, r p = n) (row j : Fin n) :
    confluentDerivVecMatrix r μ hsum row j =
      iteratedDeriv ((finSigmaFinEquiv.trans (finCongr hsum)).symm row).2.1
        (derivVec n) (μ ((finSigmaFinEquiv.trans (finCongr hsum)).symm row).1) j := by rfl

/-- Exact **confluent Vandermonde determinant** in monomial basis:
`det [ (t^j)^{(a)}(μ_p) ] = (∏ p, ∏ a < r_p, a!) * ∏_{p < p'} (μ_{p'} - μ_p)^{r_p r_{p'}}`. -/
theorem det_confluentPowerMatrix {q n : ℕ} (r : Fin q → ℕ) (μ : Fin q → ℂ)
    (hsum : ∑ p, r p = n) :
    (confluentPowerMatrix r μ hsum).det =
      (∏ p : Fin q, ∏ a : Fin (r p), (a.1.factorial : ℂ)) *
        ∏ p : Fin q, ∏ p' ∈ Finset.Ioi p, (μ p' - μ p) ^ (r p * r p') := by
  let e : (Σ p : Fin q, Fin (r p)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum)
  by_cases hdist : ∀ p₁ p₂ : Fin q, 0 < r p₁ → 0 < r p₂ → p₁ ≠ p₂ → μ p₁ ≠ μ p₂
  swap
  · push Not at hdist
    rcases hdist with ⟨p₁, p₂, hr₁, hr₂, hne, hμ⟩
    let row₁ := e ⟨p₁, ⟨0, hr₁⟩⟩
    let row₂ := e ⟨p₂, ⟨0, hr₂⟩⟩
    have hrow_ne : row₁ ≠ row₂ := by
      intro h
      exact hne (congrArg Sigma.fst (e.injective h))
    have hdet0 : (confluentPowerMatrix r μ hsum).det = 0 := by
      refine Matrix.det_zero_of_row_eq hrow_ne (funext fun j ↦ ?_)
      dsimp only [confluentPowerMatrix, Matrix.of_apply, row₁, row₂]
      rw [e.symm_apply_apply, e.symm_apply_apply]
      simp [hμ]
    rw [hdet0]
    symm
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hp2 : p₂ ∈ Finset.Ioi p₁ := Finset.mem_Ioi.mpr hlt
      have hpow0 : (μ p₂ - μ p₁) ^ (r p₁ * r p₂) = 0 := by
        rw [hμ, sub_self, zero_pow (Nat.mul_pos hr₁ hr₂).ne']
      have hprod0 : ∏ p' ∈ Finset.Ioi p₁, (μ p' - μ p₁) ^ (r p₁ * r p') = 0 :=
        Finset.prod_eq_zero hp2 hpow0
      have hprod_all :
          (∏ p : Fin q, ∏ p' ∈ Finset.Ioi p, (μ p' - μ p) ^ (r p * r p')) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ p₁) hprod0
      rw [hprod_all, mul_zero]
    · have hp1 : p₁ ∈ Finset.Ioi p₂ := Finset.mem_Ioi.mpr hgt
      have hpow0 : (μ p₁ - μ p₂) ^ (r p₂ * r p₁) = 0 := by
        rw [hμ, sub_self, zero_pow (Nat.mul_pos hr₂ hr₁).ne']
      have hprod0 : ∏ p' ∈ Finset.Ioi p₂, (μ p' - μ p₂) ^ (r p₂ * r p') = 0 :=
        Finset.prod_eq_zero hp1 hpow0
      have hprod_all :
          (∏ p : Fin q, ∏ p' ∈ Finset.Ioi p, (μ p' - μ p) ^ (r p * r p')) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ p₂) hprod0
      rw [hprod_all, mul_zero]
  · let polyMat : Matrix (Fin n) (Fin n) (Polynomial ℂ) :=
      Matrix.of fun row j ↦
        let idx := e.symm row
        if idx.2.1 ≤ j.1 then
          (idx.2.1.factorial : Polynomial ℂ) *
            Finset.completeHomog (Finset.Iic idx.2.1)
              (fun b ↦ Polynomial.C (μ idx.1) + Polynomial.C (b : ℂ) * Polynomial.X)
              (j.1 - idx.2.1)
        else 0
    let rhsPoly : Polynomial ℂ :=
      (∏ p : Fin q, ∏ a : Fin (r p), (a.1.factorial : Polynomial ℂ)) *
        ∏ p : Fin q, ∏ p' ∈ Finset.Ioi p,
          ∏ a : Fin (r p), ∏ a' : Fin (r p'),
            ((Polynomial.C (μ p') + Polynomial.C (a'.1 : ℂ) * Polynomial.X) -
              (Polynomial.C (μ p) + Polynomial.C (a.1 : ℂ) * Polynomial.X))
    have heval_zero :
        polyMat.map (Polynomial.evalRingHom 0) = confluentPowerMatrix r μ hsum := by
      ext row j
      dsimp only [polyMat]
      rw [Matrix.map_apply, Matrix.of_apply, confluentPowerMatrix, Matrix.of_apply]
      dsimp only
      set idx := (finSigmaFinEquiv.trans (finCongr hsum)).symm row
      change Polynomial.evalRingHom 0 (if idx.2.1 ≤ j.1 then _ else 0) = _
      split_ifs with hle
      · rw [map_mul, map_natCast, Finset.map_completeHomog]
        have hconst : (Polynomial.evalRingHom 0 ∘ fun b : ℕ ↦
            Polynomial.C (μ idx.1) + Polynomial.C (b : ℂ) * Polynomial.X) = fun _ ↦ μ idx.1 := by
          ext b
          simp
        rw [hconst, completeHomog_Iic_const, ← mul_assoc]
        norm_cast
        rw [factorial_mul_choose_sub_eq_descFactorial _ _ hle, iteratedDeriv_pow]
      · rw [map_zero, iteratedDeriv_pow]
        have hdesc : j.1.descFactorial idx.2.1 = 0 :=
          Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hle)
        simp [hdesc]
    have hrhs_zero : rhsPoly.eval 0 =
        (∏ p : Fin q, ∏ a : Fin (r p), (a.1.factorial : ℂ)) *
          ∏ p : Fin q, ∏ p' ∈ Finset.Ioi p, (μ p' - μ p) ^ (r p * r p') := by
      simp only [rhsPoly, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_natCast,
        Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
        mul_zero, add_zero, Finset.prod_const, Finset.card_fin, ← pow_mul]
      congr 1
      refine Finset.prod_congr rfl fun p _ ↦ Finset.prod_congr rfl fun p' _ ↦ ?_
      rw [mul_comm]
    let bad : Finset ℂ := insert 0 <| Finset.univ.biUnion fun p : Fin q ↦
      Finset.univ.biUnion fun p' : Fin q ↦
        Finset.univ.biUnion fun a : Fin (r p) ↦
          Finset.univ.image fun a' : Fin (r p') ↦
            (μ p' - μ p) / ((a.1 : ℂ) - (a'.1 : ℂ))
    have hinf : Set.Infinite {h : ℂ | polyMat.det.eval h = rhsPoly.eval h} := by
      refine bad.finite_toSet.infinite_compl.mono fun h hh ↦ ?_
      have hnot : h ∉ bad := hh
      have hh0 : h ≠ 0 := fun he ↦ hnot (he ▸ Finset.mem_insert_self _ _)
      let x : Fin n → ℂ := fun row ↦
        let idx := e.symm row
        μ idx.1 + (idx.2.1 : ℂ) * h
      have hx_inj : Function.Injective x := by
        intro row₁ row₂ hrow
        obtain ⟨⟨p₁, a₁⟩, rfl⟩ := e.surjective row₁
        obtain ⟨⟨p₂, a₂⟩, rfl⟩ := e.surjective row₂
        dsimp only [x] at hrow
        rw [e.symm_apply_apply, e.symm_apply_apply] at hrow
        dsimp only at hrow
        by_cases hp : p₁ = p₂
        · subst hp
          have ha : (a₁.1 : ℂ) * h = (a₂.1 : ℂ) * h := add_left_cancel hrow
          have ha' : a₁ = a₂ := Fin.ext (by exact_mod_cast mul_right_cancel₀ hh0 ha)
          subst ha'
          rfl
        · exfalso
          by_cases ha : (a₁.1 : ℂ) = (a₂.1 : ℂ)
          · rw [ha] at hrow
            exact hdist p₁ p₂ a₁.pos a₂.pos hp (add_right_cancel hrow)
          · have hdiv : h = (μ p₂ - μ p₁) / ((a₁.1 : ℂ) - (a₂.1 : ℂ)) := by
              have hne : (a₁.1 : ℂ) - (a₂.1 : ℂ) ≠ 0 := sub_ne_zero.mpr ha
              apply eq_div_of_mul_eq hne
              linear_combination hrow
            have hmem : (μ p₂ - μ p₁) / ((a₁.1 : ℂ) - (a₂.1 : ℂ)) ∈ bad := by
              apply Finset.mem_insert_of_mem
              refine Finset.mem_biUnion.mpr ⟨p₁, Finset.mem_univ _, Finset.mem_biUnion.mpr
                ⟨p₂, Finset.mem_univ _, Finset.mem_biUnion.mpr
                  ⟨a₁, Finset.mem_univ _, Finset.mem_image.mpr ⟨a₂, Finset.mem_univ _, rfl⟩⟩⟩⟩
            exact hnot (hdiv ▸ hmem)
      let Tblock : ∀ p : Fin q, Matrix (Fin (r p)) (Fin (r p)) ℂ := fun p ↦
        Matrix.of fun a b ↦
          if b ≤ a then
            (a.1.factorial : ℂ) *
              (∏ l ∈ (Finset.Iic a).erase b, ((μ p + (b.1 : ℂ) * h) - (μ p + (l.1 : ℂ) * h)))⁻¹
          else 0
      let T : Matrix (Fin n) (Fin n) ℂ := Matrix.sigmaBlockDiag r hsum Tblock
      have hT_det :
          T.det * (Matrix.vandermonde x).det =
            (∏ p : Fin q, ∏ a : Fin (r p), (a.1.factorial : ℂ)) *
              ∏ p : Fin q, ∏ p' ∈ Finset.Ioi p,
                ∏ a : Fin (r p), ∏ a' : Fin (r p'),
                  ((μ p' + (a'.1 : ℂ) * h) - (μ p + (a.1 : ℂ) * h)) := by
        have hdet_T : T.det =
            (∏ p : Fin q, ∏ a : Fin (r p), (a.1.factorial : ℂ)) *
              (∏ p : Fin q, ∏ a : Fin (r p), ∏ l ∈ Finset.Iio a,
                ((μ p + (a.1 : ℂ) * h) - (μ p + (l.1 : ℂ) * h)))⁻¹ := by
          rw [show T = Matrix.sigmaBlockDiag r hsum Tblock from rfl,
            Matrix.sigmaBlockDiag_def, Matrix.det_reindex_self, Matrix.det_blockDiagonal']
          have htri : ∀ p : Fin q, (Tblock p).det =
              (∏ a : Fin (r p), (a.1.factorial : ℂ)) *
                (∏ a : Fin (r p), ∏ l ∈ Finset.Iio a,
                  ((μ p + (a.1 : ℂ) * h) - (μ p + (l.1 : ℂ) * h)))⁻¹ := by
            intro p
            have hlow : (Tblock p).BlockTriangular OrderDual.toDual := fun a b hab ↦ by
              have hnotle : ¬ b ≤ a := not_le.mpr hab
              simp [Tblock, hnotle]
            rw [Matrix.det_of_isLowerTriangular (Tblock p) hlow]
            have hdiag : ∀ a : Fin (r p), Tblock p a a =
                (a.1.factorial : ℂ) *
                  (∏ l ∈ Finset.Iio a, ((μ p + (a.1 : ℂ) * h) - (μ p + (l.1 : ℂ) * h)))⁻¹ := by
              intro a
              have herase : (Finset.Iic a).erase a = Finset.Iio a := by
                ext l
                simp [lt_iff_le_and_ne]
              simp [Tblock, herase]
            simp_rw [hdiag, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
          simp_rw [htri, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
        have hV_det : (Matrix.vandermonde x).det =
            (∏ p : Fin q, ∏ a : Fin (r p), ∏ l ∈ Finset.Iio a,
              ((μ p + (a.1 : ℂ) * h) - (μ p + (l.1 : ℂ) * h))) *
              ∏ p : Fin q, ∏ p' ∈ Finset.Ioi p,
                ∏ a : Fin (r p), ∏ a' : Fin (r p'),
                  ((μ p' + (a'.1 : ℂ) * h) - (μ p + (a.1 : ℂ) * h)) := by
          rw [Matrix.det_vandermonde, Finset.prod_sigma']
          let S_all := Finset.univ.sigma (fun row₁ : Fin n ↦ Finset.Ioi row₁)
          have hbij : ∏ y ∈ S_all, (x y.2 - x y.1) =
              ∏ z ∈ Finset.univ.filter (fun z : (Σ p : Fin q, Fin (r p)) ×
                  (Σ p : Fin q, Fin (r p)) ↦
                    z.1.1 < z.2.1 ∨ (z.1.1 = z.2.1 ∧ (z.1.2 : ℕ) < (z.2.2 : ℕ))),
                (x (e z.2) - x (e z.1)) := by
            refine Finset.prod_bij (fun y _ ↦ (e.symm y.1, e.symm y.2)) ?_ ?_ ?_ ?_
            · rintro ⟨row₁, row₂⟩ hy
              simp only [S_all, Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hy
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rwa [← finSigmaFinEquiv_lt_iff hsum, e.apply_symm_apply, e.apply_symm_apply]
            · rintro ⟨a₁, a₂⟩ _ ⟨b₁, b₂⟩ _ h
              simp only [Prod.mk.injEq] at h
              exact Sigma.ext (e.symm.injective h.1) (heq_of_eq (e.symm.injective h.2))
            · rintro ⟨z₁, z₂⟩ hz
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
              refine ⟨⟨e z₁, e z₂⟩, ?_, by simp⟩
              simp only [S_all, Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and]
              exact (finSigmaFinEquiv_lt_iff hsum z₁ z₂).mpr hz
            · rintro ⟨row₁, row₂⟩ _
              simp
          change ∏ y ∈ S_all, (x y.2 - x y.1) = _
          rw [hbij]
          let P := Finset.univ.filter (fun z : (Σ p : Fin q, Fin (r p)) ×
              (Σ p : Fin q, Fin (r p)) ↦
                z.1.1 < z.2.1 ∨ (z.1.1 = z.2.1 ∧ (z.1.2 : ℕ) < (z.2.2 : ℕ)))
          change ∏ z ∈ P, (x (e z.2) - x (e z.1)) = _
          have hdisj : P =
              (Finset.univ.filter fun z : (Σ p : Fin q, Fin (r p)) × (Σ p : Fin q, Fin (r p)) ↦
                z.1.1 = z.2.1 ∧ (z.1.2 : ℕ) < (z.2.2 : ℕ)) ∪
              (Finset.univ.filter fun z : (Σ p : Fin q, Fin (r p)) × (Σ p : Fin q, Fin (r p)) ↦
                z.1.1 < z.2.1) := by
            ext z
            simp only [P, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
            tauto
          rw [hdisj, Finset.prod_union (Finset.disjoint_filter.mpr fun z _ hz1 hz2 ↦ by omega)]
          congr 1
          · rw [Finset.prod_sigma', Finset.prod_sigma']
            refine Finset.prod_bij
              (fun z hz ↦ ⟨⟨z.1.1, Fin.cast (congrArg r (Finset.mem_filter.mp hz).2.1.symm)
                z.2.2⟩, z.1.2⟩) ?_ ?_ ?_ ?_
            · rintro ⟨⟨p₁, a₁⟩, ⟨p₂, a₂⟩⟩ hz
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
              rcases hz with ⟨rfl, ha⟩
              simp [Fin.lt_def, ha]
            · rintro ⟨⟨p₁, a₁⟩, ⟨p₂, a₂⟩⟩ hz ⟨⟨q₁, b₁⟩, ⟨q₂, b₂⟩⟩ hw h
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz hw
              rcases hz with ⟨rfl, _⟩
              rcases hw with ⟨rfl, _⟩
              simp only [Sigma.mk.inj_iff] at h
              rcases h with ⟨⟨rfl, ha⟩, rfl⟩
              have ha' : a₂ = b₂ := Fin.ext (by simpa using congrArg Fin.val (eq_of_heq ha))
              subst ha'
              rfl
            · rintro ⟨⟨p, a⟩, l⟩ hl
              simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, true_and] at hl
              refine ⟨⟨⟨p, l⟩, ⟨p, a⟩⟩, by simp [Fin.lt_def.mp hl], rfl⟩
            · rintro ⟨⟨p₁, a₁⟩, ⟨p₂, a₂⟩⟩ hz
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
              rcases hz with ⟨rfl, _⟩
              dsimp only [x]
              rw [e.symm_apply_apply, e.symm_apply_apply]
              simp
          · rw [Finset.prod_sigma']
            simp_rw [← Finset.prod_product']
            rw [Finset.prod_sigma']
            refine Finset.prod_bij (fun z _ ↦ ⟨⟨z.1.1, z.2.1⟩, (z.1.2, z.2.2)⟩) ?_ ?_ ?_ ?_
            · rintro ⟨⟨p₁, a₁⟩, ⟨p₂, a₂⟩⟩ hz
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
              simp [Finset.mem_sigma, Finset.mem_Ioi, hz]
            · rintro ⟨⟨p₁, a₁⟩, ⟨p₂, a₂⟩⟩ _ ⟨⟨q₁, b₁⟩, ⟨q₂, b₂⟩⟩ _ h
              simp only [Sigma.mk.inj_iff] at h
              rcases h with ⟨⟨rfl, rfl⟩, ha⟩
              cases eq_of_heq ha
              rfl
            · rintro ⟨⟨p₁, p₂⟩, ⟨a₁, a₂⟩⟩ hp
              simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, Finset.mem_product,
                true_and, and_true] at hp
              exact ⟨⟨⟨p₁, a₁⟩, ⟨p₂, a₂⟩⟩, by simp [hp], rfl⟩
            · rintro ⟨⟨p₁, a₁⟩, ⟨p₂, a₂⟩⟩ _
              dsimp only [x]
              rw [e.symm_apply_apply, e.symm_apply_apply]
        have hne_intra :
            (∏ p : Fin q, ∏ a : Fin (r p), ∏ l ∈ Finset.Iio a,
              ((μ p + (a.1 : ℂ) * h) - (μ p + (l.1 : ℂ) * h))) ≠ 0 := by
          rw [Finset.prod_ne_zero_iff]
          intro p _
          rw [Finset.prod_ne_zero_iff]
          intro a _
          rw [Finset.prod_ne_zero_iff]
          intro l hl
          have hla : l < a := Finset.mem_Iio.mp hl
          have hla' : (l.1 : ℂ) ≠ (a.1 : ℂ) := by
            intro h'
            exact hla.ne (Fin.ext (by exact_mod_cast h'))
          intro hzero
          have heq_mul : ((a.1 : ℂ) - (l.1 : ℂ)) * h = 0 := by linear_combination hzero
          rcases mul_eq_zero.mp heq_mul with hsub | hz
          · exact hla'.symm (sub_eq_zero.mp hsub)
          · exact hh0 hz
        rw [hdet_T, hV_det, mul_assoc, ← mul_assoc _ _ (∏ p, _), inv_mul_cancel₀ hne_intra, one_mul]
      have hmul :
          T * Matrix.vandermonde x = polyMat.map (Polynomial.evalRingHom h) := by
        ext row j
        obtain ⟨⟨p, a⟩, rfl⟩ := e.surjective row
        rw [Matrix.mul_apply, Matrix.map_apply]
        dsimp only [polyMat]
        rw [Matrix.of_apply, e.symm_apply_apply]
        have hblock_sum :
            (∑ col : Fin n, T (e ⟨p, a⟩) col * Matrix.vandermonde x col j) =
              ∑ b : Fin (r p), Tblock p a b * (μ p + (b.1 : ℂ) * h) ^ j.1 := by
          rw [← e.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single p]
          · refine Finset.sum_congr rfl fun b _ ↦ ?_
            change Matrix.sigmaBlockDiag r hsum Tblock (Fin.cast hsum (finSigmaFinEquiv ⟨p, a⟩))
                (Fin.cast hsum (finSigmaFinEquiv ⟨p, b⟩)) * x (e ⟨p, b⟩) ^ j.1 = _
            rw [Matrix.sigmaBlockDiag_apply_same]
            dsimp only [x]
            rw [e.symm_apply_apply]
          · intro p' _ hp'
            refine Finset.sum_eq_zero fun b _ ↦ ?_
            change Matrix.sigmaBlockDiag r hsum Tblock (Fin.cast hsum (finSigmaFinEquiv ⟨p, a⟩))
                (Fin.cast hsum (finSigmaFinEquiv ⟨p', b⟩)) * x (e ⟨p', b⟩) ^ j.1 = 0
            rw [Matrix.sigmaBlockDiag_apply_ne r hsum Tblock hp'.symm, zero_mul]
          · intro hmem
            exact (hmem (Finset.mem_univ p)).elim
        rw [hblock_sum]
        have hdv_rhs :
            (∑ b : Fin (r p), Tblock p a b * (μ p + (b.1 : ℂ) * h) ^ j.1) =
              (a.1.factorial : ℂ) *
                Finset.dividedDiffEval (Finset.Iic a) (fun b : Fin (r p) ↦ μ p + (b.1 : ℂ) * h)
                  (fun t ↦ t ^ j.1) := by
          rw [Finset.dividedDiffEval_def]
          simp only [Tblock, Matrix.of_apply, ite_mul, zero_mul, Finset.mul_sum]
          rw [← Finset.sum_filter (s := Finset.univ) (p := fun b ↦ b ≤ a)]
          have hfilt : (Finset.univ.filter fun b : Fin (r p) ↦ b ≤ a) = Finset.Iic a := by
            ext b
            simp
          rw [hfilt]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          ring
        have hinj_a : Set.InjOn (fun b : Fin (r p) ↦ μ p + (b.1 : ℂ) * h) (Finset.Iic a) := by
          intro b₁ _ b₂ _ hb
          have hb' : (b₁.1 : ℂ) * h = (b₂.1 : ℂ) * h := add_left_cancel hb
          exact Fin.ext (by exact_mod_cast mul_right_cancel₀ hh0 hb')
        rw [hdv_rhs, Finset.dividedDiffEval_pow (Finset.nonempty_Iic) hinj_a j.1]
        have hcard : ((Finset.Iic a).card : ℤ) = (a.1 : ℤ) + 1 := by
          simp [Fin.card_Iic]
        rw [hcard]
        by_cases haj : a.1 ≤ j.1
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd haj h),
            Finset.extCompleteHomog_of_nonneg (by omega), map_mul, map_natCast,
            Finset.map_completeHomog]
          have hsub_nat : ((j.1 : ℤ) - ((a.1 : ℤ) + 1) + 1).toNat = j.1 - a.1 := by omega
          rw [hsub_nat]
          have hmap_Iic :
              Finset.completeHomog (Finset.Iic a) (fun b : Fin (r p) ↦ μ p + (b.1 : ℂ) * h)
                  (j.1 - a.1) =
                Finset.completeHomog (Finset.Iic a.1)
                  (Polynomial.evalRingHom h ∘ fun b : ℕ ↦
                    Polynomial.C (μ p) + Polynomial.C (b : ℂ) * Polynomial.X) (j.1 - a.1) := by
            have himg : (Finset.Iic a).map ⟨Fin.val, Fin.val_injective⟩ = Finset.Iic a.1 := by
              ext k
              simp only [Finset.mem_map, Finset.mem_Iic, Function.Embedding.coeFn_mk]
              constructor
              · rintro ⟨b, hb, rfl⟩
                exact hb
              · intro hk
                exact ⟨⟨k, hk.trans_lt a.isLt⟩, hk, rfl⟩
            rw [← himg, Finset.completeHomog_map]
            refine Finset.completeHomog_congr (fun b _ ↦ ?_) _
            simp
          rw [hmap_Iic]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h haj),
            Finset.extCompleteHomog_of_neg_card_lt_of_lt_zero (by omega) (by omega),
            mul_zero, map_zero]
      have hdet_eq := congr_arg Matrix.det hmul
      rw [Matrix.det_mul, hT_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hdet_eq
      change _ = polyMat.det.eval h at hdet_eq
      change Polynomial.eval h polyMat.det = Polynomial.eval h rhsPoly
      rw [← hdet_eq]
      simp only [rhsPoly, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_natCast,
        Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    have hpoly : polyMat.det = rhsPoly := Polynomial.eq_of_infinite_eval_eq _ _ hinf
    have h0 := congr_arg (Polynomial.evalRingHom 0) hpoly
    rw [RingHom.map_det, RingHom.mapMatrix_apply, heval_zero] at h0
    exact h0.trans hrhs_zero

/-- Exact **confluent Vandermonde determinant** in derivative-vector basis `derivVec n`:
`det [v^{(a)}(μ_p)] = (-1)^{n^2} * (∏ p, ∏ a < r_p, a!) * ∏_{p < p'} (μ_{p'} - μ_p)^{r_p r_{p'}}`.
-/
theorem det_confluentDerivVecMatrix {q n : ℕ} (r : Fin q → ℕ) (μ : Fin q → ℂ)
    (hsum : ∑ p, r p = n) :
    (confluentDerivVecMatrix r μ hsum).det =
      (-1 : ℂ) ^ (n ^ 2) *
        (∏ p : Fin q, ∏ a : Fin (r p), (a.1.factorial : ℂ)) *
        ∏ p : Fin q, ∏ p' ∈ Finset.Ioi p, (μ p' - μ p) ^ (r p * r p') := by
  have hmat :
      confluentDerivVecMatrix r μ hsum =
        ((confluentPowerMatrix r μ hsum).submatrix id Fin.revPerm) *
          Matrix.diagonal (fun j : Fin n ↦ (-1 : ℂ) ^ (j.1 + 1)) := by
    ext row j
    simp only [confluentDerivVecMatrix, confluentPowerMatrix, Matrix.mul_diagonal,
      Matrix.submatrix_apply, id_eq, Matrix.of_apply, Fin.revPerm_apply]
    rw [iteratedDeriv_derivVec_eq, mul_comm]
    rfl
  rw [hmat, Matrix.det_mul, Matrix.det_permute', Matrix.det_diagonal, Fin.sign_revPerm,
    prod_neg_one_pow_succ_fin, det_confluentPowerMatrix]
  push_cast
  calc
    (-1 : ℂ) ^ n.choose 2 *
        ((∏ p : Fin q, ∏ a : Fin (r p), (a.1.factorial : ℂ)) *
          ∏ p : Fin q, ∏ p' ∈ Finset.Ioi p, (μ p' - μ p) ^ (r p * r p')) *
        (-1 : ℂ) ^ (n * (n + 1) / 2)
      = ((-1 : ℂ) ^ n.choose 2 * (-1 : ℂ) ^ (n * (n + 1) / 2)) *
          (∏ p : Fin q, ∏ a : Fin (r p), (a.1.factorial : ℂ)) *
          ∏ p : Fin q, ∏ p' ∈ Finset.Ioi p, (μ p' - μ p) ^ (r p * r p') := by ring
    _ = (-1 : ℂ) ^ (n.choose 2 + n * (n + 1) / 2) *
          (∏ p : Fin q, ∏ a : Fin (r p), (a.1.factorial : ℂ)) *
          ∏ p : Fin q, ∏ p' ∈ Finset.Ioi p, (μ p' - μ p) ^ (r p * r p') := by rw [← pow_add]
    _ = (-1 : ℂ) ^ (n ^ 2) *
          (∏ p : Fin q, ∏ a : Fin (r p), (a.1.factorial : ℂ)) *
          ∏ p : Fin q, ∏ p' ∈ Finset.Ioi p, (μ p' - μ p) ^ (r p * r p') := by
          rw [choose_two_add_mul_succ_div_two]

/-- Single-confluent specialization of `det_confluentDerivVecMatrix` for
`[v(λ₁), v'(λ₁), ..., v^{(k)}(λ₁), v(λ₂), ..., v(λ_{n-k})]`: the cross-difference factors
`(λ_j - λ_1)` carry exponent `k + 1`. -/
theorem det_confluentDerivVecMatrix_single_mult {n k : ℕ} (hk : k + 1 ≤ n)
    (lam : Fin (n - k) → ℂ) :
    let r : Fin (n - k) → ℕ := fun p ↦ if p.1 = 0 then k + 1 else 1
    have hne : 0 < n - k := by omega
    have hsum : ∑ p : Fin (n - k), r p = n := by
      have heq : (n - k - 1) + 1 = n - k := by omega
      rw [← (finCongr heq).sum_comp r, Fin.sum_univ_succ]
      simp [r]
      omega
    (confluentDerivVecMatrix r lam hsum).det =
      (-1 : ℂ) ^ (n ^ 2) *
        (∏ a ∈ Finset.range (k + 1), (a.factorial : ℂ)) *
        (∏ j ∈ Finset.Ioi (⟨0, hne⟩ : Fin (n - k)), (lam j - lam ⟨0, hne⟩) ^ (k + 1)) *
        ∏ i ∈ Finset.Ioi (⟨0, hne⟩ : Fin (n - k)), ∏ j ∈ Finset.Ioi i, (lam j - lam i) := by
  intro r hne hsum
  rw [det_confluentDerivVecMatrix]
  have hfac :
      (∏ p : Fin (n - k), ∏ a : Fin (r p), (a.1.factorial : ℂ)) =
        ∏ a ∈ Finset.range (k + 1), (a.factorial : ℂ) := by
    rw [Finset.prod_eq_single (⟨0, hne⟩ : Fin (n - k))]
    · have hr0 : r ⟨0, hne⟩ = k + 1 := by simp [r]
      rw [Fin.prod_univ_eq_prod_range (fun a : ℕ ↦ (a.factorial : ℂ)) (r ⟨0, hne⟩), hr0]
    · intro p _ hp0
      have hp_ne : p.1 ≠ 0 := fun h ↦ hp0 (Fin.ext h)
      have hrp : r p = 1 := by simp [r, hp_ne]
      rw [Fin.prod_univ_eq_prod_range (fun a : ℕ ↦ (a.factorial : ℂ)) (r p), hrp]
      simp
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  have hdiff :
      (∏ p : Fin (n - k), ∏ p' ∈ Finset.Ioi p, (lam p' - lam p) ^ (r p * r p')) =
        (∏ j ∈ Finset.Ioi (⟨0, hne⟩ : Fin (n - k)), (lam j - lam ⟨0, hne⟩) ^ (k + 1)) *
          ∏ i ∈ Finset.Ioi (⟨0, hne⟩ : Fin (n - k)), ∏ j ∈ Finset.Ioi i, (lam j - lam i) := by
    have h0 : (Finset.univ : Finset (Fin (n - k))) =
        insert (⟨0, hne⟩ : Fin (n - k)) (Finset.Ioi (⟨0, hne⟩ : Fin (n - k))) := by
      ext p
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_Ioi, Fin.lt_def, Fin.ext_iff,
        true_iff]
      omega
    have hnot : (⟨0, hne⟩ : Fin (n - k)) ∉ Finset.Ioi (⟨0, hne⟩ : Fin (n - k)) := by simp
    rw [h0, Finset.prod_insert hnot]
    congr 1
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj0 : j.1 ≠ 0 := (Fin.lt_def.mp (Finset.mem_Ioi.mp hj)).ne'
      simp [r, hj0]
    · refine Finset.prod_congr rfl fun i hi ↦ Finset.prod_congr rfl fun j hj ↦ ?_
      have hi0 : i.1 ≠ 0 := (Fin.lt_def.mp (Finset.mem_Ioi.mp hi)).ne'
      have hj0 : j.1 ≠ 0 :=
        ((Fin.lt_def.mp (Finset.mem_Ioi.mp hi)).trans (Fin.lt_def.mp (Finset.mem_Ioi.mp hj))).ne'
      simp [r, hi0, hj0]
  rw [hfac, hdiff]
  ring

/-- **Hermite linear independence**: for distinct `μ : Fin q → ℂ` and counts `c : Fin q → ℕ`
with `∑ p, c p ≤ n`, the derivative coefficient vectors
`{v^{(a)}(μ_p) : p : Fin q, a < c p}` are linearly independent over `ℂ`. -/
theorem linearIndependent_iteratedDeriv_derivVec {q n : ℕ} {μ : Fin q → ℂ}
    (hμ : Function.Injective μ) (c : Fin q → ℕ) (hc : ∑ p, c p ≤ n) :
    LinearIndependent ℂ
      (fun x : Σ p : Fin q, Fin (c p) ↦ iteratedDeriv x.2.1 (derivVec n) (μ x.1)) := by
  let d : ℕ := n - ∑ p, c p
  have exists_pad : ∀ m : ℕ, ∃ ν : Fin m → ℂ,
      Function.Injective ν ∧ ∀ i j, ν i ≠ μ j := by
    intro m
    induction m with
    | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    | succ m ih =>
      obtain ⟨ν, hν_inj, hν_disj⟩ := ih
      let S : Finset ℂ := (Finset.univ.image μ) ∪ (Finset.univ.image ν)
      obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset S
      have hzμ : ∀ j, z ≠ μ j := fun j h ↦
        hz (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h.symm⟩))
      have hzν : ∀ i, z ≠ ν i := fun i h ↦
        hz (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h.symm⟩))
      refine ⟨Fin.cons z ν, ?_, ?_⟩
      · intro i j hij
        induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => rfl
          | succ j' => exact False.elim (hzν j' (by simpa using hij))
        | succ i' =>
          induction j using Fin.cases with
          | zero => exact False.elim (hzν i' (by simpa using hij.symm))
          | succ j' => exact congrArg Fin.succ (hν_inj (by simpa using hij))
      · intro i j
        induction i using Fin.cases with
        | zero => simpa using hzμ j
        | succ i' => simpa using hν_disj i' j
  obtain ⟨ν, hν_inj, hν_disj⟩ := exists_pad d
  let rAll : Fin (q + d) → ℕ := Fin.append c (fun _ ↦ 1)
  let μAll : Fin (q + d) → ℂ := Fin.append μ ν
  have hμAll_inj : Function.Injective μAll := by
    intro i j hij
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective j
    rcases x with i' | i' <;> rcases y with j' | j'
    · simp only [μAll, finSumFinEquiv_apply_left, Fin.append_left] at hij
      exact congrArg (finSumFinEquiv ∘ Sum.inl) (hμ hij)
    · simp only [μAll, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Fin.append_left, Fin.append_right] at hij
      exact False.elim (hν_disj j' i' hij.symm)
    · simp only [μAll, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Fin.append_left, Fin.append_right] at hij
      exact False.elim (hν_disj i' j' hij)
    · simp only [μAll, finSumFinEquiv_apply_right, Fin.append_right] at hij
      exact congrArg (finSumFinEquiv ∘ Sum.inr) (hν_inj hij)
  have hsumAll : ∑ p : Fin (q + d), rAll p = n := by
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp only [rAll, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Fin.append_left, Fin.append_right, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
    omega
  let M := confluentDerivVecMatrix rAll μAll hsumAll
  have hdet_ne : M.det ≠ 0 := by
    rw [det_confluentDerivVecMatrix]
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_) ?_
    · rw [Finset.prod_ne_zero_iff]
      intro p _
      rw [Finset.prod_ne_zero_iff]
      intro a _
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a.1)
    · rw [Finset.prod_ne_zero_iff]
      intro p _
      rw [Finset.prod_ne_zero_iff]
      intro p' hp'
      exact pow_ne_zero _ (sub_ne_zero.mpr (hμAll_inj.ne (Finset.mem_Ioi.mp hp').ne'))
  have hrows_li : LinearIndependent ℂ (fun row : Fin n ↦ M row) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hmul : Mᵀ *ᵥ g = 0 := by
      ext j
      have hcon := congrFun hg j
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hcon
    have hdet_T : Mᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet_T hmul)
  let ι_inj : (Σ p : Fin q, Fin (c p)) → Fin n := fun x ↦
    (finSigmaFinEquiv.trans (finCongr hsumAll))
      ⟨Fin.castAdd d x.1, Fin.cast (Fin.append_left c (fun _ ↦ 1) x.1).symm x.2⟩
  have hι_inj : Function.Injective ι_inj := by
    intro ⟨p₁, a₁⟩ ⟨p₂, a₂⟩ h
    have h1 := (finSigmaFinEquiv.trans (finCongr hsumAll)).injective h
    have hp : Fin.castAdd d p₁ = Fin.castAdd d p₂ := congrArg Sigma.fst h1
    have hp' : p₁ = p₂ := Fin.castAdd_inj.mp hp
    subst hp'
    have ha : (a₁ : ℕ) = (a₂ : ℕ) := by
      simpa using congrArg Fin.val (eq_of_heq (Sigma.ext_iff.mp h1).2)
    exact congrArg (Sigma.mk p₁) (Fin.ext ha)
  have hfam : (fun row : Fin n ↦ M row) ∘ ι_inj =
      fun x : Σ p : Fin q, Fin (c p) ↦ iteratedDeriv x.2.1 (derivVec n) (μ x.1) := by
    ext ⟨p, a⟩ j
    dsimp only [Function.comp_apply, M, confluentDerivVecMatrix, ι_inj, Matrix.of_apply]
    rw [Equiv.symm_apply_apply]
    simp [μAll]
  rw [← hfam]
  exact hrows_li.comp ι_inj hι_inj

end ConfluentVandermonde

end Papers.arxiv_2406_18302
