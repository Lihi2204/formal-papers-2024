module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Chakraborty, Chandrima Kayal, Rajat
   Mittal, Manaswi Paraashar, Nitin Saurabh, "Approximate Degree Composition for Recursive
   Functions", arXiv:2407.08385, https://arxiv.org/abs/2407.08385. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real Matrix Operator Norm and Non-Commuting Chebyshev Matrix Lipschitz Bound

This module establishes the real spectral calculus and non-commuting Chebyshev matrix perturbation
bound used by the orthogonal-projection span program in `BelovsSpanProgram.lean`:

* `OpNormLe`: Euclidean operator-norm bound `‖M‖_op ≤ c` for square real matrices.
* `aeval_mulVec_eigenvector`, `opNormLe_aeval_of_hermitian`,
  `hermitian_abs_eigenvalue_le_of_opNormLe`, `parseval_aeval_sq`: spectral calculus for polynomial
  functions of real symmetric matrices.
* `aeval_T_sub_aeval_T`: exact non-commuting telescoping identity for `T_r(A) - T_r(B)` in terms
  of `U_k(A)` and `T_j(B)`.
* `chebyshev_filter_mat_spec`: explicit degree-`2 m` Chebyshev spectral filter `q` with `q(0) = 1`,
  `|q(t)| ≤ 1` on `[-1, 1]`, `|q(t)| ≤ 1/4` on `δ ≤ |t| ≤ 1`, and a polynomial-in-`m` matrix
  Lipschitz bound `‖q(H₁) - q(H₂)‖_op ≤ 24 m² e^{24} ‖H₁ - H₂‖_op`.
-/

public section

namespace Papers.arxiv_2407_08385

open Finset Matrix
open scoped Polynomial

/-- Real Euclidean operator-norm bound `‖M‖_op ≤ c` expressed without division. -/
@[expose] def OpNormLe {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (c : ℝ) : Prop :=
  ∀ v : ι → ℝ, ∑ i : ι, (M *ᵥ v) i ^ 2 ≤ c ^ 2 * ∑ j : ι, v j ^ 2

/-- Characterization of `OpNormLe` in terms of the Euclidean norm on `EuclideanSpace ℝ ι`. -/
theorem opNormLe_iff_norm {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} {c : ℝ} (hc : 0 ≤ c) :
    OpNormLe M c ↔
      ∀ v : ι → ℝ, ‖(WithLp.toLp 2 (M *ᵥ v) : EuclideanSpace ℝ ι)‖ ≤
        c * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ := by
  constructor
  · intro h v
    have hv := h v
    have h1 : ‖(WithLp.toLp 2 (M *ᵥ v) : EuclideanSpace ℝ ι)‖ ^ 2 = ∑ i, (M *ᵥ v) i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    have h2 : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ ^ 2 = ∑ j, v j ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    have hsq : ‖(WithLp.toLp 2 (M *ᵥ v) : EuclideanSpace ℝ ι)‖ ^ 2 ≤
        (c * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖) ^ 2 := by
      rw [h1, mul_pow, h2]; exact hv
    have hnn1 : 0 ≤ ‖(WithLp.toLp 2 (M *ᵥ v) : EuclideanSpace ℝ ι)‖ := norm_nonneg _
    have hnn2 : 0 ≤ c * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ := mul_nonneg hc (norm_nonneg _)
    nlinarith only [hsq, hnn1, hnn2]
  · intro h v
    have hv := h v
    have h1 : ‖(WithLp.toLp 2 (M *ᵥ v) : EuclideanSpace ℝ ι)‖ ^ 2 = ∑ i, (M *ᵥ v) i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    have h2 : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ ^ 2 = ∑ j, v j ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hv 2
    rw [h1, mul_pow, h2] at hsq
    exact hsq

private theorem opNormLe_add {ι : Type*} [Fintype ι] {M₁ M₂ : Matrix ι ι ℝ} {c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (h₁ : OpNormLe M₁ c₁) (h₂ : OpNormLe M₂ c₂) :
    OpNormLe (M₁ + M₂) (c₁ + c₂) := by
  rw [opNormLe_iff_norm (add_nonneg hc₁ hc₂)]
  rw [opNormLe_iff_norm hc₁] at h₁
  rw [opNormLe_iff_norm hc₂] at h₂
  intro v
  have hadd : (WithLp.toLp 2 ((M₁ + M₂) *ᵥ v) : EuclideanSpace ℝ ι) =
      WithLp.toLp 2 (M₁ *ᵥ v) + WithLp.toLp 2 (M₂ *ᵥ v) := by
    apply PiLp.ext; intro i; simp [Matrix.add_mulVec]
  rw [hadd]
  calc ‖(WithLp.toLp 2 (M₁ *ᵥ v) : EuclideanSpace ℝ ι) + WithLp.toLp 2 (M₂ *ᵥ v)‖
      ≤ ‖(WithLp.toLp 2 (M₁ *ᵥ v) : EuclideanSpace ℝ ι)‖ +
          ‖(WithLp.toLp 2 (M₂ *ᵥ v) : EuclideanSpace ℝ ι)‖ := norm_add_le _ _
    _ ≤ c₁ * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ +
          c₂ * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ := add_le_add (h₁ v) (h₂ v)
    _ = (c₁ + c₂) * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ := by ring

private theorem opNormLe_mul {ι : Type*} [Fintype ι] {M₁ M₂ : Matrix ι ι ℝ} {c₁ c₂ : ℝ}
    (h₁ : OpNormLe M₁ c₁) (h₂ : OpNormLe M₂ c₂) :
    OpNormLe (M₁ * M₂) (c₁ * c₂) := by
  intro v
  calc ∑ i, ((M₁ * M₂) *ᵥ v) i ^ 2 = ∑ i, (M₁ *ᵥ (M₂ *ᵥ v)) i ^ 2 := by
        simp only [Matrix.mulVec_mulVec]
    _ ≤ c₁ ^ 2 * ∑ j, (M₂ *ᵥ v) j ^ 2 := h₁ (M₂ *ᵥ v)
    _ ≤ c₁ ^ 2 * (c₂ ^ 2 * ∑ j, v j ^ 2) := mul_le_mul_of_nonneg_left (h₂ v) (sq_nonneg c₁)
    _ = (c₁ * c₂) ^ 2 * ∑ j, v j ^ 2 := by ring

private theorem opNormLe_smul {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} {a c : ℝ}
    (h : OpNormLe M c) : OpNormLe (a • M) (|a| * c) := by
  intro v
  have heq : ∑ i, ((a • M) *ᵥ v) i ^ 2 = a ^ 2 * ∑ i, (M *ᵥ v) i ^ 2 := by
    rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
    simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [heq, mul_pow, sq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h v) (sq_nonneg a)

private theorem opNormLe_sum {ι α : Type*} [Fintype ι] (s : Finset α)
    (M : α → Matrix ι ι ℝ) (c : α → ℝ)
    (hc : ∀ a ∈ s, 0 ≤ c a) (hM : ∀ a ∈ s, OpNormLe (M a) (c a)) :
    OpNormLe (∑ a ∈ s, M a) (∑ a ∈ s, c a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro v; simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact opNormLe_add (hc a (mem_insert_self a s))
      (sum_nonneg fun x hx => hc x (mem_insert_of_mem hx))
      (hM a (mem_insert_self a s))
      (ih (fun x hx => hc x (mem_insert_of_mem hx)) (fun x hx => hM x (mem_insert_of_mem hx)))

/-- Action of a matrix polynomial `q(A)` on an eigenvector of a real symmetric matrix `A`. -/
theorem aeval_mulVec_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (q : ℝ[X]) (a : ι) :
    Polynomial.aeval A q *ᵥ ⇑(hA.eigenvectorBasis a) =
      q.eval (hA.eigenvalues a) • ⇑(hA.eigenvectorBasis a) := by
  have hpow (k : ℕ) : A ^ k *ᵥ ⇑(hA.eigenvectorBasis a) =
      (hA.eigenvalues a ^ k) • ⇑(hA.eigenvectorBasis a) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis,
        smul_smul, pow_succ']
      rw [mul_comm]
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, Matrix.add_mulVec, Polynomial.eval_add, add_smul, ih₁, ih₂]
  | monomial k r =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, Matrix.smul_mulVec, hpow k, smul_smul]

/-- Parseval identity for `‖q(A) v‖²` in the eigenbasis of a real symmetric matrix `A`. -/
theorem parseval_aeval_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (q : ℝ[X]) (v : ι → ℝ) :
    ∑ i, (Polynomial.aeval A q *ᵥ v) i ^ 2 =
      ∑ a, q.eval (hA.eigenvalues a) ^ 2 *
        inner ℝ (hA.eigenvectorBasis a) (WithLp.toLp 2 v : EuclideanSpace ℝ ι) ^ 2 := by
  let b := hA.eigenvectorBasis
  let V : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  let α (a : ι) : ℝ := inner ℝ (b a) V
  have hv_exp : v = ∑ a, α a • ⇑(b a) := by
    have h := b.sum_repr' V
    funext i
    have hi := congrArg (fun u : EuclideanSpace ℝ ι => u.ofLp i) h.symm
    simpa [V, α, Finset.sum_apply] using hi
  have hMv : Polynomial.aeval A q *ᵥ v =
      ∑ a, (q.eval (hA.eigenvalues a) * α a) • ⇑(b a) := by
    conv_lhs => rw [hv_exp]
    rw [Matrix.mulVec_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [Matrix.mulVec_smul, aeval_mulVec_eigenvector hA q a, smul_smul, mul_comm]
  let Y : EuclideanSpace ℝ ι := WithLp.toLp 2 (Polynomial.aeval A q *ᵥ v)
  have hY_eq : Y = ∑ a, (q.eval (hA.eigenvalues a) * α a) • b a := by
    apply PiLp.ext; intro i
    simpa [Y, Finset.sum_apply] using congrFun hMv i
  have h1 : ∑ i, (Polynomial.aeval A q *ᵥ v) i ^ 2 = ‖Y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Y, Real.norm_eq_abs, sq_abs]
  rw [h1, ← b.sum_sq_norm_inner_right Y]
  refine sum_congr rfl fun a _ => ?_
  rw [hY_eq, inner_sum]
  have hinner : ∑ a', inner ℝ (b a) ((q.eval (hA.eigenvalues a') * α a') • b a') =
      q.eval (hA.eigenvalues a) * α a := by
    rw [sum_eq_single a]
    · rw [inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 a]; simp
    · intro a' _ hne; rw [inner_smul_right, b.orthonormal.2 hne.symm, mul_zero]
    · simp
  rw [hinner, Real.norm_eq_abs, sq_abs, mul_pow]

/-- Operator-norm bound for a polynomial `q(A)` of a real symmetric matrix `A`. -/
theorem opNormLe_aeval_of_hermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (q : ℝ[X]) {c : ℝ}
    (heig : ∀ a : ι, |q.eval (hA.eigenvalues a)| ≤ c) :
    OpNormLe (Polynomial.aeval A q) c := by
  intro v
  let b := hA.eigenvectorBasis
  let V : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have hV_sq : ∑ j, v j ^ 2 = ∑ a, inner ℝ (b a) V ^ 2 := by
    have h1 : ∑ j, v j ^ 2 = ‖V‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [V, Real.norm_eq_abs, sq_abs]
    rw [h1, ← b.sum_sq_norm_inner_right V]
    refine sum_congr rfl fun a _ => by simp [Real.norm_eq_abs, sq_abs]
  rw [parseval_aeval_sq hA q v, hV_sq, mul_sum]
  refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (heig a) 2
  simpa [sq_abs] using hsq

/-- Every eigenvalue of a real symmetric matrix with `OpNormLe M c` satisfies `|λ| ≤ c`. -/
theorem hermitian_abs_eigenvalue_le_of_opNormLe {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {c : ℝ} (hc : 0 ≤ c) (hN : OpNormLe M c) (a : ι) :
    |hM.eigenvalues a| ≤ c := by
  have hnorm_v : ∑ i, (hM.eigenvectorBasis a).ofLp i ^ 2 = 1 := by
    have h1 := hM.eigenvectorBasis.orthonormal.1 a
    have hsq := congrArg (· ^ 2) h1
    rw [EuclideanSpace.norm_sq_eq, one_pow] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  have hmv := hN (hM.eigenvectorBasis a).ofLp
  rw [hM.mulVec_eigenvectorBasis a] at hmv
  have hlhs : ∑ i, ((hM.eigenvalues a • ⇑(hM.eigenvectorBasis a)) i) ^ 2 =
      hM.eigenvalues a ^ 2 := by
    have : ∑ i, ((hM.eigenvalues a • ⇑(hM.eigenvectorBasis a)) i) ^ 2 =
        hM.eigenvalues a ^ 2 * ∑ i, (hM.eigenvectorBasis a).ofLp i ^ 2 := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by simp [mul_pow]
    rw [this, hnorm_v, mul_one]
  rw [hlhs, hnorm_v, mul_one] at hmv
  have : |hM.eigenvalues a| ^ 2 ≤ c ^ 2 := by simpa [sq_abs] using hmv
  nlinarith only [this, abs_nonneg (hM.eigenvalues a), hc]

private theorem chebyshev_T_eval_half_add_inv {α : ℝ} (hα : α ≠ 0) :
    ∀ n : ℕ, (Polynomial.Chebyshev.T ℝ n).eval ((α + α⁻¹) / 2) = (α ^ n + (α⁻¹) ^ n) / 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      have hcast : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
      have hcast1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      rw [hcast, Polynomial.Chebyshev.T_add_two, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, ← hcast1,
        ih (k + 1) (by omega), ih k (by omega)]
      have hmul : α * α⁻¹ = 1 := mul_inv_cancel₀ hα
      have h1 : α ^ (k + 2) = α * α ^ (k + 1) := by rw [pow_succ']
      have h2 : (α⁻¹) ^ (k + 2) = α⁻¹ * (α⁻¹) ^ (k + 1) := by rw [pow_succ']
      have h3 : α * (α⁻¹) ^ (k + 1) = (α⁻¹) ^ k := by
        rw [pow_succ', ← mul_assoc, hmul, one_mul]
      have h4 : α⁻¹ * α ^ (k + 1) = α ^ k := by
        rw [pow_succ', ← mul_assoc, mul_comm α⁻¹, hmul, one_mul]
      linear_combination (1 / 2 : ℝ) * h1 + (1 / 2 : ℝ) * h2 +
        (1 / 2 : ℝ) * h3 + (1 / 2 : ℝ) * h4

private theorem chebyshev_T_ge_one_and_mono (n : ℕ) :
    ∀ {x y : ℝ}, 1 ≤ x → x ≤ y →
      1 ≤ (Polynomial.Chebyshev.T ℝ n).eval x ∧
      (Polynomial.Chebyshev.T ℝ n).eval x ≤ (Polynomial.Chebyshev.T ℝ n).eval y ∧
      (Polynomial.Chebyshev.T ℝ (n + 1 : ℕ)).eval x - (Polynomial.Chebyshev.T ℝ n).eval x ≥
        (2 * (n : ℝ) + 1) * (x - 1) ∧
      (Polynomial.Chebyshev.T ℝ (n + 1 : ℕ)).eval x - (Polynomial.Chebyshev.T ℝ n).eval x ≤
        (Polynomial.Chebyshev.T ℝ (n + 1 : ℕ)).eval y - (Polynomial.Chebyshev.T ℝ n).eval y := by
  induction n with
  | zero =>
    intro x y hx hxy
    simp only [Nat.cast_zero, Polynomial.Chebyshev.T_zero, Polynomial.eval_one, zero_add,
      Nat.cast_one, Polynomial.Chebyshev.T_one, Polynomial.eval_X]
    exact ⟨le_rfl, le_rfl, by linarith, by linarith⟩
  | succ n ih =>
    intro x y hx hxy
    have hp := ih hx hxy
    have hrec (t : ℝ) : (Polynomial.Chebyshev.T ℝ (n + 2 : ℕ)).eval t =
        2 * t * (Polynomial.Chebyshev.T ℝ (n + 1 : ℕ)).eval t -
          (Polynomial.Chebyshev.T ℝ n).eval t := by
      have hc2 : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
      have hc1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
      rw [hc2, Polynomial.Chebyshev.T_add_two, ← hc1]
      simp
    have h1 : 1 ≤ (Polynomial.Chebyshev.T ℝ (n + 1 : ℕ)).eval x := by
      nlinarith only [hp.1, hp.2.2.1, hx]
    have h2 : (Polynomial.Chebyshev.T ℝ (n + 1 : ℕ)).eval x ≤
        (Polynomial.Chebyshev.T ℝ (n + 1 : ℕ)).eval y := by linarith only [hp.2.1, hp.2.2.2]
    refine ⟨h1, h2, ?_, ?_⟩
    · have hcast : (2 * ((n + 1 : ℕ) : ℝ) + 1) * (x - 1) = (2 * (n : ℝ) + 3) * (x - 1) := by
        push_cast; ring
      rw [hrec x, hcast]; nlinarith only [h1, hp.2.2.1, hx]
    · rw [hrec x, hrec y]; nlinarith only [h1, h2, hp.2.2.2, hx, hxy]

private theorem chebyshev_T_step_mono (n : ℕ) {z : ℝ} (hz : 1 ≤ z) :
    (Polynomial.Chebyshev.T ℝ n).eval z ≤ (Polynomial.Chebyshev.T ℝ (n + 1 : ℕ)).eval z := by
  have h := chebyshev_T_ge_one_and_mono n hz le_rfl
  have hnn : 0 ≤ (2 * (n : ℝ) + 1) * (z - 1) := mul_nonneg (by positivity) (sub_nonneg.2 hz)
  linarith only [h.2.2.1, hnn]

private theorem chebyshev_T_abs_le_at_ge_one (n : ℕ) {t z : ℝ} (hz : 1 ≤ z) (ht : |t| ≤ z) :
    |(Polynomial.Chebyshev.T ℝ n).eval t| ≤ (Polynomial.Chebyshev.T ℝ n).eval z := by
  by_cases h1 : |t| ≤ 1
  · have hcos : |(Polynomial.Chebyshev.T ℝ n).eval t| ≤ 1 := by
      rw [← Real.cos_arccos (abs_le.1 h1).1 (abs_le.1 h1).2, Polynomial.Chebyshev.T_real_cos]
      exact Real.abs_cos_le_one _
    exact hcos.trans (chebyshev_T_ge_one_and_mono n hz le_rfl).1
  · push Not at h1
    have habs_eq : |(Polynomial.Chebyshev.T ℝ n).eval t| =
        (Polynomial.Chebyshev.T ℝ n).eval |t| := by
      rcases le_total 0 t with ht0 | ht0
      · have hgt : 1 ≤ t := by linarith [abs_of_nonneg ht0, h1]
        have hpos : 0 ≤ (Polynomial.Chebyshev.T ℝ n).eval t :=
          by linarith [(chebyshev_T_ge_one_and_mono n hgt le_rfl).1]
        rw [abs_of_nonneg ht0, abs_of_nonneg hpos]
      · have hgt : 1 ≤ -t := by linarith [abs_of_nonpos ht0, h1]
        rw [abs_of_nonpos ht0]
        have hneg := Polynomial.Chebyshev.T_eval_neg (R := ℝ) (n : ℤ) (-t)
        rw [neg_neg] at hneg
        rw [hneg, abs_mul]
        have hunit : |((n : ℤ).negOnePow : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (n : ℤ).negOnePow with h | h <;> simp [h]
        have hpos : 0 ≤ (Polynomial.Chebyshev.T ℝ n).eval (-t) :=
          by linarith [(chebyshev_T_ge_one_and_mono n hgt le_rfl).1]
        rw [hunit, one_mul, abs_of_nonneg hpos]
    rw [habs_eq]
    exact (chebyshev_T_ge_one_and_mono n h1.le ht).2.1

private theorem chebyshev_U_add_two_eq_two_mul_T_add_U (n : ℕ) :
    Polynomial.Chebyshev.U ℝ (n + 2 : ℕ) =
      2 * Polynomial.Chebyshev.T ℝ (n + 2 : ℕ) + Polynomial.Chebyshev.U ℝ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      simp only [Nat.cast_zero, zero_add, Nat.cast_ofNat, Polynomial.Chebyshev.U_two,
        Polynomial.Chebyshev.T_two, Polynomial.Chebyshev.U_zero]
      ring
    | 1 =>
      have hU3 : Polynomial.Chebyshev.U ℝ (3 : ℕ) =
          2 * Polynomial.X * Polynomial.Chebyshev.U ℝ 2 - Polynomial.Chebyshev.U ℝ 1 := by
        simpa using Polynomial.Chebyshev.U_add_two (R := ℝ) 1
      have hT3 : Polynomial.Chebyshev.T ℝ (3 : ℕ) =
          2 * Polynomial.X * Polynomial.Chebyshev.T ℝ 2 - Polynomial.Chebyshev.T ℝ 1 := by
        simpa using Polynomial.Chebyshev.T_add_two (R := ℝ) 1
      simp only [Nat.cast_one]
      rw [hU3, hT3, Polynomial.Chebyshev.U_two, Polynomial.Chebyshev.U_one,
        Polynomial.Chebyshev.T_two, Polynomial.Chebyshev.T_one]
      ring
    | k + 2 =>
      have hc4 : ((k + 4 : ℕ) : ℤ) = ((k + 2 : ℕ) : ℤ) + 2 := by push_cast; ring
      have hc3 : ((k + 3 : ℕ) : ℤ) = ((k + 2 : ℕ) : ℤ) + 1 := by push_cast; ring
      have hc2 : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
      have hc1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      have hU4 : Polynomial.Chebyshev.U ℝ (k + 4 : ℕ) =
          2 * Polynomial.X * Polynomial.Chebyshev.U ℝ (k + 3 : ℕ) -
            Polynomial.Chebyshev.U ℝ (k + 2 : ℕ) := by
        rw [hc4, Polynomial.Chebyshev.U_add_two, ← hc3]
      have hT4 : Polynomial.Chebyshev.T ℝ (k + 4 : ℕ) =
          2 * Polynomial.X * Polynomial.Chebyshev.T ℝ (k + 3 : ℕ) -
            Polynomial.Chebyshev.T ℝ (k + 2 : ℕ) := by
        rw [hc4, Polynomial.Chebyshev.T_add_two, ← hc3]
      have hU2 : Polynomial.Chebyshev.U ℝ (k + 2 : ℕ) =
          2 * Polynomial.X * Polynomial.Chebyshev.U ℝ (k + 1 : ℕ) -
            Polynomial.Chebyshev.U ℝ k := by
        rw [hc2, Polynomial.Chebyshev.U_add_two, ← hc1]
      have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      conv_lhs => rw [hU4, ih1, ih0]
      rw [hT4, hU2]
      ring

private theorem chebyshev_U_abs_le (n : ℕ) {t z : ℝ} (hz : 1 ≤ z) (ht : |t| ≤ z) :
    |(Polynomial.Chebyshev.U ℝ n).eval t| ≤
      2 * ((n + 1 : ℕ) : ℝ) * (Polynomial.Chebyshev.T ℝ n).eval z := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      simp only [Nat.cast_zero, Polynomial.Chebyshev.U_zero, Polynomial.eval_one, abs_one,
        zero_add, Nat.cast_one, Polynomial.Chebyshev.T_zero]
      norm_num
    | 1 =>
      simp only [Nat.cast_one, Polynomial.Chebyshev.U_one, Polynomial.eval_mul,
        Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.Chebyshev.T_one, abs_mul,
        abs_of_pos (two_pos : (0 : ℝ) < 2)]
      push_cast; linarith
    | k + 2 =>
      rw [chebyshev_U_add_two_eq_two_mul_T_add_U k, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_ofNat]
      have hT := chebyshev_T_abs_le_at_ge_one (k + 2) hz ht
      have hU := ih k (by omega)
      have hmono : (Polynomial.Chebyshev.T ℝ k).eval z ≤
          (Polynomial.Chebyshev.T ℝ (k + 2 : ℕ)).eval z :=
        (chebyshev_T_step_mono k hz).trans (chebyshev_T_step_mono (k + 1) hz)
      have hT_nn : 0 ≤ (Polynomial.Chebyshev.T ℝ (k + 2 : ℕ)).eval z :=
        by linarith [(chebyshev_T_ge_one_and_mono (k + 2) hz le_rfl).1]
      calc |2 * (Polynomial.Chebyshev.T ℝ (k + 2 : ℕ)).eval t +
              (Polynomial.Chebyshev.U ℝ k).eval t|
          ≤ |2 * (Polynomial.Chebyshev.T ℝ (k + 2 : ℕ)).eval t| +
              |(Polynomial.Chebyshev.U ℝ k).eval t| := abs_add_le _ _
        _ = 2 * |(Polynomial.Chebyshev.T ℝ (k + 2 : ℕ)).eval t| +
              |(Polynomial.Chebyshev.U ℝ k).eval t| := by
            rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        _ ≤ 2 * (Polynomial.Chebyshev.T ℝ (k + 2 : ℕ)).eval z +
              2 * ((k + 1 : ℕ) : ℝ) * (Polynomial.Chebyshev.T ℝ k).eval z :=
            add_le_add (by linarith) hU
        _ ≤ 2 * (Polynomial.Chebyshev.T ℝ (k + 2 : ℕ)).eval z +
              2 * ((k + 1 : ℕ) : ℝ) * (Polynomial.Chebyshev.T ℝ (k + 2 : ℕ)).eval z :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hmono (by positivity))
        _ ≤ 2 * ((k + 2 + 1 : ℕ) : ℝ) * (Polynomial.Chebyshev.T ℝ (k + 2 : ℕ)).eval z := by
            have hc : 2 + 2 * ((k + 1 : ℕ) : ℝ) ≤ 2 * ((k + 2 + 1 : ℕ) : ℝ) := by
              push_cast; linarith
            nlinarith only [hc, hT_nn]

private theorem aeval_T_sub_aeval_T {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) : ∀ r : ℕ, 1 ≤ r →
      Polynomial.aeval A (Polynomial.Chebyshev.T ℝ r) -
          Polynomial.aeval B (Polynomial.Chebyshev.T ℝ r) =
        Polynomial.aeval A (Polynomial.Chebyshev.U ℝ (r - 1 : ℕ)) * (A - B) +
          ∑ j ∈ Ico 1 r, (2 : ℝ) •
            (Polynomial.aeval A (Polynomial.Chebyshev.U ℝ (r - 1 - j : ℕ)) * (A - B) *
              Polynomial.aeval B (Polynomial.Chebyshev.T ℝ j)) := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr
    match r with
    | 0 => omega
    | 1 =>
      simp [Polynomial.Chebyshev.T_one, Polynomial.Chebyshev.U_zero]
    | 2 =>
      have hIco : Ico 1 2 = {1} := by decide
      rw [hIco, sum_singleton, show (2 - 1 : ℕ) = 1 by rfl, show (1 - 1 : ℕ) = 0 by rfl]
      simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, Polynomial.Chebyshev.T_two,
        Polynomial.Chebyshev.U_one, Polynomial.Chebyshev.U_zero, Polynomial.Chebyshev.T_one,
        map_sub, map_mul, map_ofNat, map_pow, map_one, Polynomial.aeval_X, one_mul,
        Algebra.smul_def]
      noncomm_ring
    | k + 3 =>
      have hc3 : ((k + 3 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) + 2 := by push_cast; ring
      have hc2 : ((k + 2 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
      have hTA : Polynomial.aeval A (Polynomial.Chebyshev.T ℝ (k + 3 : ℕ)) =
          (2 : ℝ) • (A * Polynomial.aeval A (Polynomial.Chebyshev.T ℝ (k + 2 : ℕ))) -
            Polynomial.aeval A (Polynomial.Chebyshev.T ℝ (k + 1 : ℕ)) := by
        rw [hc3, Polynomial.Chebyshev.T_add_two, ← hc2]
        simp only [map_sub, map_mul, map_ofNat, Polynomial.aeval_X, Algebra.smul_def, mul_assoc]
      have hTB : Polynomial.aeval B (Polynomial.Chebyshev.T ℝ (k + 3 : ℕ)) =
          (2 : ℝ) • (B * Polynomial.aeval B (Polynomial.Chebyshev.T ℝ (k + 2 : ℕ))) -
            Polynomial.aeval B (Polynomial.Chebyshev.T ℝ (k + 1 : ℕ)) := by
        rw [hc3, Polynomial.Chebyshev.T_add_two, ← hc2]
        simp only [map_sub, map_mul, map_ofNat, Polynomial.aeval_X, Algebra.smul_def, mul_assoc]
      have hstep : Polynomial.aeval A (Polynomial.Chebyshev.T ℝ (k + 3 : ℕ)) -
            Polynomial.aeval B (Polynomial.Chebyshev.T ℝ (k + 3 : ℕ)) =
          (2 : ℝ) • (A * (Polynomial.aeval A (Polynomial.Chebyshev.T ℝ (k + 2 : ℕ)) -
              Polynomial.aeval B (Polynomial.Chebyshev.T ℝ (k + 2 : ℕ)))) +
          (2 : ℝ) • ((A - B) * Polynomial.aeval B (Polynomial.Chebyshev.T ℝ (k + 2 : ℕ))) -
          (Polynomial.aeval A (Polynomial.Chebyshev.T ℝ (k + 1 : ℕ)) -
              Polynomial.aeval B (Polynomial.Chebyshev.T ℝ (k + 1 : ℕ))) := by
        rw [hTA, hTB]
        simp only [mul_sub, sub_mul, smul_sub]
        abel
      have hU_rec (m : ℕ) :
          (2 : ℝ) • (A * Polynomial.aeval A (Polynomial.Chebyshev.U ℝ (m + 1 : ℕ))) -
            Polynomial.aeval A (Polynomial.Chebyshev.U ℝ m) =
          Polynomial.aeval A (Polynomial.Chebyshev.U ℝ (m + 2 : ℕ)) := by
        have hm2 : ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 := by push_cast; ring
        have hm1 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
        rw [hm2, Polynomial.Chebyshev.U_add_two, ← hm1]
        simp only [map_sub, map_mul, map_ofNat, Polynomial.aeval_X, Algebra.smul_def, mul_assoc]
      have ih2 := ih (k + 2) (by omega) (by omega)
      have ih1 := ih (k + 1) (by omega) (by omega)
      rw [hstep, ih2, ih1]
      have hIco2 : Ico 1 (k + 2) = insert (k + 1) (Ico 1 (k + 1)) := by
        ext j; simp only [mem_Ico, mem_insert]; omega
      have hIco3 : Ico 1 (k + 3) = insert (k + 2) (insert (k + 1) (Ico 1 (k + 1))) := by
        ext j; simp only [mem_Ico, mem_insert]; omega
      rw [hIco2, sum_insert (by simp), hIco3, sum_insert (by simp), sum_insert (by simp)]
      have hlead :
          (2 : ℝ) • (A * (Polynomial.aeval A (Polynomial.Chebyshev.U ℝ (k + 1 : ℕ)) * (A - B))) -
            Polynomial.aeval A (Polynomial.Chebyshev.U ℝ k) * (A - B) =
          Polynomial.aeval A (Polynomial.Chebyshev.U ℝ (k + 2 : ℕ)) * (A - B) := by
        rw [← mul_assoc, ← smul_mul_assoc, ← sub_mul, hU_rec k]
      have hmid_k1 :
          (2 : ℝ) • (A * (2 : ℝ) • (Polynomial.aeval A (Polynomial.Chebyshev.U ℝ (0 : ℕ)) *
            (A - B) * Polynomial.aeval B (Polynomial.Chebyshev.T ℝ (k + 1 : ℕ)))) =
          (2 : ℝ) • (Polynomial.aeval A (Polynomial.Chebyshev.U ℝ (1 : ℕ)) *
            (A - B) * Polynomial.aeval B (Polynomial.Chebyshev.T ℝ (k + 1 : ℕ))) := by
        simp only [Nat.cast_zero, Polynomial.Chebyshev.U_zero, map_one, one_mul, Nat.cast_one,
          Polynomial.Chebyshev.U_one, map_mul, map_ofNat, Polynomial.aeval_X, Algebra.smul_def,
          mul_assoc]
        noncomm_ring
      have hmid_k2 :
          (2 : ℝ) • ((A - B) * Polynomial.aeval B (Polynomial.Chebyshev.T ℝ (k + 2 : ℕ))) =
          (2 : ℝ) • (Polynomial.aeval A (Polynomial.Chebyshev.U ℝ (0 : ℕ)) *
            (A - B) * Polynomial.aeval B (Polynomial.Chebyshev.T ℝ (k + 2 : ℕ))) := by
        simp [Polynomial.Chebyshev.U_zero]
      have hsum_combine :
          (2 : ℝ) • (A * ∑ j ∈ Ico 1 (k + 1), (2 : ℝ) •
            (Polynomial.aeval A (Polynomial.Chebyshev.U ℝ (k + 1 - j : ℕ)) * (A - B) *
              Polynomial.aeval B (Polynomial.Chebyshev.T ℝ j))) -
          (∑ j ∈ Ico 1 (k + 1), (2 : ℝ) •
            (Polynomial.aeval A (Polynomial.Chebyshev.U ℝ (k - j : ℕ)) * (A - B) *
              Polynomial.aeval B (Polynomial.Chebyshev.T ℝ j))) =
          ∑ j ∈ Ico 1 (k + 1), (2 : ℝ) •
            (Polynomial.aeval A (Polynomial.Chebyshev.U ℝ (k + 2 - j : ℕ)) * (A - B) *
              Polynomial.aeval B (Polynomial.Chebyshev.T ℝ j)) := by
        rw [Matrix.mul_sum, smul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun j hj => ?_
        have hjk : j ≤ k := by have := (mem_Ico.1 hj).2; omega
        set d := k - j
        have hd1 : k + 1 - j = d + 1 := by omega
        have hd2 : k + 2 - j = d + 2 := by omega
        rw [hd1, hd2]
        have hrec := hU_rec d
        calc (2 : ℝ) • (A * (2 : ℝ) •
                (Polynomial.aeval A (Polynomial.Chebyshev.U ℝ (d + 1 : ℕ)) *
                  (A - B) * Polynomial.aeval B (Polynomial.Chebyshev.T ℝ j))) -
              (2 : ℝ) • (Polynomial.aeval A (Polynomial.Chebyshev.U ℝ d) *
                (A - B) * Polynomial.aeval B (Polynomial.Chebyshev.T ℝ j))
            = (2 : ℝ) • ((2 : ℝ) • (A * Polynomial.aeval A (Polynomial.Chebyshev.U ℝ (d + 1 : ℕ))) *
                (A - B) * Polynomial.aeval B (Polynomial.Chebyshev.T ℝ j) -
                Polynomial.aeval A (Polynomial.Chebyshev.U ℝ d) *
                  (A - B) * Polynomial.aeval B (Polynomial.Chebyshev.T ℝ j)) := by
              rw [mul_smul_comm, ← smul_sub, smul_mul_assoc, smul_mul_assoc]
              simp only [mul_assoc]
          _ = (2 : ℝ) • (((2 : ℝ) •
                (A * Polynomial.aeval A (Polynomial.Chebyshev.U ℝ (d + 1 : ℕ))) -
                Polynomial.aeval A (Polynomial.Chebyshev.U ℝ d)) *
                (A - B) * Polynomial.aeval B (Polynomial.Chebyshev.T ℝ j)) := by
              rw [← sub_mul, ← sub_mul]
          _ = (2 : ℝ) • (Polynomial.aeval A (Polynomial.Chebyshev.U ℝ (d + 2 : ℕ)) *
                (A - B) * Polynomial.aeval B (Polynomial.Chebyshev.T ℝ j)) := by rw [hrec]
      have h1 : k + 2 - 1 = k + 1 := by omega
      have h2 : k + 1 - 1 = k := by omega
      have h3 : k + 3 - 1 = k + 2 := by omega
      have h4 : k + 1 - (k + 1) = 0 := by omega
      have h5 : k + 2 - (k + 2) = 0 := by omega
      have h6 : k + 2 - (k + 1) = 1 := by omega
      simp only [h1, h2, h3, h4, h5, h6, Matrix.mul_add, smul_add]
      rw [← hlead, ← hmid_k1, ← hmid_k2, ← hsum_combine]
      abel

/-- Explicit real Chebyshev filter polynomial `q(t) = T_m((1 + δ^2 - 2 t^2) / (1 - δ^2)) / c_norm`
together with its spectral accuracy and non-commuting matrix Lipschitz bound. -/
theorem chebyshev_filter_mat_spec {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (m : ℕ) (hm_lo : 2 / δ ≤ (m : ℝ)) (hm_hi : (m : ℝ) * δ ≤ 3) :
    ∃ q : ℝ[X],
      q.natDegree ≤ 2 * m ∧
      q.eval 0 = 1 ∧
      (∀ t : ℝ, |t| ≤ 1 → |q.eval t| ≤ 1) ∧
      (∀ t : ℝ, δ ≤ |t| → |t| ≤ 1 → |q.eval t| ≤ 1 / 4) ∧
      (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {H₁ H₂ : Matrix ι ι ℝ} {ε : ℝ},
        0 ≤ ε → H₁.IsHermitian → H₂.IsHermitian →
        OpNormLe H₁ 1 → OpNormLe H₂ 1 → OpNormLe (H₁ - H₂) ε →
        OpNormLe (Polynomial.aeval H₁ q - Polynomial.aeval H₂ q)
          (24 * ((m : ℝ) ^ 2) * Real.exp 24 * ε)) := by
  have hm_pos : 1 ≤ m := by
    have : (4 : ℝ) ≤ (m : ℝ) := by
      have : (4 : ℝ) ≤ 2 / δ := by rw [le_div_iff₀ hδ0]; linarith
      linarith
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (m : ℝ))
  set d0 : ℝ := 1 - δ ^ 2
  have hd0_ge : 3 / 4 ≤ d0 := by dsimp only [d0]; nlinarith
  have hd0_pos : 0 < d0 := by linarith
  set z₀ : ℝ := (1 + δ ^ 2) / d0
  have hz₀_ge1 : 1 ≤ z₀ := by
    dsimp only [z₀, d0]; rw [one_le_div hd0_pos]; nlinarith
  have hz₀_ge_gap : 1 + 2 * δ ^ 2 ≤ z₀ := by
    dsimp only [z₀, d0]; rw [le_div_iff₀ hd0_pos]; nlinarith [pow_nonneg hδ0.le 4]
  set α : ℝ := (1 + δ) / (1 - δ)
  have hα_pos : 0 < α := div_pos (by linarith) (by linarith)
  have hz₀_eq_α : z₀ = (α + α⁻¹) / 2 := by
    dsimp only [z₀, d0, α]
    have h1 : 1 - δ ≠ 0 := by linarith
    have h2 : 1 + δ ≠ 0 := by linarith
    have h3 : 1 - δ ^ 2 ≠ 0 := by nlinarith
    field_simp [h1, h2, h3]; ring
  have hα_le_exp : α ≤ Real.exp (4 * δ) := by
    have h1 : α ≤ 1 + 4 * δ := by
      dsimp only [α]; rw [div_le_iff₀ (by linarith)]; nlinarith
    exact h1.trans (by simpa [add_comm] using Real.add_one_le_exp (4 * δ))
  have hT_z0_ub (j : ℕ) (hj : j ≤ m) :
      (Polynomial.Chebyshev.T ℝ j).eval z₀ ≤ Real.exp 12 := by
    rw [hz₀_eq_α, chebyshev_T_eval_half_add_inv hα_pos.ne' j]
    have hα_ge1 : 1 ≤ α := by dsimp only [α]; rw [one_le_div (by linarith)]; linarith
    have hinv_le : (α⁻¹) ^ j ≤ α ^ j :=
      pow_le_pow_left₀ (by positivity) ((inv_le_one_of_one_le₀ hα_ge1).trans hα_ge1) j
    calc (α ^ j + (α⁻¹) ^ j) / 2 ≤ α ^ j := by linarith
      _ ≤ (Real.exp (4 * δ)) ^ j := pow_le_pow_left₀ hα_pos.le hα_le_exp j
      _ = Real.exp ((j : ℝ) * (4 * δ)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp 12 := by
          refine Real.exp_le_exp.2 ?_
          have hjR : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj
          nlinarith [hδ0.le]
  set c_norm : ℝ := (Polynomial.Chebyshev.T ℝ m).eval z₀
  have hc_ge9 : 9 ≤ c_norm := by
    have hquad : ∀ k : ℕ, 1 + (k : ℝ) ^ 2 * (z₀ - 1) ≤ (Polynomial.Chebyshev.T ℝ k).eval z₀ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep := (chebyshev_T_ge_one_and_mono k hz₀_ge1 le_rfl).2.2.1
        have hcast : ((k + 1 : ℕ) : ℝ) ^ 2 = (k : ℝ) ^ 2 + 2 * (k : ℝ) + 1 := by
          push_cast; ring
        rw [hcast]; nlinarith only [ih, hstep]
    have hm2 : 4 / δ ^ 2 ≤ (m : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hm_lo 2
      rw [div_pow] at this; norm_num at this; exact this
    have h8 : 8 ≤ (m : ℝ) ^ 2 * (z₀ - 1) := by
      have hmul : 4 / δ ^ 2 * (2 * δ ^ 2) = 8 := by field_simp [hδ0.ne']; ring
      have hle := mul_le_mul hm2 (by linarith : 2 * δ ^ 2 ≤ z₀ - 1) (by positivity) (by positivity)
      linarith
    linarith [hquad m]
  have hc_pos : 0 < c_norm := by linarith
  let s_poly : ℝ[X] :=
    Polynomial.C d0⁻¹ * (Polynomial.C (1 + δ ^ 2) - Polynomial.C 2 * Polynomial.X ^ 2)
  let q : ℝ[X] := Polynomial.C c_norm⁻¹ * (Polynomial.Chebyshev.T ℝ m).comp s_poly
  have hs_eval (t : ℝ) : s_poly.eval t = (1 + δ ^ 2 - 2 * t ^ 2) / d0 := by
    simp only [s_poly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, div_eq_inv_mul]
  have hs_deg : s_poly.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_sub_le _ _).trans
      (max_le (by simp) ?_))
    exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 2)
  refine ⟨q, ?_, ?_, ?_, ?_, ?_⟩
  · refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_comp_le.trans ?_)
    have hTm : (Polynomial.Chebyshev.T ℝ m).natDegree ≤ m := by
      rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
    calc (Polynomial.Chebyshev.T ℝ m).natDegree * s_poly.natDegree ≤ m * 2 :=
          Nat.mul_le_mul hTm hs_deg
      _ = 2 * m := mul_comm m 2
  · simp only [q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, hs_eval]
    have h0 : (1 + δ ^ 2 - 2 * (0 : ℝ) ^ 2) / d0 = z₀ := by simp [z₀]
    rw [h0]; exact inv_mul_cancel₀ hc_pos.ne'
  · intro t ht
    simp only [q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, hs_eval]
    rw [abs_mul, abs_inv, abs_of_pos hc_pos, inv_mul_le_iff₀ hc_pos, mul_one]
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [abs_le.1 ht]
    have hs_abs : |(1 + δ ^ 2 - 2 * t ^ 2) / d0| ≤ z₀ := by
      rw [abs_div, abs_of_pos hd0_pos]
      refine div_le_div_of_nonneg_right ?_ hd0_pos.le
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg t]
    exact chebyshev_T_abs_le_at_ge_one m hz₀_ge1 hs_abs
  · intro t hδt ht
    simp only [q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, hs_eval]
    rw [abs_mul, abs_inv, abs_of_pos hc_pos, inv_mul_le_iff₀ hc_pos]
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [abs_le.1 ht]
    have htsq : δ ^ 2 ≤ t ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ hδ0.le hδt 2
    have hs_ge : -1 ≤ (1 + δ ^ 2 - 2 * t ^ 2) / d0 := by
      rw [le_div_iff₀ hd0_pos]; dsimp only [d0]; nlinarith
    have hs_le : (1 + δ ^ 2 - 2 * t ^ 2) / d0 ≤ 1 := by
      rw [div_le_iff₀ hd0_pos]; dsimp only [d0]; nlinarith
    have hbd : |(Polynomial.Chebyshev.T ℝ m).eval ((1 + δ ^ 2 - 2 * t ^ 2) / d0)| ≤ 1 := by
      rw [← Real.cos_arccos hs_ge hs_le, Polynomial.Chebyshev.T_real_cos]
      exact Real.abs_cos_le_one _
    linarith
  · intro ι _ _ H₁ H₂ ε hε hH₁ hH₂ hN₁ hN₂ hdiff
    set A : Matrix ι ι ℝ := Polynomial.aeval H₁ s_poly
    set B : Matrix ι ι ℝ := Polynomial.aeval H₂ s_poly
    have hA_eq : A = d0⁻¹ • ((1 + δ ^ 2) • (1 : Matrix ι ι ℝ) - (2 : ℝ) • (H₁ * H₁)) := by
      simp [A, s_poly, Algebra.smul_def, pow_two, mul_sub]
    have hB_eq : B = d0⁻¹ • ((1 + δ ^ 2) • (1 : Matrix ι ι ℝ) - (2 : ℝ) • (H₂ * H₂)) := by
      simp [B, s_poly, Algebra.smul_def, pow_two, mul_sub]
    have hA_herm : A.IsHermitian := by
      rw [hA_eq, Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_mul, hH₁.eq]
      simp
    have hB_herm : B.IsHermitian := by
      rw [hB_eq, Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_mul, hH₂.eq]
      simp
    have hA_op : OpNormLe A z₀ := by
      refine opNormLe_aeval_of_hermitian hH₁ s_poly fun a => ?_
      rw [hs_eval, abs_div, abs_of_pos hd0_pos]
      refine div_le_div_of_nonneg_right ?_ hd0_pos.le
      have hle1 := hermitian_abs_eigenvalue_le_of_opNormLe hH₁ zero_le_one hN₁ a
      have hsq : hH₁.eigenvalues a ^ 2 ≤ 1 := by nlinarith [abs_le.1 hle1]
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (hH₁.eigenvalues a)]
    have hB_op : OpNormLe B z₀ := by
      refine opNormLe_aeval_of_hermitian hH₂ s_poly fun a => ?_
      rw [hs_eval, abs_div, abs_of_pos hd0_pos]
      refine div_le_div_of_nonneg_right ?_ hd0_pos.le
      have hle1 := hermitian_abs_eigenvalue_le_of_opNormLe hH₂ zero_le_one hN₂ a
      have hsq : hH₂.eigenvalues a ^ 2 ≤ 1 := by nlinarith [abs_le.1 hle1]
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (hH₂.eigenvalues a)]
    have hAB_diff : OpNormLe (A - B) (6 * ε) := by
      have hrew : A - B = (-(2 * d0⁻¹)) • (H₁ * (H₁ - H₂) + (H₁ - H₂) * H₂) := by
        rw [hA_eq, hB_eq]
        have hsq_diff : H₁ * (H₁ - H₂) + (H₁ - H₂) * H₂ = H₁ * H₁ - H₂ * H₂ := by
          simp only [mul_sub, sub_mul]; abel
        rw [hsq_diff]
        simp only [smul_sub, smul_smul, neg_smul]
        rw [show d0⁻¹ * 2 = 2 * d0⁻¹ by ring]
        abel
      have h1 : OpNormLe (H₁ * (H₁ - H₂)) (1 * ε) := opNormLe_mul hN₁ hdiff
      have h2 : OpNormLe ((H₁ - H₂) * H₂) (ε * 1) := opNormLe_mul hdiff hN₂
      have h3 : OpNormLe (H₁ * (H₁ - H₂) + (H₁ - H₂) * H₂) (2 * ε) := by
        simpa [two_mul] using opNormLe_add hε hε (by simpa using h1) (by simpa using h2)
      have h4 := opNormLe_smul (a := -(2 * d0⁻¹)) h3
      rw [← hrew] at h4
      intro v
      have hcoeff : |-(2 * d0⁻¹)| * (2 * ε) ≤ 6 * ε := by
        rw [abs_neg, abs_of_pos (by positivity : 0 < 2 * d0⁻¹)]
        have hinv : d0⁻¹ ≤ 4 / 3 := by
          rw [inv_le_comm₀ hd0_pos (by norm_num)]; linarith
        nlinarith [hε]
      calc ∑ i, ((A - B) *ᵥ v) i ^ 2 ≤ (|-(2 * d0⁻¹)| * (2 * ε)) ^ 2 * ∑ j, v j ^ 2 := h4 v
        _ ≤ (6 * ε) ^ 2 * ∑ j, v j ^ 2 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcoeff 2)
              (sum_nonneg fun _ _ => sq_nonneg _)
    have hU_op (k : ℕ) (hk : k < m) :
        OpNormLe (Polynomial.aeval A (Polynomial.Chebyshev.U ℝ k))
          (2 * (m : ℝ) * Real.exp 12) := by
      refine opNormLe_aeval_of_hermitian hA_herm _ fun a => ?_
      have h1 := chebyshev_U_abs_le k hz₀_ge1
        (hermitian_abs_eigenvalue_le_of_opNormLe hA_herm (by linarith) hA_op a)
      have h2 := hT_z0_ub k hk.le
      have hk_le : ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk
      have hT_nn : 0 ≤ (Polynomial.Chebyshev.T ℝ k).eval z₀ :=
        by linarith [(chebyshev_T_ge_one_and_mono k hz₀_ge1 le_rfl).1]
      calc |(Polynomial.Chebyshev.U ℝ k).eval (hA_herm.eigenvalues a)|
          ≤ 2 * ((k + 1 : ℕ) : ℝ) * (Polynomial.Chebyshev.T ℝ k).eval z₀ := h1
        _ ≤ 2 * (m : ℝ) * Real.exp 12 := by
            have hstep := mul_le_mul hk_le h2 hT_nn (Nat.cast_nonneg m)
            linarith
    have hT_op (j : ℕ) (hj : j ≤ m) :
        OpNormLe (Polynomial.aeval B (Polynomial.Chebyshev.T ℝ j)) (Real.exp 12) := by
      refine opNormLe_aeval_of_hermitian hB_herm _ fun a => ?_
      exact (chebyshev_T_abs_le_at_ge_one j hz₀_ge1
        (hermitian_abs_eigenvalue_le_of_opNormLe hB_herm (by linarith) hB_op a)).trans
        (hT_z0_ub j hj)
    have hdiff_T :
        OpNormLe (Polynomial.aeval A (Polynomial.Chebyshev.T ℝ m) -
            Polynomial.aeval B (Polynomial.Chebyshev.T ℝ m))
          (24 * ((m : ℝ) ^ 2) * Real.exp 24 * ε) := by
      rw [aeval_T_sub_aeval_T A B m hm_pos]
      have hlead :
          OpNormLe (Polynomial.aeval A (Polynomial.Chebyshev.U ℝ (m - 1 : ℕ)) * (A - B))
            (24 * (m : ℝ) * Real.exp 24 * ε) := by
        have h1 := opNormLe_mul (hU_op (m - 1) (by omega)) hAB_diff
        intro v
        have hcoeff : 2 * (m : ℝ) * Real.exp 12 * (6 * ε) ≤
            24 * (m : ℝ) * Real.exp 24 * ε := by
          have hexp : Real.exp 12 ≤ Real.exp 24 := Real.exp_le_exp.2 (by norm_num)
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          nlinarith [mul_nonneg hm0 hε, Real.exp_pos 12]
        calc ∑ i, ((Polynomial.aeval A (Polynomial.Chebyshev.U ℝ (m - 1 : ℕ)) *
                (A - B)) *ᵥ v) i ^ 2
            ≤ (2 * (m : ℝ) * Real.exp 12 * (6 * ε)) ^ 2 * ∑ j, v j ^ 2 := h1 v
          _ ≤ (24 * (m : ℝ) * Real.exp 24 * ε) ^ 2 * ∑ j, v j ^ 2 :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcoeff 2)
                (sum_nonneg fun _ _ => sq_nonneg _)
      have hterm (j : ℕ) (hj : j ∈ Ico 1 m) :
          OpNormLe ((2 : ℝ) •
              (Polynomial.aeval A (Polynomial.Chebyshev.U ℝ (m - 1 - j : ℕ)) * (A - B) *
                Polynomial.aeval B (Polynomial.Chebyshev.T ℝ j)))
            (24 * (m : ℝ) * Real.exp 24 * ε) := by
        have hj_lt : j < m := (mem_Ico.1 hj).2
        have h1 := opNormLe_mul (hU_op (m - 1 - j) (by omega)) hAB_diff
        have h2 := opNormLe_mul h1 (hT_op j hj_lt.le)
        have h3 := opNormLe_smul (a := (2 : ℝ)) h2
        have hcoeff : |(2 : ℝ)| * (2 * (m : ℝ) * Real.exp 12 * (6 * ε) * Real.exp 12) =
            24 * (m : ℝ) * Real.exp 24 * ε := by
          rw [abs_of_pos two_pos]
          have hexp24 : Real.exp 12 * Real.exp 12 = Real.exp 24 := by
            rw [← Real.exp_add]; norm_num
          calc 2 * (2 * (m : ℝ) * Real.exp 12 * (6 * ε) * Real.exp 12)
              = 24 * (m : ℝ) * (Real.exp 12 * Real.exp 12) * ε := by ring
            _ = 24 * (m : ℝ) * Real.exp 24 * ε := by rw [hexp24]
        rwa [hcoeff] at h3
      have hsum := opNormLe_sum (Ico 1 m)
        (fun j => (2 : ℝ) •
          (Polynomial.aeval A (Polynomial.Chebyshev.U ℝ (m - 1 - j : ℕ)) * (A - B) *
            Polynomial.aeval B (Polynomial.Chebyshev.T ℝ j)))
        (fun _ => 24 * (m : ℝ) * Real.exp 24 * ε) (fun _ _ => by positivity) hterm
      have hcomb := opNormLe_add (by positivity) (by positivity) hlead hsum
      have hcard_eq : 24 * (m : ℝ) * Real.exp 24 * ε +
          ∑ _j ∈ Ico 1 m, 24 * (m : ℝ) * Real.exp 24 * ε =
          24 * ((m : ℝ) ^ 2) * Real.exp 24 * ε := by
        rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hm_pos, Nat.cast_one]
        ring
      rwa [hcard_eq] at hcomb
    have hq_diff : Polynomial.aeval H₁ q - Polynomial.aeval H₂ q =
        c_norm⁻¹ • (Polynomial.aeval A (Polynomial.Chebyshev.T ℝ m) -
          Polynomial.aeval B (Polynomial.Chebyshev.T ℝ m)) := by
      simp only [q, A, B, map_mul, Polynomial.aeval_C, Polynomial.aeval_comp,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_sub]
    rw [hq_diff]
    have hsm := opNormLe_smul (a := c_norm⁻¹) hdiff_T
    intro v
    have hinv_le1 : |c_norm⁻¹| ≤ 1 := by
      rw [abs_of_pos (inv_pos.2 hc_pos)]; exact inv_le_one_of_one_le₀ (by linarith)
    have hcoeff : |c_norm⁻¹| * (24 * (m : ℝ) ^ 2 * Real.exp 24 * ε) ≤
        24 * (m : ℝ) ^ 2 * Real.exp 24 * ε :=
      (mul_le_mul_of_nonneg_right hinv_le1 (by positivity)).trans_eq (one_mul _)
    calc ∑ i, ((c_norm⁻¹ • (Polynomial.aeval A (Polynomial.Chebyshev.T ℝ m) -
            Polynomial.aeval B (Polynomial.Chebyshev.T ℝ m))) *ᵥ v) i ^ 2
        ≤ (|c_norm⁻¹| * (24 * (m : ℝ) ^ 2 * Real.exp 24 * ε)) ^ 2 * ∑ j, v j ^ 2 := hsm v
      _ ≤ (24 * (m : ℝ) ^ 2 * Real.exp 24 * ε) ^ 2 * ∑ j, v j ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcoeff 2)
            (sum_nonneg fun _ _ => sq_nonneg _)

/-- Spectral soundness bound: if `H u = (β/2) e₀` with `‖u‖² ≤ τnorm² W`, then a spectral filter
`q` with `|q| ≤ 1` on `[-1, 1]` and `|q| ≤ 1/4` on `δ ≤ |t| ≤ 1` satisfies `‖q(H) e₀‖² ≤ 11/48`. -/
theorem spectral_upper_of_primal_witness {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (hN : OpNormLe H 1)
    {q : ℝ[X]} {e₀ u : ι → ℝ} {β δ τnorm W : ℝ}
    (hτ : 0 < τnorm) (hW : 0 < W)
    (hβ2 : (β / 2) ^ 2 = τnorm ^ 2 / (24 * W))
    (hδ2 : δ ^ 2 = 1 / (144 * W ^ 2))
    (he₀_sq : ∑ a, e₀ a ^ 2 = 1)
    (hq_le1 : ∀ t, |t| ≤ 1 → |q.eval t| ≤ 1)
    (hq_tail : ∀ t, δ ≤ |t| → |t| ≤ 1 → |q.eval t| ≤ 1 / 4)
    (hHu : H *ᵥ u = (β / 2) • e₀)
    (hu_sq : ‖(WithLp.toLp 2 u : EuclideanSpace ℝ ι)‖ ^ 2 ≤ τnorm ^ 2 * W) :
    ∑ a, (Polynomial.aeval H q *ᵥ e₀) a ^ 2 ≤ 11 / 48 := by
  let eigB := hH.eigenvectorBasis
  let lam := hH.eigenvalues
  let E₀ : EuclideanSpace ℝ ι := WithLp.toLp 2 e₀
  let Ufull : EuclideanSpace ℝ ι := WithLp.toLp 2 u
  let c (a : ι) : ℝ := inner ℝ (eigB a) E₀
  have hc_sum : ∑ a, c a ^ 2 = 1 := by
    have h1 := eigB.sum_sq_norm_inner_right E₀
    have h2 : ‖E₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simpa [E₀, Real.norm_eq_abs, sq_abs] using he₀_sq
    simpa [c, Real.norm_eq_abs, sq_abs] using h1.trans h2
  have hlam_le (a : ι) : |lam a| ≤ 1 :=
    hermitian_abs_eigenvalue_le_of_opNormLe hH zero_le_one hN a
  have hsym_inner (a : ι) : (β / 2) * c a = lam a * inner ℝ (eigB a) Ufull := by
    have hH_sym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
    have h1 : inner ℝ (eigB a) (Matrix.toEuclideanLin H Ufull) =
        inner ℝ (Matrix.toEuclideanLin H (eigB a)) Ufull := (hH_sym _ _).symm
    have hL : Matrix.toEuclideanLin H Ufull = (β / 2) • E₀ := by
      apply PiLp.ext; intro i; exact congrFun hHu i
    have hR : Matrix.toEuclideanLin H (eigB a) = lam a • eigB a := by
      apply PiLp.ext; intro i; exact congrFun (hH.mulVec_eigenvectorBasis a) i
    rw [hL, hR, inner_smul_right, inner_smul_left] at h1
    simpa [c] using h1
  let Small := univ.filter fun a => |lam a| ≤ δ
  have hsmall : ∑ a ∈ Small, c a ^ 2 ≤ 1 / 6 := by
    have hterm (a : ι) (ha : a ∈ Small) :
        c a ^ 2 ≤ (1 / (6 * τnorm ^ 2 * W)) * inner ℝ (eigB a) Ufull ^ 2 := by
      have hsq := congrArg (· ^ 2) (hsym_inner a)
      rw [mul_pow, mul_pow] at hsq
      have hlam_sq : lam a ^ 2 ≤ δ ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (mem_filter.1 ha).2 2
      have h1 : (τnorm ^ 2 / (24 * W)) * c a ^ 2 ≤
          (1 / (144 * W ^ 2)) * inner ℝ (eigB a) Ufull ^ 2 := by
        rw [← hβ2, hsq, ← hδ2]
        exact mul_le_mul_of_nonneg_right hlam_sq (sq_nonneg _)
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 24 * W / τnorm ^ 2)
      have hL : 24 * W / τnorm ^ 2 * (τnorm ^ 2 / (24 * W) * c a ^ 2) = c a ^ 2 := by
        field_simp [hW.ne', hτ.ne']
      have hR : 24 * W / τnorm ^ 2 * (1 / (144 * W ^ 2) * inner ℝ (eigB a) Ufull ^ 2) =
          1 / (6 * τnorm ^ 2 * W) * inner ℝ (eigB a) Ufull ^ 2 := by
        field_simp [hW.ne', hτ.ne']; ring
      linarith
    calc ∑ a ∈ Small, c a ^ 2
        ≤ ∑ a ∈ Small, (1 / (6 * τnorm ^ 2 * W)) * inner ℝ (eigB a) Ufull ^ 2 := sum_le_sum hterm
      _ = (1 / (6 * τnorm ^ 2 * W)) * ∑ a ∈ Small, inner ℝ (eigB a) Ufull ^ 2 := (mul_sum ..).symm
      _ ≤ (1 / (6 * τnorm ^ 2 * W)) * ∑ a, ‖inner ℝ (eigB a) Ufull‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc ∑ a ∈ Small, inner ℝ (eigB a) Ufull ^ 2
              ≤ ∑ a, inner ℝ (eigB a) Ufull ^ 2 := sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
            _ = ∑ a, ‖inner ℝ (eigB a) Ufull‖ ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
      _ = (1 / (6 * τnorm ^ 2 * W)) * ‖Ufull‖ ^ 2 := by rw [eigB.sum_sq_norm_inner_right Ufull]
      _ ≤ (1 / (6 * τnorm ^ 2 * W)) * (τnorm ^ 2 * W) :=
          mul_le_mul_of_nonneg_left hu_sq (by positivity)
      _ = 1 / 6 := by field_simp [hW.ne', hτ.ne']
  rw [parseval_aeval_sq hH q e₀, ← sum_sdiff (subset_univ Small)]
  have h1 : ∑ a ∈ Small, q.eval (lam a) ^ 2 * c a ^ 2 ≤ 1 / 6 := by
    calc ∑ a ∈ Small, q.eval (lam a) ^ 2 * c a ^ 2
        ≤ ∑ a ∈ Small, 1 * c a ^ 2 := sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_right (by
            have := pow_le_pow_left₀ (abs_nonneg _) (hq_le1 (lam a) (hlam_le a)) 2
            simpa [sq_abs] using this) (sq_nonneg _)
      _ = ∑ a ∈ Small, c a ^ 2 := by simp
      _ ≤ 1 / 6 := hsmall
  have h2 : ∑ a ∈ univ \ Small, q.eval (lam a) ^ 2 * c a ^ 2 ≤ 1 / 16 := by
    calc ∑ a ∈ univ \ Small, q.eval (lam a) ^ 2 * c a ^ 2
        ≤ ∑ a ∈ univ \ Small, (1 / 16 : ℝ) * c a ^ 2 := sum_le_sum fun a ha =>
          mul_le_mul_of_nonneg_right (by
            have hgt : δ ≤ |lam a| := le_of_not_ge (by simpa [Small] using (mem_sdiff.1 ha).2)
            have := pow_le_pow_left₀ (abs_nonneg _) (hq_tail (lam a) hgt (hlam_le a)) 2
            rw [sq_abs] at this; linarith) (sq_nonneg _)
      _ = (1 / 16 : ℝ) * ∑ a ∈ univ \ Small, c a ^ 2 := (mul_sum ..).symm
      _ ≤ (1 / 16 : ℝ) * ∑ a, c a ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _) (by norm_num)
      _ = 1 / 16 := by rw [hc_sum, mul_one]
  change (∑ a ∈ univ \ Small, q.eval (lam a) ^ 2 * c a ^ 2) +
    (∑ a ∈ Small, q.eval (lam a) ^ 2 * c a ^ 2) ≤ 11 / 48
  linarith only [h1, h2]

/-- Spectral completeness bound: if `H u = 0` with `⟨e₀, u⟩ = β⁻¹` and `‖u‖² ≤ 7 W / τnorm²`,
then any polynomial `q` with `q(0) = 1` satisfies `‖q(H) e₀‖² ≥ 6/7`. -/
theorem spectral_lower_of_kernel_witness {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    {q : ℝ[X]} {e₀ u : ι → ℝ} {β τnorm W : ℝ}
    (hτ : 0 < τnorm) (hW : 0 < W)
    (hβinv_sq : (β⁻¹) ^ 2 = 6 * W / τnorm ^ 2)
    (hq_zero : q.eval 0 = 1)
    (hHu : H *ᵥ u = 0)
    (hoverlap : inner ℝ (WithLp.toLp 2 e₀ : EuclideanSpace ℝ ι) (WithLp.toLp 2 u) = β⁻¹)
    (hu_sq : ‖(WithLp.toLp 2 u : EuclideanSpace ℝ ι)‖ ^ 2 ≤ 7 * W / τnorm ^ 2) :
    6 / 7 ≤ ∑ a, (Polynomial.aeval H q *ᵥ e₀) a ^ 2 := by
  let eigB := hH.eigenvectorBasis
  let lam := hH.eigenvalues
  let E₀ : EuclideanSpace ℝ ι := WithLp.toLp 2 e₀
  let Ufull : EuclideanSpace ℝ ι := WithLp.toLp 2 u
  let c (a : ι) : ℝ := inner ℝ (eigB a) E₀
  have hker_orth (a : ι) (hne : lam a ≠ 0) : inner ℝ (eigB a) Ufull = 0 := by
    have hH_sym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
    have h1 : inner ℝ (eigB a) (Matrix.toEuclideanLin H Ufull) =
        inner ℝ (Matrix.toEuclideanLin H (eigB a)) Ufull := (hH_sym _ _).symm
    have hL : Matrix.toEuclideanLin H Ufull = 0 := by
      apply PiLp.ext; intro i; exact congrFun hHu i
    have hR : Matrix.toEuclideanLin H (eigB a) = lam a • eigB a := by
      apply PiLp.ext; intro i; exact congrFun (hH.mulVec_eigenvectorBasis a) i
    rw [hL, hR, inner_zero_right, inner_smul_left] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left hne
  let Z0 := univ.filter fun a => lam a = 0
  have hinner_sum : inner ℝ E₀ Ufull = ∑ a ∈ Z0, c a * inner ℝ (eigB a) Ufull := by
    have h := eigB.sum_inner_mul_inner E₀ Ufull
    rw [← h, sum_filter]
    refine sum_congr rfl fun a _ => ?_
    by_cases h0 : lam a = 0
    · simp only [h0, ↓reduceIte, c, real_inner_comm (eigB a) E₀]
    · simp only [h0, ↓reduceIte, hker_orth a h0, mul_zero]
  have hZ0_ge : 6 / 7 ≤ ∑ a ∈ Z0, c a ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Z0 c (fun a => inner ℝ (eigB a) Ufull)
    rw [← hinner_sum, hoverlap] at hcs
    have hU_part : ∑ a ∈ Z0, inner ℝ (eigB a) Ufull ^ 2 ≤ 7 * W / τnorm ^ 2 := by
      calc ∑ a ∈ Z0, inner ℝ (eigB a) Ufull ^ 2
          ≤ ∑ a, ‖inner ℝ (eigB a) Ufull‖ ^ 2 := by
            calc _ ≤ ∑ a, inner ℝ (eigB a) Ufull ^ 2 :=
                  sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
              _ = _ := by simp [Real.norm_eq_abs, sq_abs]
        _ = ‖Ufull‖ ^ 2 := eigB.sum_sq_norm_inner_right Ufull
        _ ≤ 7 * W / τnorm ^ 2 := hu_sq
    have h6W : 6 * (W / τnorm ^ 2) ≤ (∑ a ∈ Z0, c a ^ 2) * (7 * (W / τnorm ^ 2)) := by
      have h1 : 6 * W / τnorm ^ 2 ≤ (∑ a ∈ Z0, c a ^ 2) * (7 * W / τnorm ^ 2) := by
        rw [← hβinv_sq]
        exact hcs.trans (mul_le_mul_of_nonneg_left hU_part (sum_nonneg fun _ _ => sq_nonneg _))
      have hL : 6 * (W / τnorm ^ 2) = 6 * W / τnorm ^ 2 := by ring
      have hR : 7 * (W / τnorm ^ 2) = 7 * W / τnorm ^ 2 := by ring
      rw [hL, hR]; exact h1
    have hpos_wt : 0 < W / τnorm ^ 2 := div_pos hW (sq_pos_of_pos hτ)
    nlinarith only [h6W, hpos_wt]
  rw [parseval_aeval_sq hH q e₀]
  calc (6 / 7 : ℝ) ≤ ∑ a ∈ Z0, c a ^ 2 := hZ0_ge
    _ = ∑ a ∈ Z0, q.eval (lam a) ^ 2 * c a ^ 2 := sum_congr rfl fun a ha => by
        rw [(mem_filter.1 ha).2, hq_zero, one_pow, one_mul]
    _ ≤ ∑ a, q.eval (lam a) ^ 2 * c a ^ 2 :=
        sum_le_univ_sum_of_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

end Papers.arxiv_2407_08385
