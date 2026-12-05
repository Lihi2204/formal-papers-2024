module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nikita Puchkin, Maxim Rakhuba, "Dimension-free Structured Covariance Estimation",
arXiv:2402.10032, https://arxiv.org/abs/2402.10032.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Papers.arxiv_2402_10032.OrliczSubgaussian

import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2402_10032.Decoupling
import Papers.arxiv_2402_10032.KroneckerRearrangement

/-!
# Quadratic-Form Exponential Moments for Structured Matrix Models

This module formalizes Proposition 2.4 and its proof in Appendix B from Nikita Puchkin and Maxim
Rakhuba,
*Dimension-free Structured Covariance Estimation* (`arXiv:2402.10032v1`):

For a structured random matrix model
$X = \sum_{j=1}^K B_j Y_j A_j^\top \in \mathbb{R}^{q \times p}$ driven by independent centered
random matrices $Y_1, \dots, Y_K$ whose vectorizations satisfy `HasQuadFormExpMoment · 1 ω_j P`,
the vectorized response $\mathrm{vec}(X)$ satisfies `HasQuadFormExpMoment` with covariance
$\Sigma = \sum_{j=1}^K (A_j A_j^\top) \otimes (B_j B_j^\top)$ and explicit sub-exponential
parameter $\omega = \max(2 \omega_{\max}, 16 \sqrt{2} (1 + \omega_{\max}) / \log 2)$ under
standard Lean axioms.

## Main declarations

* `hasQuadFormExpMoment_sum_mul_transpose`: Proposition 2.4 with explicit parameter
  `max (2 * ω_max) (16 * Real.sqrt 2 * (1 + ω_max) / Real.log 2)`.
* `Papers.arxiv_2402_10032.hasQuadFormExpMoment_sum_mul_transpose_of_le`: monotonicity corollary
  for any `ω ≥ max (2 * ω_max) (16 * Real.sqrt 2 * (1 + ω_max) / Real.log 2)`.

## Source correspondence

* Proposition 2.4 (`\label{prop:orlicz}`, `main_colt.tex` lines 293–312) and Appendix B
  (`\label{sec:prop_orlicz_proof}`, `main_colt.tex` lines 702–964):
  `hasQuadFormExpMoment_sum_mul_transpose`, `hasQuadFormExpMoment_sum_mul_transpose_of_le`.

## Formalization Notes

In Appendix B, Step 3 (`main_colt.tex` lines 842–854), applying Lemma 13 (`\label{lem:psi_2_norm}`,
$\|u^\top \mathrm{vec}(Y_j)\|_{\psi_2}^2 \le (1 + \omega_j)\|u\|^2 / \log 2$) and Lemma 14
(`\label{lem:orlicz_exp_moment}`, $\mathbb{E}[e^{\lambda \eta}] \le e^{\lambda^2 \sigma^2}$) with
$\lambda = 8 \sqrt{(2 + 2\omega_{\max}) / \log 2}$ yields
$\lambda^2 \sigma^2 = 128 (1 + \omega_{\max})^2 (\log 2)^{-2} \|u\|^2$ rather than
$128 (1 + \omega_{\max}) (\log 2)^{-1} \|u\|^2$ as written on line 854. Propagating this exact
exponent through Steps 4 and 5 yields the second branch
$16 \sqrt{2} (1 + \omega_{\max}) / \log 2$ in $\omega$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Kronecker Matrix MatrixOrder NNReal RealInnerProductSpace
  Topology

namespace Papers.arxiv_2402_10032

open Matrix

/-! ### 1. Monotonicity and Symmetrization Helpers -/

section Symmetrization

open scoped Matrix.Norms.Frobenius

private lemma hasQuadFormExpMoment_mono {Ω d : Type*} [MeasurableSpace Ω] [Fintype d]
    [DecidableEq d] {X : Ω → d → ℝ} {S : Matrix d d ℝ} {ω₁ ω₂ : ℝ} {P : Measure Ω}
    (h : HasQuadFormExpMoment X S ω₁ P) (hω : ω₁ ≤ ω₂) :
    HasQuadFormExpMoment X S ω₂ P := by
  have hω₁ : 0 < ω₁ := h.pos
  have hω₂ : 0 < ω₂ := hω₁.trans_le hω
  refine ⟨hω₂, fun M hM ↦ ?_⟩
  have hM₁ : ‖CFC.sqrt S * M * CFC.sqrt S‖ ≤ 1 / ω₁ :=
    hM.trans (one_div_le_one_div_of_le hω₁ hω)
  refine ⟨h.integrable_exp hM₁, (h.log_integral_exp_le hM₁).trans ?_⟩
  exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ hω₁.le hω₂.le).mpr hω) (sq_nonneg _)

private noncomputable def symmPart {d : Type*} (V : Matrix d d ℝ) : Matrix d d ℝ :=
  (1 / 2 : ℝ) • (V + Vᵀ)

private lemma symmPart_transpose {d : Type*} (V : Matrix d d ℝ) :
    (symmPart V)ᵀ = symmPart V := by
  simp only [symmPart, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose,
    add_comm]

private lemma dotProduct_mulVec_symmPart {d : Type*} [Fintype d]
    (V : Matrix d d ℝ) (x : d → ℝ) :
    x ⬝ᵥ symmPart V *ᵥ x = x ⬝ᵥ V *ᵥ x := by
  simp only [symmPart, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
    smul_eq_mul]
  have htr : x ⬝ᵥ Vᵀ *ᵥ x = x ⬝ᵥ V *ᵥ x := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  linarith

private lemma trace_symmPart_mul_of_transpose_eq {d : Type*} [Fintype d]
    (V : Matrix d d ℝ) {S : Matrix d d ℝ} (hS : Sᵀ = S) :
    (symmPart V * S).trace = (V * S).trace := by
  simp only [symmPart, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add,
    smul_eq_mul]
  have htr : (Vᵀ * S).trace = (V * S).trace := by
    calc (Vᵀ * S).trace = ((Vᵀ * S)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (Sᵀ * V).trace := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = (S * V).trace := by rw [hS]
      _ = (V * S).trace := Matrix.trace_mul_comm S V
  linarith

private lemma frobenius_norm_sqrt_mul_symmPart_mul_sqrt_le {d : Type*} [Fintype d]
    [DecidableEq d] (S : Matrix d d ℝ) (V : Matrix d d ℝ) :
    ‖CFC.sqrt S * symmPart V * CFC.sqrt S‖ ≤ ‖CFC.sqrt S * V * CFC.sqrt S‖ := by
  set R : Matrix d d ℝ := CFC.sqrt S
  have hR_tr : Rᵀ = R := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
  have hrew : R * symmPart V * R = (1 / 2 : ℝ) • (R * V * R + (R * V * R)ᵀ) := by
    simp only [symmPart, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.transpose_mul, hR_tr, Matrix.mul_assoc]
  rw [hrew, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (1 / 2 : ℝ) * ‖R * V * R + (R * V * R)ᵀ‖
      ≤ (1 / 2 : ℝ) * (‖R * V * R‖ + ‖(R * V * R)ᵀ‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ = ‖R * V * R‖ := by rw [Matrix.frobenius_norm_transpose]; ring

end Symmetrization

/-! ### 2. Kronecker Covariance Structure and Step 1 Diagonal Bound -/

section KroneckerStepOne

open scoped Matrix.Norms.Frobenius

private lemma transpose_kronecker' {l m n p : Type*} (A : Matrix l m ℝ) (B : Matrix n p ℝ) :
    (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := by
  ext ⟨i, k⟩ ⟨j, l⟩
  rfl

private lemma posSemidef_mul_transpose_self' {m n : Type*} [Fintype n]
    (M : Matrix m n ℝ) : (M * Mᵀ).PosSemidef := by
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, Matrix.transpose_transpose], fun x ↦ ?_⟩
  simp only [star_trivial, Matrix.mul_apply, Matrix.transpose_apply, Finsupp.sum]
  have hswap1 : ∀ i : m,
      (∑ j ∈ x.support, x i * (∑ k : n, M i k * M j k) * x j) =
      ∑ k : n, ∑ j ∈ x.support, x i * (M i k * M j k) * x j := fun i ↦ by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm
  simp_rw [hswap1]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  have hsum : (∑ i ∈ x.support, ∑ j ∈ x.support, x i * (M i k * M j k) * x j) =
      (∑ i ∈ x.support, x i * M i k) * (∑ j ∈ x.support, x j * M j k) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  exact mul_self_nonneg _

private lemma frobenius_norm_sq_eq_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Real.rpow_two, Real.norm_eq_abs, sq, abs_mul_abs_self]
  exact Finset.sum_comm (f := fun (i : m) (j : n) ↦ A i j * A i j)

private noncomputable def kronTerm {p q : Type*} [Fintype p] [Fintype q]
    (A : Matrix p p ℝ) (B : Matrix q q ℝ) :
    Matrix (p × q) (p × q) ℝ :=
  (A * Aᵀ) ⊗ₖ (B * Bᵀ)

private lemma kronTerm_transpose {p q : Type*} [Fintype p] [Fintype q]
    (A : Matrix p p ℝ) (B : Matrix q q ℝ) :
    (kronTerm A B)ᵀ = kronTerm A B := by
  simp only [kronTerm, transpose_kronecker', Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma kronTerm_posSemidef {p q : Type*} [Fintype p] [Fintype q]
    (A : Matrix p p ℝ) (B : Matrix q q ℝ) :
    (kronTerm A B).PosSemidef := by
  have heq : kronTerm A B = (A ⊗ₖ B) * (A ⊗ₖ B)ᵀ := by
    simp only [kronTerm, transpose_kronecker', ← Matrix.mul_kronecker_mul]
  rw [heq]
  exact posSemidef_mul_transpose_self' (A ⊗ₖ B)

private lemma sum_kronTerm_transpose {p q K : Type*} [Fintype p] [Fintype q] [Fintype K]
    (A : K → Matrix p p ℝ) (B : K → Matrix q q ℝ) :
    (∑ j : K, kronTerm (A j) (B j))ᵀ = ∑ j : K, kronTerm (A j) (B j) := by
  rw [Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun j _ ↦ kronTerm_transpose (A j) (B j)

private lemma sum_kronTerm_posSemidef {p q K : Type*} [Fintype p] [Fintype q] [Fintype K]
    (A : K → Matrix p p ℝ) (B : K → Matrix q q ℝ) :
    (∑ j : K, kronTerm (A j) (B j)).PosSemidef := by
  classical
  generalize (Finset.univ : Finset K) = s
  induction s using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | insert j s' hj ih =>
    rw [Finset.sum_insert hj]
    exact (kronTerm_posSemidef (A j) (B j)).add ih

private noncomputable def kronBlock {p q : Type*} [Fintype p] [Fintype q]
    (A₁ A₂ : Matrix p p ℝ) (B₁ B₂ : Matrix q q ℝ) (W : Matrix (p × q) (p × q) ℝ) :
    Matrix (p × q) (p × q) ℝ :=
  (A₁ᵀ ⊗ₖ B₁ᵀ) * W * (A₂ ⊗ₖ B₂)

private lemma kron_mulVec_dotProduct_mul_kron_mulVec {p q : Type*} [Fintype p] [Fintype q]
    (A₁ A₂ : Matrix p p ℝ) (B₁ B₂ : Matrix q q ℝ) (W : Matrix (p × q) (p × q) ℝ)
    (x y : p × q → ℝ) :
    ((A₁ ⊗ₖ B₁) *ᵥ x) ⬝ᵥ (W *ᵥ ((A₂ ⊗ₖ B₂) *ᵥ y)) =
      x ⬝ᵥ kronBlock A₁ A₂ B₁ B₂ W *ᵥ y := by
  rw [Matrix.mulVec_mulVec, ← Matrix.vecMul_transpose, transpose_kronecker',
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
  rfl

private lemma kronBlock_transpose {p q : Type*} [Fintype p] [Fintype q]
    (A₁ A₂ : Matrix p p ℝ) (B₁ B₂ : Matrix q q ℝ)
    {W : Matrix (p × q) (p × q) ℝ} (hW : Wᵀ = W) :
    (kronBlock A₁ A₂ B₁ B₂ W)ᵀ = kronBlock A₂ A₁ B₂ B₁ W := by
  simp only [kronBlock, Matrix.transpose_mul, transpose_kronecker',
    Matrix.transpose_transpose, hW, Matrix.mul_assoc]

private lemma trace_kronBlock_self {p q : Type*} [Fintype p] [Fintype q]
    (A : Matrix p p ℝ) (B : Matrix q q ℝ) (W : Matrix (p × q) (p × q) ℝ) :
    (kronBlock A A B B W).trace = (W * kronTerm A B).trace := by
  calc (kronBlock A A B B W).trace
      = (((Aᵀ ⊗ₖ Bᵀ) * W) * (A ⊗ₖ B)).trace := rfl
    _ = ((A ⊗ₖ B) * ((Aᵀ ⊗ₖ Bᵀ) * W)).trace :=
        Matrix.trace_mul_comm ((Aᵀ ⊗ₖ Bᵀ) * W) (A ⊗ₖ B)
    _ = (((A ⊗ₖ B) * (Aᵀ ⊗ₖ Bᵀ)) * W).trace := by rw [Matrix.mul_assoc]
    _ = (kronTerm A B * W).trace := by
        simp only [kronTerm, ← Matrix.mul_kronecker_mul]
    _ = (W * kronTerm A B).trace := Matrix.trace_mul_comm (kronTerm A B) W

private lemma trace_mul_sum_kronTerm {p q K : Type*} [Fintype p] [Fintype q] [Fintype K]
    (A : K → Matrix p p ℝ) (B : K → Matrix q q ℝ) (W : Matrix (p × q) (p × q) ℝ) :
    (W * ∑ j : K, kronTerm (A j) (B j)).trace =
      ∑ j : K, (kronBlock (A j) (A j) (B j) (B j) W).trace := by
  rw [Matrix.mul_sum, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (trace_kronBlock_self (A j) (B j) W).symm

private lemma frobenius_norm_sq_kronBlock {p q : Type*} [Fintype p] [Fintype q]
    (A₁ A₂ : Matrix p p ℝ) (B₁ B₂ : Matrix q q ℝ)
    {W : Matrix (p × q) (p × q) ℝ} (hW : Wᵀ = W) :
    ‖kronBlock A₁ A₂ B₁ B₂ W‖ ^ 2 =
      (W * kronTerm A₂ B₂ * W * kronTerm A₁ B₁).trace := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul, kronBlock_transpose A₁ A₂ B₁ B₂ hW]
  calc (kronBlock A₂ A₁ B₂ B₁ W * kronBlock A₁ A₂ B₁ B₂ W).trace
      = (((A₂ᵀ ⊗ₖ B₂ᵀ) * W * (A₁ ⊗ₖ B₁)) * ((A₁ᵀ ⊗ₖ B₁ᵀ) * W * (A₂ ⊗ₖ B₂))).trace := rfl
    _ = ((A₂ᵀ ⊗ₖ B₂ᵀ) * (W * ((A₁ ⊗ₖ B₁) * (A₁ᵀ ⊗ₖ B₁ᵀ)) * W * (A₂ ⊗ₖ B₂))).trace := by
        simp only [Matrix.mul_assoc]
    _ = ((W * kronTerm A₁ B₁ * W * (A₂ ⊗ₖ B₂)) * (A₂ᵀ ⊗ₖ B₂ᵀ)).trace := by
        rw [Matrix.trace_mul_comm]
        simp only [kronTerm, ← Matrix.mul_kronecker_mul, Matrix.mul_assoc]
    _ = (W * kronTerm A₁ B₁ * W * kronTerm A₂ B₂).trace := by
        simp only [kronTerm, ← Matrix.mul_kronecker_mul, Matrix.mul_assoc]
    _ = (W * kronTerm A₂ B₂ * W * kronTerm A₁ B₁).trace := by
        calc (W * kronTerm A₁ B₁ * W * kronTerm A₂ B₂).trace
            = ((W * kronTerm A₁ B₁) * (W * kronTerm A₂ B₂)).trace := by
                simp only [Matrix.mul_assoc]
          _ = ((W * kronTerm A₂ B₂) * (W * kronTerm A₁ B₁)).trace := Matrix.trace_mul_comm _ _
          _ = (W * kronTerm A₂ B₂ * W * kronTerm A₁ B₁).trace := by
                simp only [Matrix.mul_assoc]

private lemma frobenius_norm_kronBlock_self_eq_sqrt {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] (A : Matrix p p ℝ) (B : Matrix q q ℝ)
    {W : Matrix (p × q) (p × q) ℝ} (hW : Wᵀ = W) :
    ‖kronBlock A A B B W‖ = ‖CFC.sqrt (kronTerm A B) * W * CFC.sqrt (kronTerm A B)‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_kronBlock A A B B hW,
    frobenius_norm_sq_sqrt_mul_mul_sqrt (kronTerm_posSemidef A B) W, hW]
  calc (W * kronTerm A B * W * kronTerm A B).trace
      = (W * (kronTerm A B * W * kronTerm A B)).trace := by simp only [Matrix.mul_assoc]
    _ = ((kronTerm A B * W * kronTerm A B) * W).trace := Matrix.trace_mul_comm _ _
    _ = (kronTerm A B * W * kronTerm A B * W).trace := by simp only [Matrix.mul_assoc]

private lemma trace_sqrt_sandwich_nonneg {d : Type*} [Fintype d]
    {S₁ S₂ : Matrix d d ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    {W : Matrix d d ℝ} (hW : Wᵀ = W) :
    0 ≤ (S₁ * W * S₂ * W).trace := by
  classical
  set R₁ : Matrix d d ℝ := CFC.sqrt S₁
  set R₂ : Matrix d d ℝ := CFC.sqrt S₂
  have hR₁_sq : R₁ * R₁ = S₁ := CFC.sqrt_mul_sqrt_self S₁ hS₁.nonneg
  have hR₂_sq : R₂ * R₂ = S₂ := CFC.sqrt_mul_sqrt_self S₂ hS₂.nonneg
  have hR₁_tr : R₁ᵀ = R₁ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S₁)).isHermitian.eq
  have hR₂_tr : R₂ᵀ = R₂ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S₂)).isHermitian.eq
  have hrew : ‖R₁ * W * R₂‖ ^ 2 = (S₁ * W * S₂ * W).trace := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      hR₁_tr, hR₂_tr, hW]
    calc ((R₂ * (W * R₁)) * (R₁ * W * R₂)).trace
        = (R₂ * (W * ((R₁ * R₁) * (W * R₂)))).trace := by simp only [Matrix.mul_assoc]
      _ = ((R₂ * W * S₁ * W) * R₂).trace := by rw [hR₁_sq]; simp only [Matrix.mul_assoc]
      _ = (R₂ * (R₂ * W * S₁ * W)).trace := Matrix.trace_mul_comm _ _
      _ = ((R₂ * R₂) * (W * S₁ * W)).trace := by simp only [Matrix.mul_assoc]
      _ = (S₂ * (W * S₁ * W)).trace := by rw [hR₂_sq]
      _ = ((S₂ * W * S₁) * W).trace := by simp only [Matrix.mul_assoc]
      _ = (W * (S₂ * W * S₁)).trace := Matrix.trace_mul_comm _ _
      _ = ((W * S₂ * W) * S₁).trace := by simp only [Matrix.mul_assoc]
      _ = (S₁ * (W * S₂ * W)).trace := Matrix.trace_mul_comm _ _
      _ = (S₁ * W * S₂ * W).trace := by simp only [Matrix.mul_assoc]
  rw [← hrew]
  exact sq_nonneg _

private lemma frobenius_norm_kronBlock_self_le_sum {p q K : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] [Fintype K]
    (A : K → Matrix p p ℝ) (B : K → Matrix q q ℝ)
    {W : Matrix (p × q) (p × q) ℝ} (hW : Wᵀ = W) (j : K) :
    ‖kronBlock (A j) (A j) (B j) (B j) W‖ ≤
      ‖CFC.sqrt (∑ r : K, kronTerm (A r) (B r)) * W *
        CFC.sqrt (∑ r : K, kronTerm (A r) (B r))‖ := by
  classical
  set Sigma : Matrix (p × q) (p × q) ℝ := ∑ r : K, kronTerm (A r) (B r)
  set S₁ : Matrix (p × q) (p × q) ℝ := kronTerm (A j) (B j)
  set S₂ : Matrix (p × q) (p × q) ℝ := ∑ r ∈ Finset.univ.erase j, kronTerm (A r) (B r)
  have hSigma_psd : Sigma.PosSemidef := sum_kronTerm_posSemidef A B
  have hS₁_psd : S₁.PosSemidef := kronTerm_posSemidef (A j) (B j)
  have hS₂_psd : S₂.PosSemidef := by
    dsimp only [S₂]
    generalize Finset.univ.erase j = s
    induction s using Finset.induction_on with
    | empty => simp [Matrix.PosSemidef.zero]
    | insert r s' hr ih =>
      rw [Finset.sum_insert hr]
      exact (kronTerm_posSemidef (A r) (B r)).add ih
  have hsplit : Sigma = S₁ + S₂ := by
    simpa only [Sigma, S₁, S₂] using (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)).symm
  rw [frobenius_norm_kronBlock_self_eq_sqrt (A j) (B j) hW]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_sqrt_mul_mul_sqrt hS₁_psd W,
    frobenius_norm_sq_sqrt_mul_mul_sqrt hSigma_psd W, hW, hsplit]
  have hexp : ((S₁ + S₂) * W * (S₁ + S₂) * W).trace =
      (S₁ * W * S₁ * W).trace + (S₁ * W * S₂ * W).trace +
        (S₂ * W * S₁ * W).trace + (S₂ * W * S₂ * W).trace := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
    ring
  rw [hexp]
  have h12 : 0 ≤ (S₁ * W * S₂ * W).trace := trace_sqrt_sandwich_nonneg hS₁_psd hS₂_psd hW
  have h21 : 0 ≤ (S₂ * W * S₁ * W).trace := trace_sqrt_sandwich_nonneg hS₂_psd hS₁_psd hW
  have h22 : 0 ≤ (S₂ * W * S₂ * W).trace := trace_sqrt_sandwich_nonneg hS₂_psd hS₂_psd hW
  linarith

private lemma sum_frobenius_norm_sq_kronBlock_eq {p q K : Type*}
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Fintype K]
    (A : K → Matrix p p ℝ) (B : K → Matrix q q ℝ)
    {W : Matrix (p × q) (p × q) ℝ} (hW : Wᵀ = W) :
    ∑ r : K, ∑ j : K, ‖kronBlock (A r) (A j) (B r) (B j) W‖ ^ 2 =
      ‖CFC.sqrt (∑ r : K, kronTerm (A r) (B r)) * W *
        CFC.sqrt (∑ r : K, kronTerm (A r) (B r))‖ ^ 2 := by
  have hSigma_psd : (∑ r : K, kronTerm (A r) (B r)).PosSemidef := sum_kronTerm_posSemidef A B
  have hcell : ∀ r j : K, ‖kronBlock (A r) (A j) (B r) (B j) W‖ ^ 2 =
      (W * kronTerm (A j) (B j) * W * kronTerm (A r) (B r)).trace := fun r j ↦
    frobenius_norm_sq_kronBlock (A r) (A j) (B r) (B j) hW
  simp_rw [hcell, ← Matrix.trace_sum]
  rw [frobenius_norm_sq_sqrt_mul_mul_sqrt hSigma_psd W, hW]
  have hmat_sum : ∑ r : K, ∑ j : K,
      W * kronTerm (A j) (B j) * W * kronTerm (A r) (B r) =
      W * (∑ r : K, kronTerm (A r) (B r)) * W * (∑ r : K, kronTerm (A r) (B r)) := by
    simp_rw [← Matrix.sum_mul, ← Matrix.mul_sum]
  rw [hmat_sum]
  calc (W * (∑ r : K, kronTerm (A r) (B r)) * W * (∑ r : K, kronTerm (A r) (B r))).trace
      = (W * ((∑ r : K, kronTerm (A r) (B r)) * W * (∑ r : K, kronTerm (A r) (B r)))).trace := by
          simp only [Matrix.mul_assoc]
    _ = ((∑ r : K, kronTerm (A r) (B r)) * W * (∑ r : K, kronTerm (A r) (B r)) * W).trace :=
          Matrix.trace_mul_comm _ _

private lemma sum_diag_frobenius_norm_sq_kronBlock_le {p q K : Type*}
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Fintype K]
    (A : K → Matrix p p ℝ) (B : K → Matrix q q ℝ)
    {W : Matrix (p × q) (p × q) ℝ} (hW : Wᵀ = W) :
    ∑ r : K, ‖kronBlock (A r) (A r) (B r) (B r) W‖ ^ 2 ≤
      ‖CFC.sqrt (∑ r : K, kronTerm (A r) (B r)) * W *
        CFC.sqrt (∑ r : K, kronTerm (A r) (B r))‖ ^ 2 := by
  calc ∑ r : K, ‖kronBlock (A r) (A r) (B r) (B r) W‖ ^ 2
      ≤ ∑ r : K, ∑ j : K, ‖kronBlock (A r) (A j) (B r) (B j) W‖ ^ 2 :=
        Finset.sum_le_sum fun r _ ↦
          Finset.single_le_sum (f := fun j : K ↦ ‖kronBlock (A r) (A j) (B r) (B j) W‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r)
    _ = ‖CFC.sqrt (∑ r : K, kronTerm (A r) (B r)) * W *
          CFC.sqrt (∑ r : K, kronTerm (A r) (B r))‖ ^ 2 :=
        sum_frobenius_norm_sq_kronBlock_eq A B hW

end KroneckerStepOne

/-! ### 3. Independence Product Formula and Standard Gaussian MGF -/

section ProbHelpers

private lemma integrable_prod_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {f : ι → Ω → ℝ} (hf_indep : iIndepFun f P)
    (hf_meas : ∀ j, Measurable (f j)) (hf_nonneg : ∀ j ω, 0 ≤ f j ω)
    (hf_int : ∀ j, Integrable (f j) P) :
    Integrable (fun ω ↦ ∏ j : ι, f j ω) P := by
  have hmeas_prod : AEStronglyMeasurable (fun ω ↦ ∏ j : ι, f j ω) P :=
    (Finset.measurable_prod Finset.univ fun j _ ↦ hf_meas j).aestronglyMeasurable
  refine ⟨hmeas_prod, ?_⟩
  have hnn_eq : (fun ω ↦ (‖∏ j : ι, f j ω‖ₑ)) =
      fun ω ↦ ∏ j : ι, ENNReal.ofReal (f j ω) := by
    ext ω
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ hf_nonneg j ω),
      ENNReal.ofReal_prod_of_nonneg fun j _ ↦ hf_nonneg j ω]
  rw [HasFiniteIntegral, hnn_eq]
  have hind_enorm : iIndepFun (fun j ω ↦ ENNReal.ofReal (f j ω)) P :=
    hf_indep.comp (fun _ ↦ ENNReal.ofReal) (fun _ ↦ ENNReal.measurable_ofReal)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind_enorm
    (fun j ↦ ENNReal.measurable_ofReal.comp (hf_meas j))]
  refine ENNReal.prod_lt_top fun j _ ↦ ?_
  have hfin := (hf_int j).2
  have hle : (∫⁻ ω, ENNReal.ofReal (f j ω) ∂P) ≤ ∫⁻ ω, ‖f j ω‖ₑ ∂P := by
    refine lintegral_mono fun ω ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nonneg j ω)]
  exact hle.trans_lt hfin

private lemma integral_prod_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {f : ι → Ω → ℝ} (hf_indep : iIndepFun f P)
    (hf_meas : ∀ j, Measurable (f j)) :
    ∫ ω, ∏ j : ι, f j ω ∂P = ∏ j : ι, ∫ ω, f j ω ∂P :=
  hf_indep.integral_fun_prod_comp (fun j ↦ (hf_meas j).aemeasurable)
    (fun _ ↦ aestronglyMeasurable_id)

private lemma integral_exp_inner_stdGaussian {m : Type*} [Fintype m]
    (u : EuclideanSpace ℝ m) :
    ∫ x : EuclideanSpace ℝ m, Real.exp ⟪x, u⟫ ∂(stdGaussian (EuclideanSpace ℝ m)) =
      Real.exp (‖u‖ ^ 2 / 2) := by
  rw [← map_pi_eq_stdGaussian, integral_map (by fun_prop) (by fun_prop)]
  have hexp : (fun x : m → ℝ ↦ Real.exp ⟪WithLp.toLp 2 x, u⟫) =
      fun x : m → ℝ ↦ ∏ i : m, Real.exp (u.ofLp i * x i) := by
    ext x
    rw [← Real.exp_sum]
    congr 1
  rw [hexp, integral_fintype_prod_eq_prod (f := fun i t ↦ Real.exp (u.ofLp i * t))]
  have hfactor : ∀ i : m,
      ∫ t : ℝ, Real.exp (u.ofLp i * t) ∂(gaussianReal 0 1) =
        Real.exp (u.ofLp i ^ 2 / 2) := fun i ↦ by
    have hm := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (u.ofLp i)
    simpa [mgf] using hm
  simp_rw [hfactor, ← Real.exp_sum, ← Finset.sum_div, EuclideanSpace.real_norm_sq_eq]

private lemma measurable_vec_matrix {p q : Type*} :
    Measurable (Matrix.vec : Matrix q p ℝ → (p × q) → ℝ) :=
  measurable_pi_iff.mpr fun a : p × q ↦
    (measurable_pi_apply a.1).comp (measurable_pi_apply a.2)

private lemma integrable_vec_of_hasQuadFormExpMoment {Ω d : Type*} [MeasurableSpace Ω]
    [Fintype d] [DecidableEq d] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : Ω → d → ℝ} (hζ_meas : Measurable ζ) {ω₀ : ℝ}
    (hζ_orlicz : HasQuadFormExpMoment ζ 1 ω₀ P) :
    Integrable ζ P := by
  have hcoord : ∀ a : d, Integrable (fun ω ↦ ζ ω a) P := fun a ↦ by
    have hmem := hζ_orlicz.memOrliczPsi_two_dotProduct (Pi.single a 1)
    have hm : Measurable (fun ω' ↦ (Pi.single a (1 : ℝ)) ⬝ᵥ ζ ω') := by
      simp only [dotProduct]
      exact Finset.measurable_sum Finset.univ fun b _ ↦
        measurable_const.mul ((continuous_apply b).measurable.comp hζ_meas)
    have hint1 := hmem.integrable zero_lt_two hm.aestronglyMeasurable
    refine hint1.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp [dotProduct, Pi.single_apply]
  have heq : ζ = fun ω ↦ ∑ a : d, ζ ω a • (Pi.single a (1 : ℝ) : d → ℝ) := by
    ext ω a
    simp [Finset.sum_apply, Pi.single_apply]
  rw [heq]
  exact integrable_finsetSum Finset.univ fun a _ ↦
    (hcoord a).smul_const (Pi.single a (1 : ℝ) : d → ℝ)

open scoped Matrix.Norms.Frobenius in
private lemma integral_vec_eq_zero_of_integral_matrix_eq_zero {Ω p q : Type*} [MeasurableSpace Ω]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → Matrix q p ℝ} (hY_meas : Measurable Y)
    (hY_mean : ∫ ω, Y ω ∂P = 0) {ω₀ : ℝ}
    (hY_orlicz : HasQuadFormExpMoment (fun ω ↦ (Y ω).vec) 1 ω₀ P) :
    ∫ ω, (Y ω).vec ∂P = 0 := by
  let _ : TopologicalSpace (Matrix q p ℝ) := PseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let _ : ContinuousENorm (Matrix q p ℝ) :=
    SeminormedAddGroup.toESeminormedAddMonoid.toContinuousENorm
  have hζ_int := integrable_vec_of_hasQuadFormExpMoment
    (measurable_vec_matrix.comp hY_meas) hY_orlicz
  have hcoord : ∀ a : p × q, Integrable (fun ω ↦ (Y ω).vec a) P := fun a ↦ by
    let proj : ((p × q) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) a
    exact proj.integrable_comp hζ_int
  have hY_int : Integrable Y P := by
    have heq : Y = fun ω ↦ ∑ r : q, ∑ c : p, (Y ω).vec (c, r) • Matrix.single r c (1 : ℝ) := by
      ext ω r c
      simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
    rw [heq]
    exact integrable_finsetSum Finset.univ fun r _ ↦
      integrable_finsetSum Finset.univ fun c _ ↦
        (hcoord (c, r)).smul_const (Matrix.single r c (1 : ℝ))
  ext a
  let evalMat : Matrix q p ℝ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun M ↦ M a.2 a.1
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1
      fun M ↦ by
        rw [one_mul]
        refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
        simp only [Real.rpow_two]
        have h1 : ‖M a.2 a.1‖ ^ (2 : ℕ) ≤ ∑ c : p, ‖M a.2 c‖ ^ (2 : ℕ) :=
          Finset.single_le_sum (f := fun c : p ↦ ‖M a.2 c‖ ^ (2 : ℕ))
            (fun _ _ ↦ by positivity) (Finset.mem_univ a.1)
        exact h1.trans (Finset.single_le_sum
          (f := fun r : q ↦ ∑ c : p, ‖M r c‖ ^ (2 : ℕ))
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ a.2))
  have h1 : (∫ ω, (Y ω).vec ∂P) a = ∫ ω, evalMat (Y ω) ∂P :=
    ((ContinuousLinearMap.proj (R := ℝ) a).integral_comp_comm hζ_int).symm
  have h0 : (0 : (p × q) → ℝ) a = 0 := rfl
  rw [h1, evalMat.integral_comp_comm hY_int, hY_mean, map_zero, h0]

private lemma sum_erase_univ_eq_ite {K : Type*} [Fintype K] [DecidableEq K]
    (j : K) (f : K → ℝ) :
    ∑ k ∈ Finset.univ.erase j, f k = ∑ k : K, if k ≠ j then f k else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext k
  simp [ne_comm]

private lemma prod_univ_le_prod_univ {ι : Type*} [Fintype ι] {f g : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i) :
    ∏ i : ι, f i ≤ ∏ i : ι, g i := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a) ih (Finset.prod_nonneg fun i _ ↦ hf i) ((hf a).trans (hfg a))

end ProbHelpers

/-! ### 4. Step 4 Gaussian Quadratic-Form Matrix and Trace Identity -/

section GaussianQuadMatrix

open scoped Matrix.Norms.Frobenius

private noncomputable def offDiagGramMatrix {p q K : Type*} [Fintype p] [Fintype q]
    [Fintype K] [DecidableEq K] (c_G : ℝ)
    (M : K → K → Matrix (p × q) (p × q) ℝ) :
    Matrix (K × (p × q)) (K × (p × q)) ℝ :=
  Matrix.of fun ra kb ↦
    c_G * (∑ j ∈ Finset.univ.erase ra.1 ∩ Finset.univ.erase kb.1,
      (M ra.1 j * M j kb.1) ra.2 kb.2)

private lemma offDiagGramMatrix_isHermitian {p q K : Type*} [Fintype p] [Fintype q]
    [Fintype K] [DecidableEq K] (c_G : ℝ)
    {M : K → K → Matrix (p × q) (p × q) ℝ} (hM_tr : ∀ j k, (M j k)ᵀ = M k j) :
    (offDiagGramMatrix c_G M).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext ⟨k, b⟩ ⟨r, a⟩
  simp only [offDiagGramMatrix, Matrix.transpose_apply, Matrix.of_apply]
  congr 1
  rw [Finset.inter_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have htr : (M k j * M j r)ᵀ = M r j * M j k := by
    rw [Matrix.transpose_mul, hM_tr k j, hM_tr j r]
  rw [← Matrix.transpose_apply (M k j * M j r), htr]

private lemma inner_toEuclideanLin_offDiagGramMatrix {p q K : Type*}
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Fintype K] [DecidableEq K]
    (c_G : ℝ) {M : K → K → Matrix (p × q) (p × q) ℝ} (hM_tr : ∀ j k, (M j k)ᵀ = M k j)
    (γ : EuclideanSpace ℝ (K × (p × q))) :
    ⟪γ, (offDiagGramMatrix c_G M).toEuclideanLin γ⟫ =
      c_G * ∑ j : K,
        (∑ r ∈ Finset.univ.erase j, M j r *ᵥ (fun a ↦ γ (r, a))) ⬝ᵥ
          (∑ k ∈ Finset.univ.erase j, M j k *ᵥ (fun b ↦ γ (k, b))) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [Matrix.toLpLin_apply, dotProduct, offDiagGramMatrix,
    RCLike.inner_apply, conj_trivial]
  have hterm : ∀ r : K, ∀ a : p × q,
      (∑ k : K, ∑ b : p × q,
        c_G * (∑ j ∈ Finset.univ.erase r ∩ Finset.univ.erase k,
          (M r j * M j k) a b) * γ (k, b)) * γ (r, a) =
      c_G * ∑ j : K, ∑ k : K, ∑ a' : p × q, ∑ b : p × q,
        if j ≠ r ∧ j ≠ k then
          (M j r a' a * γ (r, a)) * (M j k a' b * γ (k, b)) else 0 := by
    intro r a
    have hinner_k : ∀ k : K,
        (∑ b : p × q,
          c_G * (∑ j ∈ Finset.univ.erase r ∩ Finset.univ.erase k,
            (M r j * M j k) a b) * γ (k, b)) * γ (r, a) =
        c_G * ∑ j : K, ∑ a' : p × q, ∑ b : p × q,
          if j ≠ r ∧ j ≠ k then
            (M j r a' a * γ (r, a)) * (M j k a' b * γ (k, b)) else 0 := by
      intro k
      have hcell : ∀ j : K, ∀ b : p × q,
          (M r j * M j k) a b * γ (k, b) * γ (r, a) =
          ∑ a' : p × q, (M j r a' a * γ (r, a)) * (M j k a' b * γ (k, b)) := fun j b ↦ by
        rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a' _ ↦ ?_
        rw [← Matrix.transpose_apply (M r j) a' a, hM_tr r j]
        ring
      have hsum_inter :
          (∑ b : p × q,
            c_G * (∑ j ∈ Finset.univ.erase r ∩ Finset.univ.erase k,
              (M r j * M j k) a b) * γ (k, b)) * γ (r, a) =
          c_G * ∑ j ∈ Finset.univ.erase r ∩ Finset.univ.erase k, ∑ a' : p × q, ∑ b : p × q,
            (M j r a' a * γ (r, a)) * (M j k a' b * γ (k, b)) := by
        calc (∑ b : p × q,
              c_G * (∑ j ∈ Finset.univ.erase r ∩ Finset.univ.erase k,
                (M r j * M j k) a b) * γ (k, b)) * γ (r, a)
            = ∑ b : p × q, c_G * ∑ j ∈ Finset.univ.erase r ∩ Finset.univ.erase k,
                ((M r j * M j k) a b * γ (k, b) * γ (r, a)) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              simp only [mul_assoc, Finset.mul_sum, Finset.sum_mul]
          _ = c_G * ∑ j ∈ Finset.univ.erase r ∩ Finset.univ.erase k, ∑ a' : p × q, ∑ b : p × q,
                (M j r a' a * γ (r, a)) * (M j k a' b * γ (k, b)) := by
              rw [← Finset.mul_sum]
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              exact hcell j b
      rw [hsum_inter]
      congr 1
      symm
      have hite_pull : ∀ j : K,
          (∑ a' : p × q, ∑ b : p × q,
            if j ≠ r ∧ j ≠ k then (M j r a' a * γ (r, a)) * (M j k a' b * γ (k, b)) else 0) =
          if j ≠ r ∧ j ≠ k then
            ∑ a' : p × q, ∑ b : p × q, (M j r a' a * γ (r, a)) * (M j k a' b * γ (k, b))
          else 0 := fun j ↦ by
        split_ifs <;> simp
      simp_rw [hite_pull]
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun j : K ↦ j ≠ r ∧ j ≠ k) =
          Finset.univ.erase r ∩ Finset.univ.erase k := by
        ext j; simp [Finset.mem_erase]
      rw [hfilt]
    rw [Finset.sum_mul]
    simp_rw [hinner_k]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  have hterm_sum :
      (∑ r : K, ∑ a : p × q,
        (∑ x_2 : K × (p × q),
          (c_G * ∑ j ∈ Finset.univ.erase r ∩ Finset.univ.erase x_2.1,
            (M r j * M j x_2.1) a x_2.2) * γ x_2) * γ (r, a)) =
      ∑ r : K, ∑ a : p × q,
        c_G * ∑ j : K, ∑ k : K, ∑ a' : p × q, ∑ b : p × q,
          if j ≠ r ∧ j ≠ k then
            (M j r a' a * γ (r, a)) * (M j k a' b * γ (k, b)) else 0 := by
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fintype.sum_prod_type]
    exact hterm r a
  rw [hterm_sum]
  simp_rw [← Finset.mul_sum]
  congr 1
  have hperm1 :
      (∑ r : K, ∑ a : p × q, ∑ j : K, ∑ k : K, ∑ a' : p × q, ∑ b : p × q,
        if j ≠ r ∧ j ≠ k then (M j r a' a * γ (r, a)) * (M j k a' b * γ (k, b)) else 0) =
      ∑ j : K, ∑ a' : p × q, ∑ r : K, ∑ k : K, ∑ a : p × q, ∑ b : p × q,
        if j ≠ r ∧ j ≠ k then (M j r a' a * γ (r, a)) * (M j k a' b * γ (k, b)) else 0 := by
    rw [Finset.sum_comm]
    have h1 : ∀ a : p × q,
        (∑ r : K, ∑ j : K, ∑ k : K, ∑ a' : p × q, ∑ b : p × q,
          if j ≠ r ∧ j ≠ k then (M j r a' a * γ (r, a)) * (M j k a' b * γ (k, b)) else 0) =
        ∑ j : K, ∑ a' : p × q, ∑ r : K, ∑ k : K, ∑ b : p × q,
          if j ≠ r ∧ j ≠ k then (M j r a' a * γ (r, a)) * (M j k a' b * γ (k, b)) else 0 := by
      intro a
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      refine (Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm).trans ?_
      rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun a _ ↦ h1 a).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]
  rw [hperm1]
  refine Finset.sum_congr rfl fun (j : K) _ ↦ ?_
  simp only [dotProduct, Finset.sum_apply, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun (a' : p × q) _ ↦ ?_
  rw [sum_erase_univ_eq_ite]
  refine Finset.sum_congr rfl fun (r : K) _ ↦ ?_
  by_cases hrj : r = j
  · subst hrj; simp
  · rw [ite_eq_left_iff.mpr (fun h : ¬ r ≠ j ↦ absurd (not_not.mp h) hrj)]
    have hcond : ∀ k : K, (j ≠ r ∧ j ≠ k) ↔ k ≠ j := fun k ↦
      ⟨fun h ↦ h.2.symm, fun h ↦ ⟨Ne.symm hrj, h.symm⟩⟩
    simp_rw [hcond]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun (a : p × q) _ ↦ ?_
    rw [sum_erase_univ_eq_ite]
    refine Finset.sum_congr rfl fun (k : K) _ ↦ ?_
    by_cases hkj : k = j
    · subst hkj; simp
    · rw [ite_eq_left_iff.mpr (fun h : ¬ k ≠ j ↦ absurd (not_not.mp h) hkj)]
      simp_rw [ite_eq_left_iff.mpr (fun h : ¬ k ≠ j ↦ absurd (not_not.mp h) hkj)]
      refine Finset.sum_congr rfl fun b _ ↦ by ring

private lemma offDiagGramMatrix_posSemidef {p q K : Type*}
    [Fintype p] [Fintype q] [Fintype K] [DecidableEq K]
    {c_G : ℝ} (hc : 0 ≤ c_G) {M : K → K → Matrix (p × q) (p × q) ℝ}
    (hM_tr : ∀ j k, (M j k)ᵀ = M k j) :
    (offDiagGramMatrix c_G M).PosSemidef := by
  classical
  refine ⟨offDiagGramMatrix_isHermitian c_G hM_tr, fun x ↦ ?_⟩
  let gx : EuclideanSpace ℝ (K × (p × q)) := WithLp.toLp 2 (⇑x)
  have hxsum : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * offDiagGramMatrix c_G M i j * xj) =
      ∑ i : K × (p × q), ∑ j : K × (p × q), star (x i) * offDiagGramMatrix c_G M i j * x j := by
    rw [Finsupp.sum_fintype x _ (fun _ ↦ by simp)]
    exact Finset.sum_congr rfl fun i _ ↦ Finsupp.sum_fintype x _ (fun _ ↦ by simp)
  have hinner : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * offDiagGramMatrix c_G M i j * xj) =
      ⟪gx, (offDiagGramMatrix c_G M).toEuclideanLin gx⟫ := by
    rw [hxsum, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun (i : K × (p × q)) _ ↦ ?_
    simp only [Matrix.toLpLin_apply, gx, RCLike.inner_apply, conj_trivial, star_trivial,
      Matrix.mulVec, dotProduct]
    rw [Finset.sum_mul (R := ℝ)]
    exact Finset.sum_congr (Eq.refl _) fun j _ ↦ by ring
  rw [hinner, inner_toEuclideanLin_offDiagGramMatrix c_G hM_tr]
  exact mul_nonneg hc (Finset.sum_nonneg fun (j : K) _ ↦
    Finset.sum_nonneg fun (a : p × q) _ ↦ mul_self_nonneg _)

private lemma trace_offDiagGramMatrix_le {p q K : Type*}
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Fintype K] [DecidableEq K]
    {c_G : ℝ} (hc : 0 ≤ c_G) (A : K → Matrix p p ℝ) (B : K → Matrix q q ℝ)
    {W : Matrix (p × q) (p × q) ℝ} (hW : Wᵀ = W) :
    (offDiagGramMatrix c_G (fun j k ↦ kronBlock (A j) (A k) (B j) (B k) W)).trace ≤
      c_G * ‖CFC.sqrt (∑ r : K, kronTerm (A r) (B r)) * W *
        CFC.sqrt (∑ r : K, kronTerm (A r) (B r))‖ ^ 2 := by
  set M : K → K → Matrix (p × q) (p × q) ℝ :=
    fun j k ↦ kronBlock (A j) (A k) (B j) (B k) W
  have hM_tr : ∀ j k, (M j k)ᵀ = M k j := fun j k ↦
    kronBlock_transpose (A j) (A k) (B j) (B k) hW
  have htr_eq : (offDiagGramMatrix c_G M).trace =
      c_G * ∑ r : K, ∑ j ∈ Finset.univ.erase r, ‖M r j‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, offDiagGramMatrix, Matrix.of_apply,
      Fintype.sum_prod_type, Finset.inter_self, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun (r : K) _ ↦ ?_
    simp_rw [← Fintype.sum_prod_type']
    rw [Finset.sum_comm (f := fun (a : p × q) (j : K) ↦ ((M r j * M j r) a a : ℝ))]
    refine Finset.sum_congr rfl fun (j : K) _ ↦ ?_
    change (M r j * M j r).trace = ‖M r j‖ ^ 2
    rw [frobenius_norm_sq_eq_trace_transpose_mul, hM_tr r j]
    exact Matrix.trace_mul_comm (M r j) (M j r)
  rw [htr_eq]
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [← sum_frobenius_norm_sq_kronBlock_eq A B hW]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset r Finset.univ)
    fun _ _ _ ↦ sq_nonneg _

end GaussianQuadMatrix

/-! ### 5. Steps 2–4 Off-Diagonal Exponential Moment Bound -/

section OffDiagonalBound

open scoped Matrix.Norms.Frobenius

private lemma vec_mul_mul_transpose_eq {p q : Type*} [Fintype p] [Fintype q]
    (A : Matrix p p ℝ) (B : Matrix q q ℝ) (Y : Matrix q p ℝ) :
    (B * Y * Aᵀ).vec = (A ⊗ₖ B) *ᵥ Y.vec :=
  (Matrix.kronecker_mulVec_vec B Y A).symm

private lemma offDiag_subg_linear_bound {Ω d : Type*} [MeasurableSpace Ω] [Fintype d]
    [DecidableEq d] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : Ω → d → ℝ} (hζ_meas : Measurable ζ) (hζ_int : Integrable ζ P)
    (hζ_mean : ∫ ω, ζ ω ∂P = 0) {ω_j ω_max : ℝ} (hω_le : ω_j ≤ ω_max)
    (hζ_orlicz : HasQuadFormExpMoment ζ 1 ω_j P) (u : d → ℝ) (lam : ℝ) :
    Integrable (fun ω ↦ Real.exp (lam * (u ⬝ᵥ ζ ω))) P ∧
      ∫ ω, Real.exp (lam * (u ⬝ᵥ ζ ω)) ∂P ≤
        Real.exp (lam ^ 2 * ((1 + ω_max) * (u ⬝ᵥ u) / Real.log 2)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hη_meas : AEStronglyMeasurable (fun ω ↦ u ⬝ᵥ ζ ω) P := by
    have hm : Measurable (fun ω ↦ u ⬝ᵥ ζ ω) := by
      simp only [dotProduct]
      exact Finset.measurable_sum Finset.univ fun a _ ↦
        measurable_const.mul ((continuous_apply a).measurable.comp hζ_meas)
    exact hm.aestronglyMeasurable
  have hη_mean : ∫ ω, u ⬝ᵥ ζ ω ∂P = 0 := by
    simp only [dotProduct]
    have hcoord : ∀ a : d, Integrable (fun ω ↦ ζ ω a) P := fun a ↦ by
      let proj : (d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) a
      exact proj.integrable_comp hζ_int
    rw [integral_finsetSum _ fun a _ ↦ (hcoord a).const_mul (u a)]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [integral_const_mul]
    let proj : (d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) a
    have ha : ∫ ω, ζ ω a ∂P = 0 := by
      simpa [proj, hζ_mean] using proj.integral_comp_comm hζ_int
    rw [ha, mul_zero]
  have hη_mem : MemOrliczPsi 2 (fun ω ↦ u ⬝ᵥ ζ ω) P :=
    hζ_orlicz.memOrliczPsi_two_dotProduct u
  have huu_nn : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun a _ ↦ mul_self_nonneg (u a)
  have hω_max_nn : 0 ≤ ω_max := hζ_orlicz.pos.le.trans hω_le
  set σ : ℝ := Real.sqrt ((1 + ω_max) * (u ⬝ᵥ u) / Real.log 2)
  have hσ_sq : σ ^ 2 = (1 + ω_max) * (u ⬝ᵥ u) / Real.log 2 := Real.sq_sqrt (by positivity)
  have hnorm_sq := hζ_orlicz.psiOrliczNorm_two_dotProduct_sq_le u
  have hnorm_le_σ : psiOrliczNorm 2 (fun ω ↦ u ⬝ᵥ ζ ω) P ≤ σ := by
    refine (sq_le_sq₀ (psiOrliczNorm_nonneg 2 _ P) (Real.sqrt_nonneg _)).mp ?_
    rw [hσ_sq]
    exact hnorm_sq.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) huu_nn) hlog2.le)
  refine ⟨integrable_exp_mul_of_psiOrliczNorm_two_le hη_meas hη_mem hnorm_le_σ lam, ?_⟩
  exact (integral_exp_mul_le_of_psiOrliczNorm_two_le hη_meas hη_mean hη_mem hnorm_le_σ lam).trans_eq
    (by rw [hσ_sq])

private lemma offDiag_decoupled_inner_bound {Ω d K : Type*} [MeasurableSpace Ω] [Fintype d]
    [DecidableEq d] [Fintype K] [DecidableEq K] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : K → Ω → d → ℝ} (hζ_meas : ∀ j, Measurable (ζ j))
    (hζ_indep : iIndepFun ζ P) (hζ_int : ∀ j, Integrable (ζ j) P)
    (hζ_mean : ∀ j, ∫ ω, ζ j ω ∂P = 0) {ω_j : K → ℝ} {ω_max : ℝ}
    (hω_le : ∀ j, ω_j j ≤ ω_max)
    (hζ_orlicz : ∀ j, HasQuadFormExpMoment (ζ j) 1 (ω_j j) P)
    {M : K → K → Matrix d d ℝ} (hM_tr : ∀ j k, (M j k)ᵀ = M k j) (ω₁ : Ω) :
    let u_right : K → d → ℝ := fun k ↦ ∑ j ∈ Finset.univ.erase k, M k j *ᵥ ζ j ω₁
    let c₁ : ℝ := 64 * (1 + ω_max) / Real.log 2
    Integrable (fun ω₂ ↦
      Real.exp (8 * ∑ j : K, ∑ k ∈ Finset.univ.erase j, ζ j ω₁ ⬝ᵥ M j k *ᵥ ζ k ω₂)) P ∧
    ∫ ω₂, Real.exp (8 * ∑ j : K, ∑ k ∈ Finset.univ.erase j, ζ j ω₁ ⬝ᵥ M j k *ᵥ ζ k ω₂) ∂P ≤
      Real.exp (c₁ * ∑ k : K, u_right k ⬝ᵥ u_right k) := by
  intro u_right c₁
  have hexp_eq : (fun ω₂ ↦
      Real.exp (8 * ∑ j : K, ∑ k ∈ Finset.univ.erase j, ζ j ω₁ ⬝ᵥ M j k *ᵥ ζ k ω₂)) =
      fun ω₂ ↦ ∏ k : K, Real.exp (8 * (u_right k ⬝ᵥ ζ k ω₂)) := by
    ext ω₂
    dsimp only [u_right]
    rw [← Real.exp_sum, ← Finset.mul_sum]
    congr 1
    have hswap : ∑ j : K, ∑ k ∈ Finset.univ.erase j, ζ j ω₁ ⬝ᵥ M j k *ᵥ ζ k ω₂ =
        ∑ k : K, ∑ j ∈ Finset.univ.erase k, ζ j ω₁ ⬝ᵥ M j k *ᵥ ζ k ω₂ := by
      simp_rw [sum_erase_univ_eq_ite]
      rw [Finset.sum_comm
        (f := fun (j k : K) ↦ if k ≠ j then ζ j ω₁ ⬝ᵥ M j k *ᵥ ζ k ω₂ else 0)]
      refine Finset.sum_congr rfl fun (k : K) _ ↦ Finset.sum_congr rfl fun (j : K) _ ↦ ?_
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj, Ne.symm hkj]
    rw [hswap]
    refine congrArg (8 * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [sum_dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.dotProduct_mulVec, ← hM_tr k j, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose]
  rw [hexp_eq]
  have hfac_meas : ∀ k : K, Measurable (fun ω₂ ↦ Real.exp (8 * (u_right k ⬝ᵥ ζ k ω₂))) := fun k ↦
    Real.continuous_exp.measurable.comp (measurable_const.mul (by
      simp only [dotProduct]
      exact Finset.measurable_sum Finset.univ fun a _ ↦
        measurable_const.mul ((continuous_apply a).measurable.comp (hζ_meas k))))
  have hfac_indep : iIndepFun (fun k ω₂ ↦ Real.exp (8 * (u_right k ⬝ᵥ ζ k ω₂))) P :=
    hζ_indep.comp (fun k (y : d → ℝ) ↦ Real.exp (8 * (u_right k ⬝ᵥ y))) fun k ↦ by
      have hdot : Measurable (fun y : d → ℝ ↦ u_right k ⬝ᵥ y) := by
        simp only [dotProduct]
        exact Finset.measurable_sum Finset.univ fun a _ ↦
          measurable_const.mul (continuous_apply a).measurable
      exact Real.continuous_exp.measurable.comp (hdot.const_mul 8)
  refine ⟨integrable_prod_of_iIndepFun hfac_indep hfac_meas
    (fun _ _ ↦ (Real.exp_pos _).le)
    (fun k ↦ (offDiag_subg_linear_bound (hζ_meas k) (hζ_int k) (hζ_mean k) (hω_le k)
      (hζ_orlicz k) (u_right k) 8).1), ?_⟩
  rw [integral_prod_of_iIndepFun hfac_indep hfac_meas]
  calc ∏ k : K, ∫ ω₂, Real.exp (8 * (u_right k ⬝ᵥ ζ k ω₂)) ∂P
      ≤ ∏ k : K, Real.exp (8 ^ 2 * ((1 + ω_max) * (u_right k ⬝ᵥ u_right k) / Real.log 2)) :=
        prod_univ_le_prod_univ
          (fun _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
          (fun k ↦ (offDiag_subg_linear_bound (hζ_meas k) (hζ_int k) (hζ_mean k) (hω_le k)
            (hζ_orlicz k) (u_right k) 8).2)
    _ = Real.exp (c₁ * ∑ k : K, u_right k ⬝ᵥ u_right k) := by
        rw [← Real.exp_sum, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [c₁]; ring

private lemma offDiag_gaussian_bridge {Ω d K : Type*} [Fintype d] [Fintype K] [DecidableEq K]
    {ζ : K → Ω → d → ℝ} {M : K → K → Matrix d d ℝ} (hM_tr : ∀ j k, (M j k)ᵀ = M k j)
    {c₁ : ℝ} (hc₁ : 0 ≤ c₁) (ω₁ : Ω) :
    let u_right : K → d → ℝ := fun k ↦ ∑ j ∈ Finset.univ.erase k, M k j *ᵥ ζ j ω₁
    let c_lin : ℝ := Real.sqrt (2 * c₁)
    let v_left : K → EuclideanSpace ℝ (K × d) → d → ℝ :=
      fun j γ ↦ ∑ k ∈ Finset.univ.erase j, M j k *ᵥ (fun a ↦ γ (k, a))
    Real.exp (c₁ * ∑ k : K, u_right k ⬝ᵥ u_right k) =
      ∫ γ : EuclideanSpace ℝ (K × d),
        Real.exp (∑ j : K, c_lin * (v_left j γ ⬝ᵥ ζ j ω₁))
        ∂(stdGaussian (EuclideanSpace ℝ (K × d))) := by
  intro u_right c_lin v_left
  let U : EuclideanSpace ℝ (K × d) :=
    WithLp.toLp 2 (fun ka : K × d ↦ c_lin * u_right ka.1 ka.2)
  have hc_lin_sq : c_lin ^ 2 = 2 * c₁ := Real.sq_sqrt (by positivity)
  have hnormU : ‖U‖ ^ 2 / 2 = c₁ * ∑ k : K, u_right k ⬝ᵥ u_right k := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    simp only [U, mul_pow]
    simp_rw [← Finset.mul_sum]
    rw [hc_lin_sq]
    simp only [dotProduct, sq]
    ring
  have hinnerU : ∀ γ : EuclideanSpace ℝ (K × d),
      ⟪γ, U⟫ = ∑ j : K, c_lin * (v_left j γ ⬝ᵥ ζ j ω₁) := by
    intro γ
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    simp only [U, RCLike.inner_apply, conj_trivial, v_left, u_right,
      dotProduct, Finset.sum_apply, Matrix.mulVec]
    have hswap : ∀ k : K, ∀ a : d,
        (c_lin * ∑ j ∈ Finset.univ.erase k, ∑ b : d, M k j a b * ζ j ω₁ b) * γ (k, a) =
        ∑ j : K, ∑ b : d,
          if k ≠ j then c_lin * (M j k b a * γ (k, a)) * ζ j ω₁ b else 0 := by
      intro k a
      rw [mul_assoc, Finset.sum_mul (R := ℝ), Finset.mul_sum (R := ℝ), sum_erase_univ_eq_ite]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hkj : k ≠ j
      · rw [ite_eq_left_iff.mpr (fun h : ¬ j ≠ k ↦ absurd (not_not.mp h) (Ne.symm hkj)),
          Finset.sum_mul (R := ℝ), Finset.mul_sum (R := ℝ)]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [ite_eq_left_iff.mpr (fun h : ¬ k ≠ j ↦ absurd (not_not.mp h) hkj),
          ← Matrix.transpose_apply (M k j) b a, hM_tr k j]
        ring
      · rw [ite_eq_right_iff.mpr (fun h : j ≠ k ↦ absurd (fun h' ↦ h h'.symm) hkj)]
        symm
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        exact ite_eq_right_iff.mpr (fun h : k ≠ j ↦ absurd h hkj)
    simp_rw [hswap]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm).trans ?_
    rw [Finset.sum_comm, Finset.mul_sum (R := ℝ)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [sum_erase_univ_eq_ite, Finset.sum_mul (R := ℝ), Finset.mul_sum (R := ℝ)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hjk : k = j
    · subst hjk
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_mul, mul_zero, Finset.sum_const_zero]
    · rw [ite_eq_left_iff.mpr (fun h : ¬ k ≠ j ↦ absurd (not_not.mp h) hjk),
        Finset.sum_mul (R := ℝ), Finset.mul_sum (R := ℝ)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [ite_eq_left_iff.mpr (fun h : ¬ k ≠ j ↦ absurd (not_not.mp h) hjk)]
      ring
  rw [← hnormU, ← integral_exp_inner_stdGaussian U]
  refine integral_congr_ae (Filter.Eventually.of_forall fun γ ↦ ?_)
  dsimp only
  rw [hinnerU γ]

private lemma offDiag_integral_exp_le {Ω p q K : Type*} [MeasurableSpace Ω]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Fintype K] [DecidableEq K]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (A : K → Matrix p p ℝ) (B : K → Matrix q q ℝ)
    (Y : K → Ω → Matrix q p ℝ) (ω_j : K → ℝ)
    (hY_meas : ∀ j, Measurable (Y j))
    (hY_indep : iIndepFun Y P)
    (hY_mean : ∀ j, ∫ ω, Y j ω ∂P = 0)
    (hY_orlicz : ∀ j, HasQuadFormExpMoment (fun ω ↦ (Y j ω).vec) 1 (ω_j j) P)
    {W : Matrix (p × q) (p × q) ℝ} (hW : Wᵀ = W)
    (hW_norm : ‖CFC.sqrt (∑ r : K, kronTerm (A r) (B r)) * W *
        CFC.sqrt (∑ r : K, kronTerm (A r) (B r))‖ ≤
      1 / (16 * Real.sqrt 2 *
        (1 + (Finset.univ.image ω_j ∪ {0}).max' (by simp)) / Real.log 2)) :
    let M : K → K → Matrix (p × q) (p × q) ℝ :=
      fun j k ↦ kronBlock (A j) (A k) (B j) (B k) W
    let ω_max : ℝ := (Finset.univ.image ω_j ∪ {0}).max' (by simp)
    let c_G : ℝ := 128 * (1 + ω_max) ^ 2 / (Real.log 2) ^ 2
    Integrable (fun ω ↦ Real.exp (2 * ∑ j : K, ∑ k ∈ Finset.univ.erase j,
      (Y j ω).vec ⬝ᵥ M j k *ᵥ (Y k ω).vec)) P ∧
      ∫ ω, Real.exp (2 * ∑ j : K, ∑ k ∈ Finset.univ.erase j,
        (Y j ω).vec ⬝ᵥ M j k *ᵥ (Y k ω).vec) ∂P ≤
      Real.exp (2 * c_G *
        ‖CFC.sqrt (∑ r : K, kronTerm (A r) (B r)) * W *
          CFC.sqrt (∑ r : K, kronTerm (A r) (B r))‖ ^ 2) := by
  intro M ω_max c_G
  set ζ : K → Ω → (p × q) → ℝ := fun j ω ↦ (Y j ω).vec
  have hζ_meas : ∀ j, Measurable (ζ j) := fun j ↦ measurable_vec_matrix.comp (hY_meas j)
  have hζ_indep : iIndepFun ζ P :=
    hY_indep.comp (fun _ (Z : Matrix q p ℝ) ↦ Z.vec) (fun _ ↦ measurable_vec_matrix)
  have hζ_int : ∀ j, Integrable (ζ j) P := fun j ↦
    integrable_vec_of_hasQuadFormExpMoment (hζ_meas j) (hY_orlicz j)
  have hζ_mean : ∀ j, ∫ ω, ζ j ω ∂P = 0 := fun j ↦
    integral_vec_eq_zero_of_integral_matrix_eq_zero (hY_meas j) (hY_mean j) (hY_orlicz j)
  have hM_tr : ∀ j k, (M j k)ᵀ = M k j := fun j k ↦
    kronBlock_transpose (A j) (A k) (B j) (B k) hW
  have hω_max_nn : 0 ≤ ω_max := Finset.le_max' _ 0 (by simp)
  have hω_le_max : ∀ j : K, ω_j j ≤ ω_max := fun j ↦ Finset.le_max' _ (ω_j j) (by simp)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set c₁ : ℝ := 64 * (1 + ω_max) / Real.log 2
  have hc₁_nn : 0 ≤ c₁ := by positivity
  set c_lin : ℝ := Real.sqrt (2 * c₁)
  have hc_lin_sq : c_lin ^ 2 = 2 * c₁ := Real.sq_sqrt (by positivity)
  have hc_G_nn : 0 ≤ c_G := by dsimp only [c_G]; positivity
  set R_W : ℝ := ‖CFC.sqrt (∑ r : K, kronTerm (A r) (B r)) * W *
    CFC.sqrt (∑ r : K, kronTerm (A r) (B r))‖
  have hc_G_mul_RW : c_G * R_W ^ 2 ≤ 1 / 4 := by
    have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hW_norm
    change R_W ^ 2 ≤ (1 / (16 * Real.sqrt 2 * (1 + ω_max) / Real.log 2)) ^ 2 at hsq
    have h4cG : (16 * Real.sqrt 2 * (1 + ω_max) / Real.log 2) ^ 2 = 4 * c_G := by
      dsimp only [c_G]
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
      ring
    rw [_root_.one_div_pow, h4cG] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq hc_G_nn
    have hc_G_ne : c_G ≠ 0 := by dsimp only [c_G]; positivity
    have hcancel : c_G * (1 / (4 * c_G)) = 1 / 4 := by field_simp [hc_G_ne]
    linarith
  set S : Matrix (K × (p × q)) (K × (p × q)) ℝ := offDiagGramMatrix c_G M
  have hS_psd : S.PosSemidef := offDiagGramMatrix_posSemidef hc_G_nn hM_tr
  have hS_tr_le : S.trace ≤ c_G * R_W ^ 2 := trace_offDiagGramMatrix_le hc_G_nn A B hW
  have hS_op_le_trace : (open scoped Matrix.Norms.L2Operator in ‖S‖) ≤ S.trace := by
    open scoped Matrix.Norms.L2Operator in
    have htr_eig : S.trace = ∑ j, Matrix.IsHermitian.eigenvalues hS_psd.isHermitian j := by
      conv_lhs => rw [Matrix.IsHermitian.spectral_theorem hS_psd.isHermitian]
      simp only [Unitary.conjStarAlgAut_apply]
      rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul,
        Matrix.trace_diagonal]
      simp
    conv_lhs => rw [Matrix.IsHermitian.spectral_theorem hS_psd.isHermitian]
    rw [htr_eig]
    simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
    rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun j _ ↦ hS_psd.eigenvalues_nonneg j)]
    intro i
    simp only [Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq,
      Real.norm_of_nonneg (hS_psd.eigenvalues_nonneg i)]
    exact Finset.single_le_sum (fun j _ ↦ hS_psd.eigenvalues_nonneg j) (Finset.mem_univ i)
  have hS_op_le : (open scoped Matrix.Norms.L2Operator in ‖S‖) ≤ 1 / 4 :=
    hS_op_le_trace.trans (hS_tr_le.trans hc_G_mul_RW)
  set γ_meas : Measure (EuclideanSpace ℝ (K × (p × q))) :=
    stdGaussian (EuclideanSpace ℝ (K × (p × q)))
  let v_left : K → EuclideanSpace ℝ (K × (p × q)) → (p × q) → ℝ :=
    fun j γ ↦ ∑ k ∈ Finset.univ.erase j, M j k *ᵥ (fun a ↦ γ (k, a))
  let G_dec : Ω × Ω → ℝ := fun p ↦
    Real.exp (8 * ∑ j : K, ∑ k ∈ Finset.univ.erase j, ζ j p.1 ⬝ᵥ M j k *ᵥ ζ k p.2)
  let F_gauss : Ω × EuclideanSpace ℝ (K × (p × q)) → ℝ := fun p ↦
    Real.exp (∑ j : K, c_lin * (v_left j p.2 ⬝ᵥ ζ j p.1))
  have hgauss_inner : ∀ γ : EuclideanSpace ℝ (K × (p × q)),
      Integrable (fun ω₁ ↦ F_gauss (ω₁, γ)) P ∧
        ∫ ω₁, F_gauss (ω₁, γ) ∂P ≤ Real.exp ⟪γ, S.toEuclideanLin γ⟫ := by
    intro γ
    have hexp_eq : (fun ω₁ ↦ F_gauss (ω₁, γ)) =
        fun ω₁ ↦ ∏ j : K, Real.exp (c_lin * (v_left j γ ⬝ᵥ ζ j ω₁)) := by
      ext ω₁; dsimp only [F_gauss]; rw [Real.exp_sum]
    rw [hexp_eq]
    have hfac_meas : ∀ j : K,
        Measurable (fun ω₁ ↦ Real.exp (c_lin * (v_left j γ ⬝ᵥ ζ j ω₁))) := fun j ↦
      Real.continuous_exp.measurable.comp (measurable_const.mul (by
        simp only [dotProduct]
        exact Finset.measurable_sum Finset.univ fun a _ ↦
          measurable_const.mul ((continuous_apply a).measurable.comp (hζ_meas j))))
    have hfac_indep : iIndepFun (fun j ω₁ ↦ Real.exp (c_lin * (v_left j γ ⬝ᵥ ζ j ω₁))) P :=
      hζ_indep.comp (fun j (y : (p × q) → ℝ) ↦ Real.exp (c_lin * (v_left j γ ⬝ᵥ y))) fun j ↦ by
        have hdot : Measurable (fun y : (p × q) → ℝ ↦ v_left j γ ⬝ᵥ y) := by
          simp only [dotProduct]
          exact Finset.measurable_sum Finset.univ fun a _ ↦
            measurable_const.mul (continuous_apply a).measurable
        exact Real.continuous_exp.measurable.comp (hdot.const_mul c_lin)
    refine ⟨integrable_prod_of_iIndepFun hfac_indep hfac_meas
      (fun _ _ ↦ (Real.exp_pos _).le)
      (fun j ↦ (offDiag_subg_linear_bound (hζ_meas j) (hζ_int j) (hζ_mean j) (hω_le_max j)
        (hY_orlicz j) (v_left j γ) c_lin).1), ?_⟩
    rw [integral_prod_of_iIndepFun hfac_indep hfac_meas]
    calc ∏ j : K, ∫ ω₁, Real.exp (c_lin * (v_left j γ ⬝ᵥ ζ j ω₁)) ∂P
        ≤ ∏ j : K, Real.exp (c_lin ^ 2 *
            ((1 + ω_max) * (v_left j γ ⬝ᵥ v_left j γ) / Real.log 2)) :=
          prod_univ_le_prod_univ
            (fun _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
            (fun j ↦ (offDiag_subg_linear_bound (hζ_meas j) (hζ_int j) (hζ_mean j) (hω_le_max j)
              (hY_orlicz j) (v_left j γ) c_lin).2)
      _ = Real.exp ⟪γ, S.toEuclideanLin γ⟫ := by
          rw [← Real.exp_sum, inner_toEuclideanLin_offDiagGramMatrix c_G hM_tr γ, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hc_lin_sq]
          dsimp only [c_G, c₁]
          field_simp [hlog2.ne']
          ring
  have hF_meas : Measurable F_gauss := by
    dsimp only [F_gauss, v_left]
    refine Real.continuous_exp.measurable.comp (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
    refine measurable_const.mul ?_
    simp only [dotProduct, Finset.sum_apply, Matrix.mulVec]
    have hcoord_γ : ∀ k : K, ∀ b : p × q,
        Measurable (fun z : Ω × EuclideanSpace ℝ (K × (p × q)) ↦ z.2 (k, b)) := fun k b ↦
      ((continuous_apply (k, b)).comp
        (EuclideanSpace.equiv (K × (p × q)) ℝ).continuous).measurable.comp measurable_snd
    exact Finset.measurable_sum Finset.univ fun a _ ↦
      (Finset.measurable_sum (Finset.univ.erase j) fun k _ ↦
        Finset.measurable_sum Finset.univ fun b _ ↦
          measurable_const.mul (hcoord_γ k b)).mul
        ((continuous_apply a).measurable.comp ((hζ_meas j).comp measurable_fst))
  have hquad_int : Integrable (fun γ ↦ Real.exp ⟪γ, S.toEuclideanLin γ⟫) γ_meas :=
    integrable_exp_quadForm_stdGaussian hS_psd (by linarith)
  have hF_int : Integrable F_gauss (P.prod γ_meas) := by
    refine (integrable_prod_iff' hF_meas.aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall fun γ ↦ (hgauss_inner γ).1,
        hquad_int.mono' hF_meas.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
          (Filter.Eventually.of_forall fun γ ↦ ?_)⟩
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    dsimp only [F_gauss]; simp_rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (hgauss_inner γ).2
  have hdec_step : ∀ ω₁ : Ω, Integrable (fun ω₂ ↦ G_dec (ω₁, ω₂)) P ∧
      ∫ ω₂, G_dec (ω₁, ω₂) ∂P ≤ ∫ γ, F_gauss (ω₁, γ) ∂γ_meas := fun ω₁ ↦
    ⟨(offDiag_decoupled_inner_bound hζ_meas hζ_indep hζ_int hζ_mean hω_le_max hY_orlicz
        hM_tr ω₁).1,
      (offDiag_decoupled_inner_bound hζ_meas hζ_indep hζ_int hζ_mean hω_le_max hY_orlicz
        hM_tr ω₁).2.trans_eq (offDiag_gaussian_bridge (ζ := ζ) hM_tr hc₁_nn ω₁)⟩
  have hG_meas : Measurable G_dec := by
    dsimp only [G_dec]
    refine Real.continuous_exp.measurable.comp (measurable_const.mul
      (Finset.measurable_sum Finset.univ fun j _ ↦
        Finset.measurable_sum (Finset.univ.erase j) fun k _ ↦ ?_))
    simp only [dotProduct, Matrix.mulVec]
    exact Finset.measurable_sum Finset.univ fun a _ ↦
      ((continuous_apply a).measurable.comp ((hζ_meas j).comp measurable_fst)).mul
        (Finset.measurable_sum Finset.univ fun b _ ↦ measurable_const.mul
          ((continuous_apply b).measurable.comp ((hζ_meas k).comp measurable_snd)))
  have hG_int : Integrable G_dec (P.prod P) := by
    refine (integrable_prod_iff hG_meas.aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall fun ω₁ ↦ (hdec_step ω₁).1,
        hF_int.integral_prod_left.mono'
          hG_meas.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω₁ ↦ ?_)⟩
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    dsimp only [G_dec]; simp_rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (hdec_step ω₁).2
  have hdec_bound : ∫ p, G_dec p ∂(P.prod P) ≤ Real.exp (2 * c_G * R_W ^ 2) := by
    calc ∫ p, G_dec p ∂(P.prod P)
        = ∫ ω₁, (∫ ω₂, G_dec (ω₁, ω₂) ∂P) ∂P := integral_prod _ hG_int
      _ ≤ ∫ ω₁, (∫ γ, F_gauss (ω₁, γ) ∂γ_meas) ∂P :=
          integral_mono hG_int.integral_prod_left hF_int.integral_prod_left fun ω₁ ↦
            (hdec_step ω₁).2
      _ = ∫ z, F_gauss z ∂(P.prod γ_meas) := (integral_prod _ hF_int).symm
      _ = ∫ γ, (∫ ω₁, F_gauss (ω₁, γ) ∂P) ∂γ_meas := integral_prod_symm _ hF_int
      _ ≤ ∫ γ, Real.exp ⟪γ, S.toEuclideanLin γ⟫ ∂γ_meas :=
          integral_mono hF_int.integral_prod_right hquad_int fun γ ↦ (hgauss_inner γ).2
      _ ≤ Real.exp (2 * S.trace) :=
          integral_exp_quadForm_stdGaussian_le_exp_two_mul_trace hS_psd hS_op_le
      _ ≤ Real.exp (2 * c_G * R_W ^ 2) :=
          Real.exp_le_exp.mpr (by linarith)
  have hG_int' : Integrable (fun p : Ω × Ω ↦
      Real.exp (4 * 2 * ∑ j : K, ∑ k ∈ Finset.univ.erase j, ζ j p.1 ⬝ᵥ M j k *ᵥ ζ k p.2))
      (P.prod P) :=
    hG_int.congr (Filter.Eventually.of_forall fun _ ↦ by dsimp only [G_dec]; ring_nf)
  exact ⟨integrable_exp_offDiagQuadForm_of_decoupled hζ_indep hζ_int hζ_mean hG_int',
    (integral_exp_offDiagQuadForm_le_decoupled hζ_indep hζ_int hζ_mean hG_int').trans
      ((integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
        dsimp only [G_dec]; ring_nf)).trans_le hdec_bound)⟩

end OffDiagonalBound

/-! ### 6. Main Theorem: Proposition 2.4 -/

section MainProposition

open scoped Matrix.Norms.Frobenius

private lemma cauchySchwarz_integral_mul_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f g : Ω → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_pos : ∀ ω, 0 < f ω) (hg_pos : ∀ ω, 0 < g ω)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) P) (hg2 : Integrable (fun ω ↦ g ω ^ 2) P) :
    Integrable (fun ω ↦ f ω * g ω) P ∧
      ∫ ω, f ω * g ω ∂P ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) * Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
  have hfg_int : Integrable (fun ω ↦ f ω * g ω) P := by
    refine ((hf2.add hg2).const_mul (1 / 2 : ℝ)).mono'
      (hf_meas.mul hg_meas).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hf_pos ω).le (hg_pos ω).le)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (f ω - g ω)]
  refine ⟨hfg_int, ?_⟩
  set A : ℝ := ∫ ω, f ω ^ 2 ∂P
  set B : ℝ := ∫ ω, g ω ^ 2 ∂P
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB_nn : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have hA_ne : A ≠ 0 := by
    intro h0
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hf2).mp h0
    obtain ⟨ω₀, hω₀⟩ := hae.exists
    exact (hf_pos ω₀).ne' (sq_eq_zero_iff.mp hω₀)
  have hB_ne : B ≠ 0 := by
    intro h0
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hg2).mp h0
    obtain ⟨ω₀, hω₀⟩ := hae.exists
    exact (hg_pos ω₀).ne' (sq_eq_zero_iff.mp hω₀)
  have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA_ne)
  have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB_ne)
  set sA : ℝ := Real.sqrt A
  set sB : ℝ := Real.sqrt B
  have hsA_pos : 0 < sA := Real.sqrt_pos.mpr hA_pos
  have hsB_pos : 0 < sB := Real.sqrt_pos.mpr hB_pos
  have hsq_id : ∀ ω, (f ω / sA - g ω / sB) ^ 2 =
      ((1 / A) * f ω ^ 2 - (2 / (sA * sB)) * (f ω * g ω)) + (1 / B) * g ω ^ 2 := fun ω ↦ by
    calc (f ω / sA - g ω / sB) ^ 2
        = f ω ^ 2 / sA ^ 2 - 2 * (f ω * g ω) / (sA * sB) + g ω ^ 2 / sB ^ 2 := by ring
      _ = ((1 / A) * f ω ^ 2 - (2 / (sA * sB)) * (f ω * g ω)) + (1 / B) * g ω ^ 2 := by
          rw [Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]; ring
  have hnonneg : 0 ≤ ∫ ω, (f ω / sA - g ω / sB) ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : ∫ ω, (f ω / sA - g ω / sB) ^ 2 ∂P =
      2 - 2 * (∫ ω, f ω * g ω ∂P) / (sA * sB) := by
    have hint1 : Integrable (fun ω ↦ (1 / A) * f ω ^ 2) P := hf2.const_mul (1 / A)
    have hint2 : Integrable (fun ω ↦ (2 / (sA * sB)) * (f ω * g ω)) P :=
      hfg_int.const_mul (2 / (sA * sB))
    have hint3 : Integrable (fun ω ↦ (1 / B) * g ω ^ 2) P := hg2.const_mul (1 / B)
    have hrew : (∫ ω, (f ω / sA - g ω / sB) ^ 2 ∂P) =
        ∫ ω, (((1 / A) * f ω ^ 2 - (2 / (sA * sB)) * (f ω * g ω)) + (1 / B) * g ω ^ 2) ∂P :=
      integral_congr_ae (Filter.Eventually.of_forall hsq_id)
    rw [hrew,
      integral_add (f := fun ω ↦ (1 / A) * f ω ^ 2 - (2 / (sA * sB)) * (f ω * g ω))
        (g := fun ω ↦ (1 / B) * g ω ^ 2) (hint1.sub hint2) hint3,
      integral_sub (f := fun ω ↦ (1 / A) * f ω ^ 2)
        (g := fun ω ↦ (2 / (sA * sB)) * (f ω * g ω)) hint1 hint2,
      integral_const_mul, integral_const_mul, integral_const_mul]
    change (1 / A) * A - (2 / (sA * sB)) * (∫ ω, f ω * g ω ∂P) + (1 / B) * B = _
    rw [one_div_mul_cancel hA_pos.ne', one_div_mul_cancel hB_pos.ne']
    ring
  rw [hexp] at hnonneg
  have hdiv : (∫ ω, f ω * g ω ∂P) / (sA * sB) ≤ 1 := by
    linarith [show (2 * ∫ ω, f ω * g ω ∂P) / (sA * sB) =
      2 * ((∫ ω, f ω * g ω ∂P) / (sA * sB)) by ring]
  exact (div_le_one (mul_pos hsA_pos hsB_pos)).mp hdiv

/-- **Proposition 2.4:** If `X ω = ∑ j : K, B j * Y j ω * (A j)ᵀ` where
`Y : K → Ω → Matrix q p ℝ` is an independent family of centered random matrices whose
vectorizations satisfy `HasQuadFormExpMoment (fun ω ↦ (Y j ω).vec) 1 (ω_j j) P`, then
`(X ·).vec` satisfies `HasQuadFormExpMoment` with covariance
`Sigma = ∑ j : K, (A j * (A j)ᵀ) ⊗ₖ (B j * (B j)ᵀ)` and parameter
`max (2 * ω_max) (16 * Real.sqrt 2 * (1 + ω_max) / Real.log 2)`. -/
theorem hasQuadFormExpMoment_sum_mul_transpose
    {Ω p q K : Type*} [MeasurableSpace Ω]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Fintype K]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (A : K → Matrix p p ℝ) (B : K → Matrix q q ℝ)
    (Y : K → Ω → Matrix q p ℝ) (ω_j : K → ℝ)
    (hY_meas : ∀ j, Measurable (Y j))
    (hY_indep : iIndepFun Y P)
    (hY_mean : ∀ j, ∫ ω, Y j ω ∂P = 0)
    (hY_orlicz : ∀ j, HasQuadFormExpMoment (fun ω ↦ (Y j ω).vec) 1 (ω_j j) P) :
    let ω_max : ℝ := (Finset.univ.image ω_j ∪ {0}).max' (by simp)
    HasQuadFormExpMoment
      (fun ω ↦ (∑ j : K, B j * Y j ω * (A j)ᵀ).vec)
      (∑ j : K, (A j * (A j)ᵀ) ⊗ₖ (B j * (B j)ᵀ))
      (max (2 * ω_max) (16 * Real.sqrt 2 * (1 + ω_max) / Real.log 2)) P := by
  classical
  intro ω_max
  set Sigma : Matrix (p × q) (p × q) ℝ := ∑ j : K, kronTerm (A j) (B j)
  set ω_out : ℝ := max (2 * ω_max) (16 * Real.sqrt 2 * (1 + ω_max) / Real.log 2)
  have hω_max_nn : 0 ≤ ω_max := Finset.le_max' _ 0 (by simp)
  have hω_le_max : ∀ j : K, ω_j j ≤ ω_max := fun j ↦ Finset.le_max' _ (ω_j j) (by simp)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hω_out_pos : 0 < ω_out :=
    lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨hω_out_pos, fun V hV ↦ ?_⟩
  set W : Matrix (p × q) (p × q) ℝ := symmPart V
  have hW_tr : Wᵀ = W := symmPart_transpose V
  have hSigma_tr : Sigmaᵀ = Sigma := sum_kronTerm_transpose A B
  have hSigma_psd : Sigma.PosSemidef := sum_kronTerm_posSemidef A B
  have hW_norm : ‖CFC.sqrt Sigma * W * CFC.sqrt Sigma‖ ≤ 1 / ω_out :=
    (frobenius_norm_sqrt_mul_symmPart_mul_sqrt_le Sigma V).trans hV
  set R_W : ℝ := ‖CFC.sqrt Sigma * W * CFC.sqrt Sigma‖
  have hR_le_R_V : R_W ≤ ‖CFC.sqrt Sigma * V * CFC.sqrt Sigma‖ :=
    frobenius_norm_sqrt_mul_symmPart_mul_sqrt_le Sigma V
  set M : K → K → Matrix (p × q) (p × q) ℝ :=
    fun j k ↦ kronBlock (A j) (A k) (B j) (B k) W
  set ζ : K → Ω → (p × q) → ℝ := fun j ω ↦ (Y j ω).vec
  have hζ_meas : ∀ j, Measurable (ζ j) := fun j ↦ measurable_vec_matrix.comp (hY_meas j)
  have hζ_indep : iIndepFun ζ P :=
    hY_indep.comp (fun _ (Z : Matrix q p ℝ) ↦ Z.vec) (fun _ ↦ measurable_vec_matrix)
  have hquad_split : ∀ ω : Ω,
      (∑ j : K, B j * Y j ω * (A j)ᵀ).vec ⬝ᵥ V *ᵥ (∑ j : K, B j * Y j ω * (A j)ᵀ).vec -
        (V * Sigma).trace =
      (∑ j : K, ζ j ω ⬝ᵥ M j j *ᵥ ζ j ω - (W * Sigma).trace) +
        (∑ j : K, ∑ k ∈ Finset.univ.erase j, ζ j ω ⬝ᵥ M j k *ᵥ ζ k ω) := by
    intro ω
    rw [← dotProduct_mulVec_symmPart V _, ← trace_symmPart_mul_of_transpose_eq V hSigma_tr]
    change (∑ j : K, B j * Y j ω * (A j)ᵀ).vec ⬝ᵥ W *ᵥ (∑ j : K, B j * Y j ω * (A j)ᵀ).vec -
      (W * Sigma).trace = _
    have hvec_sum : (∑ j : K, B j * Y j ω * (A j)ᵀ).vec =
        ∑ j : K, (A j ⊗ₖ B j) *ᵥ ζ j ω := by
      rw [Matrix.vec_sum]
      exact Finset.sum_congr rfl fun j _ ↦ vec_mul_mul_transpose_eq (A j) (B j) (Y j ω)
    rw [hvec_sum, Matrix.mulVec_sum, sum_dotProduct]
    have hterm : ∀ j : K,
        ((A j ⊗ₖ B j) *ᵥ ζ j ω) ⬝ᵥ ∑ k : K, W *ᵥ ((A k ⊗ₖ B k) *ᵥ ζ k ω) =
        ζ j ω ⬝ᵥ M j j *ᵥ ζ j ω +
          ∑ k ∈ Finset.univ.erase j, ζ j ω ⬝ᵥ M j k *ᵥ ζ k ω := by
      intro j
      rw [dotProduct_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      congr 1
      · exact kron_mulVec_dotProduct_mul_kron_mulVec (A j) (A j) (B j) (B j) W (ζ j ω) (ζ j ω)
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        exact kron_mulVec_dotProduct_mul_kron_mulVec (A j) (A k) (B j) (B k) W (ζ j ω) (ζ k ω)
    simp_rw [hterm, Finset.sum_add_distrib]
    ring
  -- Step 1: Diagonal bound
  set f : Ω → ℝ := fun ω ↦ Real.exp (∑ j : K, ζ j ω ⬝ᵥ M j j *ᵥ ζ j ω - (W * Sigma).trace)
  set g : Ω → ℝ := fun ω ↦
    Real.exp (∑ j : K, ∑ k ∈ Finset.univ.erase j, ζ j ω ⬝ᵥ M j k *ᵥ ζ k ω)
  have hquad_meas : ∀ j k : K, Measurable (fun ω ↦ ζ j ω ⬝ᵥ M j k *ᵥ ζ k ω) := fun j k ↦ by
    simp only [dotProduct, Matrix.mulVec]
    exact Finset.measurable_sum Finset.univ fun a _ ↦
      ((continuous_apply a).measurable.comp (hζ_meas j)).mul
        (Finset.measurable_sum Finset.univ fun b _ ↦
          measurable_const.mul ((continuous_apply b).measurable.comp (hζ_meas k)))
  have hf_meas : Measurable f := Real.continuous_exp.measurable.comp
    ((Finset.measurable_sum Finset.univ fun j _ ↦ hquad_meas j j).sub measurable_const)
  have hg_meas : Measurable g := Real.continuous_exp.measurable.comp
    (Finset.measurable_sum Finset.univ fun j _ ↦
      Finset.measurable_sum (Finset.univ.erase j) fun k _ ↦ hquad_meas j k)
  have hf2_eq : (fun ω ↦ f ω ^ 2) = fun ω ↦
      ∏ j : K, Real.exp (ζ j ω ⬝ᵥ ((2 : ℝ) • M j j) *ᵥ ζ j ω -
        (((2 : ℝ) • M j j) * (1 : Matrix (p × q) (p × q) ℝ)).trace) := by
    ext ω
    dsimp only [f]
    rw [← Real.exp_nat_mul, ← Real.exp_sum, trace_mul_sum_kronTerm A B]
    congr 1
    simp only [Nat.cast_ofNat, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.mul_one,
      Matrix.trace_smul, Finset.sum_sub_distrib, Finset.mul_sum, mul_sub]
    rfl
  have hdiag_j : ∀ j : K,
      Integrable (fun ω ↦ Real.exp (ζ j ω ⬝ᵥ ((2 : ℝ) • M j j) *ᵥ ζ j ω -
        (((2 : ℝ) • M j j) * (1 : Matrix (p × q) (p × q) ℝ)).trace)) P ∧
      ∫ ω, Real.exp (ζ j ω ⬝ᵥ ((2 : ℝ) • M j j) *ᵥ ζ j ω -
        (((2 : ℝ) • M j j) * (1 : Matrix (p × q) (p × q) ℝ)).trace) ∂P ≤
        Real.exp (4 * ω_max ^ 2 * ‖M j j‖ ^ 2) := by
    intro j
    have hωj_pos : 0 < ω_j j := (hY_orlicz j).pos
    have hMjj_le : ‖M j j‖ ≤ R_W := frobenius_norm_kronBlock_self_le_sum A B hW_tr j
    have h2Mjj_norm : ‖CFC.sqrt (1 : Matrix (p × q) (p × q) ℝ) * ((2 : ℝ) • M j j) *
        CFC.sqrt 1‖ ≤ 1 / ω_j j := by
      simp only [CFC.sqrt_one, Matrix.one_mul, Matrix.mul_one, norm_smul,
        Real.norm_of_nonneg zero_le_two]
      have h1 : 2 * ‖M j j‖ ≤ 2 * R_W := by linarith
      have h2 : 2 * R_W ≤ 2 * (1 / ω_out) := by linarith
      have h2ω : 2 * ω_max ≤ ω_out := le_max_left _ _
      have h3 : 2 * (1 / ω_out) ≤ 1 / ω_j j := by
        rw [show 2 * (1 / ω_out) = 1 / (ω_out / 2) by ring]
        exact one_div_le_one_div_of_le hωj_pos (by linarith [hω_le_max j])
      linarith
    refine ⟨(hY_orlicz j).integrable_exp h2Mjj_norm, ?_⟩
    refine ((hY_orlicz j).integral_exp_le h2Mjj_norm).trans (Real.exp_le_exp.mpr ?_)
    simp only [CFC.sqrt_one, Matrix.one_mul, Matrix.mul_one, norm_smul,
      Real.norm_of_nonneg zero_le_two]
    have hsq_ω : ω_j j ^ 2 ≤ ω_max ^ 2 := (sq_le_sq₀ hωj_pos.le hω_max_nn).mpr (hω_le_max j)
    calc ω_j j ^ 2 * (2 * ‖M j j‖) ^ 2
        = 4 * ω_j j ^ 2 * ‖M j j‖ ^ 2 := by ring
      _ ≤ 4 * ω_max ^ 2 * ‖M j j‖ ^ 2 := by nlinarith [sq_nonneg ‖M j j‖]
  have hdiag_fac_meas : ∀ j : K, Measurable (fun ω ↦
      Real.exp (ζ j ω ⬝ᵥ ((2 : ℝ) • M j j) *ᵥ ζ j ω -
        (((2 : ℝ) • M j j) * (1 : Matrix (p × q) (p × q) ℝ)).trace)) := fun j ↦ by
    simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact Real.continuous_exp.measurable.comp
      (((hquad_meas j j).const_mul 2).sub measurable_const)
  have hdiag_fac_indep : iIndepFun (fun j ω ↦
      Real.exp (ζ j ω ⬝ᵥ ((2 : ℝ) • M j j) *ᵥ ζ j ω -
        (((2 : ℝ) • M j j) * (1 : Matrix (p × q) (p × q) ℝ)).trace)) P :=
    hζ_indep.comp (fun j y ↦ Real.exp (y ⬝ᵥ ((2 : ℝ) • M j j) *ᵥ y -
      (((2 : ℝ) • M j j) * (1 : Matrix (p × q) (p × q) ℝ)).trace))
      fun j ↦ Real.continuous_exp.measurable.comp ((Finset.measurable_sum Finset.univ fun a _ ↦
        (continuous_apply a).measurable.mul (Finset.measurable_sum Finset.univ fun b _ ↦
          measurable_const.mul (continuous_apply b).measurable)).sub measurable_const)
  have hf2_int : Integrable (fun ω ↦ f ω ^ 2) P := by
    rw [hf2_eq]
    exact integrable_prod_of_iIndepFun hdiag_fac_indep hdiag_fac_meas
      (fun _ _ ↦ (Real.exp_pos _).le) (fun j ↦ (hdiag_j j).1)
  have hf2_bound : ∫ ω, f ω ^ 2 ∂P ≤
      Real.exp (2 * (2 * ω_max ^ 2 * ∑ j : K, ‖M j j‖ ^ 2)) := by
    rw [hf2_eq, integral_prod_of_iIndepFun hdiag_fac_indep hdiag_fac_meas]
    calc ∏ j : K, ∫ ω, Real.exp (ζ j ω ⬝ᵥ ((2 : ℝ) • M j j) *ᵥ ζ j ω -
            (((2 : ℝ) • M j j) * (1 : Matrix (p × q) (p × q) ℝ)).trace) ∂P
        ≤ ∏ j : K, Real.exp (4 * ω_max ^ 2 * ‖M j j‖ ^ 2) :=
          prod_univ_le_prod_univ
            (fun _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
            (fun j ↦ (hdiag_j j).2)
      _ = Real.exp (2 * (2 * ω_max ^ 2 * ∑ j : K, ‖M j j‖ ^ 2)) := by
          rw [← Real.exp_sum, Finset.mul_sum, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ by ring
  -- Steps 2-4: Off-diagonal bound
  set c_G : ℝ := 128 * (1 + ω_max) ^ 2 / (Real.log 2) ^ 2
  have hW_norm_off : R_W ≤ 1 / (16 * Real.sqrt 2 * (1 + ω_max) / Real.log 2) :=
    hW_norm.trans (one_div_le_one_div_of_le (by positivity) (le_max_right _ _))
  have hoff := offDiag_integral_exp_le A B Y ω_j hY_meas hY_indep hY_mean hY_orlicz hW_tr
    hW_norm_off
  have hg2_eq : (fun ω ↦ g ω ^ 2) = fun ω ↦
      Real.exp (2 * ∑ j : K, ∑ k ∈ Finset.univ.erase j, ζ j ω ⬝ᵥ M j k *ᵥ ζ k ω) := by
    ext ω; dsimp only [g]; rw [← Real.exp_nat_mul]; simp
  have hg2_int : Integrable (fun ω ↦ g ω ^ 2) P := by
    rw [hg2_eq]; exact hoff.1
  have hg2_bound : ∫ ω, g ω ^ 2 ∂P ≤ Real.exp (2 * c_G * R_W ^ 2) := by
    rw [hg2_eq]; exact hoff.2
  -- Step 5: Combine via Cauchy-Schwarz
  have hcs := cauchySchwarz_integral_mul_le hf_meas hg_meas (fun _ ↦ Real.exp_pos _)
    (fun _ ↦ Real.exp_pos _) hf2_int hg2_int
  have hfg_eq : (fun ω' ↦ Real.exp
      ((fun ω ↦ (∑ j : K, B j * Y j ω * (A j)ᵀ).vec) ω' ⬝ᵥ V *ᵥ
        (fun ω ↦ (∑ j : K, B j * Y j ω * (A j)ᵀ).vec) ω' -
        (V * ∑ j : K, (A j * (A j)ᵀ) ⊗ₖ (B j * (B j)ᵀ)).trace)) = fun ω ↦ f ω * g ω := by
    change (fun ω ↦ Real.exp
      ((∑ j : K, B j * Y j ω * (A j)ᵀ).vec ⬝ᵥ V *ᵥ (∑ j : K, B j * Y j ω * (A j)ᵀ).vec -
        (V * Sigma).trace)) = fun ω ↦ f ω * g ω
    ext ω; dsimp only [f, g]; rw [hquad_split ω, Real.exp_add]
  rw [hfg_eq]
  refine ⟨hcs.1, ?_⟩
  have hpos_int : 0 < ∫ ω, f ω * g ω ∂P := by
    have hnn : ∀ ω, 0 ≤ f ω * g ω := fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    refine lt_of_le_of_ne (integral_nonneg hnn) (Ne.symm fun heq0 ↦ ?_)
    obtain ⟨ω₀, hω₀⟩ := ((integral_eq_zero_iff_of_nonneg hnn hcs.1).mp heq0).exists
    exact (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne' hω₀
  rw [Real.log_le_iff_le_exp hpos_int]
  have hsqrt_prod : Real.sqrt (∫ ω, f ω ^ 2 ∂P) * Real.sqrt (∫ ω, g ω ^ 2 ∂P) ≤
      Real.exp (2 * ω_max ^ 2 * ∑ j : K, ‖M j j‖ ^ 2 + c_G * R_W ^ 2) := by
    have h1 : Real.sqrt (∫ ω, f ω ^ 2 ∂P) ≤ Real.exp (2 * ω_max ^ 2 * ∑ j : K, ‖M j j‖ ^ 2) := by
      refine (Real.sqrt_le_sqrt hf2_bound).trans_eq ?_; rw [← Real.exp_half]; congr 1; ring
    have h2 : Real.sqrt (∫ ω, g ω ^ 2 ∂P) ≤ Real.exp (c_G * R_W ^ 2) := by
      refine (Real.sqrt_le_sqrt hg2_bound).trans_eq ?_; rw [← Real.exp_half]; congr 1; ring
    rw [Real.exp_add]
    exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.exp_pos _).le
  have hdiag_sum_le : ∑ j : K, ‖M j j‖ ^ 2 ≤ R_W ^ 2 :=
    sum_diag_frobenius_norm_sq_kronBlock_le A B hW_tr
  have hexp_le : 2 * ω_max ^ 2 * ∑ j : K, ‖M j j‖ ^ 2 + c_G * R_W ^ 2 ≤
      ω_out ^ 2 * ‖CFC.sqrt Sigma * V * CFC.sqrt Sigma‖ ^ 2 := by
    have hcoeff : 2 * ω_max ^ 2 + c_G ≤ ω_out ^ 2 := by
      have h1 : 2 * ω_max ^ 2 = (1 / 2) * (2 * ω_max) ^ 2 := by ring
      have h2 : (2 * ω_max) ^ 2 ≤ ω_out ^ 2 :=
        (sq_le_sq₀ (by positivity) (by positivity)).mpr (le_max_left _ _)
      have h3 : c_G = (1 / 4) * (16 * Real.sqrt 2 * (1 + ω_max) / Real.log 2) ^ 2 := by
        dsimp only [c_G]
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
        ring
      have h4 : (16 * Real.sqrt 2 * (1 + ω_max) / Real.log 2) ^ 2 ≤ ω_out ^ 2 :=
        (sq_le_sq₀ (by positivity) (by positivity)).mpr (le_max_right _ _)
      nlinarith [sq_nonneg ω_out]
    have hdiag_mul : 2 * ω_max ^ 2 * ∑ j : K, ‖M j j‖ ^ 2 ≤ 2 * ω_max ^ 2 * R_W ^ 2 :=
      mul_le_mul_of_nonneg_left hdiag_sum_le (by positivity)
    calc 2 * ω_max ^ 2 * ∑ j : K, ‖M j j‖ ^ 2 + c_G * R_W ^ 2
        ≤ 2 * ω_max ^ 2 * R_W ^ 2 + c_G * R_W ^ 2 := add_le_add_left hdiag_mul _
      _ = (2 * ω_max ^ 2 + c_G) * R_W ^ 2 := by ring
      _ ≤ ω_out ^ 2 * R_W ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff (sq_nonneg R_W)
      _ ≤ ω_out ^ 2 * ‖CFC.sqrt Sigma * V * CFC.sqrt Sigma‖ ^ 2 :=
          mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hR_le_R_V)
            (sq_nonneg ω_out)
  exact hcs.2.trans (hsqrt_prod.trans (Real.exp_le_exp.mpr hexp_le))

/-- Monotonicity corollary of `hasQuadFormExpMoment_sum_mul_transpose`: any parameter `ω` at
least `max (2 * ω_max) (16 * Real.sqrt 2 * (1 + ω_max) / Real.log 2)` also witnesses
`HasQuadFormExpMoment` for the structured matrix model. -/
theorem hasQuadFormExpMoment_sum_mul_transpose_of_le
    {Ω p q K : Type*} [MeasurableSpace Ω]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Fintype K]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (A : K → Matrix p p ℝ) (B : K → Matrix q q ℝ)
    (Y : K → Ω → Matrix q p ℝ) (ω_j : K → ℝ)
    (hY_meas : ∀ j, Measurable (Y j))
    (hY_indep : iIndepFun Y P)
    (hY_mean : ∀ j, ∫ ω, Y j ω ∂P = 0)
    (hY_orlicz : ∀ j, HasQuadFormExpMoment (fun ω ↦ (Y j ω).vec) 1 (ω_j j) P)
    {ω : ℝ}
    (hω : max (2 * (Finset.univ.image ω_j ∪ {0}).max' (by simp))
      (16 * Real.sqrt 2 * (1 + (Finset.univ.image ω_j ∪ {0}).max' (by simp)) / Real.log 2) ≤ ω) :
    HasQuadFormExpMoment
      (fun ω' ↦ (∑ j : K, B j * Y j ω' * (A j)ᵀ).vec)
      (∑ j : K, (A j * (A j)ᵀ) ⊗ₖ (B j * (B j)ᵀ)) ω P :=
  hasQuadFormExpMoment_mono
    (hasQuadFormExpMoment_sum_mul_transpose A B Y ω_j hY_meas hY_indep hY_mean hY_orlicz) hω

end MainProposition

end Papers.arxiv_2402_10032
