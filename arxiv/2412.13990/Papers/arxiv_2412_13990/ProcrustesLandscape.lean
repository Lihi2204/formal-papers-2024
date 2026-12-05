module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Foivos Alimisis, Bart Vandereycken, "A
   geodesic convexity-like structure for the polar decomposition of a square matrix",
   arXiv:2412.13990, https://arxiv.org/abs/2412.13990. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2412_13990.OrthogonalGeometry

import PaperLib.Analysis.Matrix.OrthogonalProcrustes

/-!
# Orthogonal Procrustes Objective, Polar Factor Minimizers, and Riemannian Derivatives

This module formalizes the orthogonal Procrustes objective
$f(X) = -\mathrm{Tr}(CX)$ of Section 4 of Alimisis and Vandereycken
(`arXiv:2412.13990`), the two-sided reduction
$\|A X_1 - B X_2\|_F^2 = \|A X_1 X_2^T - B\|_F^2$, singular value bounds $\sigma_{\max}(C)$ and
$\sigma_{\min}(C)$, the SVD polar-factor global minimizer characterization $X_* = V U^T$ and
uniqueness criterion ($C$ invertible), and the Riemannian gradient and
Hessian on $\mathbb{O}(n)$.

## Main declarations

* `Papers.arxiv_2412_13990.procrustesObj`, `Papers.arxiv_2412_13990.procrustesMinVal`:
  objective $f(X) = -\mathrm{Tr}(CX)$ and its global minimum $f_*$.
* `Papers.arxiv_2412_13990.sigmaMax`, `Papers.arxiv_2412_13990.sigmaMin`: largest and smallest
  singular values $\sigma_{\max}(C)$ and $\sigma_{\min}(C)$.
* `Papers.arxiv_2412_13990.exists_svd_polar_minimizer`,
  `Papers.arxiv_2412_13990.unique_minimizer_iff_isUnit`: global optimality of $X_* = V U^T$ from
  an SVD $C = U \Sigma V^T$ and uniqueness characterization ($C$ invertible).
* `Papers.arxiv_2412_13990.procrustesGrad`, `Papers.arxiv_2412_13990.procrustesHess`:
  Riemannian gradient and Hessian.
* `Papers.arxiv_2412_13990.procrustesHess_quadratic_form`: quadratic form identity
  $\langle \dot{X}, \mathrm{Hess}\,f(X)[\dot{X}] \rangle = \mathrm{Tr}(CX \Omega \Omega^T)$.

## Source correspondence

* `main.tex` Section 4 (`\label{main_problem}`, and Hessian quadratic form at line 614).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2412_13990

/-! ### 1. Singular Values, Procrustes Objective, and Global Minimizers -/

section ObjectiveAndSVD

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Orthogonal Procrustes objective $f(X) = -\mathrm{Tr}(CX)$ on $\mathbb{O}(n)$. -/
def procrustesObj (C : Matrix n n ℝ) (X : Matrix.orthogonalGroup n ℝ) : ℝ :=
  -Matrix.trace (C * (X : Matrix n n ℝ))

/-- Definitional unfolding of `procrustesObj`. -/
@[simp]
theorem procrustesObj_def (C : Matrix n n ℝ) (X : Matrix.orthogonalGroup n ℝ) :
    procrustesObj C X = -Matrix.trace (C * (X : Matrix n n ℝ)) := rfl

/-- Global minimum $f_* = \inf_{X \in \mathbb{O}(n)} f(X)$ of the Procrustes objective. -/
noncomputable def procrustesMinVal (C : Matrix n n ℝ) : ℝ :=
  sInf (Set.range (procrustesObj C))

/-- Largest singular value $\sigma_{\max}(C) = \|C\|_2$ (Euclidean operator norm). -/
noncomputable def sigmaMax (C : Matrix n n ℝ) : ℝ :=
  open scoped Matrix.Norms.L2Operator in ‖C‖

/-- Definitional unfolding of `sigmaMax`. -/
theorem sigmaMax_def (C : Matrix n n ℝ) :
    sigmaMax C = (open scoped Matrix.Norms.L2Operator in ‖C‖) := rfl

/-- Smallest singular value $\sigma_{\min}(C) = \inf_{\|x\|_2 = 1} \|C x\|_2$ (`0` when `n` is
empty). -/
noncomputable def sigmaMin (C : Matrix n n ℝ) : ℝ := by
  classical
  exact if IsEmpty n then 0
    else sInf (Set.range fun x : {x : EuclideanSpace ℝ n // ‖x‖ = 1} ↦
      ‖(EuclideanSpace.equiv n ℝ).symm (C *ᵥ x.1.ofLp)‖)

/-- Two-sided Procrustes objective `‖A * X₁ - B * X₂‖_F^2` reduces by right orthogonal invariance
to the one-sided objective `‖A * (X₁ * X₂⁻¹) - B‖_F^2`. -/
theorem procrustesTwoSided_eq_oneSided {k : Type*} [Fintype k]
    (A B : Matrix k n ℝ) (X₁ X₂ : Matrix.orthogonalGroup n ℝ) :
    ‖A * (X₁ : Matrix n n ℝ) - B * (X₂ : Matrix n n ℝ)‖ ^ 2 =
      ‖A * ((X₁ * X₂⁻¹ : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) - B‖ ^ 2 := by
  let D : Matrix k n ℝ := A * ((X₁ * X₂⁻¹ : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) - B
  have h1 : A * (X₁ : Matrix n n ℝ) - B * (X₂ : Matrix n n ℝ) = D * (X₂ : Matrix n n ℝ) := by
    dsimp only [D]
    have hmul : ((X₁ * X₂⁻¹ : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) =
        (X₁ : Matrix n n ℝ) * (X₂ : Matrix n n ℝ)ᵀ := rfl
    rw [hmul, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, orth_transpose_mul_self X₂,
      Matrix.mul_one]
  rw [h1, Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self (D * (X₂ : Matrix n n ℝ)),
    Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self D, Matrix.transpose_mul, Matrix.mul_assoc,
    Matrix.trace_mul_comm (X₂ : Matrix n n ℝ)ᵀ, ← Matrix.mul_assoc,
    Matrix.mul_assoc (Dᵀ * D), orth_mul_transpose_self X₂, Matrix.mul_one]

/-- Equivalence between `‖A * X - B‖_F^2` and `procrustesObj (Bᵀ * A) X`. -/
theorem procrustesReduction_sq_frobenius {k : Type*} [Fintype k]
    (A B : Matrix k n ℝ) (X : Matrix.orthogonalGroup n ℝ) :
    ‖A * (X : Matrix n n ℝ) - B‖ ^ 2 =
      ‖A‖ ^ 2 + ‖B‖ ^ 2 + 2 * procrustesObj (Bᵀ * A) X := by
  rw [← norm_neg (A * (X : Matrix n n ℝ) - B), neg_sub,
    Matrix.frobenius_sub_mul_sq_eq B A (orth_transpose_mul_self X), procrustesObj_def]
  ring

/-- Every real square matrix `C` admits a square SVD `C = U * Matrix.diagonal σ * Vᵀ` with
`U, V ∈ O(n)` and `∀ i, 0 ≤ σ i`. -/
theorem exists_matrix_svd (C : Matrix n n ℝ) :
    ∃ (U V : Matrix.orthogonalGroup n ℝ) (σ : n → ℝ),
      (∀ i, 0 ≤ σ i) ∧ C = (U : Matrix n n ℝ) * Matrix.diagonal σ * (V : Matrix n n ℝ)ᵀ := by
  obtain ⟨U₀, V₀, σ, hU₀, hV₀, hσ, hC⟩ := Matrix.exists_real_svd C
  exact ⟨⟨U₀, (Matrix.mem_orthogonalGroup_iff' n ℝ).mpr hU₀⟩,
    ⟨V₀, (Matrix.mem_orthogonalGroup_iff' n ℝ).mpr hV₀⟩, σ, hσ, hC⟩

private lemma svd_mulVec_norm_sq {C : Matrix n n ℝ} {U V : Matrix.orthogonalGroup n ℝ} {σ : n → ℝ}
    (hsvd : C = (U : Matrix n n ℝ) * Matrix.diagonal σ * (V : Matrix n n ℝ)ᵀ)
    (x : EuclideanSpace ℝ n) :
    ‖(EuclideanSpace.equiv n ℝ).symm (C *ᵥ x.ofLp)‖ ^ 2 =
      ∑ i : n, σ i ^ 2 *
        (((EuclideanSpace.equiv n ℝ).symm
          (((V⁻¹ : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) *ᵥ x.ofLp)).ofLp i) ^ 2 := by
  let y : EuclideanSpace ℝ n :=
    (EuclideanSpace.equiv n ℝ).symm
      (((V⁻¹ : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) *ᵥ x.ofLp)
  have hy_ofLp : y.ofLp = (V : Matrix n n ℝ)ᵀ *ᵥ x.ofLp := rfl
  have hvec : (EuclideanSpace.equiv n ℝ).symm (C *ᵥ x.ofLp) =
      (EuclideanSpace.equiv n ℝ).symm
        ((U : Matrix n n ℝ) *ᵥ (Matrix.diagonal σ *ᵥ y.ofLp)) := by
    ext i
    rw [hsvd, hy_ofLp, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [hvec, orth_mulVec_norm_eq U, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs]
  dsimp only [y]
  ring

private lemma svd_mulVec_basis_norm {C : Matrix n n ℝ} {U V : Matrix.orthogonalGroup n ℝ}
    {σ : n → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    (hsvd : C = (U : Matrix n n ℝ) * Matrix.diagonal σ * (V : Matrix n n ℝ)ᵀ) (i₀ : n) :
    let x₀ : EuclideanSpace ℝ n :=
      (EuclideanSpace.equiv n ℝ).symm ((V : Matrix n n ℝ) *ᵥ (EuclideanSpace.single i₀ 1).ofLp)
    ‖x₀‖ = 1 ∧ ‖(EuclideanSpace.equiv n ℝ).symm (C *ᵥ x₀.ofLp)‖ = σ i₀ := by
  let x₀ : EuclideanSpace ℝ n :=
    (EuclideanSpace.equiv n ℝ).symm ((V : Matrix n n ℝ) *ᵥ (EuclideanSpace.single i₀ 1).ofLp)
  have hx₀ : ‖x₀‖ = 1 := by
    dsimp only [x₀]
    rw [orth_mulVec_norm_eq V]
    simp
  refine ⟨hx₀, ?_⟩
  have hsq : ‖(EuclideanSpace.equiv n ℝ).symm (C *ᵥ x₀.ofLp)‖ ^ 2 = σ i₀ ^ 2 := by
    rw [svd_mulVec_norm_sq hsvd x₀]
    have hy : (EuclideanSpace.equiv n ℝ).symm
        (((V⁻¹ : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) *ᵥ x₀.ofLp) =
        EuclideanSpace.single i₀ 1 := by
      ext i
      change (((V⁻¹ : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) *ᵥ
        ((V : Matrix n n ℝ) *ᵥ (EuclideanSpace.single i₀ (1 : ℝ)).ofLp)) i =
        (EuclideanSpace.single i₀ (1 : ℝ)).ofLp i
      have hmul1 : ((V⁻¹ : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) *
          (V : Matrix n n ℝ) = 1 := orth_transpose_mul_self V
      rw [Matrix.mulVec_mulVec, hmul1, Matrix.one_mulVec]
    rw [hy, Finset.sum_eq_single i₀]
    · simp
    · intro j _ hj
      have h0 : (EuclideanSpace.single i₀ (1 : ℝ)).ofLp j = 0 := by
        simp [EuclideanSpace.single, Ne.symm hj]
      rw [h0]
      ring
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  exact (sq_eq_sq₀ (norm_nonneg _) (hσ i₀)).mp hsq

/-- `sigmaMax C` is always non-negative. -/
theorem sigmaMax_nonneg (C : Matrix n n ℝ) : 0 ≤ sigmaMax C := by
  rw [sigmaMax_def, Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_nonneg _

/-- For any SVD `C = U * Matrix.diagonal σ * Vᵀ` (`σ ≥ 0`), `sigmaMax C` equals `sup_i σ i`. -/
theorem sigmaMax_eq_sup_svd {C : Matrix n n ℝ} {U V : Matrix.orthogonalGroup n ℝ} {σ : n → ℝ}
    (hσ : ∀ i, 0 ≤ σ i)
    (hsvd : C = (U : Matrix n n ℝ) * Matrix.diagonal σ * (V : Matrix n n ℝ)ᵀ) :
    sigmaMax C = ((Finset.univ.sup fun i ↦ Real.toNNReal (σ i) : NNReal) : ℝ) := by
  let M : ℝ := ((Finset.univ.sup fun i ↦ Real.toNNReal (σ i) : NNReal) : ℝ)
  have hM_nonneg : 0 ≤ M := NNReal.coe_nonneg _
  have hσ_le_M : ∀ i, σ i ≤ M := by
    intro i
    have h1 : Real.toNNReal (σ i) ≤ Finset.univ.sup fun j ↦ Real.toNNReal (σ j) :=
      Finset.le_sup (f := fun j ↦ Real.toNNReal (σ j)) (Finset.mem_univ i)
    have h2 : (Real.toNNReal (σ i) : ℝ) ≤ M := h1
    rwa [Real.coe_toNNReal _ (hσ i)] at h2
  refine le_antisymm ?_ ?_
  · rw [sigmaMax_def]
    open scoped Matrix.Norms.L2Operator in
    rw [Matrix.l2_opNorm_def, ContinuousLinearMap.opNorm_le_iff hM_nonneg]
    intro x
    have hsq : ‖(EuclideanSpace.equiv n ℝ).symm (C *ᵥ x.ofLp)‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
      rw [svd_mulVec_norm_sq hsvd x]
      let y := (EuclideanSpace.equiv n ℝ).symm
        (((V⁻¹ : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) *ᵥ x.ofLp)
      have hy_norm : ‖y‖ = ‖x‖ := orth_mulVec_norm_eq V⁻¹ x
      have hy_sum : ∑ i : n, (y.ofLp i) ^ 2 = ‖x‖ ^ 2 := by
        have := EuclideanSpace.norm_sq_eq y
        rw [hy_norm] at this
        simpa [Real.norm_eq_abs, sq] using this.symm
      calc
        ∑ i : n, σ i ^ 2 * (y.ofLp i) ^ 2
          ≤ ∑ i : n, M ^ 2 * (y.ofLp i) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            gcongr
            · exact hσ i
            · exact hσ_le_M i
        _ = M ^ 2 * ∑ i : n, (y.ofLp i) ^ 2 := by rw [← Finset.mul_sum]
        _ = (M * ‖x‖) ^ 2 := by rw [hy_sum]; ring
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM_nonneg (norm_nonneg x))).mp hsq
  · by_cases hemp : IsEmpty n
    · have hM0 : M = 0 := by simp [M]
      change M ≤ sigmaMax C
      rw [hM0]
      exact sigmaMax_nonneg C
    · rw [not_isEmpty_iff] at hemp
      obtain ⟨i_max, _, hi_max⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
          (fun i ↦ Real.toNNReal (σ i))
      have hM_eq : M = σ i_max := by
        dsimp only [M]
        rw [hi_max, Real.coe_toNNReal _ (hσ i_max)]
      change M ≤ sigmaMax C
      rw [hM_eq]
      let x₀ : EuclideanSpace ℝ n :=
        (EuclideanSpace.equiv n ℝ).symm
          ((V : Matrix n n ℝ) *ᵥ (EuclideanSpace.single i_max 1).ofLp)
      obtain ⟨hx₀_norm, hval⟩ := svd_mulVec_basis_norm hσ hsvd i_max
      have hop : ‖(EuclideanSpace.equiv n ℝ).symm (C *ᵥ x₀.ofLp)‖ ≤ sigmaMax C * ‖x₀‖ := by
        rw [sigmaMax_def]
        open scoped Matrix.Norms.L2Operator in exact Matrix.l2_opNorm_mulVec C x₀
      rw [hval, hx₀_norm, mul_one] at hop
      exact hop

/-- Every singular value in an SVD is bounded above by `sigmaMax C`. -/
theorem svd_le_sigmaMax {C : Matrix n n ℝ} {U V : Matrix.orthogonalGroup n ℝ} {σ : n → ℝ}
    (hσ : ∀ i, 0 ≤ σ i)
    (hsvd : C = (U : Matrix n n ℝ) * Matrix.diagonal σ * (V : Matrix n n ℝ)ᵀ) (i : n) :
    σ i ≤ sigmaMax C := by
  rw [sigmaMax_eq_sup_svd hσ hsvd]
  have h1 : Real.toNNReal (σ i) ≤ Finset.univ.sup fun j ↦ Real.toNNReal (σ j) :=
    Finset.le_sup (f := fun j ↦ Real.toNNReal (σ j)) (Finset.mem_univ i)
  have h2 : (Real.toNNReal (σ i) : ℝ) ≤
      ((Finset.univ.sup fun j ↦ Real.toNNReal (σ j) : NNReal) : ℝ) := h1
  rwa [Real.coe_toNNReal _ (hσ i)] at h2

omit [DecidableEq n] in
/-- `sigmaMin C` is always non-negative. -/
theorem sigmaMin_nonneg (C : Matrix n n ℝ) : 0 ≤ sigmaMin C := by
  dsimp only [sigmaMin]
  split_ifs with hemp
  · exact le_rfl
  · refine Real.sInf_nonneg ?_
    rintro _ ⟨x, rfl⟩
    exact norm_nonneg _

/-- For any SVD `C = U * Matrix.diagonal σ * Vᵀ` (`σ ≥ 0`) on a nonempty index type, `sigmaMin C`
equals `inf_i σ i`. -/
theorem sigmaMin_eq_inf_svd [Nonempty n] {C : Matrix n n ℝ} {U V : Matrix.orthogonalGroup n ℝ}
    {σ : n → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    (hsvd : C = (U : Matrix n n ℝ) * Matrix.diagonal σ * (V : Matrix n n ℝ)ᵀ) :
    sigmaMin C = Finset.univ.inf' Finset.univ_nonempty σ := by
  dsimp only [sigmaMin]
  split_ifs with hemp
  · exact absurd ‹Nonempty n› (not_nonempty_iff.mpr hemp)
  · let m : ℝ := Finset.univ.inf' Finset.univ_nonempty σ
    have hm_nonneg : 0 ≤ m := by
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty σ
      dsimp only [m]
      rw [hi₀]
      exact hσ i₀
    have hm_le_σ : ∀ i, m ≤ σ i := fun i ↦ Finset.inf'_le σ (Finset.mem_univ i)
    have hne_s : (Set.range fun x : {x : EuclideanSpace ℝ n // ‖x‖ = 1} ↦
        ‖(EuclideanSpace.equiv n ℝ).symm (C *ᵥ x.1.ofLp)‖).Nonempty := by
      obtain ⟨i₀⟩ := ‹Nonempty n›
      refine ⟨_, ⟨⟨EuclideanSpace.single i₀ 1, by simp⟩, rfl⟩⟩
    have hbdd_below : BddBelow (Set.range fun x : {x : EuclideanSpace ℝ n // ‖x‖ = 1} ↦
        ‖(EuclideanSpace.equiv n ℝ).symm (C *ᵥ x.1.ofLp)‖) :=
      ⟨0, fun _ ⟨_, hx⟩ ↦ hx ▸ norm_nonneg _⟩
    refine le_antisymm ?_ (le_csInf hne_s ?_)
    · obtain ⟨i_min, _, hi_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty σ
      rw [hi_min]
      obtain ⟨hx₀_norm, hval⟩ := svd_mulVec_basis_norm hσ hsvd i_min
      let x₀ : {x : EuclideanSpace ℝ n // ‖x‖ = 1} :=
        ⟨(EuclideanSpace.equiv n ℝ).symm
          ((V : Matrix n n ℝ) *ᵥ (EuclideanSpace.single i_min 1).ofLp), hx₀_norm⟩
      rw [← hval]
      exact csInf_le hbdd_below ⟨x₀, rfl⟩
    · rintro _ ⟨x, rfl⟩
      have hsq : m ^ 2 ≤ ‖(EuclideanSpace.equiv n ℝ).symm (C *ᵥ x.1.ofLp)‖ ^ 2 := by
        rw [svd_mulVec_norm_sq hsvd x.1]
        let y := (EuclideanSpace.equiv n ℝ).symm
          (((V⁻¹ : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) *ᵥ x.1.ofLp)
        have hy_norm : ‖y‖ = 1 := by
          rw [orth_mulVec_norm_eq V⁻¹, x.2]
        have hy_sum : ∑ i : n, (y.ofLp i) ^ 2 = 1 := by
          have := EuclideanSpace.norm_sq_eq y
          rw [hy_norm, one_pow] at this
          simpa [Real.norm_eq_abs, sq] using this.symm
        calc
          m ^ 2 = m ^ 2 * ∑ i : n, (y.ofLp i) ^ 2 := by rw [hy_sum, mul_one]
          _ = ∑ i : n, m ^ 2 * (y.ofLp i) ^ 2 := by rw [Finset.mul_sum]
          _ ≤ ∑ i : n, σ i ^ 2 * (y.ofLp i) ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              gcongr
              exact hm_le_σ i
      exact (sq_le_sq₀ hm_nonneg (norm_nonneg _)).mp hsq

/-- `sigmaMin C` is a lower bound for every singular value in an SVD of `C`. -/
theorem sigmaMin_le_svd {C : Matrix n n ℝ} {U V : Matrix.orthogonalGroup n ℝ} {σ : n → ℝ}
    (hσ : ∀ i, 0 ≤ σ i)
    (hsvd : C = (U : Matrix n n ℝ) * Matrix.diagonal σ * (V : Matrix n n ℝ)ᵀ) (i : n) :
    sigmaMin C ≤ σ i := by
  have : Nonempty n := ⟨i⟩
  rw [sigmaMin_eq_inf_svd hσ hsvd]
  exact Finset.inf'_le σ (Finset.mem_univ i)

/-- `sigmaMax Cᵀ = sigmaMax C`. -/
theorem sigmaMax_transpose (C : Matrix n n ℝ) : sigmaMax Cᵀ = sigmaMax C := by
  dsimp only [sigmaMax]
  open scoped Matrix.Norms.L2Operator in
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose C

/-- `sigmaMax (C * X) = sigmaMax C` for any orthogonal matrix `X ∈ O(n)`. -/
theorem sigmaMax_mul_orth (C : Matrix n n ℝ) (X : Matrix.orthogonalGroup n ℝ) :
    sigmaMax (C * (X : Matrix n n ℝ)) = sigmaMax C := by
  obtain ⟨U, V, σ, hσ, hsvd⟩ := exists_matrix_svd C
  have hsvdX : C * (X : Matrix n n ℝ) =
      (U : Matrix n n ℝ) * Matrix.diagonal σ *
        ((X⁻¹ * V : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ)ᵀ := by
    have hmul : (((X⁻¹ * V : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ))ᵀ =
        (V : Matrix n n ℝ)ᵀ * (X : Matrix n n ℝ) := by
      change ((X : Matrix n n ℝ)ᵀ * (V : Matrix n n ℝ))ᵀ = _
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [hsvd, hmul, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [sigmaMax_eq_sup_svd hσ hsvd, sigmaMax_eq_sup_svd hσ hsvdX]

/-- `sigmaMax C = 0` if and only if `C = 0`. -/
theorem sigmaMax_eq_zero_iff (C : Matrix n n ℝ) : sigmaMax C = 0 ↔ C = 0 := by
  dsimp only [sigmaMax]
  open scoped Matrix.Norms.L2Operator in exact norm_eq_zero

/-- Submultiplicativity of Frobenius norm against `sigmaMax`: `‖A * B‖_F ≤ sigmaMax A * ‖B‖_F`. -/
theorem frobenius_norm_mul_le_sigmaMax_mul (A B : Matrix n n ℝ) :
    ‖A * B‖ ≤ sigmaMax A * ‖B‖ :=
  frobenius_norm_mul_le_l2_opNorm_mul_frobenius A B

/-- Submultiplicativity of Frobenius norm against `sigmaMax`: `‖B * A‖_F ≤ ‖B‖_F * sigmaMax A`. -/
theorem frobenius_norm_mul_le_mul_sigmaMax (B A : Matrix n n ℝ) :
    ‖B * A‖ ≤ ‖B‖ * sigmaMax A :=
  frobenius_norm_mul_le_frobenius_mul_l2_opNorm B A

private lemma procrustesObj_polar_factor {C : Matrix n n ℝ}
    {U V : Matrix.orthogonalGroup n ℝ} {σ : n → ℝ}
    (hsvd : C = (U : Matrix n n ℝ) * Matrix.diagonal σ * (V : Matrix n n ℝ)ᵀ) :
    procrustesObj C (V * U⁻¹) = -∑ i : n, σ i := by
  rw [procrustesObj_def, hsvd]
  have hVU : ((V * U⁻¹ : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) =
      (V : Matrix n n ℝ) * (U : Matrix n n ℝ)ᵀ := rfl
  rw [hVU, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (V : Matrix n n ℝ)ᵀ,
    orth_transpose_mul_self V, Matrix.one_mul, Matrix.trace_mul_comm (U : Matrix n n ℝ),
    Matrix.mul_assoc (Matrix.diagonal σ), orth_transpose_mul_self U, Matrix.mul_one]
  simp [Matrix.trace]

/-- For any SVD `C = U * Matrix.diagonal σ * Vᵀ` (`σ ≥ 0`), `procrustesMinVal C = -∑ i, σ i`. -/
theorem procrustesMinVal_eq_neg_sum_svd {C : Matrix n n ℝ}
    {U V : Matrix.orthogonalGroup n ℝ} {σ : n → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    (hsvd : C = (U : Matrix n n ℝ) * Matrix.diagonal σ * (V : Matrix n n ℝ)ᵀ) :
    procrustesMinVal C = -∑ i : n, σ i := by
  have hlower : ∀ X : Matrix.orthogonalGroup n ℝ, -∑ i : n, σ i ≤ procrustesObj C X := by
    intro X
    let Q : Matrix.orthogonalGroup n ℝ := V⁻¹ * X * U
    have hQ : (V : Matrix n n ℝ)ᵀ * (X : Matrix n n ℝ) * (U : Matrix n n ℝ) =
        (Q : Matrix n n ℝ) := rfl
    rw [procrustesObj_def, hsvd, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.trace_mul_comm (U : Matrix n n ℝ), Matrix.mul_assoc (Matrix.diagonal σ),
      hQ, neg_le_neg_iff]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hQii_le : (Q : Matrix n n ℝ) i i ≤ 1 := by
      have hm := congrFun (congrFun
        ((Matrix.mem_orthogonalGroup_iff' (n := n) (R := ℝ)).mp Q.2) i) i
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hm
      have hsq : ((Q : Matrix n n ℝ) i i) ^ 2 ≤ 1 := by
        rw [sq, ← hm]
        exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg ((Q : Matrix n n ℝ) j i))
          (Finset.mem_univ i)
      nlinarith
    nlinarith [hσ i]
  have hattain : procrustesObj C (V * U⁻¹) = -∑ i : n, σ i :=
    procrustesObj_polar_factor hsvd
  refine le_antisymm ?_ ?_
  · rw [← hattain]
    exact csInf_le ⟨-∑ i : n, σ i, fun _ ⟨X, hX⟩ ↦ hX ▸ hlower X⟩ ⟨V * U⁻¹, rfl⟩
  · refine le_csInf ⟨procrustesObj C 1, ⟨1, rfl⟩⟩ ?_
    rintro _ ⟨X, rfl⟩
    exact hlower X

/-- Closed-form polar minimizer from SVD: if `C = U * Matrix.diagonal σ * Vᵀ` with `σ ≥ 0`,
then `X_* = V * U⁻¹` is a global minimizer of `procrustesObj C`. -/
theorem exists_svd_polar_minimizer (C : Matrix n n ℝ) :
    ∃ (U V : Matrix.orthogonalGroup n ℝ) (σ : n → ℝ),
      (∀ i, 0 ≤ σ i) ∧
      C = (U : Matrix n n ℝ) * Matrix.diagonal σ * (V : Matrix n n ℝ)ᵀ ∧
      procrustesObj C (V * U⁻¹) = procrustesMinVal C := by
  obtain ⟨U, V, σ, hσ, hsvd⟩ := exists_matrix_svd C
  refine ⟨U, V, σ, hσ, hsvd, ?_⟩
  rw [procrustesMinVal_eq_neg_sum_svd hσ hsvd, procrustesObj_polar_factor hsvd]

/-- Every global minimizer `X_*` of `procrustesObj C` satisfies `X_*ᵀ * Cᵀ = U * diagonal σ * Uᵀ`
for any SVD `C = U * diagonal σ * Vᵀ` (`σ ≥ 0`). -/
theorem minimizer_transpose_mul_transpose_eq {C : Matrix n n ℝ}
    {U V X_star : Matrix.orthogonalGroup n ℝ} {σ : n → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    (hsvd : C = (U : Matrix n n ℝ) * Matrix.diagonal σ * (V : Matrix n n ℝ)ᵀ)
    (hmin : procrustesObj C X_star = procrustesMinVal C) :
    (X_star : Matrix n n ℝ)ᵀ * Cᵀ =
      (U : Matrix n n ℝ) * Matrix.diagonal σ * (U : Matrix n n ℝ)ᵀ := by
  let Q : Matrix.orthogonalGroup n ℝ := V⁻¹ * X_star * U
  have hQ : (V : Matrix n n ℝ)ᵀ * (X_star : Matrix n n ℝ) * (U : Matrix n n ℝ) =
      (Q : Matrix n n ℝ) := rfl
  have hsum_eq : ∑ i : n, σ i * (1 - (Q : Matrix n n ℝ) i i) = 0 := by
    have h1 := hmin
    rw [procrustesMinVal_eq_neg_sum_svd hσ hsvd, procrustesObj_def, hsvd, Matrix.mul_assoc,
      Matrix.mul_assoc, Matrix.trace_mul_comm (U : Matrix n n ℝ),
      Matrix.mul_assoc (Matrix.diagonal σ), hQ] at h1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, neg_inj] at h1
    calc
      ∑ i : n, σ i * (1 - (Q : Matrix n n ℝ) i i)
        = (∑ i : n, σ i) - ∑ i : n, σ i * (Q : Matrix n n ℝ) i i := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 0 := by linarith
  have hQ_diag : ∀ i : n, σ i * (1 - (Q : Matrix n n ℝ) i i) = 0 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg] at hsum_eq
    · exact fun i ↦ hsum_eq i (Finset.mem_univ i)
    · intro i _
      have hQii_le : (Q : Matrix n n ℝ) i i ≤ 1 := by
        have hm := congrFun (congrFun
          ((Matrix.mem_orthogonalGroup_iff' (n := n) (R := ℝ)).mp Q.2) i) i
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hm
        have hsq : ((Q : Matrix n n ℝ) i i) ^ 2 ≤ 1 := by
          rw [sq, ← hm]
          exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg ((Q : Matrix n n ℝ) j i))
            (Finset.mem_univ i)
        nlinarith
      exact mul_nonneg (hσ i) (sub_nonneg.mpr hQii_le)
  have hQT_diag : (Q : Matrix n n ℝ)ᵀ * Matrix.diagonal σ = Matrix.diagonal σ := by
    ext i j
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.diagonal_apply]
    by_cases hσj : σ j = 0
    · by_cases hij : i = j <;> simp [hσj, hij]
    · have hQjj : (Q : Matrix n n ℝ) j j = 1 := by
        have := hQ_diag j
        rcases mul_eq_zero.mp this with h0 | h1
        · exact absurd h0 hσj
        · linarith
      by_cases hij : i = j
      · subst hij
        simp [hQjj]
      · simp only [hij, ↓reduceIte]
        have hm := congrFun (congrFun
          ((Matrix.mem_orthogonalGroup_iff (n := n) (R := ℝ)).mp Q.2) j) j
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hm
        have hsum_off : ∑ k ∈ Finset.univ.erase j, ((Q : Matrix n n ℝ) j k) ^ 2 = 0 := by
          have hsplit := Finset.add_sum_erase Finset.univ
            (fun k ↦ (Q : Matrix n n ℝ) j k * (Q : Matrix n n ℝ) j k) (Finset.mem_univ j)
          rw [hm, hQjj, mul_one] at hsplit
          have h0 : ∑ k ∈ Finset.univ.erase j,
              (Q : Matrix n n ℝ) j k * (Q : Matrix n n ℝ) j k = 0 := by linarith
          simpa [sq] using h0
        rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hsum_off
        have hQji : (Q : Matrix n n ℝ) j i = 0 :=
          sq_eq_zero_iff.mp (hsum_off i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩))
        simp [hQji]
  have hQ_eq : (Q : Matrix n n ℝ)ᵀ =
      (U : Matrix n n ℝ)ᵀ * (X_star : Matrix n n ℝ)ᵀ * (V : Matrix n n ℝ) := by
    change ((V : Matrix n n ℝ)ᵀ * (X_star : Matrix n n ℝ) * (U : Matrix n n ℝ))ᵀ = _
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  calc
    (X_star : Matrix n n ℝ)ᵀ * Cᵀ
      = (X_star : Matrix n n ℝ)ᵀ *
          ((V : Matrix n n ℝ) * Matrix.diagonal σ * (U : Matrix n n ℝ)ᵀ) := by
        rw [hsvd, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.diagonal_transpose, Matrix.mul_assoc]
    _ = (U : Matrix n n ℝ) *
          (((U : Matrix n n ℝ)ᵀ * (X_star : Matrix n n ℝ)ᵀ * (V : Matrix n n ℝ)) *
            Matrix.diagonal σ) * (U : Matrix n n ℝ)ᵀ := by
        simp only [← Matrix.mul_assoc, orth_mul_transpose_self U, Matrix.one_mul]
    _ = (U : Matrix n n ℝ) * ((Q : Matrix n n ℝ)ᵀ * Matrix.diagonal σ) * (U : Matrix n n ℝ)ᵀ := by
        rw [hQ_eq]
    _ = (U : Matrix n n ℝ) * Matrix.diagonal σ * (U : Matrix n n ℝ)ᵀ := by
        rw [hQT_diag]

/-- Uniqueness of the global minimizer of `procrustesObj C` is equivalent to `IsUnit C`
(invertibility of `C`, i.e., all singular values strictly positive; Section 4, line 303). -/
theorem unique_minimizer_iff_isUnit (C : Matrix n n ℝ) :
    (∃! X_star : Matrix.orthogonalGroup n ℝ,
      procrustesObj C X_star = procrustesMinVal C) ↔ IsUnit C := by
  obtain ⟨U, V, σ, hσ, hsvd⟩ := exists_matrix_svd C
  have hdiag_unit : IsUnit (Matrix.diagonal σ) ↔ ∀ i, σ i ≠ 0 := by
    constructor
    · rintro ⟨⟨_, B, hAB, _⟩, rfl⟩ i
      have h1 := congrFun (congrFun hAB i) i
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply_eq] at h1
      rw [Finset.sum_eq_single i] at h1
      · simp only [↓reduceIte] at h1
        exact left_ne_zero_of_mul_eq_one h1
      · intro j _ hj; simp [Ne.symm hj]
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
    · intro hne
      refine ⟨⟨Matrix.diagonal σ, Matrix.diagonal (fun i ↦ (σ i)⁻¹), ?_, ?_⟩, rfl⟩
      · ext i j
        by_cases hij : i = j
        · subst hij; simp [mul_inv_cancel₀ (hne i)]
        · simp [hij]
      · ext i j
        by_cases hij : i = j
        · subst hij; simp [inv_mul_cancel₀ (hne i)]
        · simp [hij]
  have hunit_iff : IsUnit C ↔ ∀ i, 0 < σ i := by
    rw [hsvd, IsUnit.mul_iff, IsUnit.mul_iff, hdiag_unit]
    refine ⟨fun ⟨⟨_, hdiag⟩, _⟩ i ↦ lt_of_le_of_ne (hσ i) (Ne.symm (hdiag i)), ?_⟩
    intro hpos
    exact ⟨⟨orth_isUnit U, fun i ↦ (hpos i).ne'⟩, orth_isUnit V⁻¹⟩
  rw [hunit_iff]
  constructor
  · rintro ⟨X_star, _, huniq⟩ i₀
    by_contra hnot_pos
    have hσ0 : σ i₀ = 0 := le_antisymm (not_lt.mp hnot_pos) (hσ i₀)
    let J : Matrix n n ℝ := Matrix.diagonal fun i ↦ if i = i₀ then (-1 : ℝ) else 1
    have hJ_orth : J ∈ Matrix.orthogonalGroup n ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff]
      ext i j
      simp only [J, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        by_cases hi : i = i₀ <;> simp [hi]
      · simp [hij]
    let JG : Matrix.orthogonalGroup n ℝ := ⟨J, hJ_orth⟩
    let X₁ : Matrix.orthogonalGroup n ℝ := V * U⁻¹
    let X₂ : Matrix.orthogonalGroup n ℝ := V * JG * U⁻¹
    have hX₁ : procrustesObj C X₁ = procrustesMinVal C := by
      rw [procrustesMinVal_eq_neg_sum_svd hσ hsvd]
      exact procrustesObj_polar_factor hsvd
    have hJ_diag : J * Matrix.diagonal σ = Matrix.diagonal σ := by
      ext i j
      by_cases hij : i = j
      · subst hij
        by_cases hi : i = i₀ <;> simp [J, hi, hσ0]
      · simp [J, hij]
    have hX₂ : procrustesObj C X₂ = procrustesMinVal C := by
      rw [procrustesMinVal_eq_neg_sum_svd hσ hsvd, procrustesObj_def, hsvd]
      have hVJU : ((V * JG * U⁻¹ : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) =
          (V : Matrix n n ℝ) * J * (U : Matrix n n ℝ)ᵀ := rfl
      have hdiagJ : Matrix.diagonal σ * J = Matrix.diagonal σ := by
        have hJT : Jᵀ = J := Matrix.diagonal_transpose _
        calc
          Matrix.diagonal σ * J = (J * Matrix.diagonal σ)ᵀ := by
            rw [Matrix.transpose_mul, Matrix.diagonal_transpose, hJT]
          _ = Matrix.diagonal σ := by rw [hJ_diag, Matrix.diagonal_transpose]
      rw [hVJU, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (V : Matrix n n ℝ)ᵀ,
        ← Matrix.mul_assoc (V : Matrix n n ℝ)ᵀ, orth_transpose_mul_self V, Matrix.one_mul,
        ← Matrix.mul_assoc (Matrix.diagonal σ), hdiagJ, Matrix.trace_mul_comm (U : Matrix n n ℝ),
        Matrix.mul_assoc (Matrix.diagonal σ), orth_transpose_mul_self U, Matrix.mul_one]
      simp [Matrix.trace]
    have heq12 : X₁ = X₂ := (huniq X₁ hX₁).trans (huniq X₂ hX₂).symm
    have hJ1 : J = 1 := by
      have hmat := congrArg Subtype.val heq12
      change (V : Matrix n n ℝ) * (U : Matrix n n ℝ)ᵀ =
        (V : Matrix n n ℝ) * J * (U : Matrix n n ℝ)ᵀ at hmat
      have h2 := congrArg (fun M ↦ (V : Matrix n n ℝ)ᵀ * M * (U : Matrix n n ℝ)) hmat
      simp only [Matrix.mul_assoc, orth_transpose_mul_self U, Matrix.mul_one] at h2
      rw [← Matrix.mul_assoc, orth_transpose_mul_self V, Matrix.one_mul] at h2
      exact h2.symm
    have hneg1 : (-1 : ℝ) = 1 := by
      simpa [J] using congrFun (congrFun hJ1 i₀) i₀
    norm_num at hneg1
  · intro hpos
    refine ⟨V * U⁻¹, ?_, ?_⟩
    · rw [procrustesMinVal_eq_neg_sum_svd hσ hsvd]
      exact procrustesObj_polar_factor hsvd
    · intro X hX
      have hXT := minimizer_transpose_mul_transpose_eq hσ hsvd hX
      have hXT2 : (X : Matrix n n ℝ)ᵀ * ((V : Matrix n n ℝ) * Matrix.diagonal σ) *
          (U : Matrix n n ℝ)ᵀ = (U : Matrix n n ℝ) * Matrix.diagonal σ * (U : Matrix n n ℝ)ᵀ := by
        rw [hsvd, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.diagonal_transpose] at hXT
        simpa [Matrix.mul_assoc] using hXT
      have hdiag_inv : Matrix.diagonal σ * Matrix.diagonal σ⁻¹ = (1 : Matrix n n ℝ) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp [mul_inv_cancel₀ (hpos i).ne']
        · simp [hij]
      have h3 := congrArg (fun M ↦ M * (U : Matrix n n ℝ) * Matrix.diagonal σ⁻¹) hXT2
      simp only [Matrix.mul_assoc, orth_transpose_mul_self U, Matrix.mul_one, hdiag_inv] at h3
      have h4 := congrArg Matrix.transpose h3
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose] at h4
      apply Subtype.ext
      change (X : Matrix n n ℝ) = (V : Matrix n n ℝ) * (U : Matrix n n ℝ)ᵀ
      calc
        (X : Matrix n n ℝ) = ((V : Matrix n n ℝ) * (V : Matrix n n ℝ)ᵀ) * (X : Matrix n n ℝ) := by
          rw [orth_mul_transpose_self V, Matrix.one_mul]
        _ = (V : Matrix n n ℝ) * ((V : Matrix n n ℝ)ᵀ * (X : Matrix n n ℝ)) := by
          rw [Matrix.mul_assoc]
        _ = (V : Matrix n n ℝ) * (U : Matrix n n ℝ)ᵀ := by rw [h4]

end ObjectiveAndSVD

/-! ### 2. Riemannian Gradient and Hessian -/

section LandscapeProperties

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Riemannian gradient $\mathrm{grad}\,f(X) = P_X(-C^T) = -X\,\mathrm{skew}(X^T C^T)$. -/
noncomputable def procrustesGrad (C : Matrix n n ℝ) (X : Matrix.orthogonalGroup n ℝ) :
    Matrix n n ℝ :=
  orthProj X (-Cᵀ)

/-- Explicit formula $\mathrm{grad}\,f(X) = -X\,\mathrm{skew}(X^T C^T)$. -/
theorem procrustesGrad_def (C : Matrix n n ℝ) (X : Matrix.orthogonalGroup n ℝ) :
    procrustesGrad C X = -(X : Matrix n n ℝ) * skewPart ((X : Matrix n n ℝ)ᵀ * Cᵀ) := by
  dsimp only [procrustesGrad]
  rw [orthProj_def, Matrix.mul_neg, skewPart_neg, Matrix.mul_neg, neg_mul]

/-- The Riemannian gradient `procrustesGrad C X` lies in $T_X \mathbb{O}(n)$. -/
theorem procrustesGrad_mem_tangent (C : Matrix n n ℝ) (X : Matrix.orthogonalGroup n ℝ) :
    IsOrthTangent X (procrustesGrad C X) :=
  orthProj_mem_tangent X (-Cᵀ)

/-- Riemannian Hessian $\mathrm{Hess}\,f(X)[\dot{X}] = -\dot{X}\,\mathrm{skew}(X^T C^T) -
X\,\mathrm{skew}(\dot{X}^T C^T)$. -/
noncomputable def procrustesHess (C : Matrix n n ℝ) (X : Matrix.orthogonalGroup n ℝ)
    (V : Matrix n n ℝ) : Matrix n n ℝ :=
  -V * skewPart ((X : Matrix n n ℝ)ᵀ * Cᵀ) - (X : Matrix n n ℝ) * skewPart (Vᵀ * Cᵀ)

/-- Definitional unfolding of `procrustesHess`. -/
@[simp]
theorem procrustesHess_def (C : Matrix n n ℝ) (X : Matrix.orthogonalGroup n ℝ)
    (V : Matrix n n ℝ) :
    procrustesHess C X V =
      -V * skewPart ((X : Matrix n n ℝ)ᵀ * Cᵀ) - (X : Matrix n n ℝ) * skewPart (Vᵀ * Cᵀ) := rfl

/-- Hessian quadratic form identity (Section 4, line 614): for $\dot{X} = X \Omega \in T_X
\mathbb{O}(n)$ with $\Omega = X^T \dot{X} \in \mathfrak{so}(n)$,
$\langle \dot{X}, \mathrm{Hess}\,f(X)[\dot{X}] \rangle = \mathrm{Tr}(CX \Omega \Omega^T)$. -/
theorem procrustesHess_quadratic_form (C : Matrix n n ℝ) (X : Matrix.orthogonalGroup n ℝ)
    {V : Matrix n n ℝ} (hV : IsOrthTangent X V) :
    Matrix.trace (Vᵀ * procrustesHess C X V) =
      Matrix.trace (C * (X : Matrix n n ℝ) *
        (((X : Matrix n n ℝ)ᵀ * V) * ((X : Matrix n n ℝ)ᵀ * V)ᵀ)) := by
  rw [isOrthTangent_iff] at hV
  obtain ⟨Ω, hΩ_skew, hV_eq⟩ := hV
  have hΩ_eq : (X : Matrix n n ℝ)ᵀ * V = Ω := by
    rw [hV_eq, ← Matrix.mul_assoc, orth_transpose_mul_self X, Matrix.one_mul]
  rw [hΩ_eq]
  have hterm1 : Matrix.trace (Vᵀ * (-V * skewPart ((X : Matrix n n ℝ)ᵀ * Cᵀ))) = 0 := by
    have h1 : Vᵀ * (-V * skewPart ((X : Matrix n n ℝ)ᵀ * Cᵀ)) =
        -(Vᵀ * V) * skewPart ((X : Matrix n n ℝ)ᵀ * Cᵀ) := by
      simp only [Matrix.mul_neg, neg_mul, Matrix.mul_assoc]
    rw [h1]
    refine trace_mul_eq_zero_of_isSymm_of_transpose_eq_neg ?_ (transpose_skewPart _)
    rw [Matrix.IsSymm, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hterm2 : Matrix.trace (Vᵀ * ((X : Matrix n n ℝ) * skewPart (Vᵀ * Cᵀ))) =
      -Matrix.trace (C * (X : Matrix n n ℝ) * (Ω * Ωᵀ)) := by
    have hVTX : Vᵀ * (X : Matrix n n ℝ) = Ωᵀ := by
      rw [hV_eq, Matrix.transpose_mul, Matrix.mul_assoc, orth_transpose_mul_self X, Matrix.mul_one]
    have hsk : skewPart (Vᵀ * Cᵀ) = (1 / 2 : ℝ) • (Vᵀ * Cᵀ - C * V) := by
      rw [skewPart_def, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_transpose]
    rw [← Matrix.mul_assoc, hVTX, hsk, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sub,
      Matrix.trace_sub]
    have htr_a : Matrix.trace (Ωᵀ * (Vᵀ * Cᵀ)) = Matrix.trace (Ω * C * V) := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.transpose_transpose, Matrix.transpose_transpose,
        Matrix.trace_mul_comm (C * V) Ω, ← Matrix.mul_assoc]
    have htr_b : Matrix.trace (Ωᵀ * (C * V)) = -Matrix.trace (Ω * C * V) := by
      rw [hΩ_skew, Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc]
    rw [htr_a, htr_b, hV_eq, hΩ_skew, Matrix.mul_neg, Matrix.mul_neg, Matrix.trace_neg,
      ← Matrix.mul_assoc (C * (X : Matrix n n ℝ)),
      Matrix.trace_mul_comm (C * (X : Matrix n n ℝ) * Ω) Ω,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc Ω C (X : Matrix n n ℝ)]
    simp only [smul_eq_mul]
    ring
  rw [procrustesHess_def, Matrix.mul_sub, Matrix.trace_sub, hterm1, zero_sub, hterm2, neg_neg]

end LandscapeProperties

end Papers.arxiv_2412_13990
