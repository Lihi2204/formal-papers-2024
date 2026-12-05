module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Reinhard Hansen, Chen Tong,
   "Convolution-t Distributions", arXiv:2404.00864 (v1), https://arxiv.org/abs/2404.00864v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00864.ScoreHessian

import Mathlib.Tactic.FinCases

/-!
# Counterexamples to Source Hessian Formulas in Theorem `thm:ScoreHess`

This module constructs concrete counterexamples on genuine, invertible convolution-$t$ models
refuting three display formulas in Theorem `thm:ScoreHess` of Hansen and Tong (`arXiv:2404.00864v1`,
lines 987, 988, and 989–990):

* `line987_counterexample_1d`: refutes the missing minus sign on term 1 of
  $\nabla_{\mu\tilde{\Xi}'}$ (`line 987`), where $A X_k' e_k'$ is also dimensionally
  mismatched with $X_k' e_k' A$ for $n > 1$.
* `line988_counterexample`: refutes the spurious outer sum $\sum_{k=1}^K$ in $\nabla_{\mu\nu_k}$
  (`line 988`).
* `line989_990_leading_sign_counterexample` and `line989_990_counterexample_at_two`: refute
  both sign reversals in $\nabla_{\tilde{\Xi}\tilde{\Xi}'}$ (`lines 989–990`): `-(A ⊗ A') K_n` vs
  `+(A ⊗ A') K_n`, and `+(X X_k' e_k' A ⊗ A') K_n` vs `-(X X_k' e_k' A ⊗ A') K_n`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace Matrix Kronecker BigOperators

namespace Papers.arxiv_2404_00864

section SourceFormulas

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable (ι : κ → Type*) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]

/-- Unrepaired scalar-compatible `line 987` display for $\nabla_{\mu\tilde{\Xi}'}$ when
`n = 1` (or after restoring factor order `X_k' e_k' A`): has `+W_k` instead of `-W_k` on
term 1. -/
def sourceSignHessMuXiMatrix
    (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (ν : κ → ℝ)
    (y : EuclideanSpace ℝ ((k : κ) × ι k)) :
    Matrix (Unit × ((k : κ) × ι k)) (((k : κ) × ι k) × ((k : κ) × ι k)) ℝ :=
  let A := Ξ⁻¹
  let X := convTResponse ι μ Ξ y
  ∑ k : κ,
    let Xk := convTClusterResponse ι μ Ξ k y
    let Wk := convTWeight ι (ν k) Xk
    let uk := (Aᵀ * eBlock (ι := ι) k).toEuclideanLin Xk
    let Mk := (Aᵀ * eBlock (ι := ι) k) * Matrix.vecMulVec Xk.ofLp X.ofLp
    (Wk • ((Matrix.replicateRow Unit Xk.ofLp * (eBlock (ι := ι) k)ᵀ * A) ⊗ₖ Aᵀ) *
        Matrix.kroneckerComm ℝ ((k : κ) × ι k) ((k : κ) × ι k) +
      (2 * Wk ^ 2 / (ν k + Fintype.card (ι k))) •
        Matrix.vecMulVec (Matrix.replicateCol Unit uk.ofLp).vec Mk.vec -
      Wk • (Matrix.replicateRow Unit X.ofLp ⊗ₖ (Aᵀ * JBlock (ι := ι) k * A)))

theorem sourceSignHessMuXiMatrix_def
    (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (ν : κ → ℝ)
    (y : EuclideanSpace ℝ ((k : κ) × ι k)) :
    sourceSignHessMuXiMatrix ι μ Ξ ν y =
      let A := Ξ⁻¹
      let X := convTResponse ι μ Ξ y
      ∑ k : κ,
        let Xk := convTClusterResponse ι μ Ξ k y
        let Wk := convTWeight ι (ν k) Xk
        let uk := (Aᵀ * eBlock (ι := ι) k).toEuclideanLin Xk
        let Mk := (Aᵀ * eBlock (ι := ι) k) * Matrix.vecMulVec Xk.ofLp X.ofLp
        (Wk • ((Matrix.replicateRow Unit Xk.ofLp * (eBlock (ι := ι) k)ᵀ * A) ⊗ₖ Aᵀ) *
            Matrix.kroneckerComm ℝ ((k : κ) × ι k) ((k : κ) × ι k) +
          (2 * Wk ^ 2 / (ν k + Fintype.card (ι k))) •
            Matrix.vecMulVec (Matrix.replicateCol Unit uk.ofLp).vec Mk.vec -
          Wk • (Matrix.replicateRow Unit X.ofLp ⊗ₖ (Aᵀ * JBlock (ι := ι) k * A))) := by
  rfl

/-- Unrepaired `line 988` display for $\nabla_{\mu\nu_k}$, summing over all clusters instead
of retaining only cluster $k$. -/
def sourceHessMuNu
    (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (ν : κ → ℝ)
    (y : EuclideanSpace ℝ ((k : κ) × ι k)) : EuclideanSpace ℝ ((k : κ) × ι k) :=
  ∑ j : κ,
    let Xj := convTClusterResponse ι μ Ξ j y
    let Wj := convTWeight ι (ν j) Xj
    ((1 / (ν j + Fintype.card (ι j))) * (Wj - Wj ^ 2)) •
      (Ξ⁻¹ᵀ * eBlock (ι := ι) j).toEuclideanLin Xj

theorem sourceHessMuNu_def
    (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (ν : κ → ℝ)
    (y : EuclideanSpace ℝ ((k : κ) × ι k)) :
    sourceHessMuNu ι μ Ξ ν y =
      ∑ j : κ,
        let Xj := convTClusterResponse ι μ Ξ j y
        let Wj := convTWeight ι (ν j) Xj
        ((1 / (ν j + Fintype.card (ι j))) * (Wj - Wj ^ 2)) •
          (Ξ⁻¹ᵀ * eBlock (ι := ι) j).toEuclideanLin Xj := by
  rfl

/-- Unrepaired `lines 989–990` display for $\nabla_{\tilde{\Xi}\tilde{\Xi}'}$, with flipped
signs on both `(A ⊗ A') K_n` and `(X X_k' e_k' A ⊗ A') K_n`. -/
def sourceHessXiXiMatrix
    (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (ν : κ → ℝ)
    (y : EuclideanSpace ℝ ((k : κ) × ι k)) :
    Matrix (((k : κ) × ι k) × ((k : κ) × ι k))
      (((k : κ) × ι k) × ((k : κ) × ι k)) ℝ :=
  let A := Ξ⁻¹
  let X := convTResponse ι μ Ξ y
  (-((A ⊗ₖ Aᵀ) * Matrix.kroneckerComm ℝ ((k : κ) × ι k) ((k : κ) × ι k))) +
    ∑ k : κ,
      let Xk := convTClusterResponse ι μ Ξ k y
      let Wk := convTWeight ι (ν k) Xk
      let Mk := (Aᵀ * eBlock (ι := ι) k) * Matrix.vecMulVec Xk.ofLp X.ofLp
      ((2 * Wk ^ 2 / (ν k + Fintype.card (ι k))) • Matrix.vecMulVec Mk.vec Mk.vec +
        Wk • ((Mkᵀ ⊗ₖ Aᵀ) * Matrix.kroneckerComm ℝ ((k : κ) × ι k) ((k : κ) × ι k) -
          Matrix.vecMulVec X.ofLp X.ofLp ⊗ₖ (Aᵀ * JBlock (ι := ι) k * A) -
          (A ⊗ₖ Mk) * Matrix.kroneckerComm ℝ ((k : κ) × ι k) ((k : κ) × ι k)))

theorem sourceHessXiXiMatrix_def
    (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (ν : κ → ℝ)
    (y : EuclideanSpace ℝ ((k : κ) × ι k)) :
    sourceHessXiXiMatrix ι μ Ξ ν y =
      let A := Ξ⁻¹
      let X := convTResponse ι μ Ξ y
      (-((A ⊗ₖ Aᵀ) * Matrix.kroneckerComm ℝ ((k : κ) × ι k) ((k : κ) × ι k))) +
        ∑ k : κ,
          let Xk := convTClusterResponse ι μ Ξ k y
          let Wk := convTWeight ι (ν k) Xk
          let Mk := (Aᵀ * eBlock (ι := ι) k) * Matrix.vecMulVec Xk.ofLp X.ofLp
          ((2 * Wk ^ 2 / (ν k + Fintype.card (ι k))) • Matrix.vecMulVec Mk.vec Mk.vec +
            Wk • ((Mkᵀ ⊗ₖ Aᵀ) * Matrix.kroneckerComm ℝ ((k : κ) × ι k) ((k : κ) × ι k) -
              Matrix.vecMulVec X.ofLp X.ofLp ⊗ₖ (Aᵀ * JBlock (ι := ι) k * A) -
              (A ⊗ₖ Mk) * Matrix.kroneckerComm ℝ ((k : κ) × ι k) ((k : κ) × ι k))) := by
  rfl

end SourceFormulas

section Counterexamples

private lemma response_id_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    (y : EuclideanSpace ℝ ((k : κ) × ι k)) :
    convTResponse ι 0 (1 : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) y = y := by
  rw [convTResponse_def, sub_zero, inv_one]
  simp

private lemma clusterResponse_id_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    (k : κ) (y : EuclideanSpace ℝ ((k : κ) × ι k)) (i : ι k) :
    convTClusterResponse ι 0 (1 : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) k y i = y ⟨k, i⟩ := by
  rw [convTClusterResponse_def, response_id_zero]
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, eBlock_apply]

private lemma oneD_idx_eq (p : (_ : Fin 1) × Fin 1) : p = ⟨0, 0⟩ := by
  rcases p with ⟨j, i⟩
  fin_cases j; fin_cases i; rfl

private lemma oneD_norm_sq (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ ^ 2 = (v 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

private lemma oneD_sigma_norm_sq (v : EuclideanSpace ℝ ((_ : Fin 1) × Fin 1)) :
    ‖v‖ ^ 2 = (v ⟨0, 0⟩) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_eq_single ⟨0, 0⟩]
  · simp
  · intro b _ hb; exact False.elim (hb (oneD_idx_eq b))
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Counterexample to `Convolt.tex` line 987 ($\nabla_{\mu\tilde{\Xi}'}$) on the genuine
1-dimensional Cauchy model $\mathrm{CT}_{(1),(1)}(0, (1))$ at $y = (1)$: the true directional
derivative of `scoreMu` gives `hessMuXiMatrix` entry `-1`, whereas the source sign formula
evaluates to `+1`. -/
theorem line987_counterexample_1d :
    let ι : Fin 1 → Type := fun _ => Fin 1
    let μ : EuclideanSpace ℝ ((k : Fin 1) × ι k) := 0
    let Ξ : Matrix ((k : Fin 1) × ι k) ((k : Fin 1) × ι k) ℝ := 1
    let ν : Fin 1 → ℝ := fun _ => 1
    let y : EuclideanSpace ℝ ((k : Fin 1) × ι k) := WithLp.toLp 2 (fun _ => 1)
    Ξ.det ≠ 0 ∧ (∀ k, 0 < ν k) ∧
      HasFDerivAt (fun M => scoreMu ι μ M ν y) (hessMuXiCLM ι μ Ξ ν y) Ξ ∧
      (∀ H, (Matrix.replicateCol Unit (hessMuXiCLM ι μ Ξ ν y H).ofLp).vec =
        hessMuXiMatrix ι μ Ξ ν y *ᵥ
          Matrix.vecLinearEquiv ℝ ((k : Fin 1) × ι k) ((k : Fin 1) × ι k) H) ∧
      hessMuXiMatrix ι μ Ξ ν y ((), ⟨0, 0⟩) (⟨0, 0⟩, ⟨0, 0⟩) = -1 ∧
      sourceSignHessMuXiMatrix ι μ Ξ ν y ((), ⟨0, 0⟩) (⟨0, 0⟩, ⟨0, 0⟩) = 1 ∧
      sourceSignHessMuXiMatrix ι μ Ξ ν y ≠ hessMuXiMatrix ι μ Ξ ν y := by
  dsimp only
  set ι : Fin 1 → Type := fun _ => Fin 1
  set μ : EuclideanSpace ℝ ((k : Fin 1) × ι k) := 0
  set Ξ : Matrix ((k : Fin 1) × ι k) ((k : Fin 1) × ι k) ℝ := 1
  set ν : Fin 1 → ℝ := fun _ => 1
  set y : EuclideanSpace ℝ ((k : Fin 1) × ι k) := WithLp.toLp 2 (fun _ => 1)
  have hΞ : Ξ.det ≠ 0 := by simp [Ξ]
  have hν : ∀ k, 0 < ν k := fun _ => one_pos
  have hd := hasFDerivAt_scoreMu_xi ι μ hΞ hν y
  have hvec : ∀ H, (Matrix.replicateCol Unit (hessMuXiCLM ι μ Ξ ν y H).ofLp).vec =
      hessMuXiMatrix ι μ Ξ ν y *ᵥ
        Matrix.vecLinearEquiv ℝ ((k : Fin 1) × ι k) ((k : Fin 1) × ι k) H := by
    intro H
    rw [hessMuXiCLM_apply]
    exact vec_hessMuXiApply_eq ι μ Ξ ν y H
  have hX0 : convTResponse ι μ Ξ y ⟨0, 0⟩ = 1 := by
    rw [response_id_zero]
  have hXk0 : convTClusterResponse ι μ Ξ 0 y 0 = 1 := by
    rw [clusterResponse_id_zero]
  have hW0 : convTWeight ι (k := 0) (ν 0) (convTClusterResponse ι μ Ξ 0 y) = 1 := by
    rw [convTWeight_def, oneD_norm_sq, hXk0]
    norm_num [ι, ν]
  have hX0_1 : convTResponse ι μ 1 y ⟨0, 0⟩ = 1 := hX0
  have hXk0_1 : convTClusterResponse ι μ 1 0 y 0 = 1 := hXk0
  have hhess : hessMuXiMatrix ι μ Ξ ν y ((), ⟨0, 0⟩) (⟨0, 0⟩, ⟨0, 0⟩) = -1 := by
    rw [hessMuXiMatrix_def]
    dsimp only
    rw [Fin.sum_univ_one, hW0]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.kroneckerMap_apply, Matrix.kroneckerComm_apply, Matrix.vecMulVec_apply,
      Matrix.vec, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, eBlock_apply, JBlock_apply,
      smul_eq_mul, Fintype.sum_prod_type, Fintype.sum_sigma]
    dsimp only [ι]
    simp only [Fin.sum_univ_one, ↓reduceIte, mul_one, one_mul,
      Fintype.card_fin, Nat.cast_one]
    rw [hX0_1, hXk0_1]
    norm_num [ν]
  have hsrc : sourceSignHessMuXiMatrix ι μ Ξ ν y ((), ⟨0, 0⟩) (⟨0, 0⟩, ⟨0, 0⟩) = 1 := by
    rw [sourceSignHessMuXiMatrix_def]
    dsimp only
    rw [Fin.sum_univ_one, hW0]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.kroneckerMap_apply, Matrix.kroneckerComm_apply, Matrix.vecMulVec_apply,
      Matrix.vec, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, eBlock_apply, JBlock_apply,
      smul_eq_mul, Fintype.sum_prod_type, Fintype.sum_sigma]
    dsimp only [ι]
    simp only [Fin.sum_univ_one, ↓reduceIte, mul_one, one_mul,
      Fintype.card_fin, Nat.cast_one]
    rw [hX0_1, hXk0_1]
    norm_num [ν]
  refine ⟨hΞ, hν, hd, hvec, hhess, hsrc, ?_⟩
  intro heq
  have := congrArg (fun M : Matrix _ _ ℝ => M ((), ⟨0, 0⟩) (⟨0, 0⟩, ⟨0, 0⟩)) heq
  linarith

/-- Counterexample to `Convolt.tex` line 988 ($\nabla_{\mu\nu_k}$) on the genuine 2-cluster
Cauchy model $\mathrm{CT}_{(1,1),(1,1)}(0, I_2)$ at $y = (0, 2)$ and $k = 0$: the true
derivative of `scoreMu` with respect to $\nu_0$ is $0$, whereas the source formula with the
spurious sum $\sum_{j=0}^1$ evaluates to $(0, 6/25) \neq 0$. -/
theorem line988_counterexample :
    let ι : Fin 2 → Type := fun _ => Fin 1
    let μ : EuclideanSpace ℝ ((k : Fin 2) × ι k) := 0
    let Ξ : Matrix ((k : Fin 2) × ι k) ((k : Fin 2) × ι k) ℝ := 1
    let ν : Fin 2 → ℝ := fun _ => 1
    let y : EuclideanSpace ℝ ((k : Fin 2) × ι k) :=
      WithLp.toLp 2 (fun p : (k : Fin 2) × ι k => if p.1 = 0 then 0 else 2)
    let v_true :=
      ((1 / (ν 0 + Fintype.card (ι 0))) *
        (convTWeight ι (k := 0) (ν 0) (convTClusterResponse ι μ Ξ 0 y) -
          convTWeight ι (k := 0) (ν 0) (convTClusterResponse ι μ Ξ 0 y) ^ 2)) •
        (Ξ⁻¹ᵀ * eBlock (ι := ι) 0).toEuclideanLin (convTClusterResponse ι μ Ξ 0 y)
    Ξ.det ≠ 0 ∧ (∀ j, 0 < ν j) ∧
      HasDerivAt (fun t => scoreMu ι μ Ξ (Function.update ν 0 t) y) v_true (ν 0) ∧
      v_true ⟨1, 0⟩ = 0 ∧
      sourceHessMuNu ι μ Ξ ν y ⟨1, 0⟩ = 6 / 25 ∧
      sourceHessMuNu ι μ Ξ ν y ≠ v_true := by
  dsimp only
  set ι : Fin 2 → Type := fun _ => Fin 1
  set μ : EuclideanSpace ℝ ((k : Fin 2) × ι k) := 0
  set Ξ : Matrix ((k : Fin 2) × ι k) ((k : Fin 2) × ι k) ℝ := 1
  set ν : Fin 2 → ℝ := fun _ => 1
  set y : EuclideanSpace ℝ ((k : Fin 2) × ι k) :=
    WithLp.toLp 2 (fun p : (k : Fin 2) × ι k => if p.1 = 0 then 0 else 2)
  set v_true :=
    ((1 / (ν 0 + Fintype.card (ι 0))) *
      (convTWeight ι (k := 0) (ν 0) (convTClusterResponse ι μ Ξ 0 y) -
        convTWeight ι (k := 0) (ν 0) (convTClusterResponse ι μ Ξ 0 y) ^ 2)) •
      (Ξ⁻¹ᵀ * eBlock (ι := ι) 0).toEuclideanLin (convTClusterResponse ι μ Ξ 0 y)
  have hΞ : Ξ.det ≠ 0 := by simp [Ξ]
  have hν : ∀ j, 0 < ν j := fun _ => one_pos
  have hd := hasDerivAt_scoreMu_nu ι μ Ξ hν 0 y
  have hX0 : convTClusterResponse ι μ Ξ 0 y 0 = 0 := by
    rw [clusterResponse_id_zero]; rfl
  have hX0_zero : convTClusterResponse ι μ Ξ 0 y = 0 := by
    ext i; fin_cases i; exact hX0
  have hv_zero : v_true = 0 := by
    simp only [v_true, hX0_zero, map_zero, smul_zero]
  have hv1 : v_true ⟨1, 0⟩ = 0 := by rw [hv_zero]; rfl
  have hX1 : convTClusterResponse ι μ Ξ 1 y 0 = 2 := by
    rw [clusterResponse_id_zero]; rfl
  have hW1 : convTWeight ι (k := 1) (ν 1) (convTClusterResponse ι μ Ξ 1 y) = 2 / 5 := by
    rw [convTWeight_def, oneD_norm_sq, hX1]
    norm_num [ι, ν]
  have hlin0 : ((Ξ⁻¹ᵀ * eBlock (ι := ι) 0).toEuclideanLin
      (convTClusterResponse ι μ Ξ 0 y)) ⟨1, 0⟩ = 0 := by
    simp [hX0_zero]
  have hlin1 : ((Ξ⁻¹ᵀ * eBlock (ι := ι) 1).toEuclideanLin
      (convTClusterResponse ι μ Ξ 1 y)) ⟨1, 0⟩ = 2 := by
    simp only [Ξ, inv_one, Matrix.transpose_one, Matrix.one_mul, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, eBlock_apply]
    change (∑ i : ι 1, (if (⟨(1 : Fin 2), 0⟩ : (k : Fin 2) × ι k) = ⟨1, i⟩ then (1 : ℝ) else 0) *
      convTClusterResponse ι μ Ξ 1 y i) = 2
    rw [Finset.sum_eq_single (0 : Fin 1)]
    · simp [hX1]
    · intro i _ hi; fin_cases i; exact False.elim (hi rfl)
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hsrc : sourceHessMuNu ι μ Ξ ν y ⟨1, 0⟩ = 6 / 25 := by
    rw [sourceHessMuNu_def]
    dsimp only
    rw [Fin.sum_univ_two]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hlin0, hlin1, hW1]
    norm_num [ι, ν]
  refine ⟨hΞ, hν, hd, hv1, hsrc, ?_⟩
  intro heq
  have h1 :=
    congrArg (fun v : EuclideanSpace ℝ ((k : Fin 2) × ι k) => v ⟨1, 0⟩) heq
  linarith

/-- Counterexample to the leading sign of `Convolt.tex` lines 989–990
($\nabla_{\tilde{\Xi}\tilde{\Xi}'}$) at $y = (0)$ on $\mathrm{CT}_{(1),(1)}(0, (1))$:
the true derivative entry is `+1` whereas the source formula gives `-1`. -/
theorem line989_990_leading_sign_counterexample :
    let ι : Fin 1 → Type := fun _ => Fin 1
    let μ : EuclideanSpace ℝ ((k : Fin 1) × ι k) := 0
    let Ξ : Matrix ((k : Fin 1) × ι k) ((k : Fin 1) × ι k) ℝ := 1
    let ν : Fin 1 → ℝ := fun _ => 1
    let y : EuclideanSpace ℝ ((k : Fin 1) × ι k) := 0
    Ξ.det ≠ 0 ∧ (∀ k, 0 < ν k) ∧
      HasFDerivAt (fun M => scoreXi ι μ M ν y) (hessXiXiCLM ι μ Ξ ν y) Ξ ∧
      (∀ H, Matrix.vecLinearEquiv ℝ ((k : Fin 1) × ι k) ((k : Fin 1) × ι k)
          (hessXiXiCLM ι μ Ξ ν y H) =
        hessXiXiMatrix ι μ Ξ ν y *ᵥ
          Matrix.vecLinearEquiv ℝ ((k : Fin 1) × ι k) ((k : Fin 1) × ι k) H) ∧
      hessXiXiMatrix ι μ Ξ ν y (⟨0, 0⟩, ⟨0, 0⟩) (⟨0, 0⟩, ⟨0, 0⟩) = 1 ∧
      sourceHessXiXiMatrix ι μ Ξ ν y (⟨0, 0⟩, ⟨0, 0⟩) (⟨0, 0⟩, ⟨0, 0⟩) = -1 ∧
      sourceHessXiXiMatrix ι μ Ξ ν y ≠ hessXiXiMatrix ι μ Ξ ν y := by
  dsimp only
  set ι : Fin 1 → Type := fun _ => Fin 1
  set μ : EuclideanSpace ℝ ((k : Fin 1) × ι k) := 0
  set Ξ : Matrix ((k : Fin 1) × ι k) ((k : Fin 1) × ι k) ℝ := 1
  set ν : Fin 1 → ℝ := fun _ => 1
  set y : EuclideanSpace ℝ ((k : Fin 1) × ι k) := 0
  have hΞ : Ξ.det ≠ 0 := by simp [Ξ]
  have hν : ∀ k, 0 < ν k := fun _ => one_pos
  have hd := hasFDerivAt_scoreXi_xi ι μ hΞ hν y
  have hvec : ∀ H, Matrix.vecLinearEquiv ℝ ((k : Fin 1) × ι k) ((k : Fin 1) × ι k)
        (hessXiXiCLM ι μ Ξ ν y H) =
      hessXiXiMatrix ι μ Ξ ν y *ᵥ
        Matrix.vecLinearEquiv ℝ ((k : Fin 1) × ι k) ((k : Fin 1) × ι k) H := by
    intro H
    rw [hessXiXiCLM_apply]
    exact vec_hessXiXiApply_eq ι μ Ξ ν y H
  have hX0 : convTResponse ι μ Ξ y = 0 := by
    ext i; simp [convTResponse_def, μ, y]
  have hhess : hessXiXiMatrix ι μ Ξ ν y (⟨0, 0⟩, ⟨0, 0⟩) (⟨0, 0⟩, ⟨0, 0⟩) = 1 := by
    rw [hessXiXiMatrix_def]
    simp [Ξ, hX0]
  have hsrc : sourceHessXiXiMatrix ι μ Ξ ν y (⟨0, 0⟩, ⟨0, 0⟩) (⟨0, 0⟩, ⟨0, 0⟩) = -1 := by
    rw [sourceHessXiXiMatrix_def]
    simp [Ξ, hX0]
  refine ⟨hΞ, hν, hd, hvec, hhess, hsrc, ?_⟩
  intro heq
  have := congrArg (fun M : Matrix _ _ ℝ => M (⟨0, 0⟩, ⟨0, 0⟩) (⟨0, 0⟩, ⟨0, 0⟩)) heq
  linarith

/-- Joint counterexample to `Convolt.tex` lines 989–990 ($\nabla_{\tilde{\Xi}\tilde{\Xi}'}$) at
$y = (2)$ on $\mathrm{CT}_{(1),(1)}(0, (1))$: the true Hessian entry is `-31/25`, whereas the
source formula gives `-1/25`, and even after fixing only the leading `+(A ⊗ A') K_n` sign, the
reversed sign on `+(X X_k' e_k' A ⊗ A') K_n` still gives `49/25 ≠ -31/25`. -/
theorem line989_990_counterexample_at_two :
    let ι : Fin 1 → Type := fun _ => Fin 1
    let μ : EuclideanSpace ℝ ((k : Fin 1) × ι k) := 0
    let Ξ : Matrix ((k : Fin 1) × ι k) ((k : Fin 1) × ι k) ℝ := 1
    let ν : Fin 1 → ℝ := fun _ => 1
    let y : EuclideanSpace ℝ ((k : Fin 1) × ι k) := WithLp.toLp 2 (fun _ => 2)
    let M_fixed_lead :=
      sourceHessXiXiMatrix ι μ Ξ ν y +
        (2 : ℝ) • ((Ξ⁻¹ ⊗ₖ Ξ⁻¹ᵀ) * Matrix.kroneckerComm ℝ ((k : Fin 1) × ι k) ((k : Fin 1) × ι k))
    Ξ.det ≠ 0 ∧ (∀ k, 0 < ν k) ∧
      hessXiXiMatrix ι μ Ξ ν y (⟨0, 0⟩, ⟨0, 0⟩) (⟨0, 0⟩, ⟨0, 0⟩) = -31 / 25 ∧
      sourceHessXiXiMatrix ι μ Ξ ν y (⟨0, 0⟩, ⟨0, 0⟩) (⟨0, 0⟩, ⟨0, 0⟩) = -1 / 25 ∧
      M_fixed_lead (⟨0, 0⟩, ⟨0, 0⟩) (⟨0, 0⟩, ⟨0, 0⟩) = 49 / 25 ∧
      sourceHessXiXiMatrix ι μ Ξ ν y ≠ hessXiXiMatrix ι μ Ξ ν y ∧
      M_fixed_lead ≠ hessXiXiMatrix ι μ Ξ ν y := by
  dsimp only
  set ι : Fin 1 → Type := fun _ => Fin 1
  set μ : EuclideanSpace ℝ ((k : Fin 1) × ι k) := 0
  set Ξ : Matrix ((k : Fin 1) × ι k) ((k : Fin 1) × ι k) ℝ := 1
  set ν : Fin 1 → ℝ := fun _ => 1
  set y : EuclideanSpace ℝ ((k : Fin 1) × ι k) := WithLp.toLp 2 (fun _ => 2)
  set M_fixed_lead :=
    sourceHessXiXiMatrix ι μ Ξ ν y +
      (2 : ℝ) • ((Ξ⁻¹ ⊗ₖ Ξ⁻¹ᵀ) * Matrix.kroneckerComm ℝ ((k : Fin 1) × ι k) ((k : Fin 1) × ι k))
  have hΞ : Ξ.det ≠ 0 := by simp [Ξ]
  have hν : ∀ k, 0 < ν k := fun _ => one_pos
  have hX0 : convTResponse ι μ Ξ y ⟨0, 0⟩ = 2 := by
    rw [response_id_zero]
  have hXk0 : convTClusterResponse ι μ Ξ 0 y 0 = 2 := by
    rw [clusterResponse_id_zero]
  have hW0 : convTWeight ι (k := 0) (ν 0) (convTClusterResponse ι μ Ξ 0 y) = 2 / 5 := by
    rw [convTWeight_def, oneD_norm_sq, hXk0]
    norm_num [ι, ν]
  have hX0_1 : convTResponse ι μ 1 y ⟨0, 0⟩ = 2 := hX0
  have hXk0_1 : convTClusterResponse ι μ 1 0 y 0 = 2 := hXk0
  have hdef : (default : ι 0) = 0 := rfl
  have hlead : ((Ξ⁻¹ ⊗ₖ Ξ⁻¹ᵀ) * Matrix.kroneckerComm ℝ ((k : Fin 1) × ι k) ((k : Fin 1) × ι k))
      (⟨0, 0⟩, ⟨0, 0⟩) (⟨0, 0⟩, ⟨0, 0⟩) = 1 := by
    simp [Ξ]
  have hhess : hessXiXiMatrix ι μ Ξ ν y (⟨0, 0⟩, ⟨0, 0⟩) (⟨0, 0⟩, ⟨0, 0⟩) = -31 / 25 := by
    rw [hessXiXiMatrix_def]
    dsimp only
    rw [Fin.sum_univ_one, hW0]
    simp [Ξ, ν, Matrix.mul_apply, Matrix.vecMulVec_apply, eBlock_apply, JBlock_apply,
      Matrix.one_apply, Fintype.sum_prod_type, Fintype.sum_sigma]
    simp [hdef, hX0_1, hXk0_1]
    norm_num
  have hsrc : sourceHessXiXiMatrix ι μ Ξ ν y (⟨0, 0⟩, ⟨0, 0⟩) (⟨0, 0⟩, ⟨0, 0⟩) = -1 / 25 := by
    rw [sourceHessXiXiMatrix_def]
    dsimp only
    rw [Fin.sum_univ_one, hW0]
    simp [Ξ, ν, Matrix.mul_apply, Matrix.vecMulVec_apply, eBlock_apply, JBlock_apply,
      Matrix.one_apply, Fintype.sum_prod_type, Fintype.sum_sigma]
    simp [hdef, hX0_1, hXk0_1]
    norm_num
  have hfixed : M_fixed_lead (⟨0, 0⟩, ⟨0, 0⟩) (⟨0, 0⟩, ⟨0, 0⟩) = 49 / 25 := by
    simp only [M_fixed_lead, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hsrc, hlead]
    norm_num
  refine ⟨hΞ, hν, hhess, hsrc, hfixed, ?_, ?_⟩
  · intro heq
    have := congrArg (fun M : Matrix _ _ ℝ => M (⟨0, 0⟩, ⟨0, 0⟩) (⟨0, 0⟩, ⟨0, 0⟩)) heq
    linarith
  · intro heq
    have := congrArg (fun M : Matrix _ _ ℝ => M (⟨0, 0⟩, ⟨0, 0⟩) (⟨0, 0⟩, ⟨0, 0⟩)) heq
    linarith

end Counterexamples

end Papers.arxiv_2404_00864
