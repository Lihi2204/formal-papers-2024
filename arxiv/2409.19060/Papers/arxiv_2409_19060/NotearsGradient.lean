module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Payel Bhattacharjee, Ravi Tandon, "CURATE:
   Scaling-up Differentially Private Causal Graph Discovery", arXiv:2409.19060 (v1),
   https://arxiv.org/abs/2409.19060. Original paper copyright (c) 2024 Payel Bhattacharjee,
   Ravi Tandon, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Papers.arxiv_2409_19060.Defs

namespace Papers.arxiv_2409_19060

open MeasureTheory
open scoped Matrix Matrix.Norms.Operator

public section

/-!
# Per-Sample NOTEARS Smooth Objective and Gradient

Formalizes the per-sample squared loss, smooth augmented-Lagrangian score function
`notearsSampleSmoothScore`, and exact Fréchet derivative `notearsSampleGrad` used in score-based
CURATE (`Algorithm 2`, Section 3.2, `main.tex:322–374`) of Bhattacharjee and Tandon (2024),
*CURATE: Scaling-up Differentially Private Causal Graph Discovery* (`arXiv:2409.19060v1`), together
with continuity and Borel measurability of the per-sample gradient.
-/

section SampleObjectiveAndGradient

variable {n d : ℕ}

/-- Per-sample NOTEARS squared loss `(1 / 2) ∑_c (x_c - ∑_i x_i W_{i, c})²` for a single
sample vector `x : Fin d → ℝ`. -/
noncomputable def notearsSampleLoss (x : Fin d → ℝ) (W : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ c : Fin d, (x c - ∑ i : Fin d, x i * W i c) ^ 2

lemma notearsSampleLoss_def (x : Fin d → ℝ) (W : Matrix (Fin d) (Fin d) ℝ) :
    notearsSampleLoss x W =
      (1 / 2 : ℝ) * ∑ c : Fin d, (x c - ∑ i : Fin d, x i * W i c) ^ 2 := by rfl

/-- The empirical average of `notearsSampleLoss` over rows of a dataset `D`
equals `notearsSquaredLoss (Matrix.of D) W`. -/
theorem avg_notearsSampleLoss_eq_notearsSquaredLoss (D : Fin n → (Fin d → ℝ))
    (W : Matrix (Fin d) (Fin d) ℝ) :
    ((n : ℝ)⁻¹) * ∑ r : Fin n, notearsSampleLoss (D r) W =
      notearsSquaredLoss (Matrix.of D) W := by
  rw [notearsSquaredLoss_def]
  simp only [notearsSampleLoss_def, Matrix.mul_apply, Matrix.of_apply]
  rw [← Finset.mul_sum, ← mul_assoc]
  congr 1
  ring

/-- Per-sample NOTEARS squared-loss gradient matrix `∇_W ℓ(W; x)` with `(i, c)` entry
`- x_i (x_c - ∑_k x_k W_{k, c})`. -/
noncomputable def notearsSampleLossGrad (x : Fin d → ℝ) (W : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i c ↦ -(x i * (x c - ∑ k : Fin d, x k * W k c))

lemma notearsSampleLossGrad_def (x : Fin d → ℝ) (W : Matrix (Fin d) (Fin d) ℝ) :
    notearsSampleLossGrad x W =
      Matrix.of fun i c ↦ -(x i * (x c - ∑ k : Fin d, x k * W k c)) := by rfl

@[simp]
lemma notearsSampleLossGrad_apply (x : Fin d → ℝ) (W : Matrix (Fin d) (Fin d) ℝ) (i c : Fin d) :
    notearsSampleLossGrad x W i c = -(x i * (x c - ∑ k : Fin d, x k * W k c)) := by rfl

private noncomputable def colDotVecCLM (x : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] (Fin d → ℝ) :=
  ({ toFun := fun V c ↦ ∑ k : Fin d, x k * V k c
     map_add' := fun A B ↦ by ext c; simp [mul_add, Finset.sum_add_distrib]
     map_smul' := fun r A ↦ by ext c; simp [mul_left_comm, Finset.mul_sum] } :
    Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] (Fin d → ℝ)).toContinuousLinearMap

private lemma colDotVecCLM_apply (x : Fin d → ℝ) (V : Matrix (Fin d) (Fin d) ℝ) (c : Fin d) :
    colDotVecCLM x V c = ∑ k : Fin d, x k * V k c := by rfl

/-- Exact Fréchet derivative of the per-sample squared loss `notearsSampleLoss x` at `W`. -/
theorem hasFDerivAt_notearsSampleLoss (x : Fin d → ℝ) (W : Matrix (Fin d) (Fin d) ℝ) :
    HasFDerivAt (notearsSampleLoss x) (frobInnerCLM (notearsSampleLossGrad x W)) W := by
  let y₀ : Fin d → ℝ := colDotVecCLM x W
  let dOuter : (Fin d → ℝ) →L[ℝ] ℝ :=
    ({ toFun := fun v ↦ ∑ c : Fin d, -(x c - y₀ c) * v c
       map_add' := fun u v ↦ by simp [mul_add, Finset.sum_add_distrib]
       map_smul' := fun r v ↦ by simp [mul_left_comm, Finset.mul_sum] } :
      (Fin d → ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap
  have hterm (c : Fin d) :=
    ((hasFDerivAt_const (x c) y₀).fun_sub
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) c).hasFDerivAt).pow 2
  have hsum := HasFDerivAt.fun_sum fun c (_ : c ∈ Finset.univ) ↦ hterm c
  have houter : HasFDerivAt
      (fun y : Fin d → ℝ ↦ (1 / 2 : ℝ) * ∑ c : Fin d, (x c - y c) ^ 2) dOuter y₀ := by
    refine (hsum.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v
    simp only [dOuter, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      smul_apply, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply, zero_sub,
      neg_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    ring
  have hcomp := houter.comp W ((colDotVecCLM x).hasFDerivAt (x := W))
  refine (hcomp.congr_fderiv ?_ : HasFDerivAt (notearsSampleLoss x) _ W)
  ext H
  change dOuter (colDotVecCLM x H) = frobInnerCLM (notearsSampleLossGrad x W) H
  rw [frobInnerCLM_apply, Matrix.frobInner_eq_sum]
  change ∑ c : Fin d, -(x c - y₀ c) * colDotVecCLM x H c =
    ∑ i : Fin d, ∑ c : Fin d, notearsSampleLossGrad x W i c * H i c
  simp only [notearsSampleLossGrad_apply, colDotVecCLM_apply, y₀, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  ring

/-- Smooth part of the NOTEARS augmented-Lagrangian score function on a single sample `x`:
`ℓ(W; x) + (ρ / 2) h(W)² + α h(W)` (omitting the non-smooth `λ ‖W‖₁` term). -/
noncomputable def notearsSampleSmoothScore (rho alpha : ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) : ℝ :=
  notearsSampleLoss x W + (rho / 2) * (notearsAcyclicity W) ^ 2 + alpha * notearsAcyclicity W

lemma notearsSampleSmoothScore_def (rho alpha : ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    notearsSampleSmoothScore rho alpha W x =
      notearsSampleLoss x W + (rho / 2) * (notearsAcyclicity W) ^ 2 +
        alpha * notearsAcyclicity W := by rfl

/-- For any nonempty dataset `D` (`[NeZero n]`), the empirical average of
`notearsSampleSmoothScore` plus `λ ‖W‖₁` equals `notearsScore (Matrix.of D) W λ ρ α`. -/
theorem avg_notearsSampleSmoothScore_add_l1_eq_notearsScore [NeZero n]
    (D : Fin n → (Fin d → ℝ)) (W : Matrix (Fin d) (Fin d) ℝ) (lam rho alpha : ℝ) :
    ((n : ℝ)⁻¹) * ∑ r : Fin n, notearsSampleSmoothScore rho alpha W (D r) +
      lam * matrixEntryL1Norm W =
      notearsScore (Matrix.of D) W lam rho alpha := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [notearsScore_def, ← avg_notearsSampleLoss_eq_notearsSquaredLoss D W]
  simp only [notearsSampleSmoothScore_def, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
  have hinv : (n : ℝ)⁻¹ * ((n : ℝ) * ((rho / 2) * notearsAcyclicity W ^ 2)) =
      (rho / 2) * |notearsAcyclicity W| ^ 2 := by
    rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul, sq_abs]
  have hinv2 : (n : ℝ)⁻¹ * ((n : ℝ) * (alpha * notearsAcyclicity W)) =
      alpha * notearsAcyclicity W := by
    rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  rw [hinv, hinv2]
  ring

/-- Per-sample gradient of the smooth NOTEARS augmented-Lagrangian score function:
`∇_W ℓ(W; x) + (ρ h(W) + α) ∇h(W)`. -/
noncomputable def notearsSampleGrad (rho alpha : ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  notearsSampleLossGrad x W + (rho * notearsAcyclicity W + alpha) • notearsAcyclicityGrad W

lemma notearsSampleGrad_def (rho alpha : ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    notearsSampleGrad rho alpha W x =
      notearsSampleLossGrad x W +
        (rho * notearsAcyclicity W + alpha) • notearsAcyclicityGrad W := by rfl

/-- Exact Fréchet derivative of `V ↦ notearsSampleSmoothScore rho alpha V x` at `W`. -/
theorem hasFDerivAt_notearsSampleSmoothScore (rho alpha : ℝ) (x : Fin d → ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    HasFDerivAt (fun V ↦ notearsSampleSmoothScore rho alpha V x)
      (frobInnerCLM (notearsSampleGrad rho alpha W x)) W := by
  have hloss := hasFDerivAt_notearsSampleLoss x W
  have hacyc := hasFDerivAt_notearsAcyclicity W
  let q : ℝ × ℝ := (notearsSampleLoss x W, notearsAcyclicity W)
  let dG : ℝ × ℝ →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ ℝ + (rho * notearsAcyclicity W + alpha) •
      ContinuousLinearMap.snd ℝ ℝ ℝ
  have hfst : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hG : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 + (rho / 2) * p.2 ^ 2 + alpha * p.2) dG q := by
    refine ((hfst.fun_add ((hsnd.pow 2).const_mul (rho / 2))).fun_add
      (hsnd.const_mul alpha)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun p ↦ ?_
    simp only [dG, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      Nat.add_one_sub_one, pow_one, q]
    ring
  have htot := hG.comp W (hloss.prodMk hacyc)
  refine (htot.congr_fderiv ?_ :
    HasFDerivAt (fun V ↦ notearsSampleSmoothScore rho alpha V x) _ W)
  ext H
  change dG (frobInnerCLM (notearsSampleLossGrad x W) H,
      frobInnerCLM (notearsAcyclicityGrad W) H) =
    frobInnerCLM (notearsSampleGrad rho alpha W x) H
  rw [frobInnerCLM_apply, frobInnerCLM_apply, frobInnerCLM_apply]
  change Matrix.frobInner (notearsSampleLossGrad x W) H +
      (rho * notearsAcyclicity W + alpha) * Matrix.frobInner (notearsAcyclicityGrad W) H =
    Matrix.frobInner (notearsSampleGrad rho alpha W x) H
  rw [notearsSampleGrad_def, Matrix.frobInner_add_left, Matrix.frobInner_smul_left]

private lemma continuous_notearsAcyclicity {d : ℕ} :
    Continuous (notearsAcyclicity : Matrix (Fin d) (Fin d) ℝ → ℝ) :=
  continuous_iff_continuousAt.mpr fun W ↦ (hasFDerivAt_notearsAcyclicity W).continuousAt

private lemma continuous_matrixEntry {d : ℕ} (i j : Fin d) :
    Continuous (fun W : Matrix (Fin d) (Fin d) ℝ ↦ W i j) :=
  (continuous_apply j).comp (continuous_apply i)

private lemma continuous_hadamardSq {d : ℕ} :
    Continuous (fun W : Matrix (Fin d) (Fin d) ℝ ↦ W ⊙ W) :=
  continuous_matrix fun i j ↦ (continuous_matrixEntry i j).mul (continuous_matrixEntry i j)

private lemma continuous_notearsAcyclicityGrad {d : ℕ} :
    Continuous (notearsAcyclicityGrad : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) := by
  have hexp : Continuous (fun W : Matrix (Fin d) (Fin d) ℝ ↦ NormedSpace.exp (W ⊙ W)) :=
    (NormedSpace.exp_continuous :
      Continuous (NormedSpace.exp : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)).comp
      continuous_hadamardSq
  refine continuous_matrix fun i j ↦ ?_
  simp only [notearsAcyclicityGrad_def, Matrix.hadamard_apply, Matrix.transpose_apply, two_smul]
  exact ((continuous_matrixEntry j i).comp hexp).mul
    ((continuous_matrixEntry i j).add (continuous_matrixEntry i j))

/-- Continuity of the per-sample smooth NOTEARS gradient `W ↦ notearsSampleGrad rho alpha W x`. -/
theorem continuous_notearsSampleGrad (rho alpha : ℝ) (x : Fin d → ℝ) :
    Continuous (fun W : Matrix (Fin d) (Fin d) ℝ ↦ notearsSampleGrad rho alpha W x) := by
  have hloss : Continuous (fun W : Matrix (Fin d) (Fin d) ℝ ↦ notearsSampleLossGrad x W) := by
    refine continuous_matrix fun i c ↦ ?_
    simp only [notearsSampleLossGrad_apply, ← colDotVecCLM_apply]
    exact (continuous_const.mul (continuous_const.sub
      ((continuous_apply c).comp (colDotVecCLM x).continuous))).neg
  have hacyc : Continuous (fun W : Matrix (Fin d) (Fin d) ℝ ↦
      (rho * notearsAcyclicity W + alpha) • notearsAcyclicityGrad W) :=
    ((continuous_const.mul continuous_notearsAcyclicity).add continuous_const).smul
      continuous_notearsAcyclicityGrad
  simp only [notearsSampleGrad_def]
  exact hloss.add hacyc

/-- Borel measurability of the per-sample smooth NOTEARS gradient
`W ↦ notearsSampleGrad rho alpha W x`. -/
theorem measurable_notearsSampleGrad (rho alpha : ℝ) (x : Fin d → ℝ) :
    Measurable (fun W : Matrix (Fin d) (Fin d) ℝ ↦ notearsSampleGrad rho alpha W x) :=
  (continuous_notearsSampleGrad rho alpha x).measurable

end SampleObjectiveAndGradient

end

end Papers.arxiv_2409_19060
