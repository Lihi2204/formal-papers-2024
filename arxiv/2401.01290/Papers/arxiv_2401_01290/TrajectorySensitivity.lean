module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Padovan, Blaine Vollmer, Daniel J.
   Bodony, "Data-driven model reduction via non-intrusive optimization of projection operators
   and reduced-order dynamics", arXiv:2401.01290 (v1), https://arxiv.org/abs/2401.01290, DOI:
   https://doi.org/10.1137/24m1628414. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_01290.GrassmannSymmetry
public import Papers.arxiv_2401_01290.OperatorInference
public import Papers.arxiv_2401_01290.ParameterGradients
public import Papers.arxiv_2401_01290.RiemannianManifold

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Total Constrained Trajectory Sensitivity and Product-Manifold Riemannian Gradients

This module formalizes the non-intrusive total constrained reduced-cost sensitivity theorem along
differentiable parameter curves, the Grassmannian and Stiefel Riesz Riemannian gradients, the
first-order sensitivity theorem along thin-QR manifold retractions, and the canonical product
manifold evaluation interfaces on `NiTROMManifold`, `TrOOPManifold`, and `OpInfManifold` from
Sections 2.2–2.4 (Proposition 2.1) and Appendix A of
`manuscript.tex` (`arXiv:2401.01290v1`, Padovan, Vollmer, and
Bodony) under standard Lean axioms.

## Main declarations

- **Total constrained cost sensitivity**:
  `hasDerivAt_constrained_nitromCost`.
- **Riemannian gradients and retraction sensitivity**:
  `nitromGradPhi_mem_grassmannHorizontalSubspace`, `grassmannHorizontalProj_nitromGradPhi`,
  `nitromRiemannianGradPhiAmbient`,
  `nitromRiemannianGradPhiAmbient_mem_grassmannHorizontalSubspace`,
  `grassmannAmbientMetric_nitromRiemannianGradPhiAmbient`,
  `nitromRiemannianGradPhiAmbient_of_mem_stiefelMatrixSet`,
  `hasDerivAt_retraction_constrained_nitromCost`.
- **Product optimization manifold interfaces**:
  `niTROMManifoldCost`, `niTROMManifoldCost_mk`, `trOOPManifoldProj`, `trOOPManifoldProj_mk`,
  `opInfManifoldCost`, `opInfManifoldCost_pinv_le`.

## Source correspondence

- `manuscript.tex` (`arXiv:2401.01290v1`):
  - `\eqref{eq:opt_problem}` (lines 207–218), `\eqref{eq:Phi_metric}`–`\eqref{eq:metric_grass}`
    (lines 246–285), `\label{prop:gradient}` (lines 298–326), `\eqref{eq:opt_problem_troop}`
    (lines 354–364), `\eqref{eq:opt_problem_opinf}` (lines 370–383), and `\label{app:proof}`
    (lines 877–894).
  - See `Papers.«arxiv-2401.01290».GradientCounterexamples` and `README.md#formalization-notes`.
-/

public section
open scoped Matrix Matrix.Norms.Frobenius
namespace Papers.arxiv_2401_01290

/-! ### 1. Total Constrained Trajectory Cost Sensitivity -/

section TotalSensitivity
open Matrix

private noncomputable def matrixEntryCLM {α β : Type*} [Fintype α] [Fintype β] (a : α) (b : β) :
    Matrix α β ℝ →L[ℝ] ℝ :=
  ({ toFun := fun M ↦ M a b, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
    Matrix α β ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap

private noncomputable def matrixUnflattenCLM (α β : Type*) [Fintype α] [Fintype β] :
    (α × β → ℝ) →L[ℝ] Matrix α β ℝ :=
  ({ toFun := fun p ↦ Matrix.of fun a b ↦ p (a, b)
     map_add' := fun _ _ ↦ by ext a b; rfl
     map_smul' := fun _ _ ↦ by ext a b; rfl } :
    (α × β → ℝ) →ₗ[ℝ] Matrix α β ℝ).toContinuousLinearMap

private lemma hasFDerivAt_matrix_inv {r : Type*} [Fintype r] [DecidableEq r] {B : Matrix r r ℝ}
    (hB : IsUnit B) : HasFDerivAt (fun X : Matrix r r ℝ ↦ X⁻¹)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix r r ℝ) B⁻¹ B⁻¹) B := by
  let u : (Matrix r r ℝ)ˣ := hB.unit
  have hu_val : (↑u : Matrix r r ℝ) = B := IsUnit.unit_spec hB
  have hu_inv : (↑u⁻¹ : Matrix r r ℝ) = B⁻¹ := by
    rw [← Ring.inverse_unit u, hu_val, Matrix.nonsing_inv_eq_ringInverse]
  rw [show (fun X : Matrix r r ℝ ↦ X⁻¹) = Ring.inverse from
    funext Matrix.nonsing_inv_eq_ringInverse]
  have hraw := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu_val, hu_inv] at hraw; exact hraw

private lemma hasFDerivAt_matrix_mul_sq {E n r : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite n] [Fintype r] {f : E → Matrix n r ℝ} {f' : E →L[ℝ] Matrix n r ℝ}
    {g : E → Matrix r r ℝ} {g' : E →L[ℝ] Matrix r r ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x)
    (L : E →L[ℝ] Matrix n r ℝ) (hL : ∀ dx, L dx = f' dx * g x + f x * g' dx) :
    HasFDerivAt (fun y ↦ f y * g y) L x := by
  have : Fintype n := Fintype.ofFinite n
  have hpi : HasFDerivAt (fun y (p : n × r) ↦ ∑ k : r, f y p.1 k * g y k p.2)
      (ContinuousLinearMap.pi fun p : n × r ↦ ∑ k : r,
        (g x k p.2 • (matrixEntryCLM p.1 k).comp f' +
          f x p.1 k • (matrixEntryCLM k p.2).comp g')) x := by
    rw [hasFDerivAt_pi]; intro p
    refine (HasFDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
      ((matrixEntryCLM p.1 k).hasFDerivAt.comp x hf).mul
        ((matrixEntryCLM k p.2).hasFDerivAt.comp x hg)).congr_fderiv
      (DFunLike.ext _ _ fun dx ↦ ?_)
    simp only [sum_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    change f x p.1 k * g' dx k p.2 + g x k p.2 * f' dx p.1 k =
      g x k p.2 * f' dx p.1 k + f x p.1 k * g' dx k p.2; ring
  have hfn : (fun y ↦ f y * g y) =
      fun y ↦ matrixUnflattenCLM n r (fun p : n × r ↦ ∑ k : r, f y p.1 k * g y k p.2) := by
    ext y a b; rfl
  rw [hfn]; refine ((matrixUnflattenCLM n r).hasFDerivAt.comp x hpi).congr_fderiv
    (DFunLike.ext _ _ fun dx ↦ ?_)
  have hval : ((matrixUnflattenCLM n r).comp (ContinuousLinearMap.pi fun p : n × r ↦ ∑ k : r,
      (g x k p.2 • (matrixEntryCLM p.1 k).comp f' +
        f x p.1 k • (matrixEntryCLM k p.2).comp g'))) dx = f' dx * g x + f x * g' dx := by
    ext a b
    have hsum : (∑ k : r, (g x k b • (matrixEntryCLM a k).comp f' +
        f x a k • (matrixEntryCLM k b).comp g')) dx =
        ∑ k : r, (g x k b * f' dx a k + f x a k * g' dx k b) := by
      simp only [sum_apply]; exact Finset.sum_congr rfl fun k _ ↦ rfl
    exact hsum.trans (by
      simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
  exact hval.trans (hL dx).symm

private lemma dotProduct_mulVec_eq_transpose {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℝ) (x : α → ℝ) (y : β → ℝ) : dotProduct x (A *ᵥ y) = dotProduct (Aᵀ *ᵥ x) y :=
  by rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private lemma trace_transpose_vecMulVec_mul {α β : Type*} [Fintype α] [Fintype β]
    (w : α → ℝ) (q : β → ℝ) (Δ : Matrix α β ℝ) :
    ((Matrix.vecMulVec w q)ᵀ * Δ).trace = dotProduct w (Δ *ᵥ q) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma mul_vecMulVec_mul_transpose {α β γ δ : Type*} [Fintype γ] [Fintype δ]
    (A : Matrix α γ ℝ) (v : γ → ℝ) (z : δ → ℝ) (B : Matrix β δ ℝ) :
    A * Matrix.vecMulVec v z * Bᵀ = Matrix.vecMulVec (A *ᵥ v) (B *ᵥ z) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply, Matrix.mulVec,
    dotProduct, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma hasDerivAt_decoded_curve {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    {Φ Ψ : ℝ → Matrix n r ℝ} {dΦ dΨ : Matrix n r ℝ} {z : ℝ → r → ℝ} {dz : r → ℝ}
    (hΦ : HasDerivAt Φ dΦ 0) (hΨ : HasDerivAt Ψ dΨ 0) (hz : HasDerivAt z dz 0)
    (hM : IsUnit ((Ψ 0)ᵀ * Φ 0)) :
    HasDerivAt (fun s : ℝ ↦ petrovGalerkinDecoder (Φ s) (Ψ s) *ᵥ z s)
      ((dΦ * ((Ψ 0)ᵀ * Φ 0)⁻¹ -
          Φ 0 * ((Ψ 0)ᵀ * Φ 0)⁻¹ * (Ψ 0)ᵀ * dΦ * ((Ψ 0)ᵀ * Φ 0)⁻¹) *ᵥ z 0 +
        (-(petrovGalerkinDecoder (Φ 0) (Ψ 0) * dΨᵀ * petrovGalerkinDecoder (Φ 0) (Ψ 0))) *ᵥ z 0 +
        petrovGalerkinDecoder (Φ 0) (Ψ 0) *ᵥ dz) 0 := by
  have hprod : HasDerivAt (fun s : ℝ ↦ (Ψ s)ᵀ * Φ s) (dΨᵀ * Φ 0 + (Ψ 0)ᵀ * dΦ) 0 := by
    have hpi : HasDerivAt (fun s (p : r × r) ↦ ∑ k : n, Ψ s k p.1 * Φ s k p.2)
        (fun p : r × r ↦ ∑ k : n, (dΨ k p.1 * Φ 0 k p.2 + Ψ 0 k p.1 * dΦ k p.2)) 0 :=
      hasDerivAt_pi.mpr fun p ↦ (HasDerivAt.fun_sum fun k _ ↦
        ((matrixEntryCLM k p.1).hasFDerivAt.comp_hasDerivAt 0 hΨ).mul
          ((matrixEntryCLM k p.2).hasFDerivAt.comp_hasDerivAt 0 hΦ)).congr_deriv rfl
    have hfn : (fun s : ℝ ↦ (Ψ s)ᵀ * Φ s) =
        fun s ↦ matrixUnflattenCLM r r (fun p : r × r ↦ ∑ k : n, Ψ s k p.1 * Φ s k p.2) := by
      ext s a b; rfl
    rw [hfn]
    refine ((matrixUnflattenCLM r r).hasFDerivAt.comp_hasDerivAt 0 hpi).congr_deriv ?_
    ext a b
    change ∑ k : n, (dΨ k a * Φ 0 k b + Ψ 0 k a * dΦ k b) = (dΨᵀ * Φ 0 + (Ψ 0)ᵀ * dΦ) a b
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_add_distrib]
  have hinv : HasDerivAt (fun s : ℝ ↦ ((Ψ s)ᵀ * Φ s)⁻¹)
      (-((Ψ 0)ᵀ * Φ 0)⁻¹ * (dΨᵀ * Φ 0 + (Ψ 0)ᵀ * dΦ) * ((Ψ 0)ᵀ * Φ 0)⁻¹) 0 :=
    ((hasFDerivAt_matrix_inv hM).comp_hasDerivAt 0 hprod).congr_deriv (by
      change -(((Ψ 0)ᵀ * Φ 0)⁻¹ * (dΨᵀ * Φ 0 + (Ψ 0)ᵀ * dΦ) * ((Ψ 0)ᵀ * Φ 0)⁻¹) = _
      simp only [Matrix.neg_mul, Matrix.mul_assoc])
  have hdec : HasDerivAt (fun s : ℝ ↦ petrovGalerkinDecoder (Φ s) (Ψ s))
      (dΦ * ((Ψ 0)ᵀ * Φ 0)⁻¹ +
        Φ 0 * (-((Ψ 0)ᵀ * Φ 0)⁻¹ * (dΨᵀ * Φ 0 + (Ψ 0)ᵀ * dΦ) * ((Ψ 0)ᵀ * Φ 0)⁻¹)) 0 := by
    let decF' : ℝ →L[ℝ] Matrix n r ℝ :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
        (dΦ * ((Ψ 0)ᵀ * Φ 0)⁻¹ +
          Φ 0 * (-((Ψ 0)ᵀ * Φ 0)⁻¹ * (dΨᵀ * Φ 0 + (Ψ 0)ᵀ * dΦ) * ((Ψ 0)ᵀ * Φ 0)⁻¹))
    rw [show (fun s : ℝ ↦ petrovGalerkinDecoder (Φ s) (Ψ s)) = fun s ↦ Φ s * ((Ψ s)ᵀ * Φ s)⁻¹ from
      funext fun s ↦ petrovGalerkinDecoder_def (Φ s) (Ψ s), hasDerivAt_iff_hasFDerivAt]
    refine hasFDerivAt_matrix_mul_sq hΦ.hasFDerivAt hinv.hasFDerivAt decF' fun ds ↦ ?_
    simp [decF', smul_add, Matrix.smul_mul, Matrix.mul_smul]
  have hzc := hasDerivAt_pi.mp hz
  refine hasDerivAt_pi.mpr fun a ↦ ?_
  have hfn_a : (fun s : ℝ ↦ (petrovGalerkinDecoder (Φ s) (Ψ s) *ᵥ z s) a) =
      fun s ↦ ∑ b : r, petrovGalerkinDecoder (Φ s) (Ψ s) a b * z s b := rfl
  rw [hfn_a]
  refine (HasDerivAt.fun_sum (u := Finset.univ) fun b _ ↦
    (((matrixEntryCLM a b).hasFDerivAt.comp_hasDerivAt 0 hdec).mul (hzc b))).congr_deriv ?_
  have hmat_eq : dΦ * ((Ψ 0)ᵀ * Φ 0)⁻¹ +
      Φ 0 * (-((Ψ 0)ᵀ * Φ 0)⁻¹ * (dΨᵀ * Φ 0 + (Ψ 0)ᵀ * dΦ) * ((Ψ 0)ᵀ * Φ 0)⁻¹) =
      (dΦ * ((Ψ 0)ᵀ * Φ 0)⁻¹ -
        Φ 0 * ((Ψ 0)ᵀ * Φ 0)⁻¹ * (Ψ 0)ᵀ * dΦ * ((Ψ 0)ᵀ * Φ 0)⁻¹) +
      -(petrovGalerkinDecoder (Φ 0) (Ψ 0) * dΨᵀ * petrovGalerkinDecoder (Φ 0) (Ψ 0)) := by
    rw [petrovGalerkinDecoder_def]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    abel
  change (∑ b : r, ((dΦ * ((Ψ 0)ᵀ * Φ 0)⁻¹ +
        Φ 0 * (-((Ψ 0)ᵀ * Φ 0)⁻¹ * (dΨᵀ * Φ 0 + (Ψ 0)ᵀ * dΦ) * ((Ψ 0)ᵀ * Φ 0)⁻¹)) a b * z 0 b +
      petrovGalerkinDecoder (Φ 0) (Ψ 0) a b * dz b)) = _
  simp_rw [hmat_eq]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_add_distrib]
  have hdist : ∑ b : r, (dΦ * ((Ψ 0)ᵀ * Φ 0)⁻¹ -
        Φ 0 * ((Ψ 0)ᵀ * Φ 0)⁻¹ * (Ψ 0)ᵀ * dΦ * ((Ψ 0)ᵀ * Φ 0)⁻¹ +
      -(petrovGalerkinDecoder (Φ 0) (Ψ 0) * dΨᵀ * petrovGalerkinDecoder (Φ 0) (Ψ 0))) a b *
        z 0 b =
      (∑ b : r, (dΦ * ((Ψ 0)ᵀ * Φ 0)⁻¹ -
        Φ 0 * ((Ψ 0)ᵀ * Φ 0)⁻¹ * (Ψ 0)ᵀ * dΦ * ((Ψ 0)ᵀ * Φ 0)⁻¹) a b * z 0 b) +
      ∑ b : r, (-(petrovGalerkinDecoder (Φ 0) (Ψ 0) * dΨᵀ *
        petrovGalerkinDecoder (Φ 0) (Ψ 0))) a b * z 0 b := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ add_mul _ _ _
  rw [hdist]

private lemma hasDerivAt_quadReducedDrift_curve {r m : Type*} [Fintype r] [Fintype m]
    {Ar : ℝ → Matrix r r ℝ} {dAr : Matrix r r ℝ} {Hr : ℝ → r → r → r → ℝ} {dHr : r → r → r → ℝ}
    {Br : ℝ → Matrix r m ℝ} {dBr : Matrix r m ℝ} {z : ℝ → r → ℝ} {dz : r → ℝ} (u : m → ℝ)
    (hAr : HasDerivAt Ar dAr 0) (hHr : HasDerivAt Hr dHr 0) (hBr : HasDerivAt Br dBr 0)
    (hz : HasDerivAt z dz 0) :
    HasDerivAt (fun s : ℝ ↦ quadReducedDrift (Ar s) (Hr s) (Br s) (z s) u)
      (quadReducedDriftJacobian (Ar 0) (Hr 0) (z 0) *ᵥ dz + dAr *ᵥ z 0 + dBr *ᵥ u +
        quadTensorContract dHr (z 0)) 0 := by
  have hzc := hasDerivAt_pi.mp hz
  have hHrc (a b c : r) : HasDerivAt (fun s ↦ Hr s a b c) (dHr a b c) 0 :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp (hasDerivAt_pi.mp hHr a) b) c
  refine hasDerivAt_pi.mpr fun a ↦ ?_
  have hA := HasDerivAt.fun_sum (u := Finset.univ) fun c _ ↦
    ((matrixEntryCLM a c).hasFDerivAt.comp_hasDerivAt 0 hAr).mul (hzc c)
  have hB := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
    ((matrixEntryCLM a k).hasFDerivAt.comp_hasDerivAt 0 hBr).mul_const (u k)
  have hH := HasDerivAt.fun_sum (u := Finset.univ) fun b _ ↦ HasDerivAt.fun_sum (u := Finset.univ)
    fun c _ ↦ ((hHrc a b c).mul (hzc b)).mul (hzc c)
  have hfn : (fun s : ℝ ↦ quadReducedDrift (Ar s) (Hr s) (Br s) (z s) u a) =
      fun s ↦ ((∑ c : r, Ar s a c * z s c) + ∑ k : m, Br s a k * u k) +
        ∑ b : r, ∑ c : r, Hr s a b c * z s b * z s c := by
    ext s; rw [quadReducedDrift_apply, quadTensorContract_apply]; rfl
  rw [hfn]; refine ((hA.fun_add hB).fun_add hH).congr_deriv ?_
  change ((∑ c : r, (dAr a c * z 0 c + Ar 0 a c * dz c)) + ∑ k : m, dBr a k * u k) +
      (∑ b : r, ∑ c : r,
        ((dHr a b c * z 0 b + Hr 0 a b c * dz b) * z 0 c + Hr 0 a b c * z 0 b * dz c)) = _
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, quadReducedDriftJacobian_apply,
    quadTensorContract_apply]
  have hcross : (∑ b : r, ∑ c : r,
      ((dHr a b c * z 0 b + Hr 0 a b c * dz b) * z 0 c + Hr 0 a b c * z 0 b * dz c)) =
      (∑ b : r, ∑ c : r, dHr a b c * z 0 b * z 0 c) +
        ∑ c : r, (∑ b : r, (Hr 0 a b c + Hr 0 a c b) * z 0 b) * dz c := by
    have hsplit : (∑ b : r, ∑ c : r,
        ((dHr a b c * z 0 b + Hr 0 a b c * dz b) * z 0 c + Hr 0 a b c * z 0 b * dz c)) =
        (∑ b : r, ∑ c : r, dHr a b c * z 0 b * z 0 c) +
          ((∑ b : r, ∑ c : r, Hr 0 a b c * z 0 b * dz c) +
            ∑ b : r, ∑ c : r, Hr 0 a b c * dz b * z 0 c) := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit]; congr 1
    have h2 : (∑ b : r, ∑ c : r, Hr 0 a b c * dz b * z 0 c) =
        ∑ c : r, ∑ b : r, Hr 0 a c b * z 0 b * dz c :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [Finset.sum_comm (f := fun b c ↦ Hr 0 a b c * z 0 b * dz c), h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hJac : (∑ c : r, (Ar 0 a c + ∑ b : r, (Hr 0 a b c + Hr 0 a c b) * z 0 b) * dz c) =
      (∑ c : r, Ar 0 a c * dz c) +
        ∑ c : r, (∑ b : r, (Hr 0 a b c + Hr 0 a c b) * z 0 b) * dz c := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ add_mul _ _ _
  have hA_split : (∑ c : r, (dAr a c * z 0 c + Ar 0 a c * dz c)) =
      (∑ c : r, dAr a c * z 0 c) + ∑ c : r, Ar 0 a c * dz c := Finset.sum_add_distrib
  rw [hA_split, hcross, hJac]; ring

private lemma continuousOn_dotProduct {α : Type*} [Fintype α] {s : Set ℝ} {f g : ℝ → α → ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun t ↦ dotProduct (f t) (g t)) s :=
  continuousOn_finsetSum Finset.univ fun a _ ↦
    ((continuous_apply a).comp_continuousOn hf).mul ((continuous_apply a).comp_continuousOn hg)

private lemma continuousOn_jacobian_mulVec {r : Type*} [Fintype r] {s : Set ℝ}
    (Ar : Matrix r r ℝ) (Hr : r → r → r → ℝ) {z v : ℝ → r → ℝ}
    (hz : ContinuousOn z s) (hv : ContinuousOn v s) :
    ContinuousOn (fun t ↦ quadReducedDriftJacobian Ar Hr (z t) *ᵥ v t) s := by
  refine continuousOn_pi.mpr fun a ↦ ?_
  simp only [Matrix.mulVec, dotProduct, quadReducedDriftJacobian_apply]
  exact continuousOn_finsetSum Finset.univ fun c _ ↦
    (continuousOn_const.add (continuousOn_finsetSum Finset.univ fun b _ ↦
      continuousOn_const.mul ((continuous_apply b).comp_continuousOn hz))).mul
      ((continuous_apply c).comp_continuousOn hv)

private lemma continuousOn_quadTensorContract {r : Type*} [Fintype r] {s : Set ℝ}
    (dHr : r → r → r → ℝ) {z : ℝ → r → ℝ} (hz : ContinuousOn z s) :
    ContinuousOn (fun t ↦ quadTensorContract dHr (z t)) s := by
  refine continuousOn_pi.mpr fun a ↦ ?_
  simp only [quadTensorContract_apply]
  exact continuousOn_finsetSum Finset.univ fun b _ ↦
    continuousOn_finsetSum Finset.univ fun c _ ↦
      (continuousOn_const.mul ((continuous_apply b).comp_continuousOn hz)).mul
        ((continuous_apply c).comp_continuousOn hz)

private lemma continuousOn_drift_pert {r m : Type*} [Fintype r] [Fintype m] {s : Set ℝ}
    (dAr : Matrix r r ℝ) (dHr : r → r → r → ℝ) (dBr : Matrix r m ℝ) {z : ℝ → r → ℝ}
    {u : ℝ → m → ℝ} (hz : ContinuousOn z s) (hu : ContinuousOn u s) :
    ContinuousOn (fun t ↦ dAr *ᵥ z t + quadTensorContract dHr (z t) + dBr *ᵥ u t) s :=
  ((dAr.mulVecLin.toContinuousLinearMap.continuous.comp_continuousOn hz).add
    (continuousOn_quadTensorContract dHr hz)).add
    (dBr.mulVecLin.toContinuousLinearMap.continuous.comp_continuousOn hu)

/-- Total derivative of `s ↦ nitromCost (Φ s) (Ψ s) h y (zHat s) times` at `s = 0` along a
differentiable parameter curve `(Φ, Ψ, Ar, Hr, Br)` with primal family `zHat` and commuting mixed
sensitivity derivatives, expressed purely in terms of the five non-intrusive Euclidean gradients. -/
theorem hasDerivAt_constrained_nitromCost {n r m p : Type*} [Fintype n] [Fintype r] [Fintype m]
    [Fintype p] [DecidableEq n] [DecidableEq r] {Φ Ψ : ℝ → Matrix n r ℝ} {dΦ dΨ : Matrix n r ℝ}
    {Ar : ℝ → Matrix r r ℝ} {dAr : Matrix r r ℝ} {Hr : ℝ → r → r → r → ℝ} {dHr : r → r → r → ℝ}
    {Br : ℝ → Matrix r m ℝ} {dBr : Matrix r m ℝ} {N : ℕ} (C : Fin N → Matrix p n ℝ)
    (h : (n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ) (u : ℝ → m → ℝ) (x₀ : n → ℝ)
    (zHat zHatDot : ℝ → ℝ → r → ℝ) (δz δzDot : ℝ → r → ℝ) (times : Fin N → ℝ)
    (lam : Fin N → ℝ → r → ℝ) (t₀ : ℝ) (hΦ : HasDerivAt Φ dΦ 0) (hΨ : HasDerivAt Ψ dΨ 0)
    (hAr : HasDerivAt Ar dAr 0) (hHr : HasDerivAt Hr dHr 0) (hBr : HasDerivAt Br dBr 0)
    (hM : IsUnit ((Ψ 0)ᵀ * Φ 0)) (htimes : ∀ i : Fin N, t₀ ≤ times i)
    (hh : ∀ i : Fin N, HasFDerivAt h (C i).mulVecLin.toContinuousLinearMap
      (petrovGalerkinDecoder (Φ 0) (Ψ 0) *ᵥ zHat 0 (times i)))
    (hu : ∀ i : Fin N, ContinuousOn u (Set.Icc t₀ (times i)))
    (hz : ∀ s : ℝ, ∀ i : Fin N,
      IsNiTROMTrajectory (Ψ s) (quadReducedDrift (Ar s) (Hr s) (Br s)) (zHat s) u x₀ t₀ (times i))
    (hzDot : ∀ s : ℝ, ∀ i : Fin N, ∀ t ∈ Set.Icc t₀ (times i), HasDerivAt (zHat s) (zHatDot s t) t)
    (hδz : ∀ i : Fin N, ∀ t ∈ Set.Icc t₀ (times i), HasDerivAt (fun s ↦ zHat s t) (δz t) 0)
    (hδzDot : ∀ i : Fin N, ∀ t ∈ Set.Icc t₀ (times i),
      HasDerivAt (fun s ↦ zHatDot s t) (δzDot t) 0)
    (hδz_time : ∀ i : Fin N, ∀ t ∈ Set.Icc t₀ (times i), HasDerivAt δz (δzDot t) t)
    (hlam : ∀ i : Fin N,
      IsAdjointROMTrajectory (Φ 0) (Ψ 0) (Ar 0) (Hr 0) (C i) h y (zHat 0) (lam i) t₀ (times i)) :
    HasDerivAt (fun s : ℝ ↦ nitromCost (Φ s) (Ψ s) h y (zHat s) times)
      (((nitromGradPhi (Φ 0) (Ψ 0) h y (zHat 0) times C)ᵀ * dΦ).trace +
        ((nitromGradPsi (Φ 0) (Ψ 0) h y x₀ (zHat 0) times C lam t₀)ᵀ * dΨ).trace +
        ((nitromGradAr (zHat 0) times lam t₀)ᵀ * dAr).trace +
        tensor3InnerCLM (nitromGradHr (zHat 0) times lam t₀) dHr +
        ((nitromGradBr u times lam t₀)ᵀ * dBr).trace) 0 := by
  have hfn : (fun s : ℝ ↦ nitromCost (Φ s) (Ψ s) h y (zHat s) times) = fun s ↦ ∑ i : Fin N,
      dotProduct (y (times i) - h (petrovGalerkinDecoder (Φ s) (Ψ s) *ᵥ zHat s (times i)))
        (y (times i) - h (petrovGalerkinDecoder (Φ s) (Ψ s) *ᵥ zHat s (times i))) := by
    ext s; rw [nitromCost_eq_sum_nitromResidual]
    simp only [nitromResidual_apply, nitromOutput_apply]
  rw [hfn]
  have hinvT : (((Ψ 0)ᵀ * Φ 0)⁻¹)ᵀ = ((Φ 0)ᵀ * Ψ 0)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hcost_sum : HasDerivAt (fun s : ℝ ↦ ∑ i : Fin N,
      dotProduct (y (times i) - h (petrovGalerkinDecoder (Φ s) (Ψ s) *ᵥ zHat s (times i)))
        (y (times i) - h (petrovGalerkinDecoder (Φ s) (Ψ s) *ᵥ zHat s (times i))))
      (∑ i : Fin N, (-2 * ((((1 - Ψ 0 * ((Φ 0)ᵀ * Ψ 0)⁻¹ * (Φ 0)ᵀ) *
            Matrix.vecMulVec ((C i)ᵀ *ᵥ nitromResidual (Φ 0) (Ψ 0) h y (zHat 0) (times i))
              (zHat 0 (times i)) * ((Φ 0)ᵀ * Ψ 0)⁻¹)ᵀ * dΦ).trace) +
        (2 * ((Matrix.vecMulVec (petrovGalerkinDecoder (Φ 0) (Ψ 0) *ᵥ zHat 0 (times i))
            ((petrovGalerkinDecoder (Φ 0) (Ψ 0))ᵀ *ᵥ
              ((C i)ᵀ *ᵥ nitromResidual (Φ 0) (Ψ 0) h y (zHat 0) (times i))))ᵀ * dΨ).trace -
          dotProduct (lam i t₀) (dΨᵀ *ᵥ x₀)) -
        ∫ t in t₀..times i, dotProduct (lam i t)
          (dAr *ᵥ zHat 0 t + quadTensorContract dHr (zHat 0 t) + dBr *ᵥ u t))) 0 := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    obtain ⟨hlam_term, hlam_ode⟩ := isAdjointROMTrajectory_iff.mp (hlam i)
    have hδz0 : δz t₀ = dΨᵀ *ᵥ x₀ := by
      have hinit_eq : (fun s ↦ zHat s t₀) = fun s ↦ (Ψ s)ᵀ *ᵥ x₀ :=
        funext fun s ↦ ((isNiTROMTrajectory_def _ _ _ _ _ _ _).mp (hz s i)).1
      have hΨx : HasDerivAt (fun s ↦ (Ψ s)ᵀ *ᵥ x₀) (dΨᵀ *ᵥ x₀) 0 :=
        hasDerivAt_pi.mpr fun a ↦ (HasDerivAt.fun_sum fun k _ ↦
          ((matrixEntryCLM k a).hasFDerivAt.comp_hasDerivAt 0 hΨ).mul_const (x₀ k)).congr_deriv rfl
      exact (hδz i t₀ ⟨le_rfl, htimes i⟩).unique (hinit_eq ▸ hΨx)
    have hvar : ∀ t ∈ Set.Icc t₀ (times i), δzDot t =
        quadReducedDriftJacobian (Ar 0) (Hr 0) (zHat 0 t) *ᵥ δz t + dAr *ᵥ zHat 0 t +
          dBr *ᵥ u t + quadTensorContract dHr (zHat 0 t) := fun t ht ↦ by
      have hode_eq : (fun s ↦ zHatDot s t) =
          fun s ↦ quadReducedDrift (Ar s) (Hr s) (Br s) (zHat s t) (u t) :=
        funext fun s ↦ (hzDot s i t ht).unique
          (((isNiTROMTrajectory_def _ _ _ _ _ _ _).mp (hz s i)).2 t ht)
      exact (hδzDot i t ht).unique (hode_eq ▸
        hasDerivAt_quadReducedDrift_curve (u t) hAr hHr hBr (hδz i t ht))
    have hdec := hasDerivAt_decoded_curve hΦ hΨ (hδz i (times i) ⟨htimes i, le_rfl⟩) hM
    have hhx := ((hh i).comp_hasDerivAt 0 hdec).congr_deriv rfl
    have hres : HasDerivAt
        (fun s ↦ y (times i) - h (petrovGalerkinDecoder (Φ s) (Ψ s) *ᵥ zHat s (times i)))
        (-(C i *ᵥ ((dΦ * ((Ψ 0)ᵀ * Φ 0)⁻¹ -
            Φ 0 * ((Ψ 0)ᵀ * Φ 0)⁻¹ * (Ψ 0)ᵀ * dΦ * ((Ψ 0)ᵀ * Φ 0)⁻¹) *ᵥ zHat 0 (times i) +
          (-(petrovGalerkinDecoder (Φ 0) (Ψ 0) * dΨᵀ * petrovGalerkinDecoder (Φ 0) (Ψ 0))) *ᵥ
            zHat 0 (times i) +
          petrovGalerkinDecoder (Φ 0) (Ψ 0) *ᵥ δz (times i)))) 0 :=
      ((hasDerivAt_const 0 (y (times i))).fun_sub hhx).congr_deriv (zero_sub _)
    have hcoord := hasDerivAt_pi.mp hres
    refine (HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
      (hcoord k).mul (hcoord k)).congr_deriv ?_
    have hlhs_raw : (∑ k : p, ((-(C i *ᵥ ((dΦ * ((Ψ 0)ᵀ * Φ 0)⁻¹ -
          Φ 0 * ((Ψ 0)ᵀ * Φ 0)⁻¹ * (Ψ 0)ᵀ * dΦ * ((Ψ 0)ᵀ * Φ 0)⁻¹) *ᵥ zHat 0 (times i) +
        (-(petrovGalerkinDecoder (Φ 0) (Ψ 0) * dΨᵀ * petrovGalerkinDecoder (Φ 0) (Ψ 0))) *ᵥ
          zHat 0 (times i) +
        petrovGalerkinDecoder (Φ 0) (Ψ 0) *ᵥ δz (times i)))) k *
          (y (times i) - h (petrovGalerkinDecoder (Φ 0) (Ψ 0) *ᵥ zHat 0 (times i))) k +
        (y (times i) - h (petrovGalerkinDecoder (Φ 0) (Ψ 0) *ᵥ zHat 0 (times i))) k *
          (-(C i *ᵥ ((dΦ * ((Ψ 0)ᵀ * Φ 0)⁻¹ -
            Φ 0 * ((Ψ 0)ᵀ * Φ 0)⁻¹ * (Ψ 0)ᵀ * dΦ * ((Ψ 0)ᵀ * Φ 0)⁻¹) *ᵥ zHat 0 (times i) +
          (-(petrovGalerkinDecoder (Φ 0) (Ψ 0) * dΨᵀ * petrovGalerkinDecoder (Φ 0) (Ψ 0))) *ᵥ
            zHat 0 (times i) +
          petrovGalerkinDecoder (Φ 0) (Ψ 0) *ᵥ δz (times i)))) k)) =
        -2 * dotProduct (nitromResidual (Φ 0) (Ψ 0) h y (zHat 0) (times i))
          (C i *ᵥ ((dΦ * ((Ψ 0)ᵀ * Φ 0)⁻¹ -
              Φ 0 * ((Ψ 0)ᵀ * Φ 0)⁻¹ * (Ψ 0)ᵀ * dΦ * ((Ψ 0)ᵀ * Φ 0)⁻¹) *ᵥ zHat 0 (times i) +
            (-(petrovGalerkinDecoder (Φ 0) (Ψ 0) * dΨᵀ * petrovGalerkinDecoder (Φ 0) (Ψ 0))) *ᵥ
              zHat 0 (times i) +
            petrovGalerkinDecoder (Φ 0) (Ψ 0) *ᵥ δz (times i))) := by
      rw [nitromResidual_apply, nitromOutput_apply]
      simp only [dotProduct, Pi.neg_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hlhs_raw, Matrix.mulVec_add, Matrix.mulVec_add, dotProduct_add, dotProduct_add]
    have hterm_phi : -2 * dotProduct (nitromResidual (Φ 0) (Ψ 0) h y (zHat 0) (times i))
        (C i *ᵥ ((dΦ * ((Ψ 0)ᵀ * Φ 0)⁻¹ -
          Φ 0 * ((Ψ 0)ᵀ * Φ 0)⁻¹ * (Ψ 0)ᵀ * dΦ * ((Ψ 0)ᵀ * Φ 0)⁻¹) *ᵥ zHat 0 (times i))) =
        -2 * ((((1 - Ψ 0 * ((Φ 0)ᵀ * Ψ 0)⁻¹ * (Φ 0)ᵀ) *
          Matrix.vecMulVec ((C i)ᵀ *ᵥ nitromResidual (Φ 0) (Ψ 0) h y (zHat 0) (times i))
            (zHat 0 (times i)) * ((Φ 0)ᵀ * Ψ 0)⁻¹)ᵀ * dΦ).trace) := by
      rw [← hinvT, mul_vecMulVec_mul_transpose, trace_transpose_vecMulVec_mul,
        dotProduct_mulVec_eq_transpose (C i)]
      have hsub : (dΦ * ((Ψ 0)ᵀ * Φ 0)⁻¹ -
          Φ 0 * ((Ψ 0)ᵀ * Φ 0)⁻¹ * (Ψ 0)ᵀ * dΦ * ((Ψ 0)ᵀ * Φ 0)⁻¹) *ᵥ zHat 0 (times i) =
          (1 - Φ 0 * ((Ψ 0)ᵀ * Φ 0)⁻¹ * (Ψ 0)ᵀ) *ᵥ
            (dΦ *ᵥ (((Ψ 0)ᵀ * Φ 0)⁻¹ *ᵥ zHat 0 (times i))) := by
        simp only [Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      have hprojT : (1 - Φ 0 * ((Ψ 0)ᵀ * Φ 0)⁻¹ * (Ψ 0)ᵀ)ᵀ =
          1 - Ψ 0 * ((Φ 0)ᵀ * Ψ 0)⁻¹ * (Φ 0)ᵀ := by
        rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, hinvT, Matrix.mul_assoc]
      rw [hsub, dotProduct_mulVec_eq_transpose (1 - Φ 0 * ((Ψ 0)ᵀ * Φ 0)⁻¹ * (Ψ 0)ᵀ), hprojT,
        hinvT]
    have hterm_psi : -2 * dotProduct (nitromResidual (Φ 0) (Ψ 0) h y (zHat 0) (times i))
        (C i *ᵥ ((-(petrovGalerkinDecoder (Φ 0) (Ψ 0) * dΨᵀ *
          petrovGalerkinDecoder (Φ 0) (Ψ 0))) *ᵥ zHat 0 (times i))) =
        2 * ((Matrix.vecMulVec (petrovGalerkinDecoder (Φ 0) (Ψ 0) *ᵥ zHat 0 (times i))
          ((petrovGalerkinDecoder (Φ 0) (Ψ 0))ᵀ *ᵥ
            ((C i)ᵀ *ᵥ nitromResidual (Φ 0) (Ψ 0) h y (zHat 0) (times i))))ᵀ * dΨ).trace := by
      rw [trace_transpose_vecMulVec_mul, Matrix.neg_mulVec, Matrix.mulVec_neg, dotProduct_neg,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec_eq_transpose (C i),
        dotProduct_mulVec_eq_transpose (petrovGalerkinDecoder (Φ 0) (Ψ 0)),
        dotProduct_mulVec_eq_transpose dΨᵀ, Matrix.transpose_transpose,
        dotProduct_comm (dΨ *ᵥ _)]; ring
    have hterm_z : -2 * dotProduct (nitromResidual (Φ 0) (Ψ 0) h y (zHat 0) (times i))
        (C i *ᵥ (petrovGalerkinDecoder (Φ 0) (Ψ 0) *ᵥ δz (times i))) =
        -dotProduct (lam i (times i)) (δz (times i)) := by
      rw [hlam_term, smul_dotProduct, smul_eq_mul, dotProduct_mulVec_eq_transpose (C i),
        petrovGalerkinDecoder_def, ← Matrix.mulVec_mulVec, dotProduct_mulVec_eq_transpose (Φ 0),
        dotProduct_mulVec_eq_transpose ((Ψ 0)ᵀ * Φ 0)⁻¹, hinvT]; ring
    have huIcc := Set.uIcc_of_le (htimes i)
    have hz0_c : ContinuousOn (zHat 0) (Set.Icc t₀ (times i)) :=
      fun t ht ↦ (hzDot 0 i t ht).continuousAt.continuousWithinAt
    have hlam_c : ContinuousOn (lam i) (Set.Icc t₀ (times i)) :=
      fun t ht ↦ (hlam_ode t ht).continuousAt.continuousWithinAt
    have hδz_c : ContinuousOn δz (Set.Icc t₀ (times i)) :=
      fun t ht ↦ (hδz_time i t ht).continuousAt.continuousWithinAt
    let lamDot : ℝ → r → ℝ :=
      fun t ↦ -((quadReducedDriftJacobian (Ar 0) (Hr 0) (zHat 0 t))ᵀ *ᵥ lam i t)
    have hlamInt (a : r) :
        IntervalIntegrable (fun t ↦ lamDot t a) MeasureTheory.volume t₀ (times i) := by
      refine ContinuousOn.intervalIntegrable ?_; rw [huIcc]
      have hc : ContinuousOn (fun t ↦ (quadReducedDriftJacobian (Ar 0) (Hr 0) (zHat 0 t))ᵀ *ᵥ
          lam i t) (Set.Icc t₀ (times i)) := by
        refine continuousOn_pi.mpr fun j ↦ ?_
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          quadReducedDriftJacobian_apply]
        exact continuousOn_finsetSum Finset.univ fun c _ ↦
          (continuousOn_const.add (continuousOn_finsetSum Finset.univ fun b _ ↦
            continuousOn_const.mul ((continuous_apply b).comp_continuousOn hz0_c))).mul
            ((continuous_apply c).comp_continuousOn hlam_c)
      exact ((continuous_apply a).comp_continuousOn hc).neg
    have hδzInt (a : r) :
        IntervalIntegrable (fun t ↦ δzDot t a) MeasureTheory.volume t₀ (times i) := by
      refine ContinuousOn.intervalIntegrable ?_; rw [huIcc]
      have hrhs_c := (continuousOn_jacobian_mulVec (Ar 0) (Hr 0) hz0_c hδz_c).add
        (continuousOn_drift_pert dAr dHr dBr hz0_c (hu i))
      refine ContinuousOn.congr ((continuous_apply a).comp_continuousOn hrhs_c) fun t ht ↦ ?_
      rw [hvar t ht]; simp only [Function.comp_apply, Pi.add_apply]; ring
    have hibp := integral_dotProduct_deriv_add_init_eq (htimes i) hlam_ode (hδz_time i)
      hlamInt hδzInt
    have hint_J : IntervalIntegrable
        (fun t ↦ dotProduct (lam i t) (quadReducedDriftJacobian (Ar 0) (Hr 0) (zHat 0 t) *ᵥ δz t))
        MeasureTheory.volume t₀ (times i) := by
      refine ContinuousOn.intervalIntegrable ?_; rw [huIcc]
      exact continuousOn_dotProduct hlam_c (continuousOn_jacobian_mulVec (Ar 0) (Hr 0) hz0_c hδz_c)
    have hint_rem : IntervalIntegrable (fun t ↦ dotProduct (lam i t)
        (dAr *ᵥ zHat 0 t + quadTensorContract dHr (zHat 0 t) + dBr *ᵥ u t))
        MeasureTheory.volume t₀ (times i) := by
      refine ContinuousOn.intervalIntegrable ?_; rw [huIcc]
      exact continuousOn_dotProduct hlam_c (continuousOn_drift_pert dAr dHr dBr hz0_c (hu i))
    have hsplit_δz : (∫ t in t₀..times i, dotProduct (lam i t) (δzDot t)) =
        (∫ t in t₀..times i,
          dotProduct (lam i t) (quadReducedDriftJacobian (Ar 0) (Hr 0) (zHat 0 t) *ᵥ δz t)) +
        ∫ t in t₀..times i, dotProduct (lam i t)
          (dAr *ᵥ zHat 0 t + quadTensorContract dHr (zHat 0 t) + dBr *ᵥ u t) := by
      refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans
        (intervalIntegral.integral_add hint_J hint_rem)
      rw [huIcc] at ht; rw [hvar t ht, ← dotProduct_add]; congr 1; abel
    have hlamDot_eq : (∫ t in t₀..times i, dotProduct (lamDot t) (δz t)) =
        -∫ t in t₀..times i,
          dotProduct (lam i t) (quadReducedDriftJacobian (Ar 0) (Hr 0) (zHat 0 t) *ᵥ δz t) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun t _ ↦ by
        simp only [lamDot, neg_dotProduct, dotProduct_mulVec_eq_transpose]
    rw [mul_add, mul_add, hterm_phi, hterm_psi, hterm_z, hδz0] at *
    linarith only [hibp, hsplit_δz, hlamDot_eq]
  refine hcost_sum.congr_deriv ?_
  have hz0_u (i : Fin N) : ContinuousOn (zHat 0) (Set.uIcc t₀ (times i)) := by
    rw [Set.uIcc_of_le (htimes i)]
    exact fun t ht ↦ (hzDot 0 i t ht).continuousAt.continuousWithinAt
  have hlam_u (i : Fin N) : ContinuousOn (lam i) (Set.uIcc t₀ (times i)) := by
    rw [Set.uIcc_of_le (htimes i)]
    exact fun t ht ↦
      ((isAdjointROMTrajectory_iff.mp (hlam i)).2 t ht).continuousAt.continuousWithinAt
  have hu_u (i : Fin N) : ContinuousOn u (Set.uIcc t₀ (times i)) := by
    rw [Set.uIcc_of_le (htimes i)]; exact hu i
  have hlamzInt (i : Fin N) (a b : r) :
      IntervalIntegrable (fun t ↦ lam i t a * zHat 0 t b) MeasureTheory.volume t₀ (times i) :=
    ContinuousOn.intervalIntegrable (((continuous_apply a).comp_continuousOn (hlam_u i)).mul
      ((continuous_apply b).comp_continuousOn (hz0_u i)))
  have hlamzzInt (i : Fin N) (a b c : r) : IntervalIntegrable
      (fun t ↦ lam i t a * zHat 0 t b * zHat 0 t c) MeasureTheory.volume t₀ (times i) :=
    ContinuousOn.intervalIntegrable ((((continuous_apply a).comp_continuousOn (hlam_u i)).mul
      ((continuous_apply b).comp_continuousOn (hz0_u i))).mul
      ((continuous_apply c).comp_continuousOn (hz0_u i)))
  have hlamuInt (i : Fin N) (a : r) (b : m) :
      IntervalIntegrable (fun t ↦ lam i t a * u t b) MeasureTheory.volume t₀ (times i) :=
    ContinuousOn.intervalIntegrable (((continuous_apply a).comp_continuousOn (hlam_u i)).mul
      ((continuous_apply b).comp_continuousOn (hu_u i)))
  have hphi_trace :
      ((nitromGradPhi (Φ 0) (Ψ 0) h y (zHat 0) times C)ᵀ * dΦ).trace =
        ∑ i : Fin N, -2 * (((1 - Ψ 0 * ((Φ 0)ᵀ * Ψ 0)⁻¹ * (Φ 0)ᵀ) *
          Matrix.vecMulVec ((C i)ᵀ *ᵥ nitromResidual (Φ 0) (Ψ 0) h y (zHat 0) (times i))
            (zHat 0 (times i)) * ((Φ 0)ᵀ * Ψ 0)⁻¹)ᵀ * dΦ).trace := by
    rw [nitromGradPhi_def, Matrix.transpose_neg, Matrix.transpose_smul, Matrix.neg_mul,
      Matrix.smul_mul, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul, Matrix.transpose_sum,
      Matrix.sum_mul, Matrix.trace_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpsi_trace :
      ((nitromGradPsi (Φ 0) (Ψ 0) h y x₀ (zHat 0) times C lam t₀)ᵀ * dΨ).trace =
        ∑ i : Fin N, (2 * ((Matrix.vecMulVec (petrovGalerkinDecoder (Φ 0) (Ψ 0) *ᵥ
            zHat 0 (times i)) ((petrovGalerkinDecoder (Φ 0) (Ψ 0))ᵀ *ᵥ
              ((C i)ᵀ *ᵥ nitromResidual (Φ 0) (Ψ 0) h y (zHat 0) (times i))))ᵀ * dΨ).trace -
          dotProduct (lam i t₀) (dΨᵀ *ᵥ x₀)) := by
    rw [nitromGradPsi_def, Matrix.transpose_sum, Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.transpose_smul,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, trace_transpose_vecMulVec_mul x₀,
      dotProduct_mulVec_eq_transpose dΨ, dotProduct_comm]
  have hint_split (i : Fin N) : (∫ t in t₀..times i, dotProduct (lam i t)
      (dAr *ᵥ zHat 0 t + quadTensorContract dHr (zHat 0 t) + dBr *ᵥ u t)) =
      ((∫ t in t₀..times i, dotProduct (lam i t) (dAr *ᵥ zHat 0 t)) +
        ∫ t in t₀..times i, dotProduct (lam i t) (quadTensorContract dHr (zHat 0 t))) +
        ∫ t in t₀..times i, dotProduct (lam i t) (dBr *ᵥ u t) := by
    have hiA : IntervalIntegrable (fun t ↦ dotProduct (lam i t) (dAr *ᵥ zHat 0 t))
        MeasureTheory.volume t₀ (times i) :=
      ContinuousOn.intervalIntegrable (continuousOn_dotProduct (hlam_u i)
        (dAr.mulVecLin.toContinuousLinearMap.continuous.comp_continuousOn (hz0_u i)))
    have hiH : IntervalIntegrable (fun t ↦ dotProduct (lam i t) (quadTensorContract dHr (zHat 0 t)))
        MeasureTheory.volume t₀ (times i) :=
      ContinuousOn.intervalIntegrable (continuousOn_dotProduct (hlam_u i)
        (continuousOn_quadTensorContract dHr (hz0_u i)))
    have hiB : IntervalIntegrable (fun t ↦ dotProduct (lam i t) (dBr *ᵥ u t))
        MeasureTheory.volume t₀ (times i) :=
      ContinuousOn.intervalIntegrable (continuousOn_dotProduct (hlam_u i)
        (dBr.mulVecLin.toContinuousLinearMap.continuous.comp_continuousOn (hu_u i)))
    refine (intervalIntegral.integral_congr fun t _ ↦ by
        rw [dotProduct_add, dotProduct_add]).trans ?_
    rw [intervalIntegral.integral_add (hiA.add hiH) hiB, intervalIntegral.integral_add hiA hiH]
  rw [hphi_trace, hpsi_trace, trace_nitromGradAr_mul hlamzInt dAr,
    tensor3InnerCLM_nitromGradHr hlamzzInt dHr, trace_nitromGradBr_mul hlamuInt dBr]
  simp only [hint_split, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

end TotalSensitivity

/-! ### 2. Riemannian Gradients, Retraction Sensitivity, and Product Manifold Domains -/

section RiemannianGradientAndManifoldDomains
open Matrix

/-- Because `petrovGalerkinDecoder Φ Ψ` is right `GL_r`-invariant in `Φ`, `nitromGradPhi` already
lies in `grassmannHorizontalSubspace Φ` ($\Phi^{\mathsf{T}} \nabla_\Phi L = 0$). -/
theorem nitromGradPhi_mem_grassmannHorizontalSubspace {n r p : Type*} [Fintype n] [Fintype r]
    [Fintype p] [DecidableEq n] [DecidableEq r] {Φ Ψ : Matrix n r ℝ} (hM : IsUnit (Ψᵀ * Φ))
    (h : (n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ) (zHat : ℝ → r → ℝ) {N : ℕ} (times : Fin N → ℝ)
    (C : Fin N → Matrix p n ℝ) :
    nitromGradPhi Φ Ψ h y zHat times C ∈ grassmannHorizontalSubspace Φ := by
  have hdet : IsUnit (Φᵀ * Ψ).det := by
    rw [show Φᵀ * Ψ = (Ψᵀ * Φ)ᵀ by rw [Matrix.transpose_mul, Matrix.transpose_transpose],
      Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hM
  have hzero : Φᵀ * (1 - Ψ * (Φᵀ * Ψ)⁻¹ * Φᵀ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul, sub_self]
  rw [mem_grassmannHorizontalSubspace_iff, nitromGradPhi_def, Matrix.mul_neg, Matrix.mul_smul,
    Matrix.mul_sum, Finset.sum_eq_zero fun i _ ↦ ?_, smul_zero, neg_zero]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hzero, Matrix.zero_mul, Matrix.zero_mul]

/-- Horizontal projection leaves `nitromGradPhi` unchanged when `IsUnit (Ψᵀ * Φ)`. -/
@[simp, grind =] theorem grassmannHorizontalProj_nitromGradPhi {n r p : Type*} [Fintype n]
    [Fintype r] [Fintype p] [DecidableEq n] [DecidableEq r] {Φ Ψ : Matrix n r ℝ}
    (hM : IsUnit (Ψᵀ * Φ)) (h : (n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ) (zHat : ℝ → r → ℝ)
    {N : ℕ} (times : Fin N → ℝ) (C : Fin N → Matrix p n ℝ) :
    grassmannHorizontalProj Φ (nitromGradPhi Φ Ψ h y zHat times C) =
      nitromGradPhi Φ Ψ h y zHat times C :=
  grassmannHorizontalProj_eq_self_of_mem
    (nitromGradPhi_mem_grassmannHorizontalSubspace hM h y zHat times C)

/-- Ambient-metric Riesz gradient $(\nabla_\Phi L)(\Phi^{\mathsf{T}} \Phi)$ wrt the non-orthogonal
Stiefel metric `grassmannAmbientMetric Φ` (`manuscript.tex`, `\eqref{eq:Phi_metric}`, line 892). -/
noncomputable def nitromRiemannianGradPhiAmbient {n r p : Type*} [Fintype n] [Fintype r]
    [Fintype p] [DecidableEq n] [DecidableEq r] (Φ Ψ : Matrix n r ℝ) (h : (n → ℝ) → (p → ℝ))
    (y : ℝ → p → ℝ) (zHat : ℝ → r → ℝ) {N : ℕ} (times : Fin N → ℝ) (C : Fin N → Matrix p n ℝ) :
    Matrix n r ℝ :=
  nitromGradPhi Φ Ψ h y zHat times C * (Φᵀ * Φ)
theorem nitromRiemannianGradPhiAmbient_def {n r p : Type*} [Fintype n] [Fintype r] [Fintype p]
    [DecidableEq n] [DecidableEq r] (Φ Ψ : Matrix n r ℝ) (h : (n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ)
    (zHat : ℝ → r → ℝ) {N : ℕ} (times : Fin N → ℝ) (C : Fin N → Matrix p n ℝ) :
    nitromRiemannianGradPhiAmbient Φ Ψ h y zHat times C =
      nitromGradPhi Φ Ψ h y zHat times C * (Φᵀ * Φ) := by rfl

/-- When `IsUnit (Ψᵀ * Φ)`, `nitromRiemannianGradPhiAmbient` lies in
`grassmannHorizontalSubspace Φ`. -/
theorem nitromRiemannianGradPhiAmbient_mem_grassmannHorizontalSubspace {n r p : Type*} [Fintype n]
    [Fintype r] [Fintype p] [DecidableEq n] [DecidableEq r] {Φ Ψ : Matrix n r ℝ}
    (hM : IsUnit (Ψᵀ * Φ)) (h : (n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ) (zHat : ℝ → r → ℝ)
    {N : ℕ} (times : Fin N → ℝ) (C : Fin N → Matrix p n ℝ) :
    nitromRiemannianGradPhiAmbient Φ Ψ h y zHat times C ∈ grassmannHorizontalSubspace Φ := by
  rw [mem_grassmannHorizontalSubspace_iff, nitromRiemannianGradPhiAmbient_def, ← Matrix.mul_assoc,
    mem_grassmannHorizontalSubspace_iff.mp
      (nitromGradPhi_mem_grassmannHorizontalSubspace hM h y zHat times C), Matrix.zero_mul]

/-- Riesz representation of `nitromRiemannianGradPhiAmbient` under `grassmannAmbientMetric Φ` at any
full-column-rank representative `Φ` (`manuscript.tex`, `\eqref{eq:Phi_metric}`, line 892). -/
theorem grassmannAmbientMetric_nitromRiemannianGradPhiAmbient {n r p : Type*} [Fintype n]
    [Fintype r] [Fintype p] [DecidableEq n] [DecidableEq r] {Φ : Matrix n r ℝ}
    (hΦ : LinearIndependent ℝ Φᵀ) (Ψ : Matrix n r ℝ) (h : (n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ)
    (zHat : ℝ → r → ℝ) {N : ℕ} (times : Fin N → ℝ) (C : Fin N → Matrix p n ℝ)
    (ξ : Matrix n r ℝ) :
    grassmannAmbientMetric Φ (nitromRiemannianGradPhiAmbient Φ Ψ h y zHat times C) ξ =
      ((nitromGradPhi Φ Ψ h y zHat times C)ᵀ * ξ).trace := by
  have hdet : IsUnit (Φᵀ * Φ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_transpose_mul_self hΦ).isUnit
  rw [grassmannAmbientMetric_def, nitromRiemannianGradPhiAmbient_def, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- When `Φ ∈ Matrix.stiefelMatrixSet n r` ($\Phi^{\mathsf{T}} \Phi = I_r$),
`nitromRiemannianGradPhiAmbient` reduces directly to `nitromGradPhi` (line 892). -/
@[simp, grind =] theorem nitromRiemannianGradPhiAmbient_of_mem_stiefelMatrixSet {n r p : Type*}
    [Fintype n] [Fintype r] [Fintype p] [DecidableEq n] [DecidableEq r] {Φ : Matrix n r ℝ}
    (hΦ : Φ ∈ Matrix.stiefelMatrixSet n r) (Ψ : Matrix n r ℝ) (h : (n → ℝ) → (p → ℝ))
    (y : ℝ → p → ℝ) (zHat : ℝ → r → ℝ) {N : ℕ} (times : Fin N → ℝ) (C : Fin N → Matrix p n ℝ) :
    nitromRiemannianGradPhiAmbient Φ Ψ h y zHat times C =
      nitromGradPhi Φ Ψ h y zHat times C := by
  rw [nitromRiemannianGradPhiAmbient_def,
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hΦ), Matrix.mul_one]

/-- First-order constrained cost sensitivity along thin-QR manifold retractions
`s ↦ stiefelQRRetraction Φ (s • ξ)` (`ξ ∈ grassmannHorizontalSubspace Φ`) and
`s ↦ stiefelQRRetraction Ψ (s • η)` (`η ∈ Matrix.stiefelTangentSubspace Ψ`), expressed via the
product Riemannian inner product on $\mathcal{G}_{n,r} \times S_{n,r} \times \mathbb{R}^{r\times r}
\times \mathbb{R}^{r\times r\times r} \times \mathbb{R}^{r\times m}$. -/
theorem hasDerivAt_retraction_constrained_nitromCost {n r : ℕ} {m p : Type*} [Fintype m]
    [Fintype p] {Φ Ψ ξ η : Matrix (Fin n) (Fin r) ℝ} (Ar dAr : Matrix (Fin r) (Fin r) ℝ)
    (Hr dHr : Fin r → Fin r → Fin r → ℝ) (Br dBr : Matrix (Fin r) m ℝ) {N : ℕ}
    (C : Fin N → Matrix p (Fin n) ℝ) (h : (Fin n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ)
    (u : ℝ → m → ℝ) (x₀ : Fin n → ℝ) (zHat zHatDot : ℝ → ℝ → Fin r → ℝ)
    (δz δzDot : ℝ → Fin r → ℝ) (times : Fin N → ℝ) (lam : Fin N → ℝ → Fin r → ℝ) (t₀ : ℝ)
    (hΦ : Φ ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r))
    (hΨ : Ψ ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r))
    (hξ : ξ ∈ grassmannHorizontalSubspace Φ) (hη : η ∈ Matrix.stiefelTangentSubspace Ψ)
    (hM : IsUnit (Ψᵀ * Φ)) (htimes : ∀ i : Fin N, t₀ ≤ times i)
    (hh : ∀ i : Fin N, HasFDerivAt h (C i).mulVecLin.toContinuousLinearMap
      (petrovGalerkinDecoder Φ Ψ *ᵥ zHat 0 (times i)))
    (hu : ∀ i : Fin N, ContinuousOn u (Set.Icc t₀ (times i)))
    (hz : ∀ s : ℝ, ∀ i : Fin N,
      IsNiTROMTrajectory (stiefelQRRetraction Ψ (s • η))
        (quadReducedDrift (Ar + s • dAr) (Hr + s • dHr) (Br + s • dBr))
        (zHat s) u x₀ t₀ (times i))
    (hzDot : ∀ s : ℝ, ∀ i : Fin N, ∀ t ∈ Set.Icc t₀ (times i), HasDerivAt (zHat s) (zHatDot s t) t)
    (hδz : ∀ i : Fin N, ∀ t ∈ Set.Icc t₀ (times i), HasDerivAt (fun s ↦ zHat s t) (δz t) 0)
    (hδzDot : ∀ i : Fin N, ∀ t ∈ Set.Icc t₀ (times i),
      HasDerivAt (fun s ↦ zHatDot s t) (δzDot t) 0)
    (hδz_time : ∀ i : Fin N, ∀ t ∈ Set.Icc t₀ (times i), HasDerivAt δz (δzDot t) t)
    (hlam : ∀ i : Fin N,
      IsAdjointROMTrajectory Φ Ψ Ar Hr (C i) h y (zHat 0) (lam i) t₀ (times i)) :
    HasDerivAt
      (fun s : ℝ ↦ nitromCost (stiefelQRRetraction Φ (s • ξ)) (stiefelQRRetraction Ψ (s • η))
        h y (zHat s) times)
      (grassmannAmbientMetric Φ (nitromGradPhi Φ Ψ h y (zHat 0) times C) ξ +
        stiefelMetric (Matrix.stiefelTangentProj Ψ
          (nitromGradPsi Φ Ψ h y x₀ (zHat 0) times C lam t₀)) η +
        stiefelMetric (nitromGradAr (zHat 0) times lam t₀) dAr +
        tensor3InnerCLM (nitromGradHr (zHat 0) times lam t₀) dHr +
        stiefelMetric (nitromGradBr u times lam t₀) dBr) 0 := by
  have hΦ0 : stiefelQRRetraction Φ ((0 : ℝ) • ξ) = Φ := by simp [hΦ]
  have hΨ0 : stiefelQRRetraction Ψ ((0 : ℝ) • η) = Ψ := by simp [hΨ]
  have hAr_d : HasDerivAt (fun s : ℝ ↦ Ar + s • dAr) dAr 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const dAr).const_add Ar).congr_deriv (by simp)
  have hHr_d : HasDerivAt (fun s : ℝ ↦ Hr + s • dHr) dHr 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const dHr).const_add Hr).congr_deriv (by simp)
  have hBr_d : HasDerivAt (fun s : ℝ ↦ Br + s • dBr) dBr 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const dBr).const_add Br).congr_deriv (by simp)
  have hM0 : IsUnit ((stiefelQRRetraction Ψ ((0 : ℝ) • η))ᵀ *
      stiefelQRRetraction Φ ((0 : ℝ) • ξ)) := by rwa [hΦ0, hΨ0]
  have hh0 : ∀ i : Fin N, HasFDerivAt h (C i).mulVecLin.toContinuousLinearMap
      (petrovGalerkinDecoder (stiefelQRRetraction Φ ((0 : ℝ) • ξ))
        (stiefelQRRetraction Ψ ((0 : ℝ) • η)) *ᵥ zHat 0 (times i)) := by
    rwa [hΦ0, hΨ0]
  have hlam0 : ∀ i : Fin N, IsAdjointROMTrajectory
      (stiefelQRRetraction Φ ((0 : ℝ) • ξ)) (stiefelQRRetraction Ψ ((0 : ℝ) • η))
      (Ar + (0 : ℝ) • dAr) (Hr + (0 : ℝ) • dHr) (C i) h y (zHat 0) (lam i) t₀ (times i) := by
    rw [hΦ0, hΨ0, zero_smul, zero_smul, add_zero, add_zero]; exact hlam
  have hraw := hasDerivAt_constrained_nitromCost C h y u x₀ zHat zHatDot δz δzDot times lam t₀
    (hasDerivAt_stiefelQRRetraction_of_mem_grassmannHorizontalSubspace hΦ hξ)
    (hasDerivAt_stiefelQRRetraction hΨ hη) hAr_d hHr_d hBr_d hM0 htimes hh0 hu hz hzDot hδz
    hδzDot hδz_time hlam0
  refine hraw.congr_deriv ?_
  rw [hΦ0, hΨ0, grassmannAmbientMetric_of_mem_stiefelMatrixSet hΦ,
    stiefelMetric_stiefelTangentProj_left _ hη]
  simp only [stiefelMetric_def]

/-- Sampled output cost evaluated directly at a point `q : NiTROMManifold n r m`. -/
noncomputable def niTROMManifoldCost {n r m : ℕ} {p : Type*} [Fintype p]
    (q : NiTROMManifold n r m) (h : (Fin n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ)
    (zHat : ℝ → Fin r → ℝ) {N : ℕ} (times : Fin N → ℝ) : ℝ :=
  grassmannNitromCost q.1 q.2.1.1 h y zHat times
theorem niTROMManifoldCost_def {n r m : ℕ} {p : Type*} [Fintype p]
    (q : NiTROMManifold n r m) (h : (Fin n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ)
    (zHat : ℝ → Fin r → ℝ) {N : ℕ} (times : Fin N → ℝ) :
    niTROMManifoldCost q h y zHat times = grassmannNitromCost q.1 q.2.1.1 h y zHat times := by rfl

/-- Lifting `niTROMManifoldCost` along a full-rank representative `Φ` recovers `nitromCost`. -/
@[simp, grind =] theorem niTROMManifoldCost_mk {n r m : ℕ} {p : Type*} [Fintype p]
    {Φ : Matrix (Fin n) (Fin r) ℝ} (hΦ : LinearIndependent ℝ Φᵀ)
    (Ψ : Matrix.stiefelMatrixSet (Fin n) (Fin r)) (Ar : Matrix (Fin r) (Fin r) ℝ)
    (Hr : Fin r → Fin r → Fin r → ℝ) (Br : Matrix (Fin r) (Fin m) ℝ)
    (h : (Fin n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ) (zHat : ℝ → Fin r → ℝ)
    {N : ℕ} (times : Fin N → ℝ) :
    niTROMManifoldCost (⟨TauCeti.finiteGrassmannian.frameSpan ⟨Φᵀ, hΦ⟩, Ψ, Ar, Hr, Br⟩ :
        NiTROMManifold n r m) h y zHat times =
      nitromCost Φ Ψ.1 h y zHat times :=
  grassmannNitromCost_frameSpan Φ Ψ.1 hΦ h y zHat times

/-- Bi-Grassmannian Petrov–Galerkin oblique projector evaluated on `TrOOPManifold n r`. -/
noncomputable def trOOPManifoldProj {n r : ℕ} (q : TrOOPManifold n r) :
    Matrix (Fin n) (Fin n) ℝ :=
  biGrassmannProj q.1 q.2
theorem trOOPManifoldProj_def {n r : ℕ} (q : TrOOPManifold n r) :
    trOOPManifoldProj q = biGrassmannProj q.1 q.2 := by rfl

/-- Lifting `trOOPManifoldProj` along full-rank representatives `(Φ, Ψ)` recovers
`petrovGalerkinProj Φ Ψ`. -/
@[simp, grind =] theorem trOOPManifoldProj_mk {n r : ℕ} {Φ Ψ : Matrix (Fin n) (Fin r) ℝ}
    (hΦ : LinearIndependent ℝ Φᵀ) (hΨ : LinearIndependent ℝ Ψᵀ) :
    trOOPManifoldProj (⟨TauCeti.finiteGrassmannian.frameSpan ⟨Φᵀ, hΦ⟩,
        TauCeti.finiteGrassmannian.frameSpan ⟨Ψᵀ, hΨ⟩⟩ : TrOOPManifold n r) =
      petrovGalerkinProj Φ Ψ :=
  biGrassmannProj_frameSpan Φ Ψ hΦ hΨ

/-- Unregularized Operator Inference cost evaluated on `OpInfManifold r m`. -/
def opInfManifoldCost {r m N : ℕ} (zSnap zDot : Fin N → Fin r → ℝ)
    (uSnap : Fin N → Fin m → ℝ) (q : OpInfManifold r m) : ℝ :=
  opInfCost zSnap zDot uSnap q.1 q.2.1 q.2.2
theorem opInfManifoldCost_def {r m N : ℕ} (zSnap zDot : Fin N → Fin r → ℝ)
    (uSnap : Fin N → Fin m → ℝ) (q : OpInfManifold r m) :
    opInfManifoldCost zSnap zDot uSnap q = opInfCost zSnap zDot uSnap q.1 q.2.1 q.2.2 := by rfl

/-- Global optimality of `opInfPinvParams` over `OpInfManifold r m`. -/
theorem opInfManifoldCost_pinv_le {r m N : ℕ} (zSnap zDot : Fin N → Fin r → ℝ)
    (uSnap : Fin N → Fin m → ℝ) (q : OpInfManifold r m) :
    opInfManifoldCost zSnap zDot uSnap (opInfPinvParams zSnap zDot uSnap) ≤
      opInfManifoldCost zSnap zDot uSnap q :=
  opInfCost_opInfPinvParams_le zSnap zDot uSnap q.1 q.2.1 q.2.2

end RiemannianGradientAndManifoldDomains
end Papers.arxiv_2401_01290
