module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Bonet, Théo Uscidda, Adam David,
   Pierre-Cyril Aubin-Frankowski, Anna Korba, "Mirror and Preconditioned Gradient Descent in
   Wasserstein Space", arXiv:2406.08938v2, https://arxiv.org/abs/2406.08938v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_08938.BregmanL2
public import Papers.arxiv_2406_08938.GaussianEntropy
public import TauCeti.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.Matrix.PosDef

/-!
# Preconditioned Forward–Backward and Relative Smoothness on Gaussians

Closed-form updates for the Preconditioned Forward–Backward (PFB) scheme on
$\mathcal{N}(m, \Sigma)$, linear Gaussian interpolations, relative smoothness of
$\mathcal{F} = \mathcal{V} + \mathcal{H}$ with respect to $\mathcal{H}$
(`prop:relative_smoothness_f_to_H`), and the 1D witness refuting the halved smoothness constant
in `appendix/proofs.tex`.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2406.08938».pfbForwardMap`, `Papers.«arxiv-2406.08938».pfbHalfMean`,
  `Papers.«arxiv-2406.08938».pfbHalfCov`, `Papers.«arxiv-2406.08938».pfbBackwardInverseMap`,
  `Papers.«arxiv-2406.08938».pfbBackwardNextCovComm`,
  `Papers.«arxiv-2406.08938».pfbForward_noncommuting_transpose_witness`.
* `Papers.«arxiv-2406.08938».affineInterpolant`, `Papers.«arxiv-2406.08938».gaussianInterpCov`,
  `Papers.«arxiv-2406.08938».prop_relative_smoothness_f_to_H`,
  `Papers.«arxiv-2406.08938».prop_relative_smoothness_f_to_H_nem`,
  `Papers.«arxiv-2406.08938».relative_smoothness_half_factor_counterexample`.

## Source correspondence

Read against `arXiv:2406.08938`:
* `appendix/proximal_gradient.tex` (L90–143, `eq:closed_form_pfb`).
* `main.tex` (L401–405), `appendix/applications.tex` (L106–163,
  `prop:relative_smoothness_f_to_H`), and `appendix/proofs.tex` (L459–493).

## Formalization notes

* **`appendix/proofs.tex` (L463, L476, L490, `prop:relative_smoothness_f_to_H`)**: An extraneous
  factor of `1 / 2` in $\frac{\mathrm{d}^2}{\mathrm{d}t^2}\mathcal{V}(\mu_t)$ yields smoothness
  constant $1 + \frac{1}{2}\lambda\sigma_{\max}(\Sigma^{-1})$ instead of the sharp
  $1 + \lambda\sigma_{\max}(\Sigma^{-1})$ (`prop_relative_smoothness_f_to_H`). A 1D NEM step
  refutes the halved constant (`relative_smoothness_half_factor_counterexample`).
* **`appendix/proximal_gradient.tex` (L110, L123, L138, `eq:closed_form_pfb`)**: Affine
  pushforward covariance of $x \mapsto A x + b$ on $\mathcal{N}(m, \Sigma)$ is $A \Sigma A^T$,
  not $A^T \Sigma A$; they coincide when $\Lambda$ commutes with $\Sigma$ (resp. $\Sigma_{k+1}$)
  and differ in general (`pfbForward_noncommuting_transpose_witness`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2406_08938

private lemma det_isUnit' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hA

private lemma transpose_eq_of_isHermitian' {ι : Type*} {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) : Aᵀ = A := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hA.eq]

private lemma isUnit_of_commute_inv' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : IsUnit A) (hAB : Commute A B) : Commute A⁻¹ B := by
  have hd := det_isUnit' hA
  calc A⁻¹ * B = A⁻¹ * (B * (A * A⁻¹)) := by rw [Matrix.mul_nonsing_inv A hd, mul_one]
    _ = A⁻¹ * (A * (B * A⁻¹)) := by rw [← Matrix.mul_assoc B A A⁻¹, hAB.symm.eq, Matrix.mul_assoc]
    _ = B * A⁻¹ := by rw [← Matrix.mul_assoc A⁻¹, Matrix.nonsing_inv_mul A hd, Matrix.one_mul]

private lemma posSemidef_trace_mul_nonneg' {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  classical
  have hconj : ((CFC.sqrt B)ᵀ * A * CFC.sqrt B).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hA.conjTranspose_mul_mul_same (CFC.sqrt B)
  have htr : (A * B).trace = ((CFC.sqrt B)ᵀ * A * CFC.sqrt B).trace := by
    conv_lhs => rw [← hB.sqrt_mul_transpose_sqrt]
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  exact htr ▸ hconj.trace_nonneg

private lemma real_inner_toEuclideanLin_left_right' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    ⟪A.toEuclideanLin x, B.toEuclideanLin x⟫_ℝ = ⟪x, (Aᵀ * B).toEuclideanLin x⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply]
  change (B *ᵥ x.ofLp) ⬝ᵥ (A *ᵥ x.ofLp) = ((Aᵀ * B) *ᵥ x.ofLp) ⬝ᵥ x.ofLp
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]

private lemma integral_inner_toEuclideanLin_left_right_zero' {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A B : Matrix ι ι ℝ) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosSemidef) :
    ∫ x : EuclideanSpace ℝ ι, ⟪A.toEuclideanLin x, B.toEuclideanLin x⟫_ℝ
        ∂(multivariateGaussian 0 S₀) = (Aᵀ * B * S₀).trace := by
  simp_rw [real_inner_toEuclideanLin_left_right']
  simpa only [sub_zero] using
    integral_inner_toEuclideanLin_sub_multivariateGaussian_same_mean 0 (Aᵀ * B) hS₀

/-! ### 4. Preconditioned Forward–Backward (PFB) on Gaussians -/

section PreconditionedForwardBackward

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Forward step `S_{k+1}(x) = x - τ • (Λ * S⁻¹) (x - m)` (`proximal_gradient.tex:104`). -/
def pfbForwardMap (τ : ℝ) (Λ S : Matrix ι ι ℝ) (m x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  x - τ • (Λ * S⁻¹).toEuclideanLin (x - m)

/-- Definitional formula for `pfbForwardMap`. -/
theorem pfbForwardMap_def (τ : ℝ) (Λ S : Matrix ι ι ℝ) (m : EuclideanSpace ℝ ι) :
    pfbForwardMap τ Λ S m = fun x ↦ x - τ • (Λ * S⁻¹).toEuclideanLin (x - m) := rfl

/-- Applied simplification rule for `pfbForwardMap`. -/
@[simp, grind =]
theorem pfbForwardMap_apply (τ : ℝ) (Λ S : Matrix ι ι ℝ) (m x : EuclideanSpace ℝ ι) :
    pfbForwardMap τ Λ S m x = x - τ • (Λ * S⁻¹).toEuclideanLin (x - m) := rfl

/-- Half-step mean `m_{k+1/2} = (1 - τ Λ S⁻¹) m_k + τ Λ S⁻¹ m` (`proximal_gradient.tex:109`). -/
def pfbHalfMean (τ : ℝ) (Λ S : Matrix ι ι ℝ) (m_k m : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  (1 - τ • (Λ * S⁻¹)).toEuclideanLin m_k + (τ • (Λ * S⁻¹)).toEuclideanLin m

/-- Definitional formula for `pfbHalfMean`. -/
theorem pfbHalfMean_def (τ : ℝ) (Λ S : Matrix ι ι ℝ) (m_k m : EuclideanSpace ℝ ι) :
    pfbHalfMean τ Λ S m_k m =
      (1 - τ • (Λ * S⁻¹)).toEuclideanLin m_k + (τ • (Λ * S⁻¹)).toEuclideanLin m := rfl

/-- Half-step covariance `(1 - τ Λ S⁻¹) * Sk * (1 - τ Λ S⁻¹)ᵀ` (`proximal_gradient.tex:110`). -/
def pfbHalfCov (τ : ℝ) (Λ S Sk : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 - τ • (Λ * S⁻¹)) * Sk * (1 - τ • (Λ * S⁻¹))ᵀ

/-- Definitional formula for `pfbHalfCov`. -/
theorem pfbHalfCov_def (τ : ℝ) (Λ S Sk : Matrix ι ι ℝ) :
    pfbHalfCov τ Λ S Sk = (1 - τ • (Λ * S⁻¹)) * Sk * (1 - τ • (Λ * S⁻¹))ᵀ := rfl

/-- Forward step pushes `N(m_k, Sk)` forward to `N(m_{k+1/2}, S_{k+1/2})`. -/
theorem pfbForward_map_multivariateGaussian (τ : ℝ) (Λ S : Matrix ι ι ℝ) {Sk : Matrix ι ι ℝ}
    (hSk : Sk.PosSemidef) (m_k m : EuclideanSpace ℝ ι) :
    (multivariateGaussian m_k Sk).map (pfbForwardMap τ Λ S m) =
      multivariateGaussian (pfbHalfMean τ Λ S m_k m) (pfbHalfCov τ Λ S Sk) := by
  have hfn : pfbForwardMap τ Λ S m = fun x ↦
      (1 - τ • (Λ * S⁻¹)).toEuclideanLin x + (τ • (Λ * S⁻¹)).toEuclideanLin m := by
    ext x i
    simp only [pfbForwardMap_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.toLpLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec]
    change x.ofLp i - τ * ((Λ * S⁻¹) *ᵥ (x.ofLp - m.ofLp)) i =
      x.ofLp i - ((τ • (Λ * S⁻¹)) *ᵥ x.ofLp) i + ((τ • (Λ * S⁻¹)) *ᵥ m.ofLp) i
    rw [Matrix.mulVec_sub, Matrix.smul_mulVec, Matrix.smul_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hfn, map_affine_multivariateGaussian m_k hSk (1 - τ • (Λ * S⁻¹))
      ((τ • (Λ * S⁻¹)).toEuclideanLin m), pfbHalfMean_def, pfbHalfCov_def]

/-- When `Λ` and `S` commute, `pfbHalfCov` equals `(1 - τ Λ S⁻¹)ᵀ Sk (1 - τ Λ S⁻¹)`. -/
theorem pfbHalfCov_eq_transpose_left_of_commute (τ : ℝ) {Λ S : Matrix ι ι ℝ} (Sk : Matrix ι ι ℝ)
    (hΛ : Λ.PosDef) (hS : S.PosDef) (hΛS : Commute Λ S) :
    pfbHalfCov τ Λ S Sk = (1 - τ • (Λ * S⁻¹))ᵀ * Sk * (1 - τ • (Λ * S⁻¹)) := by
  have hT : (1 - τ • (Λ * S⁻¹))ᵀ = 1 - τ • (Λ * S⁻¹) := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_mul,
      transpose_eq_of_isHermitian' hΛ.isHermitian, transpose_eq_of_isHermitian' hS.inv.isHermitian,
      (isUnit_of_commute_inv' hS.isUnit hΛS.symm).symm.eq]
  rw [pfbHalfCov_def, hT]

/-- Explicit `Fin 2` non-commuting SPD witness showing that `(1 - τ Λ S⁻¹) Sk (1 - τ Λ S⁻¹)ᵀ`
and `(1 - τ Λ S⁻¹)ᵀ Sk (1 - τ Λ S⁻¹)` differ in general, and that the forward step pushes
`multivariateGaussian 0 Sk` to the former rather than the latter
(`appendix/proximal_gradient.tex:110, 123, 138`). -/
theorem pfbForward_noncommuting_transpose_witness :
    let Λ : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 2]
    let Sk : Matrix (Fin 2) (Fin 2) ℝ := (1 : Matrix (Fin 2) (Fin 2) ℝ)
    Λ.PosDef ∧ S.PosDef ∧ Sk.PosDef ∧
      pfbHalfCov 1 Λ S Sk ≠ (1 - (1 : ℝ) • (Λ * S⁻¹))ᵀ * Sk * (1 - (1 : ℝ) • (Λ * S⁻¹)) ∧
      (multivariateGaussian 0 Sk).map (pfbForwardMap 1 Λ S 0) ≠
        multivariateGaussian 0 ((1 - (1 : ℝ) • (Λ * S⁻¹))ᵀ * Sk * (1 - (1 : ℝ) • (Λ * S⁻¹))) := by
  intro Λ S Sk
  have hΛ_pd : Λ.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, fun x hx ↦ ?_⟩
    have hx_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      exact hx (funext fun i ↦ by fin_cases i <;> tauto)
    simp only [star_trivial, Λ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsq : 2 * x 0 * x 0 + x 0 * x 1 + (x 0 * x 1 + 2 * x 1 * x 1) =
        (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by ring
    rcases hx_ne with h0 | h1
    · have hp : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
    · have hp : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]
  have hS_pd : S.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, fun x hx ↦ ?_⟩
    have hx_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      exact hx (funext fun i ↦ by fin_cases i <;> tauto)
    simp only [star_trivial, S, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases hx_ne with h0 | h1
    · have hp : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (x 1)]
    · have hp : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (x 0)]
  have hSk_pd : Sk.PosDef := Matrix.PosDef.one
  set B : Matrix (Fin 2) (Fin 2) ℝ := (1 - (1 : ℝ) • (Λ * S⁻¹))ᵀ * Sk * (1 - (1 : ℝ) • (Λ * S⁻¹))
  have hcov_ne00 : pfbHalfCov 1 Λ S Sk 0 0 ≠ B 0 0 := by
    intro h00
    have hSinv : S⁻¹ = !![1, 0; 0, (1 / 2 : ℝ)] := by
      apply Matrix.inv_eq_left_inv; ext i j
      fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply]
    simp only [pfbHalfCov_def, B, hSinv, Sk, Λ, one_smul, Matrix.mul_one,
      Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h00
    norm_num at h00
  have hcov_ne : pfbHalfCov 1 Λ S Sk ≠ B := fun h ↦ hcov_ne00 (congrFun (congrFun h 0) 0)
  refine ⟨hΛ_pd, hS_pd, hSk_pd, hcov_ne, fun hmeas ↦ hcov_ne00 ?_⟩
  rw [pfbForward_map_multivariateGaussian 1 Λ S hSk_pd.posSemidef 0 0,
    show pfbHalfMean 1 Λ S 0 0 = 0 by simp [pfbHalfMean_def]] at hmeas
  have hpsd1 : (pfbHalfCov 1 Λ S Sk).PosSemidef := by
    simpa only [pfbHalfCov_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hSk_pd.posSemidef.mul_mul_conjTranspose_same (1 - (1 : ℝ) • (Λ * S⁻¹))
  have hpsd2 : B.PosSemidef := by
    simpa only [B, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hSk_pd.posSemidef.conjTranspose_mul_mul_same (1 - (1 : ℝ) • (Λ * S⁻¹))
  let E00 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 0 1
  have hc1 := integral_inner_toEuclideanLin_left_right_zero' E00 1 hpsd1
  have hc2 := integral_inner_toEuclideanLin_left_right_zero' E00 1 hpsd2
  rw [hmeas, hc2] at hc1
  simpa [E00, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply] using hc1.symm

/-- Inverse backward PFB map `y ↦ y - τ • (Λ * Sk1⁻¹) (y - m_k1)`
(`proximal_gradient.tex:117`). -/
def pfbBackwardInverseMap (τ : ℝ) (Λ Sk1 : Matrix ι ι ℝ) (m_k1 y : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  y - τ • (Λ * Sk1⁻¹).toEuclideanLin (y - m_k1)

/-- Definitional formula for `pfbBackwardInverseMap`. -/
theorem pfbBackwardInverseMap_def (τ : ℝ) (Λ Sk1 : Matrix ι ι ℝ) (m_k1 : EuclideanSpace ℝ ι) :
    pfbBackwardInverseMap τ Λ Sk1 m_k1 =
      fun y ↦ y - τ • (Λ * Sk1⁻¹).toEuclideanLin (y - m_k1) := rfl

/-- Applied simplification rule for `pfbBackwardInverseMap`. -/
@[simp, grind =]
theorem pfbBackwardInverseMap_apply (τ : ℝ) (Λ Sk1 : Matrix ι ι ℝ) (m_k1 y : EuclideanSpace ℝ ι) :
    pfbBackwardInverseMap τ Λ Sk1 m_k1 y = y - τ • (Λ * Sk1⁻¹).toEuclideanLin (y - m_k1) := rfl

/-- First-order equivalence for the PFB backward step (`proximal_gradient.tex:115–118`). -/
theorem pfbBackward_first_order_iff (τ : ℝ) {Λ : Matrix ι ι ℝ} (hΛ : Λ.PosDef)
    (Sk1 : Matrix ι ι ℝ) (m_k1 x y : EuclideanSpace ℝ ι) :
    Λ⁻¹ *ᵥ y.ofLp - τ • (Sk1⁻¹ *ᵥ (y - m_k1).ofLp) = Λ⁻¹ *ᵥ x.ofLp ↔
      pfbBackwardInverseMap τ Λ Sk1 m_k1 y = x := by
  have hL := Matrix.mul_nonsing_inv Λ (det_isUnit' hΛ.isUnit)
  have hR := Matrix.nonsing_inv_mul Λ (det_isUnit' hΛ.isUnit)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hm := congrArg (Λ *ᵥ ·) h
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec (v := y.ofLp) Λ Λ⁻¹, hL,
      Matrix.one_mulVec, Matrix.mulVec_mulVec (v := x.ofLp) Λ Λ⁻¹, hL, Matrix.one_mulVec,
      Matrix.mulVec_mulVec (v := (y - m_k1).ofLp) Λ Sk1⁻¹] at hm
    exact WithLp.ofLp_injective _ hm
  · have hm := congrArg (fun z : EuclideanSpace ℝ ι ↦ Λ⁻¹ *ᵥ z.ofLp) h
    dsimp only at hm
    rwa [pfbBackwardInverseMap_apply, show (y - τ • (Λ * Sk1⁻¹).toEuclideanLin (y - m_k1)).ofLp =
        y.ofLp - τ • (Λ * Sk1⁻¹) *ᵥ (y - m_k1).ofLp from rfl,
      Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hR,
      Matrix.one_mul] at hm

/-- Inverse backward pushforward `N(m_{k+1}, Sk1) ↦ N(m_{k+1}, (1 - τ Λ Sk1⁻¹) Sk1 (...)ᵀ)`. -/
theorem pfbBackward_inverse_map_multivariateGaussian (τ : ℝ) (Λ : Matrix ι ι ℝ)
    {Sk1 : Matrix ι ι ℝ} (hSk1 : Sk1.PosSemidef) (m_k1 : EuclideanSpace ℝ ι) :
    (multivariateGaussian m_k1 Sk1).map (pfbBackwardInverseMap τ Λ Sk1 m_k1) =
      multivariateGaussian m_k1 ((1 - τ • (Λ * Sk1⁻¹)) * Sk1 * (1 - τ • (Λ * Sk1⁻¹))ᵀ) := by
  have hfn : pfbBackwardInverseMap τ Λ Sk1 m_k1 = fun y ↦
      (1 - τ • (Λ * Sk1⁻¹)).toEuclideanLin y + (τ • (Λ * Sk1⁻¹)).toEuclideanLin m_k1 := by
    ext y i
    simp only [pfbBackwardInverseMap_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Matrix.toLpLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec]
    change y.ofLp i - τ * ((Λ * Sk1⁻¹) *ᵥ (y.ofLp - m_k1.ofLp)) i =
      y.ofLp i - ((τ • (Λ * Sk1⁻¹)) *ᵥ y.ofLp) i + ((τ • (Λ * Sk1⁻¹)) *ᵥ m_k1.ofLp) i
    rw [Matrix.mulVec_sub, Matrix.smul_mulVec, Matrix.smul_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hm : (1 - τ • (Λ * Sk1⁻¹)).toEuclideanLin m_k1 + (τ • (Λ * Sk1⁻¹)).toEuclideanLin m_k1 =
      m_k1 := by
    ext i; simp only [PiLp.add_apply, Matrix.toLpLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hfn, map_affine_multivariateGaussian m_k1 hSk1 (1 - τ • (Λ * Sk1⁻¹))
    ((τ • (Λ * Sk1⁻¹)).toEuclideanLin m_k1), hm]

/-- Under commutation `Commute Λ Sk1`, the backward PFB covariance relation is equivalent to
`Sk1^2 - ((2 * τ) • Λ + S_half) * Sk1 + τ^2 • Λ^2 = 0` (`proximal_gradient.tex:128–130`). -/
theorem pfbBackward_cov_iff_quadratic (τ : ℝ) {Λ Sk1 : Matrix ι ι ℝ} (S_half : Matrix ι ι ℝ)
    (hΛ : Λ.PosDef) (hSk1 : Sk1.PosDef) (hΛSk1 : Commute Λ Sk1) :
    (1 - τ • (Λ * Sk1⁻¹)) * Sk1 * (1 - τ • (Λ * Sk1⁻¹))ᵀ = S_half ↔
      Sk1 ^ 2 - ((2 * τ) • Λ + S_half) * Sk1 + τ ^ 2 • Λ ^ 2 = 0 := by
  have hcΛSk1i := (isUnit_of_commute_inv' hSk1.isUnit hΛSk1.symm).symm
  have hSk1m := Matrix.nonsing_inv_mul Sk1 (det_isUnit' hSk1.isUnit)
  have hSk1m' := Matrix.mul_nonsing_inv Sk1 (det_isUnit' hSk1.isUnit)
  have hT : (1 - τ • (Λ * Sk1⁻¹))ᵀ = 1 - τ • (Λ * Sk1⁻¹) := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_mul,
      transpose_eq_of_isHermitian' hΛ.isHermitian,
      transpose_eq_of_isHermitian' hSk1.inv.isHermitian, hcΛSk1i.eq]
  have hLHS : (1 - τ • (Λ * Sk1⁻¹)) * Sk1 * (1 - τ • (Λ * Sk1⁻¹))ᵀ =
      Sk1 - (2 * τ) • Λ + τ ^ 2 • (Λ ^ 2 * Sk1⁻¹) := by
    rw [hT]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul]
    rw [Matrix.mul_assoc Λ Sk1⁻¹ Sk1, hSk1m, Matrix.mul_one,
      show Λ * (Λ * Sk1⁻¹) = Λ ^ 2 * Sk1⁻¹ by rw [← Matrix.mul_assoc, sq],
      show Sk1 * (Λ * Sk1⁻¹) = Λ by
        rw [← Matrix.mul_assoc, hΛSk1.symm.eq, Matrix.mul_assoc, hSk1m', Matrix.mul_one]]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hLHS]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := congrArg (· * Sk1) h
    rw [Matrix.add_mul, Matrix.sub_mul, smul_mul_assoc, smul_mul_assoc, Matrix.mul_assoc (Λ ^ 2),
      hSk1m, Matrix.mul_one, ← sq] at h'
    rw [Matrix.add_mul, smul_mul_assoc, ← h']
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul]
    ring
  · have h1 : Sk1 ^ 2 - (2 * τ) • Λ * Sk1 + τ ^ 2 • Λ ^ 2 = S_half * Sk1 := by
      rw [Matrix.add_mul] at h
      ext i j
      have hij := congrFun (congrFun h i) j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
        smul_eq_mul] at hij ⊢
      linarith
    have h' := congrArg (· * Sk1⁻¹) h1
    rw [Matrix.add_mul, Matrix.sub_mul, sq, Matrix.mul_assoc, hSk1m', Matrix.mul_one,
      smul_mul_assoc, smul_mul_assoc, Matrix.mul_assoc Λ, hSk1m', Matrix.mul_one,
      smul_mul_assoc, Matrix.mul_assoc S_half, hSk1m', Matrix.mul_one] at h'
    exact h'

/-- Closed-form commuting PFB covariance solution
`1/2 • (S_half + 2 τ Λ + sqrt(S_half (4 τ Λ + S_half)))` (`proximal_gradient.tex:133, 139`). -/
def pfbBackwardNextCovComm (τ : ℝ) (Λ S_half : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (S_half + (2 * τ) • Λ + CFC.sqrt (S_half * ((4 * τ) • Λ + S_half)))

/-- Definitional formula for `pfbBackwardNextCovComm`. -/
theorem pfbBackwardNextCovComm_def (τ : ℝ) (Λ S_half : Matrix ι ι ℝ) :
    pfbBackwardNextCovComm τ Λ S_half =
      (1 / 2 : ℝ) • (S_half + (2 * τ) • Λ + CFC.sqrt (S_half * ((4 * τ) • Λ + S_half))) := rfl

private lemma commuting_quadratic_matrix_sol' {C Λ : Matrix ι ι ℝ}
    (hΛ : Λ.PosDef) (hC_ge : (2 : ℝ) • Λ ≤ C) (hcCΛ : Commute C Λ) :
    (C ^ 2 - 4 • Λ ^ 2).PosSemidef ∧
    ((1 / 2 : ℝ) • (C + CFC.sqrt (C ^ 2 - 4 • Λ ^ 2))).PosDef ∧
    Commute Λ ((1 / 2 : ℝ) • (C + CFC.sqrt (C ^ 2 - 4 • Λ ^ 2))) ∧
    ((1 / 2 : ℝ) • (C + CFC.sqrt (C ^ 2 - 4 • Λ ^ 2))) ^ 2 -
      C * ((1 / 2 : ℝ) • (C + CFC.sqrt (C ^ 2 - 4 • Λ ^ 2))) + Λ ^ 2 = 0 := by
  have hsub : (C - (2 : ℝ) • Λ).PosSemidef := Matrix.le_iff.1 hC_ge
  have hC_pd : C.PosDef := (show C = (C - (2 : ℝ) • Λ) + (2 : ℝ) • Λ by abel) ▸
    (hΛ.smul (by norm_num : (0 : ℝ) < 2)).posSemidef_add hsub
  have hCp_pd : (C + (2 : ℝ) • Λ).PosDef := by
    have h4 : C + (2 : ℝ) • Λ = (C - (2 : ℝ) • Λ) + (4 : ℝ) • Λ := by
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    exact h4 ▸ (hΛ.smul (by norm_num : (0 : ℝ) < 4)).posSemidef_add hsub
  have hc1 : Commute C (C + (2 : ℝ) • Λ) := (Commute.refl C).add_right (hcCΛ.smul_right 2)
  have hc2 : Commute ((2 : ℝ) • Λ) (C + (2 : ℝ) • Λ) :=
    (hcCΛ.symm.smul_left 2).add_right (Commute.refl _)
  have hcR : Commute (CFC.sqrt (C + (2 : ℝ) • Λ)) (C - (2 : ℝ) • Λ) := by
    rw [CFC.sqrt_eq_cfc]; exact (hc1.symm.sub_right hc2.symm).cfc_nnreal NNReal.sqrt
  have hfact : C ^ 2 - 4 • Λ ^ 2 = (C - (2 : ℝ) • Λ) * (C + (2 : ℝ) • Λ) := by
    rw [sq, sq, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, hcCΛ.eq, smul_smul]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hdisc : (C ^ 2 - 4 • Λ ^ 2).PosSemidef := by
    let R := CFC.sqrt (C + (2 : ℝ) • Λ)
    have hR_H : Rᴴ = R := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg _)).isHermitian.eq
    have hR_sq : R * R = C + (2 : ℝ) • Λ := CFC.sqrt_mul_sqrt_self _ hCp_pd.posSemidef.nonneg
    have heq : C ^ 2 - 4 • Λ ^ 2 = Rᴴ * (C - (2 : ℝ) • Λ) * R := by
      rw [hR_H, hfact, ← hR_sq, ← Matrix.mul_assoc, hcR.symm.eq, Matrix.mul_assoc]
    exact heq ▸ hsub.conjTranspose_mul_mul_same R
  set D := CFC.sqrt (C ^ 2 - 4 • Λ ^ 2)
  have hD_psd : D.PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg _)
  have hcDΛ : Commute D Λ := by
    dsimp only [D]; rw [CFC.sqrt_eq_cfc]
    exact ((hcCΛ.pow_left 2).sub_left ((Commute.refl Λ).pow_left 2 |>.smul_left 4)).cfc_nnreal
      NNReal.sqrt
  have hcCD : Commute C D := by
    have h : Commute D C := by
      dsimp only [D]; rw [CFC.sqrt_eq_cfc]
      exact (((Commute.refl C).pow_left 2).sub_left
        ((hcCΛ.pow_right 2).symm.smul_left 4)).cfc_nnreal NNReal.sqrt
    exact h.symm
  have hDsq : D * D = C ^ 2 - 4 • Λ ^ 2 := CFC.sqrt_mul_sqrt_self _ hdisc.nonneg
  have hquad : ((1 / 2 : ℝ) • (C + D)) ^ 2 - C * ((1 / 2 : ℝ) • (C + D)) + Λ ^ 2 = 0 := by
    rw [sq, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ← sq C, hcCD.symm.eq, hDsq]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul]
    ring
  exact ⟨hdisc, (hC_pd.add_posSemidef hD_psd).smul (by norm_num : (0 : ℝ) < 1 / 2),
    (hcCΛ.symm.add_right hcDΛ.symm).smul_right (1 / 2 : ℝ), hquad⟩

/-- When `τ > 0`, `Λ.PosDef`, `S_half.PosSemidef`, and `Commute Λ S_half`, `pfbBackwardNextCovComm`
is SPD, commutes with `Λ`, and solves `Sk1^2 - ((2 * τ) • Λ + S_half) * Sk1 + τ^2 • Λ^2 = 0`. -/
theorem pfbBackwardNextCovComm_posDef_and_solves {τ : ℝ} (hτ : 0 < τ) {Λ S_half : Matrix ι ι ℝ}
    (hΛ : Λ.PosDef) (hSh : S_half.PosSemidef) (hΛSh : Commute Λ S_half) :
    (pfbBackwardNextCovComm τ Λ S_half).PosDef ∧
      Commute Λ (pfbBackwardNextCovComm τ Λ S_half) ∧
      pfbBackwardNextCovComm τ Λ S_half ^ 2 -
        ((2 * τ) • Λ + S_half) * pfbBackwardNextCovComm τ Λ S_half + τ ^ 2 • Λ ^ 2 = 0 := by
  have hC_ge : (2 : ℝ) • (τ • Λ) ≤ S_half + (2 * τ) • Λ := by
    rw [Matrix.le_iff, show S_half + (2 * τ) • Λ - (2 : ℝ) • (τ • Λ) = S_half by
      rw [smul_smul, add_sub_cancel_right]]; exact hSh
  have hcCΛ : Commute (S_half + (2 * τ) • Λ) (τ • Λ) :=
    (hΛSh.symm.smul_right τ).add_left (((Commute.refl Λ).smul_left (2 * τ)).smul_right τ)
  have hdisc_eq : (S_half + (2 * τ) • Λ) ^ 2 - 4 • (τ • Λ) ^ 2 =
      S_half * ((4 * τ) • Λ + S_half) := by
    rw [sq, sq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← sq, hΛSh.symm.eq,
      Matrix.mul_add, Matrix.mul_smul S_half (4 * τ) Λ,
      Matrix.smul_mul τ Λ (τ • Λ), Matrix.mul_smul Λ τ Λ, smul_smul, sq, hΛSh.eq]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  obtain ⟨-, hpd, hcomm, hquad⟩ := commuting_quadratic_matrix_sol' (hΛ.smul hτ) hC_ge hcCΛ
  rw [hdisc_eq] at hpd hcomm hquad
  have hcomm' : Commute Λ (pfbBackwardNextCovComm τ Λ S_half) := by
    simpa only [inv_smul_smul₀ hτ.ne', pfbBackwardNextCovComm_def] using hcomm.smul_left τ⁻¹
  refine ⟨hpd, hcomm', ?_⟩
  rw [show (τ • Λ) ^ 2 = τ ^ 2 • Λ ^ 2 by
    rw [sq, sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq Λ]] at hquad
  rw [pfbBackwardNextCovComm_def, add_comm ((2 * τ) • Λ) S_half]
  exact hquad

/-- Complete closed-form PFB pushforward identity (`eq:closed_form_pfb`): under commutation,
`pfbBackwardNextCovComm` maps back under `pfbBackwardInverseMap` to the forward Gaussian
`N(m_{k+1/2}, S_{k+1/2})`. -/
theorem pfbBackward_map_forward_multivariateGaussian {τ : ℝ} (hτ : 0 < τ)
    {Λ S Sk : Matrix ι ι ℝ} (hΛ : Λ.PosDef) (hSk : Sk.PosSemidef)
    (hΛSh : Commute Λ (pfbHalfCov τ Λ S Sk)) (m_k m : EuclideanSpace ℝ ι) :
    let m_half := pfbHalfMean τ Λ S m_k m
    let S_half := pfbHalfCov τ Λ S Sk
    let Sk1 := pfbBackwardNextCovComm τ Λ S_half
    (multivariateGaussian m_half Sk1).map (pfbBackwardInverseMap τ Λ Sk1 m_half) =
      (multivariateGaussian m_k Sk).map (pfbForwardMap τ Λ S m) := by
  intro m_half S_half Sk1
  have hSh_psd : S_half.PosSemidef := by
    simpa only [S_half, pfbHalfCov_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hSk.mul_mul_conjTranspose_same (1 - τ • (Λ * S⁻¹))
  obtain ⟨hSk1_pd, hcomm, hquad⟩ := pfbBackwardNextCovComm_posDef_and_solves hτ hΛ hSh_psd hΛSh
  rw [pfbForward_map_multivariateGaussian τ Λ S hSk m_k m,
    pfbBackward_inverse_map_multivariateGaussian τ Λ hSk1_pd.posSemidef m_half,
    (pfbBackward_cov_iff_quadratic τ S_half hΛ hSk1_pd hcomm).2 hquad]

end PreconditionedForwardBackward

/-! ### 5. Relative Smoothness of $\mathcal{F} = \mathcal{V} + \mathcal{H}$ w.r.t. $\mathcal{H}$ -/

section AffineInterpolant

variable {ι : Type*} [DecidableEq ι]

/-- Affine linear interpolation `M_t = (1 - t) • 1 + t • M` along `[0, 1]`. -/
def affineInterpolant (M : Matrix ι ι ℝ) (t : ℝ) : Matrix ι ι ℝ := (1 - t) • 1 + t • M

/-- Definitional formula for `affineInterpolant`. -/
theorem affineInterpolant_def (M : Matrix ι ι ℝ) (t : ℝ) :
    affineInterpolant M t = (1 - t) • 1 + t • M := rfl

/-- Applied simplification rule for `affineInterpolant`. -/
@[simp, grind =]
theorem affineInterpolant_apply (M : Matrix ι ι ℝ) (t : ℝ) (i j : ι) :
    affineInterpolant M t i j = (1 - t) * (1 : Matrix ι ι ℝ) i j + t * M i j := rfl

/-- `affineInterpolant M t = 1 - t • (1 - M)`. -/
theorem affineInterpolant_eq_one_sub_smul (M : Matrix ι ι ℝ) (t : ℝ) :
    affineInterpolant M t = 1 - t • (1 - M) := by
  simp only [affineInterpolant_def, sub_smul, one_smul, smul_sub]; abel

/-- For `t ∈ [0, 1]` and `M.PosDef`, `affineInterpolant M t` is positive definite. -/
theorem affineInterpolant_posDef {M : Matrix ι ι ℝ} (hM : M.PosDef) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (affineInterpolant M t).PosDef :=
  Matrix.PosDef.one_sub_smul_add_smul Matrix.PosDef.one hM ht

end AffineInterpolant

section RelativeSmoothnessGaussian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Covariance `S_t = M_t * Sk * M_tᵀ` along the linear interpolation `T_t = M_t`. -/
def gaussianInterpCov (Sk M : Matrix ι ι ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  affineInterpolant M t * Sk * (affineInterpolant M t)ᵀ

/-- Definitional formula for `gaussianInterpCov`. -/
theorem gaussianInterpCov_def (Sk M : Matrix ι ι ℝ) (t : ℝ) :
    gaussianInterpCov Sk M t = affineInterpolant M t * Sk * (affineInterpolant M t)ᵀ := rfl

/-- `gaussianInterpCov Sk M t` is positive definite for `Sk.PosDef`, `M.PosDef`, `t ∈ [0, 1]`. -/
theorem gaussianInterpCov_posDef {Sk M : Matrix ι ι ℝ} (hSk : Sk.PosDef) (hM : M.PosDef)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (gaussianInterpCov Sk M t).PosDef := by
  have hMt := affineInterpolant_posDef hM ht
  have hinj : Function.Injective (affineInterpolant M t).vecMul := fun v w h ↦ by
    have h' := congrArg (· ᵥ* (affineInterpolant M t)⁻¹) h
    simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (det_isUnit' hMt.isUnit)] using h'
  simpa only [gaussianInterpCov_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hSk.mul_mul_conjTranspose_same hinj

/-- Loewner upper bound preservation (`proofs.tex:473`): if `Sk ≤ λ • 1` and `M * Sk * Mᵀ ≤ λ • 1`,
then `gaussianInterpCov Sk M t ≤ λ • 1` for all `t ∈ [0, 1]`. -/
theorem gaussianInterpCov_le_smul_one {Sk M : Matrix ι ι ℝ} {lam : ℝ}
    (hSk : Sk.PosSemidef) (hSk_le : Sk ≤ lam • 1) (hSk1_le : M * Sk * Mᵀ ≤ lam • 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : gaussianInterpCov Sk M t ≤ lam • 1 := by
  let R := CFC.sqrt Sk
  have hR_H : Rᴴ = R := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg Sk)).isHermitian.eq
  have hRR : R * R = Sk := CFC.sqrt_mul_sqrt_self Sk hSk.nonneg
  have hq : Matrix.quadOverLin ((1 - t) • R + t • (R * Mᵀ)) 1 = gaussianInterpCov Sk M t := by
    rw [Matrix.quadOverLin_one_right, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, star_trivial, star_trivial, Matrix.conjTranspose_mul, hR_H,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
      show (1 - t) • R + t • (M * R) = affineInterpolant M t * R by
        rw [affineInterpolant_def, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
          Matrix.one_mul],
      show (1 - t) • R + t • (R * Mᵀ) = R * (affineInterpolant M t)ᵀ by
        rw [affineInterpolant_def, Matrix.transpose_add, Matrix.transpose_smul,
          Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_add, Matrix.mul_smul,
          Matrix.mul_smul, Matrix.mul_one],
      Matrix.mul_assoc, ← Matrix.mul_assoc R R, hRR, ← Matrix.mul_assoc, gaussianInterpCov_def]
  have hle_q := (Matrix.quadOverLin_one_sub_smul_add_smul_le R (R * Mᵀ)
    Matrix.PosDef.one Matrix.PosDef.one ht).2
  have hq1 : Matrix.quadOverLin R 1 = Sk := by rw [Matrix.quadOverLin_one_right, hR_H, hRR]
  have hq2 : Matrix.quadOverLin (R * Mᵀ) 1 = M * Sk * Mᵀ := by
    rw [Matrix.quadOverLin_one_right, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose, hR_H,
      Matrix.mul_assoc, ← Matrix.mul_assoc R R, hRR, ← Matrix.mul_assoc]
  rw [← add_smul, sub_add_cancel, one_smul, hq, hq1, hq2] at hle_q
  refine hle_q.trans ?_
  rw [Matrix.le_iff, show lam • (1 : Matrix ι ι ℝ) - ((1 - t) • Sk + t • (M * Sk * Mᵀ)) =
      (1 - t) • (lam • 1 - Sk) + t • (lam • 1 - M * Sk * Mᵀ) by
    simp only [sub_smul, one_smul, smul_sub]; abel]
  exact ((Matrix.le_iff.1 hSk_le).smul (sub_nonneg.2 ht.2)).add
    ((Matrix.le_iff.1 hSk1_le).smul ht.1)

/-- Potential energy along the Gaussian interpolation `μ_t = N(0, gaussianInterpCov Sk M t)`. -/
def gaussianInterpPotential (S Sk M : Matrix ι ι ℝ) (t : ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ ι, (1 / 2 : ℝ) * ⟪x, S⁻¹.toEuclideanLin x⟫_ℝ
    ∂(multivariateGaussian 0 (gaussianInterpCov Sk M t))

/-- Negative Boltzmann entropy along the Gaussian interpolation `μ_t`. -/
def gaussianInterpEntropy (Sk M : Matrix ι ι ℝ) (t : ℝ) : ℝ :=
  (TauCeti.boltzmannEntropy volume (multivariateGaussian 0 (gaussianInterpCov Sk M t))).toReal

/-- Free energy `F = V + H` along the Gaussian interpolation `μ_t`. -/
def gaussianInterpFreeEnergy (S Sk M : Matrix ι ι ℝ) (t : ℝ) : ℝ :=
  gaussianInterpPotential S Sk M t + gaussianInterpEntropy Sk M t

/-- Exact quadratic polynomial formula for `gaussianInterpPotential` along `t`. -/
theorem gaussianInterpPotential_eq {S Sk M : Matrix ι ι ℝ} (hS : S.PosDef) (hSk : Sk.PosDef)
    (t : ℝ) :
    gaussianInterpPotential S Sk M t =
      (1 / 2 : ℝ) * (S⁻¹ * Sk).trace + t * (S⁻¹ * (M - 1) * Sk).trace +
        (1 / 2 : ℝ) * t ^ 2 * ((M - 1)ᵀ * S⁻¹ * (M - 1) * Sk).trace := by
  have hcov_psd : (gaussianInterpCov Sk M t).PosSemidef := by
    simpa only [gaussianInterpCov_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hSk.posSemidef.mul_mul_conjTranspose_same (affineInterpolant M t)
  rw [gaussianInterpPotential,
    integral_half_inner_toEuclideanLin_multivariateGaussian_zero S hcov_psd]
  let D := M - 1
  have hMt : affineInterpolant M t = 1 + t • D := by
    rw [affineInterpolant_def, sub_smul, one_smul]; simp only [D, smul_sub]; abel
  have htr_sym : (S⁻¹ * (Sk * Dᵀ)).trace = (S⁻¹ * D * Sk).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, transpose_eq_of_isHermitian' hSk.isHermitian,
      transpose_eq_of_isHermitian' hS.inv.isHermitian, Matrix.trace_mul_comm (D * Sk) S⁻¹,
      Matrix.mul_assoc]
  have htr_quad : (S⁻¹ * (D * Sk * Dᵀ)).trace = (Dᵀ * S⁻¹ * D * Sk).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [gaussianInterpCov_def, hMt, Matrix.transpose_add, Matrix.transpose_one,
    Matrix.transpose_smul]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  rw [htr_sym, ← Matrix.mul_assoc S⁻¹ D Sk, htr_quad]; ring

/-- First and second derivatives of `gaussianInterpPotential` (`proofs.tex:463`, no `1/2`!). -/
theorem hasDerivAt2_gaussianInterpPotential {S Sk M : Matrix ι ι ℝ} (hS : S.PosDef)
    (hSk : Sk.PosDef) (t : ℝ) :
    HasDerivAt (gaussianInterpPotential S Sk M)
      ((S⁻¹ * (M - 1) * Sk).trace + t * ((M - 1)ᵀ * S⁻¹ * (M - 1) * Sk).trace) t ∧
    HasDerivAt (fun s ↦ (S⁻¹ * (M - 1) * Sk).trace + s * ((M - 1)ᵀ * S⁻¹ * (M - 1) * Sk).trace)
      ((M - 1)ᵀ * S⁻¹ * (M - 1) * Sk).trace t := by
  rw [funext (gaussianInterpPotential_eq hS hSk)]
  refine ⟨?_, ?_⟩
  · have h1 := ((hasDerivAt_id t).mul_const (S⁻¹ * (M - 1) * Sk).trace).const_add
      ((1 / 2 : ℝ) * (S⁻¹ * Sk).trace)
    have h2 := (((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).mul_const
      ((M - 1)ᵀ * S⁻¹ * (M - 1) * Sk).trace)
    convert h1.add h2 using 1
    · ext x; simp only [Pi.add_apply, id_eq]
    · simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  · convert ((hasDerivAt_id t).mul_const ((M - 1)ᵀ * S⁻¹ * (M - 1) * Sk).trace).const_add
      (S⁻¹ * (M - 1) * Sk).trace using 1
    · ext s; simp only [id_eq]
    · ring

/-- Exact log-eigenvalue formula for `gaussianInterpEntropy` along `t ∈ [0, 1]`. -/
theorem gaussianInterpEntropy_eq {Sk M : Matrix ι ι ℝ} (hSk : Sk.PosDef) (hM : M.PosDef)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    gaussianInterpEntropy Sk M t =
      (TauCeti.boltzmannEntropy volume (multivariateGaussian 0 Sk)).toReal -
        ∑ j : ι, Real.log (1 - t * (Matrix.isHermitian_one.sub hM.isHermitian).eigenvalues j) := by
  have hMt := affineInterpolant_posDef hM ht
  have hB : (1 - M).IsHermitian := Matrix.isHermitian_one.sub hM.isHermitian
  have hpos : ∀ j : ι, 0 < 1 - t * hB.eigenvalues j := fun j ↦ sub_pos.2
    ((hB.posDef_one_sub_smul_iff t).1 (by rwa [← affineInterpolant_eq_one_sub_smul]) j)
  rw [gaussianInterpEntropy, toReal_boltzmannEntropy_multivariateGaussian 0
      (gaussianInterpCov_posDef hSk hM ht), toReal_boltzmannEntropy_multivariateGaussian 0 hSk,
    gaussianInterpCov_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Real.log_mul (mul_pos hMt.det_pos hSk.det_pos).ne' hMt.det_pos.ne',
    Real.log_mul hMt.det_pos.ne' hSk.det_pos.ne',
    affineInterpolant_eq_one_sub_smul M t, hB.det_one_sub_smul t,
    Real.log_prod (fun j _ ↦ by exact_mod_cast (hpos j).ne')]
  simp only [RCLike.ofReal_real_eq_id, id_eq]; ring

/-- First and second derivatives of `gaussianInterpEntropy` along `[0, 1]` and trace identity
`d²/dt² H(μ_t) = Tr((M_t⁻¹ (M - 1))²)` (`proofs.tex:467`). -/
theorem hasDerivWithinAt2_gaussianInterpEntropy {Sk M : Matrix ι ι ℝ} (hSk : Sk.PosDef)
    (hM : M.PosDef) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let b := (Matrix.isHermitian_one.sub hM.isHermitian).eigenvalues
    HasDerivWithinAt (gaussianInterpEntropy Sk M) (∑ j : ι, b j / (1 - t * b j)) (Icc 0 1) t ∧
    HasDerivWithinAt (fun s ↦ ∑ j : ι, b j / (1 - s * b j))
      (∑ j : ι, (b j / (1 - t * b j)) ^ 2) (Icc 0 1) t ∧
    ∑ j : ι, (b j / (1 - t * b j)) ^ 2 =
      (((affineInterpolant M t)⁻¹ * (M - 1)) ^ 2).trace := by
  have hB : (1 - M).IsHermitian := Matrix.isHermitian_one.sub hM.isHermitian
  set b := hB.eigenvalues
  have hne : ∀ j : ι, 1 - t * b j ≠ 0 := fun j ↦
    (sub_pos.2 ((hB.posDef_one_sub_smul_iff t).1
      (by rw [← affineInterpolant_eq_one_sub_smul]; exact affineInterpolant_posDef hM ht) j)).ne'
  have hlin (j : ι) : HasDerivAt (fun s : ℝ ↦ 1 - s * b j) (-b j) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).mul_const (b j)) using 1
    · ext s; simp
    · ring
  have hd1_term (j : ι) :
      HasDerivAt (fun s ↦ Real.log (1 - s * b j)) (-(b j / (1 - t * b j))) t := by
    simpa [div_eq_mul_inv, neg_div] using (hlin j).log (hne j)
  have hd1_sum : HasDerivWithinAt (fun s ↦
      (TauCeti.boltzmannEntropy volume (multivariateGaussian 0 Sk)).toReal -
        ∑ j : ι, Real.log (1 - s * b j)) (∑ j : ι, b j / (1 - t * b j)) (Icc 0 1) t := by
    have hs := ((hasDerivAt_const t
      (TauCeti.boltzmannEntropy volume (multivariateGaussian 0 Sk)).toReal).sub
      (HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ hd1_term j)).hasDerivWithinAt (s := Icc 0 1)
    convert hs using 1
    · ext s; simp only [Pi.sub_apply, Finset.sum_apply]
    · simp only [Finset.sum_neg_distrib, sub_neg_eq_add, zero_add]
  have hd1 := hd1_sum.congr (fun s hs ↦ gaussianInterpEntropy_eq hSk hM hs)
    (gaussianInterpEntropy_eq hSk hM ht)
  have hd2_term (j : ι) :
      HasDerivAt (fun s ↦ b j / (1 - s * b j)) ((b j / (1 - t * b j)) ^ 2) t := by
    convert ((hlin j).inv (hne j)).const_mul (b j) using 1
    · ext s; simp [div_eq_mul_inv]
    · field_simp [hne j]
  have hd2 : HasDerivWithinAt (fun s ↦ ∑ j : ι, b j / (1 - s * b j))
      (∑ j : ι, (b j / (1 - t * b j)) ^ 2) (Icc 0 1) t := by
    convert (HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ hd2_term j).hasDerivWithinAt
      (s := Icc 0 1) using 1
    ext s; simp
  set U := hB.eigenvectorUnitary
  set φ := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) U
  have hdiag (c : ℝ) : affineInterpolant M c = φ (Matrix.diagonal fun j ↦ 1 - c * b j) := by
    rw [affineInterpolant_eq_one_sub_smul, hB.one_sub_smul_eq_conjStarAlgAut_diagonal c]; rfl
  have hMt_inv : (affineInterpolant M t)⁻¹ = φ (Matrix.diagonal fun j ↦ (1 - t * b j)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [hdiag t, ← map_mul, Matrix.diagonal_mul_diagonal]
    simp_rw [mul_inv_cancel₀ (hne _)]; rw [Matrix.diagonal_one, map_one]
  have hM_sub : M - 1 = φ (Matrix.diagonal fun j ↦ -b j) := by
    have hM1 : M = affineInterpolant M 1 := by simp [affineInterpolant_def]
    rw [hM1, hdiag 1, ← map_one φ, ← map_sub, ← Matrix.diagonal_one, Matrix.diagonal_sub]
    congr 2; ext j; ring
  have hsq : ((affineInterpolant M t)⁻¹ * (M - 1)) ^ 2 =
      φ (Matrix.diagonal fun j ↦ (b j / (1 - t * b j)) ^ 2) := by
    rw [sq, hMt_inv, hM_sub, ← map_mul, Matrix.diagonal_mul_diagonal, ← map_mul,
      Matrix.diagonal_mul_diagonal]
    congr 2; ext j; ring
  have htr : (((affineInterpolant M t)⁻¹ * (M - 1)) ^ 2).trace =
      ∑ j : ι, (b j / (1 - t * b j)) ^ 2 := by
    rw [hsq, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    have hU : (star U : Matrix ι ι ℝ) * (U : Matrix ι ι ℝ) = 1 := by simp
    rw [hU, Matrix.one_mul, Matrix.trace_diagonal]
  exact ⟨hd1, hd2, htr.symm⟩

private lemma trace_potential_deriv2_le_maxEigenvalue [Nonempty ι] {S Sk : Matrix ι ι ℝ}
    (hS : S.PosDef) (hSk : Sk.PosDef) (M : Matrix ι ι ℝ) :
    ((M - 1)ᵀ * S⁻¹ * (M - 1) * Sk).trace ≤
      hS.inv.isHermitian.maxEigenvalue * ((M - 1) * Sk * (M - 1)ᵀ).trace := by
  set P := (M - 1) * Sk * (M - 1)ᵀ
  have hP : P.PosSemidef := by
    simpa only [P, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hSk.posSemidef.mul_mul_conjTranspose_same (M - 1)
  have hH_max : (hS.inv.isHermitian.maxEigenvalue • (1 : Matrix ι ι ℝ) - S⁻¹).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, star_trivial,
      Matrix.conjTranspose_one, hS.inv.isHermitian.eq]
  have hmax : (hS.inv.isHermitian.maxEigenvalue • (1 : Matrix ι ι ℝ) - S⁻¹).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hH_max, fun x ↦ ?_⟩
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
    exact sub_nonneg.2 (hS.inv.isHermitian.dotProduct_le_maxEigenvalue_mul x)
  have hnn := posSemidef_trace_mul_nonneg' hmax hP
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, sub_nonneg] at hnn
  have htr : ((M - 1)ᵀ * S⁻¹ * (M - 1) * Sk).trace = (S⁻¹ * P).trace := by
    rw [Matrix.trace_mul_comm ((M - 1)ᵀ * S⁻¹ * (M - 1)) Sk, ← Matrix.mul_assoc Sk,
      ← Matrix.mul_assoc Sk, Matrix.trace_mul_comm (Sk * (M - 1)ᵀ * S⁻¹) (M - 1),
      ← Matrix.mul_assoc (M - 1), ← Matrix.mul_assoc (M - 1),
      Matrix.trace_mul_comm ((M - 1) * Sk * (M - 1)ᵀ) S⁻¹]
  rwa [htr]

private lemma trace_entropy_deriv2_ge_inv_lam {Sk M : Matrix ι ι ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hSk : Sk.PosDef) (hM : M.PosDef)
    (hSk_le : Sk ≤ lam • 1) (hSk1_le : M * Sk * Mᵀ ≤ lam • 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    lam⁻¹ * ((M - 1) * Sk * (M - 1)ᵀ).trace ≤
      (((affineInterpolant M t)⁻¹ * (M - 1)) ^ 2).trace := by
  set Mt := affineInterpolant M t
  have hMt : Mt.PosDef := affineInterpolant_posDef hM ht
  have hMt_T : Mtᵀ = Mt := transpose_eq_of_isHermitian' hMt.isHermitian
  have hcov : Mt * Sk * Mt ≤ lam • 1 := by
    simpa only [gaussianInterpCov_def, Mt, hMt_T] using
      gaussianInterpCov_le_smul_one hSk.posSemidef hSk_le hSk1_le ht
  have hd := det_isUnit' hMt.isUnit
  have h2 : (lam • (Mt⁻¹ * Mt⁻¹) - Sk).PosSemidef := by
    have hconj := (Matrix.le_iff.1 hcov).conjTranspose_mul_mul_same Mt⁻¹
    have hmid : Mt⁻¹ * (Mt * Sk * Mt) * Mt⁻¹ = Sk := by
      calc Mt⁻¹ * (Mt * Sk * Mt) * Mt⁻¹ = (Mt⁻¹ * Mt) * Sk * (Mt * Mt⁻¹) := by
            simp only [Matrix.mul_assoc]
        _ = Sk := by rw [Matrix.nonsing_inv_mul Mt hd, Matrix.mul_nonsing_inv Mt hd,
            Matrix.one_mul, Matrix.mul_one]
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial,
      transpose_eq_of_isHermitian' hMt.inv.isHermitian,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hmid] at
      hconj
  have h3 : (Mt⁻¹ * Mt⁻¹ - lam⁻¹ • Sk).PosSemidef := by
    have h := h2.smul (inv_pos.2 hlam).le
    rwa [smul_sub, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul] at h
  set D := M - 1
  have hD_T : Dᵀ = D := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, transpose_eq_of_isHermitian' hM.isHermitian]
  have hMt_eq : Mt = 1 + t • D := by
    simp only [Mt, affineInterpolant_def, D, smul_sub, sub_smul, one_smul]; abel
  have hcMtiD : Commute Mt⁻¹ D := isUnit_of_commute_inv' hMt.isUnit
    (hMt_eq ▸ (Commute.one_left D).add_left ((Commute.refl D).smul_left t))
  have h4 := h3.conjTranspose_mul_mul_same D
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hD_T,
    Matrix.mul_sub D (Mt⁻¹ * Mt⁻¹) (lam⁻¹ • Sk), Matrix.sub_mul,
    Matrix.mul_smul D lam⁻¹ Sk, Matrix.smul_mul lam⁻¹ (D * Sk) D,
    show D * (Mt⁻¹ * Mt⁻¹) * D = (Mt⁻¹ * D) ^ 2 by
      calc D * (Mt⁻¹ * Mt⁻¹) * D = D * Mt⁻¹ * (Mt⁻¹ * D) := by simp only [Matrix.mul_assoc]
        _ = (Mt⁻¹ * D) ^ 2 := by rw [hcMtiD.symm.eq, sq]] at h4
  have htr := h4.trace_nonneg
  rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, sub_nonneg] at htr
  simpa only [D, hD_T] using htr

private lemma bregman_nonneg_of_monotoneOn_deriv {φ φ' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ (φ' t) (Icc 0 1) t)
    (hmono : MonotoneOn φ' (Icc 0 1)) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ φ s - φ t - φ' t * (s - t) := by
  intro s hs t ht
  rcases lt_trichotomy t s with hts | rfl | hst
  · have hcont : ContinuousOn φ (Icc t s) :=
      fun u hu ↦ (hderiv u (Icc_subset_Icc ht.1 hs.2 hu)).continuousWithinAt.mono
        (Icc_subset_Icc ht.1 hs.2)
    have hdiff : ∀ u ∈ Ioo t s, HasDerivAt φ (φ' u) u := fun u hu ↦
      have hu01 : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt ht.1 hu.1, lt_of_lt_of_le hu.2 hs.2⟩
      (hderiv u (Ioo_subset_Icc_self hu01)).hasDerivAt (Icc_mem_nhds hu01.1 hu01.2)
    obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope φ φ' hts hcont hdiff
    have hle := hmono ht (Ioo_subset_Icc_self ⟨lt_of_le_of_lt ht.1 hc.1,
      lt_of_lt_of_le hc.2 hs.2⟩) hc.1.le
    rw [hce, le_div_iff₀ (sub_pos.2 hts)] at hle; linarith
  · simp
  · have hcont : ContinuousOn φ (Icc s t) :=
      fun u hu ↦ (hderiv u (Icc_subset_Icc hs.1 ht.2 hu)).continuousWithinAt.mono
        (Icc_subset_Icc hs.1 ht.2)
    have hdiff : ∀ u ∈ Ioo s t, HasDerivAt φ (φ' u) u := fun u hu ↦
      have hu01 : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hs.1 hu.1, lt_of_lt_of_le hu.2 ht.2⟩
      (hderiv u (Ioo_subset_Icc_self hu01)).hasDerivAt (Icc_mem_nhds hu01.1 hu01.2)
    obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope φ φ' hst hcont hdiff
    have hle := hmono (Ioo_subset_Icc_self ⟨lt_of_le_of_lt hs.1 hc.1,
      lt_of_lt_of_le hc.2 ht.2⟩) ht hc.2.le
    rw [hce, div_le_iff₀ (sub_pos.2 hst)] at hle; linarith

/-- **Relative smoothness of `F = V + H` w.r.t. `H`** (`applications.tex:147-150`,
`proofs.tex:459-493`, corrected factor `1 + λ * σ_max(Σ⁻¹)` without the erroneous `/ 2`!). -/
theorem prop_relative_smoothness_f_to_H [Nonempty ι] {lam : ℝ} (hlam : 0 < lam)
    {S Sk M : Matrix ι ι ℝ} (hS : S.PosDef) (hSk : Sk.PosDef) (hM : M.PosDef)
    (hSk_le : Sk ≤ lam • 1) (hSk1_le : M * Sk * Mᵀ ≤ lam • 1) :
    let L := 1 + lam * hS.inv.isHermitian.maxEigenvalue
    let b := (Matrix.isHermitian_one.sub hM.isHermitian).eigenvalues
    let f' := fun t : ℝ ↦ (S⁻¹ * (M - 1) * Sk).trace +
      t * ((M - 1)ᵀ * S⁻¹ * (M - 1) * Sk).trace + ∑ j : ι, b j / (1 - t * b j)
    let h' := fun t : ℝ ↦ ∑ j : ι, b j / (1 - t * b j)
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      gaussianInterpFreeEnergy S Sk M s - gaussianInterpFreeEnergy S Sk M t -
          f' t * (s - t) ≤
        L * (gaussianInterpEntropy Sk M s - gaussianInterpEntropy Sk M t -
          h' t * (s - t))) ∧
    ((∫ x : EuclideanSpace ℝ ι, (1 / 2 : ℝ) * ⟪x, S⁻¹.toEuclideanLin x⟫_ℝ
          ∂(multivariateGaussian 0 (M * Sk * Mᵀ)) +
        (TauCeti.boltzmannEntropy volume (multivariateGaussian 0 (M * Sk * Mᵀ))).toReal) -
      (∫ x : EuclideanSpace ℝ ι, (1 / 2 : ℝ) * ⟪x, S⁻¹.toEuclideanLin x⟫_ℝ
          ∂(multivariateGaussian 0 Sk) +
        (TauCeti.boltzmannEntropy volume (multivariateGaussian 0 Sk)).toReal) -
      ∫ x : EuclideanSpace ℝ ι,
        ⟪(S⁻¹ - Sk⁻¹).toEuclideanLin x, (M - 1).toEuclideanLin x⟫_ℝ
          ∂(multivariateGaussian 0 Sk) ≤
      L * ((TauCeti.boltzmannEntropy volume (multivariateGaussian 0 (M * Sk * Mᵀ))).toReal -
        (TauCeti.boltzmannEntropy volume (multivariateGaussian 0 Sk)).toReal -
        ∫ x : EuclideanSpace ℝ ι,
          ⟪(-Sk⁻¹).toEuclideanLin x, (M - 1).toEuclideanLin x⟫_ℝ
            ∂(multivariateGaussian 0 Sk))) := by
  intro L b f' h'
  set β := lam * hS.inv.isHermitian.maxEigenvalue
  have hβ : 0 ≤ β := mul_nonneg hlam.le
    (hS.inv.minEigenvalue_pos.le.trans hS.inv.isHermitian.minEigenvalue_le_maxEigenvalue)
  let φ : ℝ → ℝ := fun t ↦ β * gaussianInterpEntropy Sk M t - gaussianInterpPotential S Sk M t
  let φ' : ℝ → ℝ := fun t ↦ β * h' t -
    ((S⁻¹ * (M - 1) * Sk).trace + t * ((M - 1)ᵀ * S⁻¹ * (M - 1) * Sk).trace)
  let φ'' : ℝ → ℝ := fun t ↦ β * (∑ j : ι, (b j / (1 - t * b j)) ^ 2) -
    ((M - 1)ᵀ * S⁻¹ * (M - 1) * Sk).trace
  have hφ_deriv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivWithinAt φ (φ' t) (Icc 0 1) t :=
    ((hasDerivWithinAt2_gaussianInterpEntropy hSk hM ht).1.const_mul β).sub
      ((hasDerivAt2_gaussianInterpPotential hS hSk t).1.hasDerivWithinAt)
  have hφ'_deriv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivWithinAt φ' (φ'' t) (Icc 0 1) t :=
    ((hasDerivWithinAt2_gaussianInterpEntropy hSk hM ht).2.1.const_mul β).sub
      ((hasDerivAt2_gaussianInterpPotential hS hSk t).2.hasDerivWithinAt)
  have hφ''_nn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ φ'' t := by
    have hV2 := trace_potential_deriv2_le_maxEigenvalue hS hSk M
    have hH2 := trace_entropy_deriv2_ge_inv_lam hlam hSk hM hSk_le hSk1_le ht
    have htr := (hasDerivWithinAt2_gaussianInterpEntropy hSk hM ht).2.2
    have hmul : β * (lam⁻¹ * ((M - 1) * Sk * (M - 1)ᵀ).trace) =
        hS.inv.isHermitian.maxEigenvalue * ((M - 1) * Sk * (M - 1)ᵀ).trace := by
      simp only [β]
      rw [mul_comm lam, mul_assoc _ lam, ← mul_assoc lam, mul_inv_cancel₀ hlam.ne', one_mul]
    linarith [hV2, hmul, mul_le_mul_of_nonneg_left (htr.symm ▸ hH2) hβ]
  have hmono : MonotoneOn φ' (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun t ht ↦ (hφ'_deriv t ht).continuousWithinAt) (fun t ht ↦ ?_)
      (fun t ht ↦ hφ''_nn t (interior_subset ht))
    rw [interior_Icc] at ht
    exact (hφ'_deriv t (Ioo_subset_Icc_self ht)).mono interior_subset
  have hmain : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      gaussianInterpFreeEnergy S Sk M s - gaussianInterpFreeEnergy S Sk M t -
          f' t * (s - t) ≤
        L * (gaussianInterpEntropy Sk M s - gaussianInterpEntropy Sk M t - h' t * (s - t)) := by
    intro s hs t ht
    have h0 := bregman_nonneg_of_monotoneOn_deriv hφ_deriv hmono s hs t ht
    dsimp only [φ, φ'] at h0; simp only [gaussianInterpFreeEnergy, L, f', h']; linarith
  refine ⟨hmain, ?_⟩
  have h10 := hmain 1 (right_mem_Icc.mpr zero_le_one) 0 (left_mem_Icc.mpr zero_le_one)
  have hcov0 : gaussianInterpCov Sk M 0 = Sk := by
    simp [gaussianInterpCov_def, affineInterpolant_def]
  have hcov1 : gaussianInterpCov Sk M 1 = M * Sk * Mᵀ := by
    simp [gaussianInterpCov_def, affineInterpolant_def]
  have hgrad_H : ∫ x : EuclideanSpace ℝ ι,
        ⟪(-Sk⁻¹).toEuclideanLin x, (M - 1).toEuclideanLin x⟫_ℝ ∂(multivariateGaussian 0 Sk) =
      ∑ j : ι, b j := by
    rw [integral_inner_toEuclideanLin_left_right_zero' (-Sk⁻¹) (M - 1) hSk.posSemidef,
      Matrix.transpose_neg, transpose_eq_of_isHermitian' hSk.inv.isHermitian, Matrix.neg_mul,
      Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc, Matrix.trace_mul_comm Sk⁻¹ ((M - 1) * Sk),
      Matrix.mul_assoc (M - 1) Sk Sk⁻¹, Matrix.mul_nonsing_inv Sk (det_isUnit' hSk.isUnit),
      Matrix.mul_one, ← Matrix.trace_neg, show -(M - 1) = 1 - M by abel,
      (Matrix.isHermitian_one.sub hM.isHermitian).trace_eq_sum_eigenvalues]; rfl
  have hgrad_F : ∫ x : EuclideanSpace ℝ ι,
        ⟪(S⁻¹ - Sk⁻¹).toEuclideanLin x, (M - 1).toEuclideanLin x⟫_ℝ ∂(multivariateGaussian 0 Sk) =
      (S⁻¹ * (M - 1) * Sk).trace + ∑ j : ι, b j := by
    have hin : ∀ x : EuclideanSpace ℝ ι,
        ⟪(S⁻¹ - Sk⁻¹).toEuclideanLin x, (M - 1).toEuclideanLin x⟫_ℝ =
          ⟪S⁻¹.toEuclideanLin x, (M - 1).toEuclideanLin x⟫_ℝ +
            ⟪(-Sk⁻¹).toEuclideanLin x, (M - 1).toEuclideanLin x⟫_ℝ := fun x ↦ by
      rw [sub_eq_add_neg, map_add Matrix.toEuclideanLin, LinearMap.add_apply, inner_add_left]
    have hhi1 : Integrable (fun x : EuclideanSpace ℝ ι ↦
        ⟪S⁻¹.toEuclideanLin x, (M - 1).toEuclideanLin x⟫_ℝ) (multivariateGaussian 0 Sk) := by
      simpa only [sub_zero, real_inner_toEuclideanLin_left_right',
        transpose_eq_of_isHermitian' hS.inv.isHermitian] using
        integrable_inner_toEuclideanLin_sub_multivariateGaussian 0 0 (S⁻¹ * (M - 1)) Sk
    have hhi2 : Integrable (fun x : EuclideanSpace ℝ ι ↦
        ⟪(-Sk⁻¹).toEuclideanLin x, (M - 1).toEuclideanLin x⟫_ℝ) (multivariateGaussian 0 Sk) := by
      simpa only [sub_zero, real_inner_toEuclideanLin_left_right', Matrix.transpose_neg,
        transpose_eq_of_isHermitian' hSk.inv.isHermitian, Matrix.neg_mul] using
        integrable_inner_toEuclideanLin_sub_multivariateGaussian 0 0 (-(Sk⁻¹ * (M - 1))) Sk
    have hV : ∫ x : EuclideanSpace ℝ ι,
        ⟪S⁻¹.toEuclideanLin x, (M - 1).toEuclideanLin x⟫_ℝ ∂(multivariateGaussian 0 Sk) =
        (S⁻¹ * (M - 1) * Sk).trace := by
      rw [integral_inner_toEuclideanLin_left_right_zero' S⁻¹ (M - 1) hSk.posSemidef,
        transpose_eq_of_isHermitian' hS.inv.isHermitian]
    simp_rw [hin]; rw [integral_add hhi1 hhi2, hV, hgrad_H]
  have hf'0 : f' 0 = (S⁻¹ * (M - 1) * Sk).trace + ∑ j : ι, b j := by simp [f']
  have hh'0 : h' 0 = ∑ j : ι, b j := by simp [h']
  simp only [gaussianInterpFreeEnergy, gaussianInterpPotential, gaussianInterpEntropy, hcov0, hcov1,
    sub_zero, mul_one, hf'0, hh'0] at h10
  rw [← hgrad_F, ← hgrad_H] at h10; exact h10

/-- Relative `L`-smoothness along the open interior interpolation segment `(0, 1)` in the sense
of `IsRelSmoothOn` (`BregmanL2`). -/
theorem isRelSmoothOn_Ioo_gaussianInterpFreeEnergy [Nonempty ι] {lam : ℝ} (hlam : 0 < lam)
    {S Sk M : Matrix ι ι ℝ} (hS : S.PosDef) (hSk : Sk.PosDef) (hM : M.PosDef)
    (hSk_le : Sk ≤ lam • 1) (hSk1_le : M * Sk * Mᵀ ≤ lam • 1) :
    IsRelSmoothOn (Ioo (0 : ℝ) 1) (1 + lam * hS.inv.isHermitian.maxEigenvalue)
      (gaussianInterpEntropy Sk M) (gaussianInterpFreeEnergy S Sk M) := by
  have hmain := (prop_relative_smoothness_f_to_H hlam hS hSk hM hSk_le hSk1_le).1
  intro s hs t ht
  have hH_d : HasDerivAt (gaussianInterpEntropy Sk M)
      (∑ j : ι, (Matrix.isHermitian_one.sub hM.isHermitian).eigenvalues j /
        (1 - t * (Matrix.isHermitian_one.sub hM.isHermitian).eigenvalues j)) t :=
    ((hasDerivWithinAt2_gaussianInterpEntropy hSk hM (Ioo_subset_Icc_self ht)).1).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  have hF_d : HasDerivAt (gaussianInterpFreeEnergy S Sk M)
      ((S⁻¹ * (M - 1) * Sk).trace + t * ((M - 1)ᵀ * S⁻¹ * (M - 1) * Sk).trace +
        ∑ j : ι, (Matrix.isHermitian_one.sub hM.isHermitian).eigenvalues j /
          (1 - t * (Matrix.isHermitian_one.sub hM.isHermitian).eigenvalues j)) t :=
    ((hasDerivAt2_gaussianInterpPotential hS hSk t).1).add hH_d
  have toG {φ : ℝ → ℝ} {g : ℝ} (hd : HasDerivAt φ g t) :
      HasGateauxDerivAt φ (innerSL ℝ g) t := by
    convert hd.hasFDerivAt.hasGateauxDerivAt; ext; simp [mul_comm]
  rw [gateauxBregmanDiv_eq_of_hasGateauxDerivAt (toG hF_d),
    gateauxBregmanDiv_eq_of_hasGateauxDerivAt (toG hH_d)]
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using
    hmain s (Ioo_subset_Icc_self hs) t (Ioo_subset_Icc_self ht)

/-- NEM specialization of `prop:relative_smoothness_f_to_H` (`applications.tex:147–150`). -/
theorem prop_relative_smoothness_f_to_H_nem [Nonempty ι] {lam τ : ℝ} (hlam : 0 < lam)
    {S Sk Sk1 : Matrix ι ι ℝ} (hS : S.PosDef) (hSk : Sk.PosDef) (hSk1 : Sk1.PosDef)
    (hSk_le : Sk ≤ lam • 1) (hSk1_le : Sk1 ≤ lam • 1)
    (hcong : Sk1⁻¹ = (nemOperator τ S Sk)ᵀ * Sk * nemOperator τ S Sk)
    (hM_psd : (nemStepMatrix τ S Sk Sk1).PosSemidef) :
    let M := nemStepMatrix τ S Sk Sk1
    let L := 1 + lam * hS.inv.isHermitian.maxEigenvalue
    ((∫ x : EuclideanSpace ℝ ι, (1 / 2 : ℝ) * ⟪x, S⁻¹.toEuclideanLin x⟫_ℝ
          ∂(multivariateGaussian 0 Sk1) +
        (TauCeti.boltzmannEntropy volume (multivariateGaussian 0 Sk1)).toReal) -
      (∫ x : EuclideanSpace ℝ ι, (1 / 2 : ℝ) * ⟪x, S⁻¹.toEuclideanLin x⟫_ℝ
          ∂(multivariateGaussian 0 Sk) +
        (TauCeti.boltzmannEntropy volume (multivariateGaussian 0 Sk)).toReal) -
      ∫ x : EuclideanSpace ℝ ι,
        ⟪(S⁻¹ - Sk⁻¹).toEuclideanLin x, (M - 1).toEuclideanLin x⟫_ℝ
          ∂(multivariateGaussian 0 Sk) ≤
      L * ((TauCeti.boltzmannEntropy volume (multivariateGaussian 0 Sk1)).toReal -
        (TauCeti.boltzmannEntropy volume (multivariateGaussian 0 Sk)).toReal -
        ∫ x : EuclideanSpace ℝ ι,
          ⟪(-Sk⁻¹).toEuclideanLin x, (M - 1).toEuclideanLin x⟫_ℝ
            ∂(multivariateGaussian 0 Sk))) := by
  set M := nemStepMatrix τ S Sk Sk1
  have hcov : M * Sk * Mᵀ = Sk1 := (nem_cov_pushforward_iff τ hS hSk hSk1).2 hcong
  have hM_unit : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro h0; have hdet := hSk1.det_pos
    rw [← hcov, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul,
      zero_mul] at hdet
    exact lt_irrefl 0 hdet
  simpa only [hcov] using (prop_relative_smoothness_f_to_H hlam hS hSk
    (hM_psd.posDef_iff_isUnit.2 hM_unit) hSk_le (hcov.symm ▸ hSk1_le)).2

/-- **Source erratum counterexample (`appendix/proofs.tex` L463, L476, L490)**: On a 1D NEM step
(`ι = Fin 1`, `λ = 1`, `S = 1`, `Sk = (4 / 5) • 1`, `τ = 1 / 2`, `Sk1 = (80 / 81) • 1`), all
hypotheses of `prop:relative_smoothness_f_to_H` hold, yet `1 + (1 / 2) λ σ_max(S⁻¹)` fails. -/
theorem relative_smoothness_half_factor_counterexample :
    let lam : ℝ := 1; let τ : ℝ := 1 / 2
    let S : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Sk : Matrix (Fin 1) (Fin 1) ℝ := (4 / 5 : ℝ) • 1
    let Sk1 : Matrix (Fin 1) (Fin 1) ℝ := (80 / 81 : ℝ) • 1
    let M : Matrix (Fin 1) (Fin 1) ℝ := nemStepMatrix τ S Sk Sk1
    have hS : S.PosDef := Matrix.PosDef.one
    (0 < lam ∧ S.PosDef ∧ Sk.PosDef ∧ Sk1.PosDef ∧
      S ≤ lam • 1 ∧ Sk ≤ lam • 1 ∧ Sk1 ≤ lam • 1 ∧
      Sk1⁻¹ = (nemOperator τ S Sk)ᵀ * Sk * nemOperator τ S Sk ∧ M.PosDef) ∧
    (1 + (1 / 2 : ℝ) * lam * hS.inv.isHermitian.maxEigenvalue) *
      ((TauCeti.boltzmannEntropy volume (multivariateGaussian 0 Sk1)).toReal -
        (TauCeti.boltzmannEntropy volume (multivariateGaussian 0 Sk)).toReal -
        ∫ x : EuclideanSpace ℝ (Fin 1),
          ⟪(-Sk⁻¹).toEuclideanLin x, (M - 1).toEuclideanLin x⟫_ℝ
            ∂(multivariateGaussian 0 Sk)) <
      ((∫ x : EuclideanSpace ℝ (Fin 1), (1 / 2 : ℝ) * ⟪x, S⁻¹.toEuclideanLin x⟫_ℝ
          ∂(multivariateGaussian 0 Sk1) +
        (TauCeti.boltzmannEntropy volume (multivariateGaussian 0 Sk1)).toReal) -
      (∫ x : EuclideanSpace ℝ (Fin 1), (1 / 2 : ℝ) * ⟪x, S⁻¹.toEuclideanLin x⟫_ℝ
          ∂(multivariateGaussian 0 Sk) +
        (TauCeti.boltzmannEntropy volume (multivariateGaussian 0 Sk)).toReal) -
      ∫ x : EuclideanSpace ℝ (Fin 1),
        ⟪(S⁻¹ - Sk⁻¹).toEuclideanLin x, (M - 1).toEuclideanLin x⟫_ℝ
          ∂(multivariateGaussian 0 Sk)) := by
  intro lam τ S Sk Sk1 M hS
  have hSk : Sk.PosDef := hS.smul (by norm_num : (0 : ℝ) < 4 / 5)
  have hSk1 : Sk1.PosDef := hS.smul (by norm_num : (0 : ℝ) < 80 / 81)
  have hSk_inv : Sk⁻¹ = (5 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    apply Matrix.inv_eq_left_inv; simp [Sk, smul_smul]
  have hSk1_inv : Sk1⁻¹ = (81 / 80 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    apply Matrix.inv_eq_left_inv; simp [Sk1, smul_smul]
  have hA₀ : nemOperator τ S Sk = (9 / 8 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [nemOperator_def, hSk_inv, show S⁻¹ = (1 : Matrix (Fin 1) (Fin 1) ℝ) from inv_one,
      smul_smul, ← add_smul]; norm_num [τ]
  have hcong : Sk1⁻¹ = (nemOperator τ S Sk)ᵀ * Sk * nemOperator τ S Sk := by
    rw [hSk1_inv, hA₀, Matrix.transpose_smul, Matrix.transpose_one]
    simp only [Sk, Matrix.mul_smul, Matrix.mul_one, smul_smul]; norm_num
  have hM_eq : M = (10 / 9 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    simp only [M, nemStepMatrix_def, hA₀, Sk1, Matrix.smul_mul, Matrix.one_mul, smul_smul]; norm_num
  have hM : M.PosDef := by rw [hM_eq]; exact hS.smul (by norm_num : (0 : ℝ) < 10 / 9)
  have hsub_one {a : ℝ} (ha : 0 < 1 - a) :
      a • (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ (1 : ℝ) • 1 := by
    rw [Matrix.le_iff, ← sub_smul]; exact (hS.smul ha).posSemidef
  refine ⟨⟨by norm_num [lam], hS, hSk, hSk1, by simp [S, lam],
    hsub_one (by norm_num), hsub_one (by norm_num), hcong, hM⟩, ?_⟩
  have hmax : hS.inv.isHermitian.maxEigenvalue = 1 := by
    rw [Matrix.PosDef.maxEigenvalue_inv hS]; dsimp only [S]
    rw [Matrix.IsHermitian.minEigenvalue_one, inv_one]
  have hV1 : ∫ x : EuclideanSpace ℝ (Fin 1), (1 / 2 : ℝ) * ⟪x, S⁻¹.toEuclideanLin x⟫_ℝ
      ∂(multivariateGaussian 0 Sk1) = 40 / 81 := by
    rw [integral_half_inner_toEuclideanLin_multivariateGaussian_zero S hSk1.posSemidef]
    simp [S, Sk1, Matrix.trace_one]; norm_num
  have hV0 : ∫ x : EuclideanSpace ℝ (Fin 1), (1 / 2 : ℝ) * ⟪x, S⁻¹.toEuclideanLin x⟫_ℝ
      ∂(multivariateGaussian 0 Sk) = 2 / 5 := by
    rw [integral_half_inner_toEuclideanLin_multivariateGaussian_zero S hSk.posSemidef]
    simp [S, Sk, Matrix.trace_one]; norm_num
  have hH_diff : (TauCeti.boltzmannEntropy volume (multivariateGaussian 0 Sk1)).toReal -
      (TauCeti.boltzmannEntropy volume (multivariateGaussian 0 Sk)).toReal =
      -Real.log (10 / 9) := by
    rw [toReal_boltzmannEntropy_multivariateGaussian 0 hSk1,
      toReal_boltzmannEntropy_multivariateGaussian 0 hSk, Matrix.det_smul, Matrix.det_smul,
      Matrix.det_one, Fintype.card_fin, Nat.cast_one, pow_one, pow_one, mul_one, mul_one,
      show -(1 : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1) - 1 / 2 * Real.log (80 / 81) -
          (-(1 : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1) - 1 / 2 * Real.log (4 / 5)) =
        -(1 / 2 : ℝ) * (Real.log (80 / 81) - Real.log (4 / 5)) by ring,
      ← Real.log_div (by norm_num) (by norm_num),
      show (80 / 81 : ℝ) / (4 / 5) = (10 / 9 : ℝ) ^ 2 by norm_num, Real.log_pow]; ring
  have hM1 : M - 1 = (1 / 9 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hM_eq, show (10 / 9 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - 1 = (10 / 9 - 1 : ℝ) • 1 by
      rw [sub_smul, one_smul]]; norm_num
  have hgrad_H : ∫ x : EuclideanSpace ℝ (Fin 1),
      ⟪(-Sk⁻¹).toEuclideanLin x, (M - 1).toEuclideanLin x⟫_ℝ ∂(multivariateGaussian 0 Sk) =
      -(1 / 9) := by
    rw [integral_inner_toEuclideanLin_left_right_zero' (-Sk⁻¹) (M - 1) hSk.posSemidef,
      Matrix.transpose_neg, transpose_eq_of_isHermitian' hSk.inv.isHermitian, hSk_inv, hM1]
    simp [Sk, Matrix.trace_smul, Matrix.trace_one]; norm_num
  have hgrad_F : ∫ x : EuclideanSpace ℝ (Fin 1),
      ⟪(S⁻¹ - Sk⁻¹).toEuclideanLin x, (M - 1).toEuclideanLin x⟫_ℝ ∂(multivariateGaussian 0 Sk) =
      4 / 45 - 1 / 9 := by
    rw [integral_inner_toEuclideanLin_left_right_zero' (S⁻¹ - Sk⁻¹) (M - 1) hSk.posSemidef,
      Matrix.transpose_sub, transpose_eq_of_isHermitian' hS.inv.isHermitian,
      transpose_eq_of_isHermitian' hSk.inv.isHermitian, hSk_inv, hM1]
    simp [S, Sk, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one]; norm_num
  have hexp : Real.exp (41 / 405 : ℝ) < 10 / 9 := by
    have hb := Real.exp_bound' (x := (41 / 405 : ℝ)) (by norm_num) (by norm_num)
      (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial] at hb
    exact hb.trans_lt (by norm_num)
  rw [hmax, hV1, hV0, hgrad_H, hgrad_F]
  linarith [hH_diff, (Real.lt_log_iff_exp_lt (by norm_num)).2 hexp]

end RelativeSmoothnessGaussian

end Papers.arxiv_2406_08938
