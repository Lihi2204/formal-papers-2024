module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Kirch, Alexander Meier, Renate
   Meyer, Yifu Tang, "Asymptotic considerations in a Bayesian linear model with
   nonparametrically modelled time series innovations", arXiv:2409.16207 (v1),
   https://arxiv.org/abs/2409.16207. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16207.Defs

import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.ProductMeasure
import PaperLib.Analysis.Matrix.Loewner.Basic
import Papers.arxiv_2409_16207.DesignSpectral
import Papers.arxiv_2409_16207.GaussianKLBounds
import Papers.arxiv_2409_16207.LAN
import Papers.arxiv_2409_16207.PriorBernstein
import Papers.arxiv_2409_16207.SpectralSpace
import Papers.arxiv_2409_16207.ToeplitzWhittle
import Papers.arxiv_2409_16207.UniformGaussianSup
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Moments.Chebyshev

/-!
# Marginal Parametric Posterior Contraction Under the Flat Prior (Lemma 7)

Formalizes the Gaussian completion-of-square identity for `whittleLinearPDFReal`, reduction of
`flatWhittleJointPosterior` to uniform conditional Gaussian tail bounds, Loewner order bounds on
`whittleAsympCov`, and Lemma 7 (`\label{lemma:marginalParametricFlat}`) of Kirch, Meier, Meyer,
and Tang (`arXiv:2409.16207v1`), under standard Lean axioms.

## Source correspondence

- `BvM.tex` (`arXiv:2409.16207v1`, L974–1070):
  `\label{lemma:marginalParametricFlat}`, `\label{eq:marginalParametricFlat:toShow}`,
  `\label{eq:hatthetan}`–`\label{eq:hat_prob_upperbound}`, `\label{eq_le7_ck}`,
  `\label{eq:loewner_bound_on_sigma_n}`, `\label{eq:quad_form_upperbound}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_16207

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix Matrix.Norms.Frobenius MatrixOrder NNReal RealInnerProductSpace
open scoped Topology

/-! ### 1. Matrix, Measurability, and Slice-Evidence Helpers -/

section SliceEvidence

private lemma toEuclideanLin_mul {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private lemma toEuclideanLin_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x = x := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]

private lemma toEuclideanLin_smul {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : (c • A).toEuclideanLin x = c • A.toEuclideanLin x :=
  WithLp.ofLp_injective 2 (Matrix.smul_mulVec c A x.ofLp)

private lemma toEuclideanLin_sub {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (A - B).toEuclideanLin x = A.toEuclideanLin x - B.toEuclideanLin x :=
  WithLp.ofLp_injective 2 (Matrix.sub_mulVec A B x.ofLp)

private lemma inner_toEuclideanLin_left {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    ⟪A.toEuclideanLin u, v⟫ = ⟪u, Aᵀ.toEuclideanLin v⟫ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private lemma inner_toEuclideanLin_nn {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (v : EuclideanSpace ℝ (Fin n)) : 0 ≤ ⟪v, A.toEuclideanLin v⟫ := by
  simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, star_trivial, dotProduct,
    Matrix.toLpLin_apply, mul_comm] using hA.dotProduct_mulVec_nonneg v.ofLp

private lemma norm_freqDesign_mul {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (v : EuclideanSpace ℝ (Fin r)) : ‖(freqDesign X).toEuclideanLin v‖ = ‖X.toEuclideanLin v‖ := by
  rw [freqDesign_def, toEuclideanLin_mul]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_left, ← toEuclideanLin_mul,
    transpose_mul_realDFTMatrix, toEuclideanLin_one, real_inner_self_eq_norm_sq]

private lemma specFun_le_of_mem {τ₀ τ₁ : ℝ} {f : SpecFun} (hf : f ∈ specTruncSet τ₀ τ₁)
    (ω : SpecDom) : τ₀ ≤ f ω ∧ f ω ≤ τ₁ :=
  ⟨(mem_specTruncSet_iff.mp hf).2.1 ω, (le_abs_self _).trans <|
    (Real.norm_eq_abs _ ▸ f.norm_coe_le_norm ω).trans <|
      (norm_le_specLipNorm f).trans (mem_specTruncSet_iff.mp hf).2.2⟩

/-- Product measurability of `(θ, f) ↦ whittleLinearPDFReal X θ f z` at fixed observation `z`. -/
theorem measurable_whittleLinearPDFReal_prod {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    Measurable (fun q : EuclideanSpace ℝ (Fin r) × SpecFun ↦
      whittleLinearPDFReal X q.1 q.2 z) := by
  classical
  let U : Set SpecFun := {f | ∀ k : Fin n, f (whittleFreq n k) ≠ 0}
  have hU_meas : MeasurableSet U := by
    rw [show U = ⋂ k : Fin n, (fun f : SpecFun ↦ f (whittleFreq n k)) ⁻¹' {0}ᶜ from by
      ext f; simp [U]]
    exact MeasurableSet.iInter fun k ↦
      (continuous_eval_const (whittleFreq n k)).measurable (measurableSet_singleton 0).compl
  let expr : EuclideanSpace ℝ (Fin r) × SpecFun → ℝ := fun q ↦
    (2 * Real.pi) ^ (-(n : ℝ) / 2) *
      (∏ k : Fin n, 2 * Real.pi * q.2 (whittleFreq n k)) ^ (-1 / 2 : ℝ) *
      Real.exp (-(∑ k : Fin n, (freqObs z k - ∑ j : Fin r, freqDesign X k j * q.1 j) ^ 2 *
        (2 * Real.pi * q.2 (whittleFreq n k))⁻¹) / 2)
  have heq : (fun q : EuclideanSpace ℝ (Fin r) × SpecFun ↦
      whittleLinearPDFReal X q.1 q.2 z) = fun q ↦ if q.2 ∈ U then expr q else 0 := by
    ext ⟨θ, f⟩
    rw [whittleLinearPDFReal_apply, TauCeti.Probability.multivariateGaussianPDFReal_def]
    have hdet : (whittleDiag n f).det = ∏ k : Fin n, 2 * Real.pi * f (whittleFreq n k) := by
      rw [whittleDiag_def, Matrix.det_diagonal]
    simp only [Fintype.card_fin]; split_ifs with hf
    · have hne : ∀ k : Fin n, 2 * Real.pi * f (whittleFreq n k) ≠ 0 :=
        fun k ↦ mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (hf k)
      have hinv : (whittleDiag n f)⁻¹ =
          Matrix.diagonal fun k : Fin n ↦ (2 * Real.pi * f (whittleFreq n k))⁻¹ := by
        rw [whittleDiag_def]; refine Matrix.inv_eq_right_inv ?_
        rw [Matrix.diagonal_mul_diagonal]; ext i j
        simp only [Matrix.diagonal_apply, Matrix.one_apply]
        split_ifs with hij
        · subst hij; exact mul_inv_cancel₀ (hne _)
        · rfl
      have hinner : ⟪freqObs z - (freqDesign X).toEuclideanLin θ,
          (whittleDiag n f)⁻¹.toEuclideanLin (freqObs z - (freqDesign X).toEuclideanLin θ)⟫ =
          ∑ k : Fin n, (freqObs z k - ∑ j : Fin r, freqDesign X k j * θ j) ^ 2 *
            (2 * Real.pi * f (whittleFreq n k))⁻¹ := by
        rw [hinv, PiLp.inner_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          WithLp.ofLp_toLp, Matrix.mulVec_diagonal, WithLp.ofLp_sub, Pi.sub_apply]
        have hc : ((freqDesign X).mulVec θ.ofLp) k = ∑ j : Fin r, freqDesign X k j * θ j := rfl
        rw [hc]; ring
      dsimp only [expr]; rw [hdet, hinner]
    · obtain ⟨k, hk⟩ : ∃ k : Fin n, f (whittleFreq n k) = 0 := by simpa [U] using hf
      rw [show (whittleDiag n f).det = 0 from
        hdet ▸ Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk]),
        Real.zero_rpow (by norm_num), mul_zero, zero_mul]
  have hf_eval : ∀ k : Fin n, Measurable fun q : EuclideanSpace ℝ (Fin r) × SpecFun ↦
      2 * Real.pi * q.2 (whittleFreq n k) := fun k ↦
    measurable_const.mul ((continuous_eval_const (whittleFreq n k)).measurable.comp measurable_snd)
  have hexpr : Measurable expr :=
    (measurable_const.mul ((Finset.measurable_prod Finset.univ fun k _ ↦
      hf_eval k).pow_const _)).mul (((Finset.measurable_sum Finset.univ fun k _ ↦
        ((measurable_const.sub (Finset.measurable_sum Finset.univ fun j _ ↦
          measurable_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin r ↦ ℝ)
            j).measurable.comp measurable_fst))).pow_const 2).mul (hf_eval k).inv).neg.div_const
        2).exp)
  rw [heq]; exact Measurable.ite (measurable_snd hU_meas) hexpr measurable_const

/-- Sliced flat-prior marginal evidence `∫_{ℝ^r} p_W^n(z | θ, f) dθ` at fixed `f`. -/
def whittleFlatSliceEvidence {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (f : SpecFun) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (2 * Real.pi) ^ (((r : ℝ) - (n : ℝ)) / 2) * (whittleAsympCov X f).det ^ ((1 : ℝ) / 2) *
    (whittleDiag n f).det ^ (-(1 : ℝ) / 2) *
    Real.exp (-⟪freqObs z - (freqDesign X).toEuclideanLin (whittlePMLE X f z),
      (whittleDiag n f)⁻¹.toEuclideanLin
        (freqObs z - (freqDesign X).toEuclideanLin (whittlePMLE X f z))⟫ / 2)

/-- Unfolding equation for `whittleFlatSliceEvidence`. -/
theorem whittleFlatSliceEvidence_def {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (f : SpecFun) (z : EuclideanSpace ℝ (Fin n)) : whittleFlatSliceEvidence X f z =
      (2 * Real.pi) ^ (((r : ℝ) - (n : ℝ)) / 2) * (whittleAsympCov X f).det ^ ((1 : ℝ) / 2) *
        (whittleDiag n f).det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪freqObs z - (freqDesign X).toEuclideanLin (whittlePMLE X f z),
          (whittleDiag n f)⁻¹.toEuclideanLin
            (freqObs z - (freqDesign X).toEuclideanLin (whittlePMLE X f z))⟫ / 2) := by rfl

@[simp, grind =]
theorem whittleFlatSliceEvidence_apply {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (f : SpecFun) (z : EuclideanSpace ℝ (Fin n)) : whittleFlatSliceEvidence X f z =
      (2 * Real.pi) ^ (((r : ℝ) - (n : ℝ)) / 2) * (whittleAsympCov X f).det ^ ((1 : ℝ) / 2) *
        (whittleDiag n f).det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪freqObs z - (freqDesign X).toEuclideanLin (whittlePMLE X f z),
          (whittleDiag n f)⁻¹.toEuclideanLin
            (freqObs z - (freqDesign X).toEuclideanLin (whittlePMLE X f z))⟫ / 2) := by rfl

/-- Nonnegativity of `whittleFlatSliceEvidence X f z`. -/
theorem whittleFlatSliceEvidence_nonneg {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    {f : SpecFun} (hf : ∀ ω : SpecDom, 0 < f ω) (hS : (whittlePrecision X f).PosDef)
    (z : EuclideanSpace ℝ (Fin n)) : 0 ≤ whittleFlatSliceEvidence X f z := by
  rw [whittleFlatSliceEvidence_apply, whittleAsympCov_def]
  have := hS.inv.det_pos; have := (whittleDiag_posDef n hf).det_pos; positivity

/-- Strict positivity of `whittleFlatSliceEvidence X f z`. -/
theorem whittleFlatSliceEvidence_pos {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    {f : SpecFun} (hf : ∀ ω : SpecDom, 0 < f ω) (hS : (whittlePrecision X f).PosDef)
    (z : EuclideanSpace ℝ (Fin n)) : 0 < whittleFlatSliceEvidence X f z := by
  rw [whittleFlatSliceEvidence_apply, whittleAsympCov_def]
  have := hS.inv.det_pos; have := (whittleDiag_posDef n hf).det_pos; positivity

private lemma quad_whittleLinear_eq {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (θ : EuclideanSpace ℝ (Fin r)) {f : SpecFun} (hf : ∀ ω : SpecDom, 0 < f ω)
    (hS : (whittlePrecision X f).PosDef) (z : EuclideanSpace ℝ (Fin n)) :
    ⟪freqObs z - (freqDesign X).toEuclideanLin θ,
      (whittleDiag n f)⁻¹.toEuclideanLin (freqObs z - (freqDesign X).toEuclideanLin θ)⟫ =
      ⟪freqObs z - (freqDesign X).toEuclideanLin (whittlePMLE X f z),
        (whittleDiag n f)⁻¹.toEuclideanLin
          (freqObs z - (freqDesign X).toEuclideanLin (whittlePMLE X f z))⟫ +
        ⟪θ - whittlePMLE X f z,
          (whittleAsympCov X f)⁻¹.toEuclideanLin (θ - whittlePMLE X f z)⟫ := by
  have hSP : whittlePrecision X f * whittleAsympCov X f = 1 := by
    rw [whittleAsympCov_def]; exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  have hPS : whittleAsympCov X f * whittlePrecision X f = 1 := by
    rw [whittleAsympCov_def]; exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  have hD_sym := Matrix.isSymmetric_toEuclideanLin_iff.mpr (whittleDiag_posDef n hf).inv.isHermitian
  set w := freqObs z - (freqDesign X).toEuclideanLin (whittlePMLE X f z)
  set d := θ - whittlePMLE X f z
  have hres : ((freqDesign X)ᵀ * (whittleDiag n f)⁻¹).toEuclideanLin w = 0 := by
    dsimp only [w]; rw [LinearMap.map_sub, whittlePMLE_apply, ← toEuclideanLin_mul,
      ← toEuclideanLin_mul]
    have hmat : ((freqDesign X)ᵀ * (whittleDiag n f)⁻¹) *
        (freqDesign X * (whittleAsympCov X f * (freqDesign X)ᵀ * (whittleDiag n f)⁻¹)) =
        (whittlePrecision X f * whittleAsympCov X f) * ((freqDesign X)ᵀ * (whittleDiag n f)⁻¹) := by
      rw [whittlePrecision_def]; simp only [Matrix.mul_assoc]
    simp only [Matrix.mul_assoc] at hmat ⊢
    rw [hmat, ← Matrix.mul_assoc (whittlePrecision X f), hSP, Matrix.one_mul, sub_self]
  have hc1 : ⟪(freqDesign X).toEuclideanLin d, (whittleDiag n f)⁻¹.toEuclideanLin w⟫ = 0 := by
    rw [inner_toEuclideanLin_left, ← toEuclideanLin_mul, hres, inner_zero_right]
  have hc2 : ⟪w, (whittleDiag n f)⁻¹.toEuclideanLin ((freqDesign X).toEuclideanLin d)⟫ = 0 := by
    rw [real_inner_comm, hD_sym ((freqDesign X).toEuclideanLin d) w, hc1]
  have hqd : ⟪(freqDesign X).toEuclideanLin d,
      (whittleDiag n f)⁻¹.toEuclideanLin ((freqDesign X).toEuclideanLin d)⟫ =
      ⟪d, (whittleAsympCov X f)⁻¹.toEuclideanLin d⟫ := by
    rw [inner_toEuclideanLin_left, ← toEuclideanLin_mul, ← toEuclideanLin_mul,
      ← whittlePrecision_def, Matrix.inv_eq_right_inv hPS]
  rw [show freqObs z - (freqDesign X).toEuclideanLin θ = w - (freqDesign X).toEuclideanLin d from
      by dsimp only [w, d]; rw [LinearMap.map_sub]; abel,
    LinearMap.map_sub ((whittleDiag n f)⁻¹.toEuclideanLin), inner_sub_left, inner_sub_right,
    inner_sub_right, hc1, hc2, hqd]; ring

/-- **Gaussian completion-of-square identity** (`BvM.tex` L1001–1006, L1100–1108):
`p_W^n(z | θ, f) = whittleFlatSliceEvidence X f z * N_r(θ̂_n(f), Σ_n(f))(θ)`. -/
theorem whittleLinearPDFReal_eq_mul_gaussianPDFReal {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (θ : EuclideanSpace ℝ (Fin r)) {f : SpecFun} (hf : ∀ ω : SpecDom, 0 < f ω)
    (hS : (whittlePrecision X f).PosDef) (z : EuclideanSpace ℝ (Fin n)) :
    whittleLinearPDFReal X θ f z = whittleFlatSliceEvidence X f z *
      TauCeti.Probability.multivariateGaussianPDFReal (whittlePMLE X f z) (whittleAsympCov X f) θ :=
  by
  have hCov_det : 0 < (whittleAsympCov X f).det := by rw [whittleAsympCov_def]; exact hS.inv.det_pos
  have hquad := quad_whittleLinear_eq X θ hf hS z
  rw [whittleLinearPDFReal_apply, whittleFlatSliceEvidence_apply,
    TauCeti.Probability.multivariateGaussianPDFReal_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp only [Fintype.card_fin]
  have hpi : (2 * Real.pi) ^ (((r : ℝ) - (n : ℝ)) / 2) * (2 * Real.pi) ^ (-(r : ℝ) / 2) =
      (2 * Real.pi) ^ (-(n : ℝ) / 2) := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
  have hdet : (whittleAsympCov X f).det ^ ((1 : ℝ) / 2) *
      (whittleAsympCov X f).det ^ (-1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hCov_det, show (1 : ℝ) / 2 + (-1 / 2 : ℝ) = 0 by norm_num, Real.rpow_zero]
  set w := freqObs z - (freqDesign X).toEuclideanLin (whittlePMLE X f z)
  set d := θ - whittlePMLE X f z
  have hexp : Real.exp (-⟪w, (whittleDiag n f)⁻¹.toEuclideanLin w⟫ / 2) *
      Real.exp (-⟪d, (whittleAsympCov X f)⁻¹.toEuclideanLin d⟫ / 2) =
      Real.exp (-⟪freqObs z - (freqDesign X).toEuclideanLin θ,
        (whittleDiag n f)⁻¹.toEuclideanLin (freqObs z - (freqDesign X).toEuclideanLin θ)⟫ / 2) := by
    rw [← Real.exp_add, show -⟪w, (whittleDiag n f)⁻¹.toEuclideanLin w⟫ / 2 +
        -⟪d, (whittleAsympCov X f)⁻¹.toEuclideanLin d⟫ / 2 = -(⟪w,
        (whittleDiag n f)⁻¹.toEuclideanLin w⟫ + ⟪d, (whittleAsympCov X f)⁻¹.toEuclideanLin d⟫) / 2
      by ring, ← hquad]
  calc _ = ((2 * Real.pi) ^ (((r : ℝ) - (n : ℝ)) / 2) * (2 * Real.pi) ^ (-(r : ℝ) / 2)) *
          ((whittleAsympCov X f).det ^ ((1 : ℝ) / 2) * (whittleAsympCov X f).det ^ (-1 / 2 : ℝ)) *
          (whittleDiag n f).det ^ (-(1 : ℝ) / 2) *
          (Real.exp (-⟪w, (whittleDiag n f)⁻¹.toEuclideanLin w⟫ / 2) *
            Real.exp (-⟪d, (whittleAsympCov X f)⁻¹.toEuclideanLin d⟫ / 2)) := by
        rw [hpi, hdet, mul_one, hexp]
    _ = _ := by ring

/-- Slice set integral of `whittleLinearPDFReal` over `θ ∈ E` under Lebesgue measure. -/
theorem setLIntegral_whittleLinearPDFReal_volume {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    {f : SpecFun} (hf : ∀ ω : SpecDom, 0 < f ω) (hS : (whittlePrecision X f).PosDef)
    (z : EuclideanSpace ℝ (Fin n)) (E : Set (EuclideanSpace ℝ (Fin r))) :
    ∫⁻ θ in E, ENNReal.ofReal (whittleLinearPDFReal X θ f z) ∂volume =
      ENNReal.ofReal (whittleFlatSliceEvidence X f z) *
        (multivariateGaussian (whittlePMLE X f z) (whittleAsympCov X f)) E := by
  have hCov_pd : (whittleAsympCov X f).PosDef := by rw [whittleAsympCov_def]; exact hS.inv
  rw [show (fun θ ↦ ENNReal.ofReal (whittleLinearPDFReal X θ f z)) = fun θ ↦
      ENNReal.ofReal (whittleFlatSliceEvidence X f z) * TauCeti.Probability.multivariateGaussianPDF
        (whittlePMLE X f z) (whittleAsympCov X f) θ from funext fun θ ↦ by
      rw [whittleLinearPDFReal_eq_mul_gaussianPDFReal X θ hf hS z,
        ENNReal.ofReal_mul (whittleFlatSliceEvidence_nonneg X hf hS z),
        TauCeti.Probability.multivariateGaussianPDF_def],
    MeasureTheory.lintegral_const_mul _
      (TauCeti.Probability.measurable_multivariateGaussianPDF _ _),
    ← MeasureTheory.withDensity_apply',
    ← TauCeti.Probability.multivariateGaussian_eq_withDensity hCov_pd]

/-- Full Lebesgue integral `∫⁻ θ, ENNReal.ofReal (whittleLinearPDFReal X θ f z) ∂volume`. -/
theorem lintegral_whittleLinearPDFReal_volume {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    {f : SpecFun} (hf : ∀ ω : SpecDom, 0 < f ω) (hS : (whittlePrecision X f).PosDef)
    (z : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ θ, ENNReal.ofReal (whittleLinearPDFReal X θ f z) ∂volume =
      ENNReal.ofReal (whittleFlatSliceEvidence X f z) := by
  have hCov_pd : (whittleAsympCov X f).PosDef := by rw [whittleAsympCov_def]; exact hS.inv
  have : IsProbabilityMeasure (multivariateGaussian (whittlePMLE X f z) (whittleAsympCov X f)) :=
    inferInstance
  simpa using setLIntegral_whittleLinearPDFReal_volume X hf hS z Set.univ

/-- Reduction of the flat-prior joint Whittle posterior tail probability on `E_θ ×ˢ H_n` to a
uniform conditional Gaussian tail bound (`\label{eq:marginalParametricFlat:toShow}`). -/
theorem flatWhittleJointPosterior_real_prod_le {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (α β : ℝ → ℝ) (p : ℕ → ℝ) {τ₀ τ₁ : ℝ} (hτ₀ : 0 < τ₀)
    (hgram : (Xᵀ * X).PosDef) (z : EuclideanSpace ℝ (Fin n))
    (E_θ : Set (EuclideanSpace ℝ (Fin r))) {H_n : Set SpecFun}
    (hH_meas : MeasurableSet H_n) (hH_sub : H_n ⊆ specTruncSet τ₀ τ₁) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ f ∈ H_n,
      (multivariateGaussian (whittlePMLE X f z) (whittleAsympCov X f)).real E_θ ≤ B) :
    (flatWhittleJointPosterior X α β p τ₀ τ₁ z).real (E_θ ×ˢ H_n) ≤ B := by
  let πf := truncBernsteinGammaPrior α β p τ₀ τ₁
  have : IsFiniteMeasure πf := by
    dsimp only [πf]; rw [truncBernsteinGammaPrior_def]; infer_instance
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin r))).prod πf
  let L : EuclideanSpace ℝ (Fin r) × SpecFun → ℝ≥0∞ :=
    fun q ↦ ENNReal.ofReal (whittleLinearPDFReal X q.1 q.2 z)
  have hL_meas : Measurable L := (measurable_whittleLinearPDFReal_prod X z).ennreal_ofReal
  have hden : ∫⁻ q, L q ∂μ = ∫⁻ f, ∫⁻ θ, L (θ, f) ∂volume ∂πf :=
    lintegral_prod_symm L hL_meas.aemeasurable
  have hpt : ∀ f ∈ H_n, ∫⁻ θ in E_θ, L (θ, f) ∂volume ≤
      (∫⁻ θ, L (θ, f) ∂volume) * ENNReal.ofReal B := fun f hfH ↦ by
    have hf_pos : ∀ ω : SpecDom, 0 < f ω :=
      fun ω ↦ hτ₀.trans_le ((mem_specTruncSet_iff.mp (hH_sub hfH)).2.1 ω)
    have hS := whittlePrecision_posDef hgram hf_pos
    have hCov_pd : (whittleAsympCov X f).PosDef := by rw [whittleAsympCov_def]; exact hS.inv
    have : IsProbabilityMeasure (multivariateGaussian (whittlePMLE X f z) (whittleAsympCov X f)) :=
      inferInstance
    rw [setLIntegral_whittleLinearPDFReal_volume X hf_pos hS z E_θ,
      lintegral_whittleLinearPDFReal_volume X hf_pos hS z, ← MeasureTheory.ofReal_measureReal]
    gcongr; exact hbound f hfH
  have hnum : ∫⁻ q in E_θ ×ˢ H_n, L q ∂μ ≤ (∫⁻ q, L q ∂μ) * ENNReal.ofReal B := by
    rw [setLIntegral_prod_symm L hL_meas.aemeasurable]
    calc ∫⁻ f in H_n, ∫⁻ θ in E_θ, L (θ, f) ∂volume ∂πf
        ≤ ∫⁻ f in H_n, (∫⁻ θ, L (θ, f) ∂volume) * ENNReal.ofReal B ∂πf :=
          MeasureTheory.lintegral_mono_ae ((ae_restrict_iff' hH_meas).mpr (ae_of_all _ hpt))
      _ ≤ ∫⁻ f, (∫⁻ θ, L (θ, f) ∂volume) * ENNReal.ofReal B ∂πf := setLIntegral_le_lintegral _ _
      _ = (∫⁻ q, L q ∂μ) * ENNReal.ofReal B := by
          rw [MeasureTheory.lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← hden]
  have hmeas : (flatWhittleJointPosterior X α β p τ₀ τ₁ z) (E_θ ×ˢ H_n) ≤ ENNReal.ofReal B := by
    rw [flatWhittleJointPosterior_def, densityPosterior_def, smul_apply, smul_eq_mul,
      MeasureTheory.withDensity_apply']
    calc (∫⁻ q, L q ∂μ)⁻¹ * ∫⁻ q in E_θ ×ˢ H_n, L q ∂μ
        ≤ (∫⁻ q, L q ∂μ)⁻¹ * ((∫⁻ q, L q ∂μ) * ENNReal.ofReal B) := by gcongr
      _ = ((∫⁻ q, L q ∂μ)⁻¹ * ∫⁻ q, L q ∂μ) * ENNReal.ofReal B := by rw [mul_assoc]
      _ ≤ 1 * ENNReal.ofReal B := by gcongr; exact ENNReal.inv_mul_le_one _
      _ = ENNReal.ofReal B := one_mul _
  rw [measureReal_def]
  simpa only [ENNReal.toReal_ofReal hB] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas

end SliceEvidence

/-! ### 2. Loewner Order Bounds, Covariance Trace, and Conditional Gaussian Moments -/

section LoewnerAndMoments

private lemma inv_smul_posDef {r : ℕ} {c : ℝ} (hc : c ≠ 0)
    {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosDef) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')]

private lemma matrix_le_conjTranspose_mul_mul {n r : ℕ} (C : Matrix (Fin n) (Fin r) ℝ)
    {A B : Matrix (Fin n) (Fin n) ℝ} (hAB : A ≤ B) : Cᵀ * A * C ≤ Cᵀ * B * C := by
  rw [Matrix.le_iff] at hAB ⊢
  rw [show Cᵀ * B * C - Cᵀ * A * C = Cᵀ * (B - A) * C by rw [← Matrix.sub_mul, ← Matrix.mul_sub]]
  exact posSemidef_transpose_mul_mul_same C hAB

/-- Loewner sandwich `\label{eq:loewner_bound_on_sigma_n}`:
`2π τ₀ (Xᵀ X)⁻¹ ⪯ Σ_n(f) ⪯ 2π τ₁ (Xᵀ X)⁻¹`. -/
theorem loewner_whittleAsympCov_bounds {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    {f : SpecFun} {τ₀ τ₁ : ℝ} (hτ₀ : 0 < τ₀) (hgram : (Xᵀ * X).PosDef)
    (hf : ∀ ω : SpecDom, τ₀ ≤ f ω ∧ f ω ≤ τ₁) :
    (2 * Real.pi * τ₀) • (Xᵀ * X)⁻¹ ≤ whittleAsympCov X f ∧
      whittleAsympCov X f ≤ (2 * Real.pi * τ₁) • (Xᵀ * X)⁻¹ := by
  have hτ₁ : 0 < τ₁ := hτ₀.trans_le ((hf zeroSpecDom).1.trans (hf zeroSpecDom).2)
  have hf_pos : ∀ ω : SpecDom, 0 < f ω := fun ω ↦ hτ₀.trans_le (hf ω).1
  have h1 : ∀ c : ℝ, c • (1 : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal fun _ ↦ c :=
    fun c ↦ by ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  have hD_lo : (2 * Real.pi * τ₁)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ (whittleDiag n f)⁻¹ := by
    rw [whittleDiag_inv n hf_pos, h1, Matrix.le_iff, Matrix.diagonal_sub]
    exact Matrix.PosSemidef.diagonal fun k ↦ sub_nonneg.mpr <|
      inv_anti₀ (mul_pos (by positivity) (hf_pos _))
        (mul_le_mul_of_nonneg_left (hf _).2 (by positivity))
  have hD_hi : (whittleDiag n f)⁻¹ ≤ (2 * Real.pi * τ₀)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [whittleDiag_inv n hf_pos, h1, Matrix.le_iff, Matrix.diagonal_sub]
    exact Matrix.PosSemidef.diagonal fun k ↦ sub_nonneg.mpr <|
      inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (hf _).1 (by positivity))
  have hS_lo : (2 * Real.pi * τ₁)⁻¹ • (Xᵀ * X) ≤ whittlePrecision X f := by
    have h := matrix_le_conjTranspose_mul_mul (freqDesign X) hD_lo
    rwa [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, freqDesign_transpose_mul_self,
      ← whittlePrecision_def] at h
  have hS_hi : whittlePrecision X f ≤ (2 * Real.pi * τ₀)⁻¹ • (Xᵀ * X) := by
    have h := matrix_le_conjTranspose_mul_mul (freqDesign X) hD_hi
    rwa [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, freqDesign_transpose_mul_self,
      ← whittlePrecision_def] at h
  have hinv_lo := (whittlePrecision_posDef hgram hf_pos).inv_le_inv hS_hi
  have hinv_hi := (hgram.smul (by positivity : 0 < (2 * Real.pi * τ₁)⁻¹)).inv_le_inv hS_lo
  rw [inv_smul_posDef (by positivity) hgram, inv_inv] at hinv_lo hinv_hi
  exact ⟨by rwa [whittleAsympCov_def], by rwa [whittleAsympCov_def]⟩

/-- Second moment `∫ ‖X (θ - θ₀)‖² dN_r(θhat, S) = tr(X S Xᵀ) + ‖X (θhat - θ₀)‖²`. -/
theorem integral_sq_norm_design_multivariateGaussian {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (θ₀ θhat : EuclideanSpace ℝ (Fin r)) {S : Matrix (Fin r) (Fin r) ℝ} (hS : S.PosSemidef) :
    ∫ θ, ‖X.toEuclideanLin (θ - θ₀)‖ ^ 2 ∂multivariateGaussian θhat S =
      (X * S * Xᵀ).trace + ‖X.toEuclideanLin (θhat - θ₀)‖ ^ 2 := by
  let φ : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n) :=
    fun θ ↦ X.toEuclideanLin θ + (-X.toEuclideanLin θ₀)
  have h_cont : Continuous φ := (LinearMap.continuous_of_finiteDimensional _).add continuous_const
  have hXSX : (X * S * Xᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same X
  rw [show (fun θ ↦ ‖X.toEuclideanLin (θ - θ₀)‖ ^ 2) = fun θ ↦ (fun y ↦ ‖y‖ ^ 2) (φ θ) from by
      ext θ; dsimp only [φ]; rw [LinearMap.map_sub, sub_eq_add_neg],
    ← MeasureTheory.integral_map h_cont.aemeasurable
      (by fun_prop : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2)).aestronglyMeasurable,
    show (multivariateGaussian θhat S).map φ =
      multivariateGaussian (X.toEuclideanLin θhat - X.toEuclideanLin θ₀) (X * S * Xᵀ) from by
      simpa only [sub_eq_add_neg] using
        TauCeti.Probability.map_affine_multivariateGaussian θhat hS X (-X.toEuclideanLin θ₀)]
  have hmom := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
    (multivariateGaussian (X.toEuclideanLin θhat - X.toEuclideanLin θ₀) (X * S * Xᵀ))
    IsGaussian.memLp_two_id 0
  simp only [sub_zero] at hmom
  rw [hmom, ProbabilityTheory.integral_id_multivariateGaussian,
    TauCeti.Probability.covMatrix_multivariateGaussian _ hXSX, ← LinearMap.map_sub, add_comm]

/-- Second moment `∫ ‖y‖² dN(0, S) = tr(S)` for a centered Gaussian with `S.PosSemidef`. -/
theorem integral_sq_norm_multivariateGaussian_zero {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    ∫ y : EuclideanSpace ℝ (Fin n), ‖y‖ ^ 2 ∂multivariateGaussian 0 S = S.trace := by
  simpa [toEuclideanLin_one] using
    integral_sq_norm_design_multivariateGaussian (1 : Matrix (Fin n) (Fin n) ℝ) 0 0 hS

/-- Conditional Chebyshev tail bound (`\label{eq:hat_prob_upperbound}`). -/
theorem multivariateGaussian_design_norm_ge_le {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (θ₀ θhat : EuclideanSpace ℝ (Fin r)) {S : Matrix (Fin r) (Fin r) ℝ} (hS : S.PosSemidef)
    {M : ℝ} (hM : 0 < M) :
    (multivariateGaussian θhat S).real {θ | M ≤ ‖X.toEuclideanLin (θ - θ₀)‖} ≤
      ((X * S * Xᵀ).trace + ‖X.toEuclideanLin (θhat - θ₀)‖ ^ 2) / M ^ 2 := by
  let φ : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n) :=
    fun θ ↦ X.toEuclideanLin θ + (-X.toEuclideanLin θ₀)
  have h_cont : Continuous φ := (LinearMap.continuous_of_finiteDimensional _).add continuous_const
  have hint : Integrable (fun θ ↦ ‖X.toEuclideanLin (θ - θ₀)‖ ^ 2)
      (multivariateGaussian θhat S) := by
    rw [show (fun θ ↦ ‖X.toEuclideanLin (θ - θ₀)‖ ^ 2) = fun θ ↦ (fun y ↦ ‖y‖ ^ 2) (φ θ) from by
        ext θ; dsimp only [φ]; rw [LinearMap.map_sub, sub_eq_add_neg]]
    refine (MeasureTheory.integrable_map_measure
      (by fun_prop : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2)).aestronglyMeasurable
      h_cont.aemeasurable).mp ?_
    rw [show (multivariateGaussian θhat S).map φ =
        multivariateGaussian (X.toEuclideanLin θhat + -X.toEuclideanLin θ₀) (X * S * Xᵀ) from
      TauCeti.Probability.map_affine_multivariateGaussian θhat hS X (-X.toEuclideanLin θ₀)]
    exact (IsGaussian.memLp_two_id (μ := multivariateGaussian _ (X * S * Xᵀ))).integrable_norm_pow
      two_ne_zero
  have hcheb := TauCeti.meas_ge_le_integral_norm_sq_div_sq hint hM
  rw [integral_sq_norm_design_multivariateGaussian X θ₀ θhat hS] at hcheb
  have hXSX : (X * S * Xᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same X
  have htr_nn : 0 ≤ (X * S * Xᵀ).trace := Finset.sum_nonneg fun k _ ↦ hXSX.diag_nonneg
  rw [measureReal_def]
  simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤
    ((X * S * Xᵀ).trace + ‖X.toEuclideanLin (θhat - θ₀)‖ ^ 2) / M ^ 2)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb

/-- Chebyshev tail bound `(N(0, S)).real {y | M ≤ ‖y‖} ≤ tr(S) / M²` for `M > 0`. -/
theorem multivariateGaussian_zero_norm_ge_le {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {M : ℝ} (hM : 0 < M) :
    (multivariateGaussian 0 S).real {y | M ≤ ‖y‖} ≤ S.trace / M ^ 2 := by
  simpa [toEuclideanLin_one] using
    multivariateGaussian_design_norm_ge_le (1 : Matrix (Fin n) (Fin n) ℝ) 0 0 hS hM

/-- Chebyshev ball-complement tail bound `(N_r(m, S)).real {θ | M ≤ ‖θ - m‖} ≤ tr(S) / M²`. -/
theorem multivariateGaussian_norm_sub_ge_le {r : ℕ} (m : EuclideanSpace ℝ (Fin r))
    {S : Matrix (Fin r) (Fin r) ℝ} (hS : S.PosSemidef) {M : ℝ} (hM : 0 < M) :
    (multivariateGaussian m S).real {θ | M ≤ ‖θ - m‖} ≤ S.trace / M ^ 2 := by
  simpa [toEuclideanLin_one] using
    multivariateGaussian_design_norm_ge_le (1 : Matrix (Fin r) (Fin r) ℝ) m m hS hM

/-- Trace bound `tr(X Σ_n(f) Xᵀ) ≤ 2π r τ₁` (`BvM.tex` L1014–1018). -/
theorem trace_freqDesign_mul_whittleAsympCov_le {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    {f : SpecFun} {τ₁ : ℝ} (hf_pos : ∀ ω : SpecDom, 0 < f ω) (hf_hi : ∀ ω : SpecDom, f ω ≤ τ₁)
    (hS : (whittlePrecision X f).PosDef) :
    (X * whittleAsympCov X f * Xᵀ).trace ≤ 2 * Real.pi * (r : ℝ) * τ₁ := by
  have hCov_pd : (whittleAsympCov X f).PosDef := by rw [whittleAsympCov_def]; exact hS.inv
  let M := freqDesign X * whittleAsympCov X f * (freqDesign X)ᵀ
  have hM_psd : M.PosSemidef := by
    simpa only [M, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hCov_pd.posSemidef.mul_mul_conjTranspose_same (freqDesign X)
  have htr_eq : M.trace = (X * whittleAsympCov X f * Xᵀ).trace := by
    dsimp only [M]; rw [freqDesign_def, Matrix.transpose_mul, show
      realDFTMatrix n * X * whittleAsympCov X f * (Xᵀ * (realDFTMatrix n)ᵀ) =
        (realDFTMatrix n * (X * whittleAsympCov X f * Xᵀ)) * (realDFTMatrix n)ᵀ by
      simp only [Matrix.mul_assoc], Matrix.trace_mul_comm, ← Matrix.mul_assoc (realDFTMatrix n)ᵀ,
      transpose_mul_realDFTMatrix, Matrix.one_mul]
  have htr_mul : ((whittleDiag n f)⁻¹ * M).trace = (r : ℝ) := by
    calc ((whittleDiag n f)⁻¹ * M).trace
        = (whittlePrecision X f * whittleAsympCov X f).trace := by
          dsimp only [M]; rw [← Matrix.mul_assoc (whittleDiag n f)⁻¹, Matrix.trace_mul_comm,
            whittlePrecision_def]; simp only [Matrix.mul_assoc]
      _ = (r : ℝ) := by
          rw [whittleAsympCov_def, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hS.det_pos.ne')]
          simp
  rw [← htr_eq]
  calc M.trace = ∑ k : Fin n, M k k := rfl
    _ ≤ ∑ k : Fin n, (2 * Real.pi * τ₁) * ((whittleDiag n f)⁻¹ * M) k k :=
        Finset.sum_le_sum fun k _ ↦ by
          have hk : ((whittleDiag n f)⁻¹ * M) k k = (2 * Real.pi * f (whittleFreq n k))⁻¹ * M k k :=
            by rw [whittleDiag_inv n hf_pos, Matrix.diagonal_mul]
          have hMkk : 0 ≤ M k k := hM_psd.diag_nonneg
          have hfk : 0 < 2 * Real.pi * f (whittleFreq n k) := by
            have := hf_pos (whittleFreq n k); positivity
          calc M k k = (2 * Real.pi * f (whittleFreq n k)) * ((whittleDiag n f)⁻¹ * M) k k := by
                rw [hk, mul_inv_cancel_left₀ hfk.ne']
            _ ≤ (2 * Real.pi * τ₁) * ((whittleDiag n f)⁻¹ * M) k k :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hf_hi _) (by positivity))
                  (by rw [hk]; positivity)
    _ = 2 * Real.pi * (r : ℝ) * τ₁ := by
        rw [← Finset.mul_sum]; change (2 * Real.pi * τ₁) * ((whittleDiag n f)⁻¹ * M).trace = _
        rw [htr_mul]; ring

private lemma norm_sq_toEuclideanLin_le_of_le_smul_one {r : ℕ}
    {M : Matrix (Fin r) (Fin r) ℝ} (hM : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    (hMc : M ≤ c • (1 : Matrix (Fin r) (Fin r) ℝ)) (w : EuclideanSpace ℝ (Fin r)) :
    ‖M.toEuclideanLin w‖ ^ 2 ≤ c ^ 2 * ‖w‖ ^ 2 := by
  have hquad : ∀ v : EuclideanSpace ℝ (Fin r), ⟪v, M.toEuclideanLin v⟫ ≤ c * ‖v‖ ^ 2 := fun v ↦ by
    have hnn := inner_toEuclideanLin_nn (Matrix.le_iff.mp hMc) v
    rw [toEuclideanLin_sub, toEuclideanLin_smul, toEuclideanLin_one, inner_sub_right,
      inner_smul_right, real_inner_self_eq_norm_sq] at hnn; linarith
  set R := CFC.sqrt M
  have hR_tr : Rᵀ = R := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg M)).isHermitian.eq
  have hR_sq : R * R = M := CFC.sqrt_mul_sqrt_self M hM.nonneg
  calc ‖M.toEuclideanLin w‖ ^ 2
      = ‖R.toEuclideanLin (R.toEuclideanLin w)‖ ^ 2 := by rw [← toEuclideanLin_mul, hR_sq]
    _ = ⟪R.toEuclideanLin w, M.toEuclideanLin (R.toEuclideanLin w)⟫ := by
        rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_left, hR_tr,
          ← toEuclideanLin_mul, hR_sq]
    _ ≤ c * ‖R.toEuclideanLin w‖ ^ 2 := hquad _
    _ = c * ⟪w, M.toEuclideanLin w⟫ := by
        rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_left, hR_tr,
          ← toEuclideanLin_mul, hR_sq]
    _ ≤ c * (c * ‖w‖ ^ 2) := mul_le_mul_of_nonneg_left (hquad w) hc
    _ = c ^ 2 * ‖w‖ ^ 2 := by ring

/-- Loewner upper bound `(Xᵀ X)⁻¹ ⪯ (λ_min(Xᵀ X))⁻¹ I_r`. -/
theorem gram_inv_le_minEigenvalue_inv_smul_one {n r : ℕ} [NeZero r]
    (X : Matrix (Fin n) (Fin r) ℝ) (hgram : (Xᵀ * X).PosDef) :
    (Xᵀ * X)⁻¹ ≤ ((isHermitian_gram X).minEigenvalue)⁻¹ • (1 : Matrix (Fin r) (Fin r) ℝ) := by
  set lmin := (isHermitian_gram X).minEigenvalue; have hl_pos : 0 < lmin := hgram.minEigenvalue_pos
  have hlo : lmin • (1 : Matrix (Fin r) (Fin r) ℝ) ≤ Xᵀ * X := by
    rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(isHermitian_gram X).sub (Matrix.isHermitian_one.smul (star_trivial lmin)), fun x ↦ ?_⟩
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
    have h := (isHermitian_gram X).minEigenvalue_mul_norm_sq_le_re_inner (WithLp.toLp 2 x)
    rw [EuclideanSpace.norm_sq_eq] at h
    simpa only [← sq, RCLike.re_to_real, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.toLpLin_apply, Real.norm_eq_abs, sq_abs, dotProduct, mul_comm] using h
  simpa only [inv_smul_posDef hl_pos.ne' Matrix.PosDef.one, inv_one] using
    (Matrix.PosDef.one.smul hl_pos).inv_le_inv hlo

/-- Hermitian symmetry of `whittleAsympCov X f` whenever `(whittlePrecision X f).PosDef`. -/
theorem isHermitian_whittleAsympCov {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    {f : SpecFun} (hS : (whittlePrecision X f).PosDef) : (whittleAsympCov X f).IsHermitian := by
  rw [whittleAsympCov_def]; exact hS.inv.isHermitian

private lemma whittleAsympCov_le_smul_one {n r : ℕ} [NeZero r] (X : Matrix (Fin n) (Fin r) ℝ)
    {f : SpecFun} {τ₀ τ₁ : ℝ} (hτ₀ : 0 < τ₀) (hgram : (Xᵀ * X).PosDef)
    (hf : ∀ ω : SpecDom, τ₀ ≤ f ω ∧ f ω ≤ τ₁) :
    whittleAsympCov X f ≤
      ((2 * Real.pi * τ₁) * ((isHermitian_gram X).minEigenvalue)⁻¹) •
        (1 : Matrix (Fin r) (Fin r) ℝ) := by
  have hτ₁ : 0 < τ₁ := hτ₀.trans_le ((hf zeroSpecDom).1.trans (hf zeroSpecDom).2)
  refine (loewner_whittleAsympCov_bounds X hτ₀ hgram hf).2.trans ?_
  have hG := (Matrix.le_iff.mp (gram_inv_le_minEigenvalue_inv_smul_one X hgram)).smul
    (by positivity : 0 ≤ 2 * Real.pi * τ₁)
  rw [smul_sub, smul_smul] at hG; exact Matrix.le_iff.mpr hG

/-- Maximum-eigenvalue upper bound `λ_max(Σ_n(f)) ≤ 2π τ₁ / λ_min(Xᵀ X)`. -/
theorem maxEigenvalue_whittleAsympCov_le {n r : ℕ} [NeZero r] (X : Matrix (Fin n) (Fin r) ℝ)
    {f : SpecFun} {τ₀ τ₁ : ℝ} (hτ₀ : 0 < τ₀) (hgram : (Xᵀ * X).PosDef)
    (hf : ∀ ω : SpecDom, τ₀ ≤ f ω ∧ f ω ≤ τ₁) (hS : (whittlePrecision X f).PosDef) :
    (isHermitian_whittleAsympCov X hS).maxEigenvalue ≤
      (2 * Real.pi * τ₁) * ((isHermitian_gram X).minEigenvalue)⁻¹ := by
  have hCov_herm := isHermitian_whittleAsympCov X hS
  obtain ⟨i, hi⟩ := hCov_herm.isGreatest_range_eigenvalues_maxEigenvalue.1
  set v := hCov_herm.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hCov_herm.eigenvectorBasis.orthonormal.1 i
  have hv_eq : ⟪v, (whittleAsympCov X f).toEuclideanLin v⟫ = hCov_herm.maxEigenvalue := by
    rw [hCov_herm.toEuclideanLin_eigenvectorBasis i, RCLike.ofReal_real_eq_id, id_eq,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one, hi]
  have hnn := inner_toEuclideanLin_nn
    (Matrix.le_iff.mp (whittleAsympCov_le_smul_one X hτ₀ hgram hf)) v
  rw [toEuclideanLin_sub, toEuclideanLin_smul, toEuclideanLin_one, inner_sub_right,
    inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one, hv_eq] at hnn
  linarith

private lemma whittlePMLE_sub_eq {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin r)) {f : SpecFun} (hS : (whittlePrecision X f).PosDef)
    (z : EuclideanSpace ℝ (Fin n)) :
    whittlePMLE X f z - θ₀ = (whittleAsympCov X f).toEuclideanLin
      (((freqDesign X)ᵀ * (whittleDiag n f)⁻¹).toEuclideanLin
        (freqObs z - (freqDesign X).toEuclideanLin θ₀)) := by
  have h1 : whittleAsympCov X f * (((freqDesign X)ᵀ * (whittleDiag n f)⁻¹) * freqDesign X) = 1 := by
    rw [← whittlePrecision_def, whittleAsympCov_def]
    exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  calc whittlePMLE X f z - θ₀
      = (whittleAsympCov X f * ((freqDesign X)ᵀ * (whittleDiag n f)⁻¹)).toEuclideanLin (freqObs z) -
          (whittleAsympCov X f *
            (((freqDesign X)ᵀ * (whittleDiag n f)⁻¹) * freqDesign X)).toEuclideanLin θ₀ := by
        rw [whittlePMLE_apply, Matrix.mul_assoc (whittleAsympCov X f), h1, toEuclideanLin_one]
    _ = _ := by
        rw [toEuclideanLin_mul (whittleAsympCov X f), toEuclideanLin_mul (whittleAsympCov X f),
          ← LinearMap.map_sub, toEuclideanLin_mul ((freqDesign X)ᵀ * (whittleDiag n f)⁻¹),
          ← LinearMap.map_sub]

/-- Norm bound for the PMLE centering error:
`‖θ̂_n(f) - θ₀‖ ≤ (2π τ₁ / λ_min(Xᵀ X)) * ‖X̃ᵀ D_n(f)⁻¹ ẽ_n‖`. -/
theorem norm_whittlePMLE_sub_le {n r : ℕ} [NeZero r] (X : Matrix (Fin n) (Fin r) ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin r)) {f : SpecFun} {τ₀ τ₁ : ℝ}
    (hτ₀ : 0 < τ₀) (hgram : (Xᵀ * X).PosDef) (hf : ∀ ω : SpecDom, τ₀ ≤ f ω ∧ f ω ≤ τ₁)
    (z : EuclideanSpace ℝ (Fin n)) :
    ‖whittlePMLE X f z - θ₀‖ ≤
      ((2 * Real.pi * τ₁) * ((isHermitian_gram X).minEigenvalue)⁻¹) *
        ‖((freqDesign X)ᵀ * (whittleDiag n f)⁻¹).toEuclideanLin
          (freqObs z - (freqDesign X).toEuclideanLin θ₀)‖ := by
  have hτ₁ : 0 < τ₁ := hτ₀.trans_le ((hf zeroSpecDom).1.trans (hf zeroSpecDom).2)
  have hS := whittlePrecision_posDef hgram (fun ω ↦ hτ₀.trans_le (hf ω).1)
  have hCov_pd : (whittleAsympCov X f).PosDef := by rw [whittleAsympCov_def]; exact hS.inv
  have hc_nn : 0 ≤ (2 * Real.pi * τ₁) * ((isHermitian_gram X).minEigenvalue)⁻¹ := by
    have := hgram.minEigenvalue_pos; positivity
  rw [whittlePMLE_sub_eq X θ₀ hS z]
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hc_nn (norm_nonneg _)) ?_
  rw [mul_pow]
  exact norm_sq_toEuclideanLin_le_of_le_smul_one hCov_pd.posSemidef hc_nn
    (whittleAsympCov_le_smul_one X hτ₀ hgram hf) _

private lemma norm_sq_freqDesign_mul_whittleAsympCov_le {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    {f : SpecFun} {τ₀ τ₁ : ℝ} (hτ₀ : 0 < τ₀) (hgram : (Xᵀ * X).PosDef)
    (hf : ∀ ω : SpecDom, τ₀ ≤ f ω ∧ f ω ≤ τ₁) (u : EuclideanSpace ℝ (Fin r)) :
    ‖(freqDesign X).toEuclideanLin ((whittleAsympCov X f).toEuclideanLin u)‖ ^ 2 ≤
      (2 * Real.pi * τ₁) ^ 2 * ⟪u, (Xᵀ * X)⁻¹.toEuclideanLin u⟫ := by
  have hτ₁ : 0 < τ₁ := hτ₀.trans_le ((hf zeroSpecDom).1.trans (hf zeroSpecDom).2)
  have hCov_pd : (whittleAsympCov X f).PosDef := by
    rw [whittleAsympCov_def]
    exact (whittlePrecision_posDef hgram (fun ω ↦ hτ₀.trans_le (hf ω).1)).inv
  set G := Xᵀ * X; set R := CFC.sqrt G
  have hR_tr : Rᵀ = R := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg G)).isHermitian.eq
  have hR_sq : R * R = G := CFC.sqrt_mul_sqrt_self G hgram.posSemidef.nonneg
  have hR_unit : IsUnit R.det := isUnit_iff_ne_zero.mpr fun h ↦ by
    have hp := hgram.det_pos; rw [← hR_sq, Matrix.det_mul, h, mul_zero] at hp; exact lt_irrefl 0 hp
  have hR_inv := Matrix.mul_nonsing_inv R hR_unit
  have hRGinvR : R * G⁻¹ * R = 1 := by
    rw [show G⁻¹ = R⁻¹ * R⁻¹ by rw [← hR_sq, Matrix.mul_inv_rev], ← Matrix.mul_assoc, hR_inv,
      Matrix.one_mul, Matrix.nonsing_inv_mul R hR_unit]
  set CovTilde := R * whittleAsympCov X f * R
  have hCovTilde_psd : CovTilde.PosSemidef := by
    simpa only [CovTilde, Matrix.conjTranspose_eq_transpose_of_trivial, hR_tr] using
      hCov_pd.posSemidef.conjTranspose_mul_mul_same R
  have hCovTilde_le : CovTilde ≤ (2 * Real.pi * τ₁) • (1 : Matrix (Fin r) (Fin r) ℝ) := by
    have hconj :=
      matrix_le_conjTranspose_mul_mul R (loewner_whittleAsympCov_bounds X hτ₀ hgram hf).2
    rwa [hR_tr, Matrix.mul_smul, Matrix.smul_mul, hRGinvR] at hconj
  set w := R⁻¹.toEuclideanLin u
  have hRw : R.toEuclideanLin w = u := by
    dsimp only [w]; rw [← toEuclideanLin_mul, hR_inv, toEuclideanLin_one]
  have hnorm_w : ‖w‖ ^ 2 = ⟪u, G⁻¹.toEuclideanLin u⟫ := by
    dsimp only [w]; rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_left,
      Matrix.transpose_nonsing_inv, hR_tr, ← toEuclideanLin_mul, ← Matrix.mul_inv_rev, hR_sq]
  calc ‖(freqDesign X).toEuclideanLin ((whittleAsympCov X f).toEuclideanLin u)‖ ^ 2
      = ‖X.toEuclideanLin ((whittleAsympCov X f).toEuclideanLin u)‖ ^ 2 := by
        rw [norm_freqDesign_mul]
    _ = ⟪(whittleAsympCov X f).toEuclideanLin u,
          G.toEuclideanLin ((whittleAsympCov X f).toEuclideanLin u)⟫ := by
        rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_left, ← toEuclideanLin_mul]
    _ = ‖R.toEuclideanLin ((whittleAsympCov X f).toEuclideanLin (R.toEuclideanLin w))‖ ^ 2 := by
        rw [hRw, ← real_inner_self_eq_norm_sq]; symm
        rw [inner_toEuclideanLin_left, hR_tr, ← toEuclideanLin_mul R, hR_sq]
    _ = ‖CovTilde.toEuclideanLin w‖ ^ 2 := by rw [← toEuclideanLin_mul, ← toEuclideanLin_mul]
    _ ≤ (2 * Real.pi * τ₁) ^ 2 * ‖w‖ ^ 2 :=
        norm_sq_toEuclideanLin_le_of_le_smul_one hCovTilde_psd (by positivity) hCovTilde_le w
    _ = (2 * Real.pi * τ₁) ^ 2 * ⟪u, G⁻¹.toEuclideanLin u⟫ := by rw [hnorm_w]

/-- Loewner square projection inequality (`\label{eq:loewner_bound_on_sigma_n}`,
`BvM.tex` L1034). -/
theorem loewner_sq_freqDesign_whittleAsympCov {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    {f : SpecFun} {τ₀ τ₁ : ℝ} (hτ₀ : 0 < τ₀) (hgram : (Xᵀ * X).PosDef)
    (hf : ∀ ω : SpecDom, τ₀ ≤ f ω ∧ f ω ≤ τ₁) :
    (freqDesign X * whittleAsympCov X f * (freqDesign X)ᵀ) ^ 2 ≤
      (2 * Real.pi * τ₁) ^ 2 • (freqDesign X * (Xᵀ * X)⁻¹ * (freqDesign X)ᵀ) := by
  have hCov_pd : (whittleAsympCov X f).PosDef := by
    rw [whittleAsympCov_def]
    exact (whittlePrecision_posDef hgram (fun ω ↦ hτ₀.trans_le (hf ω).1)).inv
  set A := freqDesign X * whittleAsympCov X f * (freqDesign X)ᵀ
  set Q := freqDesign X * (Xᵀ * X)⁻¹ * (freqDesign X)ᵀ
  have hA_herm : A.IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hCov_pd.posSemidef.mul_mul_conjTranspose_same (freqDesign X)).isHermitian
  have hQ_herm : Q.IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hgram.inv.posSemidef.mul_mul_conjTranspose_same (freqDesign X)).isHermitian
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(hQ_herm.smul (star_trivial ((2 * Real.pi * τ₁) ^ 2))).sub
    (by rw [pow_two, Matrix.IsHermitian, Matrix.conjTranspose_mul, hA_herm.eq]), fun x ↦ ?_⟩
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg]
  set v := WithLp.toLp 2 x
  have hdot : ∀ M : Matrix (Fin n) (Fin n) ℝ, x ⬝ᵥ M *ᵥ x = ⟪v, M.toEuclideanLin v⟫ := fun M ↦ by
    simp only [v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, dotProduct, mul_comm]
  have h_lhs : x ⬝ᵥ (A ^ 2) *ᵥ x = ‖(freqDesign X).toEuclideanLin
      ((whittleAsympCov X f).toEuclideanLin ((freqDesign X)ᵀ.toEuclideanLin v))‖ ^ 2 := by
    rw [hdot, pow_two, ← real_inner_self_eq_norm_sq]
    have hAv : A.toEuclideanLin v = (freqDesign X).toEuclideanLin
        ((whittleAsympCov X f).toEuclideanLin ((freqDesign X)ᵀ.toEuclideanLin v)) := by
      dsimp only [A]; rw [toEuclideanLin_mul, toEuclideanLin_mul]
    rw [← hAv, inner_toEuclideanLin_left, ← Matrix.conjTranspose_eq_transpose_of_trivial A,
      hA_herm.eq, ← toEuclideanLin_mul]
  have h_rhs : (2 * Real.pi * τ₁) ^ 2 * (x ⬝ᵥ Q *ᵥ x) = (2 * Real.pi * τ₁) ^ 2 *
      ⟪(freqDesign X)ᵀ.toEuclideanLin v,
        (Xᵀ * X)⁻¹.toEuclideanLin ((freqDesign X)ᵀ.toEuclideanLin v)⟫ := by
    rw [hdot]; congr 1; dsimp only [Q]
    rw [toEuclideanLin_mul, toEuclideanLin_mul, inner_toEuclideanLin_left,
      Matrix.transpose_transpose]
  rw [h_lhs, h_rhs]
  exact norm_sq_freqDesign_mul_whittleAsympCov_le X hτ₀ hgram hf ((freqDesign X)ᵀ.toEuclideanLin v)

/-- Quadratic projection bound (`\label{eq:quad_form_upperbound}`, `BvM.tex` L1036–1040). -/
theorem norm_sq_freqDesign_whittlePMLE_sub_le {n r : ℕ} [NeZero r]
    (X : Matrix (Fin n) (Fin r) ℝ) (θ₀ : EuclideanSpace ℝ (Fin r))
    {f : SpecFun} {τ₀ τ₁ : ℝ} (hτ₀ : 0 < τ₀) (hgram : (Xᵀ * X).PosDef)
    (hf : ∀ ω : SpecDom, τ₀ ≤ f ω ∧ f ω ≤ τ₁) (z : EuclideanSpace ℝ (Fin n)) :
    ‖X.toEuclideanLin (whittlePMLE X f z - θ₀)‖ ^ 2 ≤
      (2 * Real.pi * τ₁) ^ 2 * ((isHermitian_gram X).minEigenvalue)⁻¹ *
        ‖((freqDesign X)ᵀ * (whittleDiag n f)⁻¹).toEuclideanLin
          (freqObs z - (freqDesign X).toEuclideanLin θ₀)‖ ^ 2 := by
  have hτ₁ : 0 < τ₁ := hτ₀.trans_le ((hf zeroSpecDom).1.trans (hf zeroSpecDom).2)
  have hS := whittlePrecision_posDef hgram (fun ω ↦ hτ₀.trans_le (hf ω).1)
  set u := ((freqDesign X)ᵀ * (whittleDiag n f)⁻¹).toEuclideanLin
    (freqObs z - (freqDesign X).toEuclideanLin θ₀)
  have h1 := norm_sq_freqDesign_mul_whittleAsympCov_le X hτ₀ hgram hf u
  rw [← whittlePMLE_sub_eq X θ₀ hS z, norm_freqDesign_mul] at h1
  have h2 : ⟪u, (Xᵀ * X)⁻¹.toEuclideanLin u⟫ ≤
      ((isHermitian_gram X).minEigenvalue)⁻¹ * ‖u‖ ^ 2 := by
    have hnn := inner_toEuclideanLin_nn
      (Matrix.le_iff.mp (gram_inv_le_minEigenvalue_inv_smul_one X hgram)) u
    rw [toEuclideanLin_sub, toEuclideanLin_smul, toEuclideanLin_one, inner_sub_right,
      inner_smul_right, real_inner_self_eq_norm_sq] at hnn; linarith
  calc ‖X.toEuclideanLin (whittlePMLE X f z - θ₀)‖ ^ 2
      ≤ (2 * Real.pi * τ₁) ^ 2 * ⟪u, (Xᵀ * X)⁻¹.toEuclideanLin u⟫ := h1
    _ ≤ (2 * Real.pi * τ₁) ^ 2 * (((isHermitian_gram X).minEigenvalue)⁻¹ * ‖u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

end LoewnerAndMoments

/-! ### 3. Marginal Parametric Contraction Under the Flat Prior (Lemma 7) -/

section Lemma7

/-- Operator-vector norm bound via the Frobenius norm: `‖M x‖ ≤ ‖M‖_F * ‖x‖`. -/
theorem norm_toEuclideanLin_le_frobenius_mul {r n : ℕ}
    (M : Matrix (Fin r) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖M.toEuclideanLin x‖ ≤ ‖M‖ * ‖x‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg M) (norm_nonneg x))
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
    EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [show ‖(M.toEuclideanLin x) i‖ ^ 2 = (∑ j : Fin n, M i j * x j) ^ 2 from by
    rw [Real.norm_eq_abs, sq_abs]; rfl]
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ M i j) (fun j ↦ x j)).trans_eq ?_
  congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  · exact Finset.sum_congr rfl fun j _ ↦ by simp [sq_abs]

/-- Trace bound `(Xᵀ * X).trace ≤ r * λ_max(Xᵀ * X)` for `r ≥ 1`. -/
theorem gram_trace_le_card_mul_maxEigenvalue {n r : ℕ} [NeZero r]
    (X : Matrix (Fin n) (Fin r) ℝ) :
    (Xᵀ * X).trace ≤ (r : ℝ) * (isHermitian_gram X).maxEigenvalue := by
  rw [(isHermitian_gram X).trace_eq_sum_eigenvalues]
  exact (Finset.sum_le_sum fun i _ ↦ (isHermitian_gram X).eigenvalues_le_maxEigenvalue i).trans_eq
    (by simp)

private lemma trace_freqDesign_transpose_mul_self {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) :
    ∑ i : Fin r, ∑ k : Fin n, (freqDesign X k i) ^ 2 = (Xᵀ * X).trace := by
  rw [← freqDesign_transpose_mul_self X]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

/-- Frobenius Lipschitz bound on `(freqDesign X)ᵀ * (whittleDiag n f)⁻¹` for `τ₀ ≤ f, g`. -/
theorem frobenius_norm_freqDesign_transpose_mul_whittleDiag_inv_sub_le {n r : ℕ}
    (X : Matrix (Fin n) (Fin r) ℝ) {f g : SpecFun} {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (hf : ∀ ω : SpecDom, τ₀ ≤ f ω) (hg : ∀ ω : SpecDom, τ₀ ≤ g ω) :
    ‖(freqDesign X)ᵀ * (whittleDiag n f)⁻¹ - (freqDesign X)ᵀ * (whittleDiag n g)⁻¹‖ ≤
      Real.sqrt (Xᵀ * X).trace / (2 * Real.pi * τ₀ ^ 2) * ‖f - g‖ := by
  have hf_pos : ∀ ω, 0 < f ω := fun ω ↦ hτ₀.trans_le (hf ω)
  have hg_pos : ∀ ω, 0 < g ω := fun ω ↦ hτ₀.trans_le (hg ω)
  set d : Fin n → ℝ := fun k ↦
    (2 * Real.pi * f (whittleFreq n k))⁻¹ - (2 * Real.pi * g (whittleFreq n k))⁻¹
  have hdiff : (freqDesign X)ᵀ * (whittleDiag n f)⁻¹ - (freqDesign X)ᵀ * (whittleDiag n g)⁻¹ =
      (freqDesign X)ᵀ * Matrix.diagonal d := by
    rw [whittleDiag_inv n hf_pos, whittleDiag_inv n hg_pos, ← Matrix.mul_sub]
    congr 1; ext i j; simp only [Matrix.sub_apply, Matrix.diagonal_apply]; split_ifs <;> ring
  have hd_le : ∀ k : Fin n, |d k| ≤ ‖f - g‖ / (2 * Real.pi * τ₀ ^ 2) := fun k ↦ by
    set a := f (whittleFreq n k); set b := g (whittleFreq n k)
    have hdk : d k = (b - a) / (2 * Real.pi * a * b) := by
      dsimp only [d, a, b]; have := Real.pi_ne_zero; field_simp [(hf_pos _).ne', (hg_pos _).ne']
    rw [hdk, abs_div, abs_sub_comm b a, abs_of_pos (mul_pos (mul_pos (by positivity) (hf_pos _))
      (hg_pos _))]
    have hden : 2 * Real.pi * τ₀ ^ 2 ≤ 2 * Real.pi * a * b := by
      have : τ₀ ^ 2 ≤ a * b := sq τ₀ ▸ mul_le_mul (hf _) (hg _) hτ₀.le (hf_pos _).le
      nlinarith [Real.pi_pos]
    exact div_le_div₀ (norm_nonneg _)
      (Real.norm_eq_abs _ ▸ ContinuousMap.norm_coe_le_norm (f - g) (whittleFreq n k))
      (by positivity) hden
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  have htr_nn : 0 ≤ (Xᵀ * X).trace :=
    Finset.sum_nonneg fun k _ ↦ (Matrix.posSemidef_transpose_mul_self X).diag_nonneg
  rw [hdiff, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp_rw [Real.rpow_two]
  calc ∑ i : Fin r, ∑ k : Fin n, ‖((freqDesign X)ᵀ * Matrix.diagonal d) i k‖ ^ 2
      = ∑ i : Fin r, ∑ k : Fin n, (freqDesign X k i) ^ 2 * (d k) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by
          rw [Matrix.mul_diagonal, Matrix.transpose_apply, Real.norm_eq_abs, sq_abs, mul_pow]
    _ ≤ ∑ i : Fin r, ∑ k : Fin n,
          (freqDesign X k i) ^ 2 * (‖f - g‖ / (2 * Real.pi * τ₀ ^ 2)) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (sq_abs (d k) ▸ pow_le_pow_left₀ (abs_nonneg _) (hd_le k) 2)
            (sq_nonneg _)
    _ = _ := by
        simp_rw [← Finset.sum_mul, trace_freqDesign_transpose_mul_self, mul_pow, div_pow,
          Real.sq_sqrt htr_nn]; ring

/-- Trace bound for `B * D_n(f₀) * Bᵀ` when `B = s • ((freqDesign X)ᵀ * (whittleDiag n g)⁻¹)`. -/
theorem trace_scaled_whittleWeight_mul_diag_le {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (s : ℝ) {f₀ g : SpecFun} {τ₀ τ₁ : ℝ} (hτ₀ : 0 < τ₀) (hg : ∀ ω : SpecDom, τ₀ ≤ g ω)
    (hf₀_nn : ∀ ω : SpecDom, 0 ≤ f₀ ω) (hf₀_hi : ∀ ω : SpecDom, f₀ ω ≤ τ₁) :
    let B : Matrix (Fin r) (Fin n) ℝ := s • ((freqDesign X)ᵀ * (whittleDiag n g)⁻¹)
    (B * whittleDiag n f₀ * Bᵀ).trace ≤ s ^ 2 * (τ₁ / (2 * Real.pi * τ₀ ^ 2)) * (Xᵀ * X).trace := by
  intro B
  have hg_pos : ∀ ω : SpecDom, 0 < g ω := fun ω ↦ hτ₀.trans_le (hg ω)
  have hD_tr : ((whittleDiag n g)⁻¹)ᵀ = (whittleDiag n g)⁻¹ := by
    rw [whittleDiag_inv n hg_pos, Matrix.diagonal_transpose]
  have hmat : B * whittleDiag n f₀ * Bᵀ = s ^ 2 • ((freqDesign X)ᵀ *
      Matrix.diagonal (fun k : Fin n ↦ (2 * Real.pi * f₀ (whittleFreq n k)) /
        (2 * Real.pi * g (whittleFreq n k)) ^ 2) * freqDesign X) := by
    dsimp only [B]
    rw [Matrix.smul_mul, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      ← pow_two, Matrix.transpose_mul, hD_tr, Matrix.transpose_transpose]
    congr 1; simp only [Matrix.mul_assoc]; congr 1
    rw [← Matrix.mul_assoc ((whittleDiag n g)⁻¹), whittleDiag_inv n hg_pos, whittleDiag_def,
      Matrix.diagonal_mul_diagonal, ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    congr 1; ext k; have := (hg_pos (whittleFreq n k)).ne'; have := Real.pi_ne_zero; field_simp
  rw [hmat, Matrix.trace_smul, smul_eq_mul, mul_assoc (s ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg s)
  rw [← trace_freqDesign_transpose_mul_self X, Finset.mul_sum]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk]) (fun hk ↦ absurd (Finset.mem_univ k) hk)]
  simp only [Matrix.transpose_apply, Matrix.diagonal_apply, ↓reduceIte]
  have hcoeff : 2 * Real.pi * f₀ (whittleFreq n k) / (2 * Real.pi * g (whittleFreq n k)) ^ 2 ≤
      τ₁ / (2 * Real.pi * τ₀ ^ 2) := by
    calc _ ≤ (2 * Real.pi * τ₁) / (2 * Real.pi * τ₀) ^ 2 := div_le_div₀
          (mul_nonneg (by positivity) ((hf₀_nn (whittleFreq n k)).trans (hf₀_hi _)))
          (mul_le_mul_of_nonneg_left (hf₀_hi _) (by positivity)) (by positivity)
          (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hg _) (by positivity)) 2)
      _ = τ₁ / (2 * Real.pi * τ₀ ^ 2) := by have := Real.pi_ne_zero; field_simp
  calc freqDesign X k i * _ * freqDesign X k i
      = (freqDesign X k i) ^ 2 * _ := by ring
    _ ≤ (freqDesign X k i) ^ 2 * (τ₁ / (2 * Real.pi * τ₀ ^ 2)) :=
        mul_le_mul_of_nonneg_left hcoeff (sq_nonneg _)
    _ = _ := by ring

/-- Pushforward Gaussian law of `z ↦ M (freqObs z - freqDesign X θ₀)` under `whittleLinearLaw`. -/
theorem map_whittleLinearLaw_weight_sub {k n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin r)) {f₀ : SpecFun} (hf₀ : ∀ ω : SpecDom, 0 < f₀ ω)
    (M : Matrix (Fin k) (Fin n) ℝ) :
    (whittleLinearLaw X θ₀ f₀).map
        (fun z ↦ M.toEuclideanLin (freqObs z - (freqDesign X).toEuclideanLin θ₀)) =
      multivariateGaussian 0 (M * whittleDiag n f₀ * Mᵀ) := by
  have h_comp : (fun z ↦ M.toEuclideanLin (freqObs z - (freqDesign X).toEuclideanLin θ₀)) =
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        M.toEuclideanLin y + (-M.toEuclideanLin ((freqDesign X).toEuclideanLin θ₀))) ∘ freqObs := by
    ext z; dsimp only [Function.comp_apply]; rw [map_sub, sub_eq_add_neg]
  have hm1 : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦
      M.toEuclideanLin y + (-M.toEuclideanLin ((freqDesign X).toEuclideanLin θ₀))) :=
    ((LinearMap.continuous_of_finiteDimensional _).add continuous_const).measurable
  have hm2 : Measurable (freqObs (n := n)) := by
    rw [freqObs_def]; exact (LinearMap.continuous_of_finiteDimensional _).measurable
  rw [h_comp, ← Measure.map_map hm1 hm2, map_freqObs_whittleLinearLaw, whittleFreqLaw_def,
    TauCeti.Probability.map_affine_multivariateGaussian _
      (whittleDiag_posDef n hf₀).posSemidef M _, add_neg_cancel]

private lemma flatWhittleJointPosterior_tail_slice_bound {n r : ℕ} [NeZero r]
    (X : Matrix (Fin n) (Fin r) ℝ) (θ₀ : EuclideanSpace ℝ (Fin r)) (f₀ : SpecFun)
    (α β : ℝ → ℝ) (p : ℕ → ℝ) {τ₀ τ₁ c δ M : ℝ} (hτ₀ : 0 < τ₀) (hc : 0 < c) (hδ : 0 < δ)
    (hn : 0 < n) (hM : 0 < M) (hgram : (Xᵀ * X).PosDef)
    (hmin_ge : c * (n : ℝ) ≤ (isHermitian_gram X).minEigenvalue)
    (htr_le : (2 * Real.pi * (r : ℝ) * τ₁) / M ^ 2 ≤ δ / 3)
    {W : SpecFun → Matrix (Fin r) (Fin n) ℝ}
    {ξloc : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hW_eq : ∀ f, W f = ((Real.sqrt (n : ℝ))⁻¹ * M⁻¹) • ((freqDesign X)ᵀ * (whittleDiag n f)⁻¹))
    {A : ℝ} (hA : 0 ≤ A) (hW_lip : ∀ f ∈ specTruncSet τ₀ τ₁, ∀ g ∈ specTruncSet τ₀ τ₁,
      ‖W f - W g‖ ≤ A * ‖f - g‖) (hf₀_spec : f₀ ∈ specTruncSet τ₀ τ₁) (hn1 : 1 ≤ n)
    {z : EuclideanSpace ℝ (Fin n)}
    (hs0 : ‖(W f₀).toEuclideanLin (ξloc z)‖ <
      Real.sqrt (δ / (3 * (2 * (2 * Real.pi * τ₁) ^ 2 * c⁻¹))))
    (hsup : nuisanceLinSup τ₀ τ₁ f₀ W ξloc z <
      Real.sqrt (δ / (3 * (2 * (2 * Real.pi * τ₁) ^ 2 * c⁻¹))))
    (hξ_eq : ξloc z = freqObs z - (freqDesign X).toEuclideanLin θ₀) :
    (flatWhittleJointPosterior X α β p τ₀ τ₁ z).real
      ({θ | M ≤ ‖X.toEuclideanLin (θ - θ₀)‖} ×ˢ nuisanceConcSet τ₀ τ₁ f₀ n) < δ := by
  have hτ₁ : 0 < τ₁ := hτ₀.trans_le ((specFun_le_of_mem hf₀_spec zeroSpecDom).1.trans
    (specFun_le_of_mem hf₀_spec zeroSpecDom).2)
  set K₁ := 2 * (2 * Real.pi * τ₁) ^ 2 * c⁻¹; have hK₁_pos : 0 < K₁ := by positivity
  set s₀ := ‖(W f₀).toEuclideanLin (ξloc z)‖; set supz := nuisanceLinSup τ₀ τ₁ f₀ W ξloc z
  have hH_meas : MeasurableSet (nuisanceConcSet τ₀ τ₁ f₀ n) := by
    rw [nuisanceConcSet_def]; exact (measurableSet_specTruncSet τ₀ τ₁).inter
      (isClosed_le ((continuous_id.sub continuous_const).norm) continuous_const).measurableSet
  have hH_sub : nuisanceConcSet τ₀ τ₁ f₀ n ⊆ specTruncSet τ₀ τ₁ :=
    fun _ hf ↦ (mem_nuisanceConcSet_iff.mp hf).1
  have hsup_nn : 0 ≤ supz := by
    have hf₀_H : f₀ ∈ nuisanceConcSet τ₀ τ₁ f₀ n := mem_nuisanceConcSet_iff.mpr ⟨hf₀_spec, by
      rw [sub_self, norm_zero]; exact one_div_nonneg.mpr (Real.log_nonneg (by exact_mod_cast hn1))⟩
    dsimp only [supz]; rw [nuisanceLinSup_apply]
    exact (norm_nonneg _).trans (le_csSup (bddAbove_nuisanceLinSet ξloc hf₀_spec hA hW_lip z)
      ⟨f₀, hf₀_H, rfl⟩)
  set B := (2 * Real.pi * (r : ℝ) * τ₁) / M ^ 2 + K₁ * (s₀ ^ 2 + supz ^ 2)
  have hB_lt : B < δ := by
    have hsq1 := pow_lt_pow_left₀ hs0 (norm_nonneg _) two_ne_zero
    have hsq2 := pow_lt_pow_left₀ hsup hsup_nn two_ne_zero
    have h23 : K₁ * (Real.sqrt (δ / (3 * K₁)) ^ 2 + Real.sqrt (δ / (3 * K₁)) ^ 2) = 2 * δ / 3 := by
      rw [Real.sq_sqrt (by positivity)]; field_simp [hK₁_pos.ne']; ring
    linarith [mul_lt_mul_of_pos_left (add_lt_add hsq1 hsq2) hK₁_pos]
  refine (flatWhittleJointPosterior_real_prod_le X α β p hτ₀ hgram z _ hH_meas hH_sub
    (by positivity : 0 ≤ B) fun f hf ↦ ?_).trans_lt hB_lt
  have hf_b := specFun_le_of_mem (hH_sub hf)
  have hf_pos : ∀ ω : SpecDom, 0 < f ω := fun ω ↦ hτ₀.trans_le (hf_b ω).1
  have hS := whittlePrecision_posDef hgram hf_pos
  have hCov_pd : (whittleAsympCov X f).PosDef := by rw [whittleAsympCov_def]; exact hS.inv
  have hcheb := multivariateGaussian_design_norm_ge_le X θ₀ (whittlePMLE X f z)
    hCov_pd.posSemidef hM
  have htr := trace_freqDesign_mul_whittleAsympCov_le X hf_pos (fun ω ↦ (hf_b ω).2) hS
  have hproj := norm_sq_freqDesign_whittlePMLE_sub_le X θ₀ hτ₀ hgram hf_b z
  have hW_tri : ‖(W f).toEuclideanLin (ξloc z)‖ ^ 2 ≤ 2 * (s₀ ^ 2 + supz ^ 2) := by
    have hsup_ge : ‖(W f - W f₀).toEuclideanLin (ξloc z)‖ ≤ supz := by
      dsimp only [supz]; rw [nuisanceLinSup_apply]
      exact le_csSup (bddAbove_nuisanceLinSet ξloc hf₀_spec hA hW_lip z) ⟨f, hf, rfl⟩
    have hsum : (W f).toEuclideanLin (ξloc z) =
        (W f₀).toEuclideanLin (ξloc z) + (W f - W f₀).toEuclideanLin (ξloc z) := by
      rw [toEuclideanLin_sub]; abel
    have hns := (hsum ▸ norm_add_le _ _).trans (add_le_add_right hsup_ge _)
    exact (pow_le_pow_left₀ (norm_nonneg _) hns 2).trans (by linarith [sq_nonneg (s₀ - supz)])
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlam_inv := inv_anti₀ (mul_pos hc hn_pos) hmin_ge
  have hW_split : ((Real.sqrt (n : ℝ))⁻¹ * M⁻¹) ^ 2 *
      ‖((freqDesign X)ᵀ * (whittleDiag n f)⁻¹).toEuclideanLin (ξloc z)‖ ^ 2 =
      ‖(W f).toEuclideanLin (ξloc z)‖ ^ 2 := by
    rw [hW_eq f, toEuclideanLin_smul, norm_smul, Real.norm_of_nonneg (by positivity)]; ring
  have hquad_le : ‖X.toEuclideanLin (whittlePMLE X f z - θ₀)‖ ^ 2 / M ^ 2 ≤
      K₁ * (s₀ ^ 2 + supz ^ 2) := by
    calc _ ≤ ((2 * Real.pi * τ₁) ^ 2 * ((isHermitian_gram X).minEigenvalue)⁻¹ *
            ‖((freqDesign X)ᵀ * (whittleDiag n f)⁻¹).toEuclideanLin (ξloc z)‖ ^ 2) / M ^ 2 := by
          rw [hξ_eq]; exact div_le_div_of_nonneg_right hproj (sq_nonneg _)
      _ ≤ ((2 * Real.pi * τ₁) ^ 2 * (c * (n : ℝ))⁻¹ *
            ‖((freqDesign X)ᵀ * (whittleDiag n f)⁻¹).toEuclideanLin (ξloc z)‖ ^ 2) / M ^ 2 := by
          gcongr
      _ = (2 * Real.pi * τ₁) ^ 2 * c⁻¹ * (((Real.sqrt (n : ℝ))⁻¹ * M⁻¹) ^ 2 *
            ‖((freqDesign X)ᵀ * (whittleDiag n f)⁻¹).toEuclideanLin (ξloc z)‖ ^ 2) := by
          rw [mul_inv, mul_pow ((Real.sqrt (n : ℝ))⁻¹), inv_pow, inv_pow, Real.sq_sqrt hn_pos.le]
          field_simp [hc.ne', hn_pos.ne', hM.ne']
      _ = ((2 * Real.pi * τ₁) ^ 2 * c⁻¹) * ‖(W f).toEuclideanLin (ξloc z)‖ ^ 2 := by rw [hW_split]
      _ ≤ K₁ * (s₀ ^ 2 + supz ^ 2) := by
          dsimp only [K₁]
          exact (mul_le_mul_of_nonneg_left hW_tri (by positivity)).trans_eq (by ring)
  refine hcheb.trans ?_; rw [add_div]
  exact add_le_add (div_le_div_of_nonneg_right htr (sq_nonneg _)) hquad_le

/-- **Lemma 7 (`\label{lemma:marginalParametricFlat}`)**: under the design, spectral, and
truncation assumptions, `flatWhittleJointPosterior` concentrates on
`{θ | ‖X_n (θ - θ₀)‖ < M_n} ×ˢ ℋ_n` in `whittleLinearLaw`-probability for any `M_n → ∞`. -/
theorem tendsto_flatWhittleJointPosterior_marginalParametric_whittleLaw
    {r : ℕ} [NeZero r] {X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ}
    (θ₀ : EuclideanSpace ℝ (Fin r)) {f₀ : SpecFun} {a : ℝ}
    (α β : ℝ → ℝ) (p : ℕ → ℝ) {τ₀ τ₁ : ℝ}
    (hX : IsDesignMatrixAssump X) (hf₀ : IsSpectralModelAssump f₀ a)
    (hτ₀ : 0 < τ₀) (hτ₀_lt : ∀ ω : SpecDom, τ₀ < f₀ ω) (hf₀_lip : specLipNorm f₀ < τ₁)
    {M : ℕ → ℝ} (hM_lim : Tendsto M atTop atTop) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (whittleLinearLaw (X n) θ₀ f₀).real
      {z | δ ≤ (flatWhittleJointPosterior (X n) α β p τ₀ τ₁ z).real
        ({θ | M n ≤ ‖(X n).toEuclideanLin (θ - θ₀)‖} ×ˢ nuisanceConcSet τ₀ τ₁ f₀ n)})
      atTop (𝓝 0) := by
  have hf₀_pos : ∀ ω : SpecDom, 0 < f₀ ω := fun ω ↦ hτ₀.trans (hτ₀_lt ω)
  have hf₀_spec : f₀ ∈ specTruncSet τ₀ τ₁ :=
    mem_specTruncSet_iff.mpr ⟨hf₀.isSpecC1, fun ω ↦ (hτ₀_lt ω).le, hf₀_lip.le⟩
  have hτ₀₁ : τ₀ ≤ τ₁ := (hτ₀_lt zeroSpecDom).le.trans (specFun_le_of_mem hf₀_spec zeroSpecDom).2
  have hτ₁ : 0 < τ₁ := hτ₀.trans_le hτ₀₁
  obtain ⟨c, C, hc, hcC, hev_X⟩ := isDesignMatrixAssump_iff_eventually_bounds.mp hX
  have hC_pos : 0 < C := hc.trans_le hcC
  have hev_all : ∀ᶠ n : ℕ in atTop,
      2 ≤ n ∧ (0 < n ∧ (X n).rank = r ∧ ((X n)ᵀ * X n).PosDef ∧
      c * (n : ℝ) ≤ (isHermitian_gram (X n)).minEigenvalue ∧
      (isHermitian_gram (X n)).maxEigenvalue ≤ C * (n : ℝ)) ∧
      1 ≤ M n ∧ (2 * Real.pi * (r : ℝ) * τ₁) / (M n) ^ 2 ≤ δ / 3 :=
    (eventually_ge_atTop 2).and <| hev_X.and <| (hM_lim.eventually_ge_atTop 1).and
      ((tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop two_ne_zero).comp hM_lim)).eventually_le_const (by linarith))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_all
  let X' : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ := fun n ↦ if N₀ ≤ n then X n else 0
  let Mpos : ℕ → ℝ := fun n ↦ max (M n) 1
  let W : (n : ℕ) → SpecFun → Matrix (Fin r) (Fin n) ℝ := fun n g ↦
    ((Real.sqrt (n : ℝ))⁻¹ * (Mpos n)⁻¹) • ((freqDesign (X' n))ᵀ * (whittleDiag n g)⁻¹)
  let A : ℕ → ℝ := fun n ↦ Real.sqrt ((r : ℝ) * C) / (2 * Real.pi * τ₀ ^ 2) * (Mpos n)⁻¹
  have hW : ∀ n, ∀ f ∈ specTruncSet τ₀ τ₁, ∀ g ∈ specTruncSet τ₀ τ₁,
      ‖W n f - W n g‖ ≤ A n * ‖f - g‖ := fun n f hf g hg ↦ by
    by_cases hn : N₀ ≤ n
    · obtain ⟨_, ⟨_, _, _, _, hmax_le⟩, _⟩ := hN₀ n hn
      have hX'_eq : X' n = X n := ite_eq_left_iff.mpr fun h ↦ absurd hn h
      have hMpos_pos : 0 < Mpos n := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hsqrt_le : Real.sqrt ((X' n)ᵀ * X' n).trace ≤
          Real.sqrt ((r : ℝ) * C) * Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_mul (by positivity)]; refine Real.sqrt_le_sqrt ?_
        rw [hX'_eq]; exact (gram_trace_le_card_mul_maxEigenvalue (X n)).trans <|
          (mul_le_mul_of_nonneg_left hmax_le (by positivity)).trans_eq (by ring)
      have hfrob := frobenius_norm_freqDesign_transpose_mul_whittleDiag_inv_sub_le (X' n) hτ₀
        (fun ω ↦ (mem_specTruncSet_iff.mp hf).2.1 ω)
        (fun ω ↦ (mem_specTruncSet_iff.mp hg).2.1 ω)
      rw [show W n f - W n g = ((Real.sqrt (n : ℝ))⁻¹ * (Mpos n)⁻¹) •
          ((freqDesign (X' n))ᵀ * (whittleDiag n f)⁻¹ -
            (freqDesign (X' n))ᵀ * (whittleDiag n g)⁻¹) from by dsimp only [W]; rw [smul_sub],
        norm_smul, Real.norm_of_nonneg (by positivity)]
      have hn_pos : (0 : ℝ) < Real.sqrt (n : ℝ) :=
        Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
      calc _ ≤ (Real.sqrt (n : ℝ))⁻¹ * (Mpos n)⁻¹ *
              (Real.sqrt ((X' n)ᵀ * X' n).trace / (2 * Real.pi * τ₀ ^ 2) * ‖f - g‖) :=
            mul_le_mul_of_nonneg_left hfrob (by positivity)
        _ ≤ (Real.sqrt (n : ℝ))⁻¹ * (Mpos n)⁻¹ *
              ((Real.sqrt ((r : ℝ) * C) * Real.sqrt (n : ℝ)) /
                (2 * Real.pi * τ₀ ^ 2) * ‖f - g‖) := by gcongr
        _ = A n * ‖f - g‖ := by dsimp only [A]; field_simp [hn_pos.ne', hMpos_pos.ne']
    · have hW0 : ∀ h : SpecFun, W n h = 0 := fun h ↦ by
        dsimp only [W, X']
        rw [ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hn, freqDesign_def, Matrix.mul_zero,
          Matrix.transpose_zero, Matrix.zero_mul, smul_zero]
      rw [hW0 f, hW0 g, sub_self, norm_zero]
      exact mul_nonneg (by dsimp only [A]; positivity) (norm_nonneg _)
  let Ω := (n : ℕ) → EuclideanSpace ℝ (Fin n)
  have hprob : ∀ n, IsProbabilityMeasure (whittleLinearLaw (X n) θ₀ f₀) := fun n ↦ by
    rw [whittleLinearLaw_def]; infer_instance
  let P : Measure Ω := Measure.infinitePi (fun n ↦ whittleLinearLaw (X n) θ₀ f₀)
  let ξloc : (n : ℕ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun n w ↦ freqObs w - (freqDesign (X n)).toEuclideanLin θ₀
  let ξ : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n) := fun n ω ↦ ξloc n (ω n)
  let σSq : (n : ℕ) → Fin n → ℝ≥0 := fun n j ↦
    ⟨2 * Real.pi * f₀ (whittleFreq n j), mul_nonneg (by positivity) (hf₀_pos _).le⟩
  have hσ : ∀ n j, (σSq n j : ℝ) ≤ 2 * Real.pi * τ₁ := fun n j ↦
    mul_le_mul_of_nonneg_left (specFun_le_of_mem hf₀_spec _).2 (by positivity)
  have hξloc_meas : ∀ n, Measurable (ξloc n) := fun n ↦ by
    dsimp only [ξloc]; rw [freqObs_def]
    exact ((LinearMap.continuous_of_finiteDimensional _).sub continuous_const).measurable
  have hξ_law : ∀ n, HasLaw (ξ n)
      (multivariateGaussian 0 (Matrix.diagonal fun j ↦ (σSq n j : ℝ))) P := fun n ↦
    ⟨((hξloc_meas n).comp (measurable_pi_apply n)).aemeasurable, by
      rw [show ξ n = ξloc n ∘ (fun ω : Ω ↦ ω n) from rfl,
        ← Measure.map_map (hξloc_meas n) (measurable_pi_apply n), Measure.infinitePi_map_eval]
      have hm := map_whittleLinearLaw_weight_sub (X n) θ₀ hf₀_pos (1 : Matrix (Fin n) (Fin n) ℝ)
      simp only [toEuclideanLin_one, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one,
        whittleDiag_def] at hm
      exact hm.trans rfl⟩
  have hA_lim : Tendsto (fun n : ℕ ↦ A n / Real.sqrt (Real.log (n : ℝ))) atTop (𝓝 0) := by
    have hlog_lim : Tendsto (fun n : ℕ ↦ (Real.sqrt ((r : ℝ) * C) / (2 * Real.pi * τ₀ ^ 2)) /
        Real.sqrt (Real.log (n : ℝ))) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_)
      obtain ⟨N, hN⟩ := eventually_atTop.mp ((Real.tendsto_log_atTop.comp
        tendsto_natCast_atTop_atTop).eventually_ge_atTop (max b 0 ^ 2))
      exact ⟨N, fun n hn ↦ (le_max_left b 0).trans (Real.le_sqrt_of_sq_le (hN n hn))⟩
    refine squeeze_zero (fun n ↦ div_nonneg (by dsimp only [A]; positivity)
      (Real.sqrt_nonneg _)) (fun n ↦ ?_) hlog_lim
    dsimp only [A]; rw [mul_div_right_comm]
    exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (le_max_right (M n) 1))
  set K₁ := 2 * (2 * Real.pi * τ₁) ^ 2 * c⁻¹; set c₀ := Real.sqrt (δ / (3 * K₁))
  have hc₀_pos : 0 < c₀ := Real.sqrt_pos.mpr (by positivity)
  have hsup_whittle : Tendsto (fun n : ℕ ↦ (whittleLinearLaw (X n) θ₀ f₀).real
      {z | c₀ ≤ nuisanceLinSup τ₀ τ₁ f₀ (W n) (ξloc n) z}) atTop (𝓝 0) := by
    have hsup_conv := tendsto_measureReal_nuisanceLinSup_ge W ξ σSq A hτ₀ hτ₀₁ (by positivity)
      hf₀_spec hσ (fun _ ↦ by dsimp only [A]; positivity) hξ_law hW hA_lim hc₀_pos
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsup_conv
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hmeas_sup := measurable_nuisanceLinSup hn2 hτ₀ hτ₀₁ hf₀_spec
      (by dsimp only [A]; positivity) (hW n) (hξloc_meas n)
    have hlaw_eval : HasLaw (fun ω : Ω ↦ ω n) (whittleLinearLaw (X n) θ₀ f₀) P :=
      ⟨(measurable_pi_apply n).aemeasurable, Measure.infinitePi_map_eval _ n⟩
    rw [show {ω : Ω | c₀ ≤ nuisanceLinSup τ₀ τ₁ f₀ (W n) (ξ n) ω} =
        {ω : Ω | c₀ ≤ nuisanceLinSup τ₀ τ₁ f₀ (W n) (ξloc n) (ω n)} by
      ext ω; simp only [Set.mem_ofPred_eq, nuisanceLinSup_apply, ξ]]
    simpa only [Set.mem_Ici] using (hlaw_eval.measureReal_eq
      (hmeas_sup (measurableSet_Ici : MeasurableSet (Set.Ici c₀)))).symm.le
  have hf₀_term : Tendsto (fun n : ℕ ↦ (whittleLinearLaw (X n) θ₀ f₀).real
      {z | c₀ ≤ ‖(W n f₀).toEuclideanLin (ξloc n z)‖}) atTop (𝓝 0) := by
    have hcheb_lim : Tendsto (fun n ↦ ((Mpos n)⁻¹ ^ 2 * (τ₁ / (2 * Real.pi * τ₀ ^ 2)) *
        ((r : ℝ) * C)) / c₀ ^ 2) atTop (𝓝 0) := by
      have hM_inv : Tendsto (fun n ↦ (Mpos n)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun n ↦ le_max_left (M n) 1) hM_lim)
      simpa using (((hM_inv.pow 2).mul_const _).mul_const _).div_const (c₀ ^ 2)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hcheb_lim
    filter_upwards [eventually_ge_atTop N₀] with n hn
    obtain ⟨_, ⟨_, _, _, _, hmax_le⟩, _⟩ := hN₀ n hn
    have hX'_eq : X' n = X n := ite_eq_left_iff.mpr fun h ↦ absurd hn h
    have hW_psd : ((W n f₀) * whittleDiag n f₀ * (W n f₀)ᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (whittleDiag_posDef n hf₀_pos).posSemidef.mul_mul_conjTranspose_same (W n f₀)
    have hmeas_W : Measurable (fun z ↦ (W n f₀).toEuclideanLin (ξloc n z)) :=
      (LinearMap.continuous_of_finiteDimensional _).measurable.comp (hξloc_meas n)
    have hmap_real : (whittleLinearLaw (X n) θ₀ f₀).real
        {z | c₀ ≤ ‖(W n f₀).toEuclideanLin (ξloc n z)‖} =
        (multivariateGaussian 0 ((W n f₀) * whittleDiag n f₀ * (W n f₀)ᵀ)).real
          {y | c₀ ≤ ‖y‖} := by
      rw [← map_whittleLinearLaw_weight_sub (X n) θ₀ hf₀_pos (W n f₀), measureReal_def,
        measureReal_def, Measure.map_apply hmeas_W
          (isClosed_le continuous_const continuous_norm).measurableSet]; rfl
    rw [hmap_real]
    refine (multivariateGaussian_zero_norm_ge_le hW_psd hc₀_pos).trans
      (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    have htr_le := trace_scaled_whittleWeight_mul_diag_le (X n)
      ((Real.sqrt (n : ℝ))⁻¹ * (Mpos n)⁻¹) hτ₀ (fun ω ↦ (hτ₀_lt ω).le)
      (fun ω ↦ (hf₀_pos ω).le) (fun ω ↦ (specFun_le_of_mem hf₀_spec ω).2)
    dsimp only at htr_le
    rw [show W n f₀ = ((Real.sqrt (n : ℝ))⁻¹ * (Mpos n)⁻¹) •
        ((freqDesign (X n))ᵀ * (whittleDiag n f₀)⁻¹) from by dsimp only [W]; rw [hX'_eq]]
    have htrX : ((X n)ᵀ * X n).trace ≤ (r : ℝ) * C * (n : ℝ) :=
      (gram_trace_le_card_mul_maxEigenvalue (X n)).trans <|
        (mul_le_mul_of_nonneg_left hmax_le (by positivity)).trans_eq (by ring)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    calc _ ≤ ((Real.sqrt (n : ℝ))⁻¹ * (Mpos n)⁻¹) ^ 2 *
            (τ₁ / (2 * Real.pi * τ₀ ^ 2)) * ((X n)ᵀ * X n).trace := htr_le
      _ ≤ ((Real.sqrt (n : ℝ))⁻¹ * (Mpos n)⁻¹) ^ 2 *
            (τ₁ / (2 * Real.pi * τ₀ ^ 2)) * ((r : ℝ) * C * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left htrX (by positivity)
      _ = _ := by rw [mul_pow, inv_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [add_zero] using hf₀_term.add hsup_whittle)
  filter_upwards [eventually_ge_atTop N₀] with n hn
  obtain ⟨hn2, ⟨hn_pos, _, hgram, hmin_ge, _⟩, ⟨hM1, htr_le⟩⟩ := hN₀ n hn
  have hX'_eq : X' n = X n := ite_eq_left_iff.mpr fun h ↦ absurd hn h
  have hMpos_eq : Mpos n = M n := max_eq_left hM1
  have hsub : {z | δ ≤ (flatWhittleJointPosterior (X n) α β p τ₀ τ₁ z).real
        ({θ | M n ≤ ‖(X n).toEuclideanLin (θ - θ₀)‖} ×ˢ nuisanceConcSet τ₀ τ₁ f₀ n)} ⊆
      {z | c₀ ≤ ‖(W n f₀).toEuclideanLin (ξloc n z)‖} ∪
        {z | c₀ ≤ nuisanceLinSup τ₀ τ₁ f₀ (W n) (ξloc n) z} := fun z hz ↦ by
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have hlt := flatWhittleJointPosterior_tail_slice_bound (X n) θ₀ f₀ α β p hτ₀ hc hδ hn_pos
      (lt_of_lt_of_le zero_lt_one hM1) hgram hmin_ge htr_le
      (fun f ↦ by dsimp only [W]; rw [hX'_eq, hMpos_eq]) (by dsimp only [A]; positivity)
      (hW n) hf₀_spec (by omega) hnot.1 hnot.2 rfl
    exact absurd ((hz : δ ≤ _).trans_lt hlt) (lt_irrefl δ)
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)

/-- **Lemma 7** (`HasBvMLinearModelSetup` specialization, `whittleLinearLaw`-probability). -/
theorem tendsto_flatWhittleJointPosterior_marginalParametric_whittleLaw_of_setup
    {r : ℕ} [NeZero r] {X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin r)} {f₀ : SpecFun} {a : ℝ}
    {πθ : Measure (EuclideanSpace ℝ (Fin r))} {α β : ℝ → ℝ} {p : ℕ → ℝ} {τ₀ τ₁ : ℝ}
    (h_setup : HasBvMLinearModelSetup X θ₀ f₀ a πθ α β p τ₀ τ₁)
    {M : ℕ → ℝ} (hM_lim : Tendsto M atTop atTop) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (whittleLinearLaw (X n) θ₀ f₀).real
      {z | δ ≤ (flatWhittleJointPosterior (X n) α β p τ₀ τ₁ z).real
        ({θ | M n ≤ ‖(X n).toEuclideanLin (θ - θ₀)‖} ×ˢ nuisanceConcSet τ₀ τ₁ f₀ n)})
      atTop (𝓝 0) :=
  tendsto_flatWhittleJointPosterior_marginalParametric_whittleLaw θ₀ α β p h_setup.design
    h_setup.spectral h_setup.tau_zero_pos h_setup.tau_zero_lt_f h_setup.lipNorm_lt_tau_one
    hM_lim hδ

/-- **Lemma 7** (`\label{lemma:marginalParametricFlat}`, `trueObsLaw`-probability). -/
theorem tendsto_flatWhittleJointPosterior_marginalParametric_trueObsLaw
    {r : ℕ} [NeZero r] {X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ}
    (θ₀ : EuclideanSpace ℝ (Fin r)) {f₀ : SpecFun} {a : ℝ}
    (α β : ℝ → ℝ) (p : ℕ → ℝ) {τ₀ τ₁ : ℝ}
    (hX : IsDesignMatrixAssump X) (hf₀ : IsSpectralModelAssump f₀ a)
    (hτ₀ : 0 < τ₀) (hτ₀_lt : ∀ ω : SpecDom, τ₀ < f₀ ω) (hf₀_lip : specLipNorm f₀ < τ₁)
    {M : ℕ → ℝ} (hM_lim : Tendsto M atTop atTop) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (trueObsLaw (X n) θ₀ f₀).real
      {z | δ ≤ (flatWhittleJointPosterior (X n) α β p τ₀ τ₁ z).real
        ({θ | M n ≤ ‖(X n).toEuclideanLin (θ - θ₀)‖} ×ˢ nuisanceConcSet τ₀ τ₁ f₀ n)})
      atTop (𝓝 0) :=
  tendsto_trueObsLaw_of_tendsto_whittleLinearLaw hf₀ X θ₀ _
    (tendsto_flatWhittleJointPosterior_marginalParametric_whittleLaw θ₀ α β p hX hf₀ hτ₀ hτ₀_lt
      hf₀_lip hM_lim hδ)

/-- **Lemma 7** (`HasBvMLinearModelSetup` specialization, `trueObsLaw`-probability). -/
theorem tendsto_flatWhittleJointPosterior_marginalParametric_trueObsLaw_of_setup
    {r : ℕ} [NeZero r] {X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin r)} {f₀ : SpecFun} {a : ℝ}
    {πθ : Measure (EuclideanSpace ℝ (Fin r))} {α β : ℝ → ℝ} {p : ℕ → ℝ} {τ₀ τ₁ : ℝ}
    (h_setup : HasBvMLinearModelSetup X θ₀ f₀ a πθ α β p τ₀ τ₁)
    {M : ℕ → ℝ} (hM_lim : Tendsto M atTop atTop) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (trueObsLaw (X n) θ₀ f₀).real
      {z | δ ≤ (flatWhittleJointPosterior (X n) α β p τ₀ τ₁ z).real
        ({θ | M n ≤ ‖(X n).toEuclideanLin (θ - θ₀)‖} ×ˢ nuisanceConcSet τ₀ τ₁ f₀ n)})
      atTop (𝓝 0) :=
  tendsto_trueObsLaw_of_tendsto_whittleLinearLaw h_setup.spectral X θ₀ _
    (tendsto_flatWhittleJointPosterior_marginalParametric_whittleLaw_of_setup h_setup hM_lim hδ)

end Lemma7

end Papers.arxiv_2409_16207
