module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangyu Cui, Jianjun Gao, Lingjie Kong,
   "Limited Attention Allocation in a Stochastic Linear Quadratic System with Multiplicative
   Noise", arXiv:2403.18528, https://arxiv.org/abs/2403.18528. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18528.ShockSpace

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Conditional Gaussian Filtering Distributions and Two-Stage Disintegration

Prior and posterior conditional Gaussian distributions $\bm{f}_{t+1}, \bm{b}_{t+1} \mid
\mathcal{F}_t$ and $\bm{f}_{t+1}, \bm{b}_{t+1} \mid \mathcal{F}_{t+}$, Kalman regular conditional
distribution identity `condDistrib_jointFactorSignal`, two-stage shock-triple disintegration, and
Markovian period-step disintegration on `GaussianShockSpace P` (Section 2 of Cui, Gao, and Kong,
`arXiv:2403.18528`).

## Main declarations

- `Papers.arxiv_2403_18528.AttentionLQProblem.priorFactorLaw`,
  `Papers.arxiv_2403_18528.AttentionLQProblem.priorReturnLaw`,
  `Papers.arxiv_2403_18528.AttentionLQProblem.postFactorLaw`,
  `Papers.arxiv_2403_18528.AttentionLQProblem.postReturnLaw`,
  `Papers.arxiv_2403_18528.AttentionLQProblem.signalLaw`:
  prior and posterior conditional Gaussian distributions for $\bm{f}_{t+1}$, $\bm{b}_{t+1}$, and
  $\tilde{\bm{s}}_{t+}$.
- `Papers.arxiv_2403_18528.AttentionLQProblem.map_priorFactorLaw`,
  `Papers.arxiv_2403_18528.AttentionLQProblem.map_priorReturnLaw`,
  `Papers.arxiv_2403_18528.AttentionLQProblem.map_postReturnLaw`,
  `Papers.arxiv_2403_18528.AttentionLQProblem.condDistrib_jointFactorSignal`:
  pushforward and Kalman conditional-distribution identities.
- `Papers.arxiv_2403_18528.AttentionLQProblem.lintegral_shockTriple_eq_signalLaw_postFactorLaw`,
  `Papers.arxiv_2403_18528.GaussianShockSpace.lintegral_periodStep_disintegrate`:
  two-stage Gaussian disintegration and one-step period disintegration on `GaussianShockSpace P`.

## Source correspondence

- Section 2 (`MMV_learning_one_column.tex`, lines 131–150), conditional Gaussian distributions
  $\bm{f}_{t+1}, \bm{b}_{t+1} \mid \mathcal{F}_t$ and
  $\bm{f}_{t+1}, \bm{b}_{t+1} \mid \mathcal{F}_{t+}$: all declarations in this module.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open scoped MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2403_18528

section ConditionalGaussianLaws

namespace AttentionLQProblem

variable {n k T : ℕ} (P : AttentionLQProblem n k T)

/-- Conditional factor mean $\bm{\mu}_{\bm{f},t+}(\bm{\lambda}, \bm{f}, \tilde{\bm{s}})$ as a
Euclidean vector. -/
noncomputable def postFactorMeanMap (lam f sNorm : Fin k → ℝ) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (P.postFactorMean f sNorm lam)

/-- Explicit Markov kernel for the conditional distribution $\bm{f}_{t+1} \mid
(\bm{\lambda}_t, \bm{f}_t, \tilde{\bm{s}}_{t+}) \sim \mathcal{N}(\bm{\mu}_{\bm{f},t+},
\bm{\Sigma}_{\bm{f},t+}(\bm{\lambda}_t))$. -/
noncomputable def postFactorLaw (lam f sNorm : Fin k → ℝ) : Measure (EuclideanSpace ℝ (Fin k)) :=
  multivariateGaussian (WithLp.toLp 2 (P.postFactorMean f sNorm lam)) (P.postFactorCov lam)

/-- Definitional unfolding of `postFactorLaw`. -/
lemma postFactorLaw_def (lam f sNorm : Fin k → ℝ) :
    P.postFactorLaw lam f sNorm =
      multivariateGaussian (WithLp.toLp 2 (P.postFactorMean f sNorm lam)) (P.postFactorCov lam) :=
  rfl

/-- Explicit Gaussian distribution of the normalized signal $\tilde{\bm{s}}_{t+}$ given
$(\bm{\lambda}_t, \bm{f}_t)$:
$\mathcal{N}(\bm{H}(\bm{\lambda}_t)\bm{\mu}_{\bm{f},t}, \bm{R}_e(\bm{\lambda}_t))$. -/
noncomputable def signalLaw (lam f : Fin k → ℝ) : Measure (EuclideanSpace ℝ (Fin k)) :=
  multivariateGaussian
    (WithLp.toLp 2 (signalObsMat P.theta lam *ᵥ P.priorFactorMean f))
    (P.signalInnovCov lam)

/-- Definitional unfolding of `signalLaw`. -/
lemma signalLaw_def (lam f : Fin k → ℝ) :
    P.signalLaw lam f =
      multivariateGaussian
        (WithLp.toLp 2 (signalObsMat P.theta lam *ᵥ P.priorFactorMean f))
        (P.signalInnovCov lam) :=
  rfl

/-- Explicit conditional distribution of the excess return $\bm{b}_{t+1}$ given
$\bm{f}_{t+1}$: $\mathcal{N}(\bm{c} + \bm{D}\bm{f}_{t+1}, \bm{\Sigma}_{\bm{\epsilon}})$. -/
noncomputable def returnGivenFactorLaw (fNext : Fin k → ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  multivariateGaussian (WithLp.toLp 2 (P.c + P.D *ᵥ fNext)) P.sigmaEps

/-- Definitional unfolding of `returnGivenFactorLaw`. -/
lemma returnGivenFactorLaw_def (fNext : Fin k → ℝ) :
    P.returnGivenFactorLaw fNext =
      multivariateGaussian (WithLp.toLp 2 (P.c + P.D *ᵥ fNext)) P.sigmaEps :=
  rfl

/-- Explicit posterior distribution of the excess return $\bm{b}_{t+1}$ given
$(\bm{\lambda}_t, \bm{f}_t, \tilde{\bm{s}}_{t+})$:
$\mathcal{N}(\bm{\mu}_{\bm{b},t+}, \bm{\Sigma}_{\bm{b},t+}(\bm{\lambda}_t))$. -/
noncomputable def postReturnLaw (lam f sNorm : Fin k → ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  multivariateGaussian (WithLp.toLp 2 (P.postReturnMean f sNorm lam)) (P.postReturnCov lam)

/-- Definitional unfolding of `postReturnLaw`. -/
lemma postReturnLaw_def (lam f sNorm : Fin k → ℝ) :
    P.postReturnLaw lam f sNorm =
      multivariateGaussian (WithLp.toLp 2 (P.postReturnMean f sNorm lam)) (P.postReturnCov lam) :=
  rfl

/-- Joint Gaussian mean of $(\bm{f}_{t+1}, \tilde{\bm{s}}_{t+})$ on
`EuclideanSpace ℝ (Fin k ⊕ Fin k)` when $\bm{f}_{t+1} = \bm{\mu}_{\bm{f},t} + \bm{\eta}_{t+1}$
and $\tilde{\bm{s}}_{t+} = \bm{H}(\bm{\lambda})\bm{f}_{t+1} + \tilde{\bm{v}}_{t+1}$. -/
noncomputable def jointFactorSignalMean (lam f : Fin k → ℝ) :
    EuclideanSpace ℝ (Fin k ⊕ Fin k) :=
  WithLp.toLp 2 (Sum.elim (P.priorFactorMean f)
    (signalObsMat P.theta lam *ᵥ P.priorFactorMean f))

/-- Joint Gaussian covariance matrix of $(\bm{f}_{t+1}, \tilde{\bm{s}}_{t+})$. -/
noncomputable def jointFactorSignalCov (lam : Fin k → ℝ) :
    Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
  let H := signalObsMat P.theta lam
  Matrix.fromBlocks P.sigmaEta (P.sigmaEta * Hᵀ) (H * P.sigmaEta) (P.signalInnovCov lam)

private lemma posSemidef_fromBlocks_diag {ι κ : Type*} [Finite ι] [Finite κ]
    {A : Matrix ι ι ℝ} {D : Matrix κ κ ℝ} (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (Matrix.fromBlocks A 0 0 D).PosSemidef := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · rw [Matrix.isHermitian_fromBlocks_iff]
    exact ⟨hA.isHermitian, by simp, by simp, hD.isHermitian⟩
  · have h1 := hA.dotProduct_mulVec_nonneg (v ∘ Sum.inl)
    have h2 := hD.dotProduct_mulVec_nonneg (v ∘ Sum.inr)
    have hdot : star v ⬝ᵥ Matrix.fromBlocks A 0 0 D *ᵥ v =
        star (v ∘ Sum.inl) ⬝ᵥ A *ᵥ (v ∘ Sum.inl) +
          star (v ∘ Sum.inr) ⬝ᵥ D *ᵥ (v ∘ Sum.inr) := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.mul_sum, mul_add,
        Finset.sum_add_distrib]
    rw [hdot]
    exact add_nonneg h1 h2

lemma posSemidef_jointFactorSignalCov (lam : Fin k → ℝ) :
    (P.jointFactorSignalCov lam).PosSemidef := by
  let H := signalObsMat P.theta lam
  let M : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
    Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) 0 H 1
  let B : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
    Matrix.fromBlocks P.sigmaEta 0 0 P.signalBaseCov
  have hB : B.PosSemidef :=
    posSemidef_fromBlocks_diag P.sigmaEta_posSemidef P.posDef_signalBaseCov.posSemidef
  have hcomp : M * B * Mᴴ = P.jointFactorSignalCov lam := by
    simp only [M, B, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.fromBlocks_transpose,
      Matrix.transpose_one, Matrix.transpose_zero, Matrix.fromBlocks_multiply]
    ext (i | i) (j | j) <;>
      simp [jointFactorSignalCov, signalInnovCov_def, kalmanInnovCov_def, H, Matrix.mul_assoc]
  rw [← hcomp]
  exact hB.mul_mul_conjTranspose_same M

/-- Exact conditional-distribution identity: conditioning `(fNext, sNorm)` under its joint
Gaussian law on `sNorm` recovers `postFactorLaw P lam f sNorm` for `sNorm`. -/
theorem condDistrib_jointFactorSignal (lam f : Fin k → ℝ) :
    let J := multivariateGaussian (P.jointFactorSignalMean lam f) (P.jointFactorSignalCov lam)
    condDistrib (fun x : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦ (EuclideanSpace.sumEquivProd x).1)
      (fun x : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦ (EuclideanSpace.sumEquivProd x).2) J =ᵐ[
        J.map (fun x ↦ (EuclideanSpace.sumEquivProd x).2)]
      fun sVec ↦ P.postFactorLaw lam f sVec.ofLp := by
  intro J
  have hcond := TauCeti.Probability.condDistrib_multivariateGaussian
    (id : EuclideanSpace ℝ (Fin k ⊕ Fin k) → _)
    (P.jointFactorSignalMean lam f) (S := P.jointFactorSignalCov lam)
    (HasLaw.id) (P.posSemidef_jointFactorSignalCov lam)
  refine hcond.trans (Filter.Eventually.of_forall fun sVec ↦ ?_)
  have hS₂₂ : ((P.jointFactorSignalCov lam).submatrix Sum.inr Sum.inr).PosDef := by
    have hsub : (P.jointFactorSignalCov lam).submatrix Sum.inr Sum.inr = P.signalInnovCov lam := by
      ext i j; simp [jointFactorSignalCov]
    rw [hsub]
    exact P.posDef_signalInnovCov lam
  rw [EuclideanSpace.gaussianCondKernel_apply,
    EuclideanSpace.gaussianCondMean_of_posDef _ hS₂₂ sVec,
    Matrix.gaussianCondCov_of_posDef hS₂₂]
  have hmean :
      (EuclideanSpace.sumEquivProd (P.jointFactorSignalMean lam f)).1 +
        ((P.jointFactorSignalCov lam).submatrix Sum.inl Sum.inr *
          ((P.jointFactorSignalCov lam).submatrix Sum.inr Sum.inr)⁻¹).toEuclideanLin
          (sVec - (EuclideanSpace.sumEquivProd (P.jointFactorSignalMean lam f)).2) =
        WithLp.toLp 2 (P.postFactorMean f sVec.ofLp lam) := by
    ext i
    have hS₁₂ : (P.jointFactorSignalCov lam).submatrix Sum.inl Sum.inr =
        P.sigmaEta * (signalObsMat P.theta lam)ᵀ := by
      ext a b; simp [jointFactorSignalCov]
    have hS₂₂eq : (P.jointFactorSignalCov lam).submatrix Sum.inr Sum.inr =
        P.signalInnovCov lam := by
      ext a b; simp [jointFactorSignalCov]
    rw [hS₁₂, hS₂₂eq]
    change (P.priorFactorMean f) i +
        ((P.sigmaEta * (signalObsMat P.theta lam)ᵀ * (P.signalInnovCov lam)⁻¹) *ᵥ
          (sVec.ofLp - signalObsMat P.theta lam *ᵥ P.priorFactorMean f)) i =
      (P.postFactorMean f sVec.ofLp lam) i
    rfl
  have hcov :
      (P.jointFactorSignalCov lam).submatrix Sum.inl Sum.inl -
        (P.jointFactorSignalCov lam).submatrix Sum.inl Sum.inr *
          ((P.jointFactorSignalCov lam).submatrix Sum.inr Sum.inr)⁻¹ *
          (P.jointFactorSignalCov lam).submatrix Sum.inr Sum.inl =
        P.postFactorCov lam := by
    have hS₁₁ : (P.jointFactorSignalCov lam).submatrix Sum.inl Sum.inl = P.sigmaEta := by
      ext a b; simp [jointFactorSignalCov]
    have hS₁₂ : (P.jointFactorSignalCov lam).submatrix Sum.inl Sum.inr =
        P.sigmaEta * (signalObsMat P.theta lam)ᵀ := by
      ext a b; simp [jointFactorSignalCov]
    have hS₂₁ : (P.jointFactorSignalCov lam).submatrix Sum.inr Sum.inl =
        signalObsMat P.theta lam * P.sigmaEta := by
      ext a b; simp [jointFactorSignalCov]
    have hS₂₂eq : (P.jointFactorSignalCov lam).submatrix Sum.inr Sum.inr =
        P.signalInnovCov lam := by
      ext a b; simp [jointFactorSignalCov]
    rw [hS₁₁, hS₁₂, hS₂₁, hS₂₂eq, postFactorCov_def, kalmanMeasUpdateCov_eq_sub,
      kalmanFilterGain_def]
    simp [signalInnovCov_def, kalmanInnovCov_def, Matrix.mul_assoc]
  rw [hmean, hcov]
  rfl

/-- Exact posterior Gaussian law of $(\bm{f}_{t+1}, \tilde{\bm{s}}_{t+})$ obtained by transforming
`(η, ṽ) ~ N(0, Σ_η) ⊗ N(0, R)`. -/
theorem map_factorSignal_eq_jointGaussian (lam f : Fin k → ℝ) :
    ((multivariateGaussian 0 P.sigmaEta).prod (multivariateGaussian 0 P.signalBaseCov)).map
      (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
        let fNext := P.priorFactorMean f + p.1.ofLp
        let sNorm := signalObsMat P.theta lam *ᵥ fNext + p.2.ofLp
        WithLp.toLp 2 (Sum.elim fNext sNorm)) =
      multivariateGaussian (P.jointFactorSignalMean lam f) (P.jointFactorSignalCov lam) := by
  let H := signalObsMat P.theta lam
  let M : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
    Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) 0 H 1
  let B : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
    Matrix.fromBlocks P.sigmaEta 0 0 P.signalBaseCov
  have hB : B.PosSemidef :=
    posSemidef_fromBlocks_diag P.sigmaEta_posSemidef P.posDef_signalBaseCov.posSemidef
  have hprodLaw :
      ((multivariateGaussian 0 P.sigmaEta).prod (multivariateGaussian 0 P.signalBaseCov)).map
        (fun p ↦ (EuclideanSpace.sumEquivProd (ι := Fin k) (κ := Fin k)).symm p) =
      multivariateGaussian 0 B := by
    have hzero : B.submatrix Sum.inl Sum.inr = 0 := by ext a b; simp [B]
    have hind :
        IndepFun (fun x : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦ (EuclideanSpace.sumEquivProd x).1)
          (fun x ↦ (EuclideanSpace.sumEquivProd x).2) (multivariateGaussian 0 B) :=
      (TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff 0 hB).2 hzero
    have hm₁ := TauCeti.Probability.map_comp_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin k ⊕ Fin k)) hB Sum.inl
    have hm₂ := TauCeti.Probability.map_comp_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin k ⊕ Fin k)) hB Sum.inr
    have hB₁₁ : B.submatrix Sum.inl Sum.inl = P.sigmaEta := by ext a b; simp [B]
    have hB₂₂ : B.submatrix Sum.inr Sum.inr = P.signalBaseCov := by ext a b; simp [B]
    have hl₁ : HasLaw (fun x : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦ (EuclideanSpace.sumEquivProd x).1)
        (multivariateGaussian 0 P.sigmaEta) (multivariateGaussian 0 B) := by
      refine ⟨by fun_prop, ?_⟩
      have heq1 : (fun x : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦ (EuclideanSpace.sumEquivProd x).1) =
          fun x ↦ WithLp.toLp 2 fun j ↦ x (Sum.inl j) := by
        ext x i; rfl
      have h01 : (WithLp.toLp 2 fun j : Fin k ↦ (0 : EuclideanSpace ℝ (Fin k ⊕ Fin k)) (Sum.inl j))
          = (0 : EuclideanSpace ℝ (Fin k)) := rfl
      rw [heq1, hm₁, h01, hB₁₁]
    have hl₂ : HasLaw (fun x : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦ (EuclideanSpace.sumEquivProd x).2)
        (multivariateGaussian 0 P.signalBaseCov) (multivariateGaussian 0 B) := by
      refine ⟨by fun_prop, ?_⟩
      have heq2 : (fun x : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦ (EuclideanSpace.sumEquivProd x).2) =
          fun x ↦ WithLp.toLp 2 fun j ↦ x (Sum.inr j) := by
        ext x i; rfl
      have h02 : (WithLp.toLp 2 fun j : Fin k ↦ (0 : EuclideanSpace ℝ (Fin k ⊕ Fin k)) (Sum.inr j))
          = (0 : EuclideanSpace ℝ (Fin k)) := rfl
      rw [heq2, hm₂, h02, hB₂₂]
    have hpair := (hind.hasLaw_prod hl₁ hl₂).map_eq
    calc ((multivariateGaussian 0 P.sigmaEta).prod (multivariateGaussian 0 P.signalBaseCov)).map
          (EuclideanSpace.sumEquivProd (ι := Fin k) (κ := Fin k)).symm
      _ = ((multivariateGaussian 0 B).map (fun x ↦ ((EuclideanSpace.sumEquivProd x).1,
            (EuclideanSpace.sumEquivProd x).2))).map
            (EuclideanSpace.sumEquivProd (ι := Fin k) (κ := Fin k)).symm := by rw [← hpair]
      _ = (multivariateGaussian 0 B).map id := by
            rw [Measure.map_map (by fun_prop) (by fun_prop)]
            congr 1; funext x; ext (i | i) <;> rfl
      _ = multivariateGaussian 0 B := Measure.map_id
  have haff := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin k ⊕ Fin k)) hB M (P.jointFactorSignalMean lam f)
  have hM : M.toEuclideanLin 0 + P.jointFactorSignalMean lam f = P.jointFactorSignalMean lam f := by
    simp
  have hcov : M * B * Mᵀ = P.jointFactorSignalCov lam := by
    simp only [M, B, Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.fromBlocks_multiply]
    ext (i | i) (j | j) <;>
      simp [jointFactorSignalCov, signalInnovCov_def, kalmanInnovCov_def, H, Matrix.mul_assoc]
  rw [hM, hcov] at haff
  have hmap_aff : Measurable (fun x : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦
      M.toEuclideanLin x + P.jointFactorSignalMean lam f) := by fun_prop
  have hmap_symm : Measurable
      (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin k) (κ := Fin k)).symm := by fun_prop
  rw [← haff, ← hprodLaw, Measure.map_map hmap_aff hmap_symm]
  congr 1
  funext p
  ext (i | i)
  · simp [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, jointFactorSignalMean, add_comm,
      Matrix.one_apply]
  · have hmul : (M *ᵥ
        ((EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin k) (κ := Fin k)).symm p).ofLp)
          (Sum.inr i) = (H *ᵥ p.1.ofLp) i + p.2.ofLp i := by
      simp [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
    have hmean : (P.jointFactorSignalMean lam f).ofLp (Sum.inr i) =
        (H *ᵥ P.priorFactorMean f) i := rfl
    change (H *ᵥ (P.priorFactorMean f + p.1.ofLp)) i + p.2.ofLp i =
      (M *ᵥ ((EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin k) (κ := Fin k)).symm p).ofLp)
          (Sum.inr i) + (P.jointFactorSignalMean lam f).ofLp (Sum.inr i)
    rw [hmul, hmean, Matrix.mulVec_add]
    simp only [Pi.add_apply]
    ring

/-- Marginal law of the normalized signal component $\tilde{\bm{s}}_{t+}$ under the joint
Gaussian law equals `signalLaw P lam f`. -/
theorem map_snd_jointFactorSignal (lam f : Fin k → ℝ) :
    (multivariateGaussian (P.jointFactorSignalMean lam f) (P.jointFactorSignalCov lam)).map
        (fun x ↦ (EuclideanSpace.sumEquivProd x).2) =
      P.signalLaw lam f := by
  have hm := TauCeti.Probability.map_comp_multivariateGaussian
    (P.jointFactorSignalMean lam f) (P.posSemidef_jointFactorSignalCov lam)
    (Sum.inr : Fin k → Fin k ⊕ Fin k)
  have hcov : (P.jointFactorSignalCov lam).submatrix Sum.inr Sum.inr = P.signalInnovCov lam := by
    ext i j; simp [jointFactorSignalCov]
  have hmean : (WithLp.toLp 2 fun j ↦ (P.jointFactorSignalMean lam f) (Sum.inr j)) =
      WithLp.toLp 2 (signalObsMat P.theta lam *ᵥ P.priorFactorMean f) := by
    ext i; simp [jointFactorSignalMean]
  simpa [hcov, hmean, signalLaw] using hm

/-- `signalLaw P lam f` is a probability measure. -/
instance isProbabilityMeasure_signalLaw (lam f : Fin k → ℝ) :
    IsProbabilityMeasure (P.signalLaw lam f) := by
  unfold signalLaw
  infer_instance

/-- `postFactorLaw P lam f sNorm` is a probability measure. -/
instance isProbabilityMeasure_postFactorLaw (lam f sNorm : Fin k → ℝ) :
    IsProbabilityMeasure (P.postFactorLaw lam f sNorm) := by
  unfold postFactorLaw
  infer_instance

/-- `postReturnLaw P lam f sNorm` is a probability measure. -/
instance isProbabilityMeasure_postReturnLaw (lam f sNorm : Fin k → ℝ) :
    IsProbabilityMeasure (P.postReturnLaw lam f sNorm) := by
  unfold postReturnLaw
  infer_instance

/-- Prior conditional Gaussian distribution of $\bm{f}_{t+1}$ given $\bm{f}_t$:
$\mathcal{N}(\bm{\mu}_{\bm{f},t}, \bm{\Sigma}_{\bm{\eta}})$. -/
noncomputable def priorFactorLaw (f : Fin k → ℝ) : Measure (EuclideanSpace ℝ (Fin k)) :=
  multivariateGaussian (WithLp.toLp 2 (P.priorFactorMean f)) P.sigmaEta

/-- Definitional unfolding of `priorFactorLaw`. -/
lemma priorFactorLaw_def (f : Fin k → ℝ) :
    P.priorFactorLaw f =
      multivariateGaussian (WithLp.toLp 2 (P.priorFactorMean f)) P.sigmaEta :=
  rfl

/-- Prior conditional Gaussian distribution of $\bm{b}_{t+1}$ given $\bm{f}_t$:
$\mathcal{N}(\bm{\mu}_{\bm{b},t}, \bm{\Sigma}_{\bm{b},t})$. -/
noncomputable def priorReturnLaw (f : Fin k → ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  multivariateGaussian (WithLp.toLp 2 (P.priorReturnMean f)) P.priorReturnCov

/-- Definitional unfolding of `priorReturnLaw`. -/
lemma priorReturnLaw_def (f : Fin k → ℝ) :
    P.priorReturnLaw f =
      multivariateGaussian (WithLp.toLp 2 (P.priorReturnMean f)) P.priorReturnCov :=
  rfl

/-- Pushing $\bm{\eta} \sim \mathcal{N}(\bm{0}, \bm{\Sigma}_{\bm{\eta}})$ forward along
$(\bm{I} - \bm{\Phi})\bm{f} + \bm{\eta}$ gives `priorFactorLaw P f`. -/
theorem map_priorFactorLaw (f : Fin k → ℝ) :
    (multivariateGaussian 0 P.sigmaEta).map
        (fun eta : EuclideanSpace ℝ (Fin k) ↦ WithLp.toLp 2 (P.priorFactorMean f + eta.ofLp)) =
      P.priorFactorLaw f := by
  have haff := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin k)) P.sigmaEta_posSemidef (1 : Matrix (Fin k) (Fin k) ℝ)
    (WithLp.toLp 2 (P.priorFactorMean f))
  have heq : (fun eta : EuclideanSpace ℝ (Fin k) ↦ WithLp.toLp 2 (P.priorFactorMean f + eta.ofLp)) =
      fun x ↦ (1 : Matrix (Fin k) (Fin k) ℝ).toEuclideanLin x +
        WithLp.toLp 2 (P.priorFactorMean f) := by
    ext x i; simp [add_comm]
  rw [heq, haff]
  simp [priorFactorLaw_def]

private lemma map_factor_eps_return (mF : Fin k → ℝ) {SF : Matrix (Fin k) (Fin k) ℝ}
    (hSF : SF.PosSemidef) :
    ((multivariateGaussian (WithLp.toLp 2 mF) SF).prod (multivariateGaussian 0 P.sigmaEps)).map
        (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) ↦
          WithLp.toLp 2 (P.c + P.D *ᵥ p.1.ofLp + p.2.ofLp)) =
      multivariateGaussian (WithLp.toLp 2 (P.c + P.D *ᵥ mF))
        (P.D * SF * P.Dᵀ + P.sigmaEps) := by
  let B : Matrix (Fin k ⊕ Fin n) (Fin k ⊕ Fin n) ℝ := Matrix.fromBlocks SF 0 0 P.sigmaEps
  let mJ : EuclideanSpace ℝ (Fin k ⊕ Fin n) := WithLp.toLp 2 (Sum.elim mF 0)
  have hB : B.PosSemidef := posSemidef_fromBlocks_diag hSF P.sigmaEps_posSemidef
  have hprod :
      ((multivariateGaussian (WithLp.toLp 2 mF) SF).prod (multivariateGaussian 0 P.sigmaEps)).map
        (EuclideanSpace.sumEquivProd (ι := Fin k) (κ := Fin n)).symm =
      multivariateGaussian mJ B := by
    have hzero : B.submatrix Sum.inl Sum.inr = 0 := by ext a b; simp [B]
    have hind :
        IndepFun (fun x : EuclideanSpace ℝ (Fin k ⊕ Fin n) ↦ (EuclideanSpace.sumEquivProd x).1)
          (fun x ↦ (EuclideanSpace.sumEquivProd x).2) (multivariateGaussian mJ B) :=
      (TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff mJ hB).2 hzero
    have hm₁ := TauCeti.Probability.map_comp_multivariateGaussian mJ hB Sum.inl
    have hm₂ := TauCeti.Probability.map_comp_multivariateGaussian mJ hB Sum.inr
    have hl₁ : HasLaw (fun x : EuclideanSpace ℝ (Fin k ⊕ Fin n) ↦ (EuclideanSpace.sumEquivProd x).1)
        (multivariateGaussian (WithLp.toLp 2 mF) SF) (multivariateGaussian mJ B) := by
      refine ⟨by fun_prop, ?_⟩
      have heq1 : (fun x : EuclideanSpace ℝ (Fin k ⊕ Fin n) ↦ (EuclideanSpace.sumEquivProd x).1) =
          fun x ↦ WithLp.toLp 2 fun j ↦ x (Sum.inl j) := by ext x i; rfl
      have hB1 : B.submatrix Sum.inl Sum.inl = SF := by ext a b; simp [B]
      have hm1_eq : (WithLp.toLp 2 fun j : Fin k ↦ mJ (Sum.inl j)) = WithLp.toLp 2 mF := by
        ext i; rfl
      rw [heq1, hm₁, hm1_eq, hB1]
    have hl₂ : HasLaw (fun x : EuclideanSpace ℝ (Fin k ⊕ Fin n) ↦ (EuclideanSpace.sumEquivProd x).2)
        (multivariateGaussian 0 P.sigmaEps) (multivariateGaussian mJ B) := by
      refine ⟨by fun_prop, ?_⟩
      have heq2 : (fun x : EuclideanSpace ℝ (Fin k ⊕ Fin n) ↦ (EuclideanSpace.sumEquivProd x).2) =
          fun x ↦ WithLp.toLp 2 fun j ↦ x (Sum.inr j) := by ext x i; rfl
      have hB2 : B.submatrix Sum.inr Sum.inr = P.sigmaEps := by ext a b; simp [B]
      have hm2_eq : (WithLp.toLp 2 fun j : Fin n ↦ mJ (Sum.inr j)) = 0 := by ext i; rfl
      rw [heq2, hm₂, hm2_eq, hB2]
    have hpair := (hind.hasLaw_prod hl₁ hl₂).map_eq
    calc ((multivariateGaussian (WithLp.toLp 2 mF) SF).prod
            (multivariateGaussian 0 P.sigmaEps)).map
          (EuclideanSpace.sumEquivProd (ι := Fin k) (κ := Fin n)).symm
      _ = ((multivariateGaussian mJ B).map (fun x ↦ ((EuclideanSpace.sumEquivProd x).1,
            (EuclideanSpace.sumEquivProd x).2))).map
            (EuclideanSpace.sumEquivProd (ι := Fin k) (κ := Fin n)).symm := by rw [← hpair]
      _ = (multivariateGaussian mJ B).map id := by
            rw [Measure.map_map (by fun_prop) (by fun_prop)]
            congr 1; funext x; ext (i | i) <;> rfl
      _ = multivariateGaussian mJ B := Measure.map_id
  let L : Matrix (Fin n) (Fin k ⊕ Fin n) ℝ :=
    Matrix.fromCols P.D (1 : Matrix (Fin n) (Fin n) ℝ)
  have haff := TauCeti.Probability.map_affine_multivariateGaussian mJ hB L (WithLp.toLp 2 P.c)
  have hmL : L.toEuclideanLin mJ + WithLp.toLp 2 P.c = WithLp.toLp 2 (P.c + P.D *ᵥ mF) := by
    ext i
    simp [L, mJ, Matrix.mulVec, dotProduct, add_comm]
  have hcovL : L * B * Lᵀ = P.D * SF * P.Dᵀ + P.sigmaEps := by
    ext i j
    simp only [L, B, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromCols_apply_inl,
      Matrix.fromCols_apply_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply,
      Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
      Matrix.add_apply]
    refine congrArg₂ (· + ·) ?_ ?_
    · simp only [Finset.sum_mul]
    · simp [Matrix.one_apply]
  rw [hmL, hcovL] at haff
  have hm1 : Measurable (fun x : EuclideanSpace ℝ (Fin k ⊕ Fin n) ↦
      L.toEuclideanLin x + WithLp.toLp 2 P.c) := by fun_prop
  have hm2 : Measurable
      (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin k) (κ := Fin n)).symm := by fun_prop
  rw [← haff, ← hprod, Measure.map_map hm1 hm2]
  congr 1; funext p; ext i
  have hLp : (L *ᵥ ((EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin k) (κ := Fin n)).symm p).ofLp)
      i = (P.D *ᵥ p.1.ofLp) i + p.2.ofLp i := by
    simp [L, Matrix.mulVec, dotProduct, Matrix.one_apply]
  change P.c i + (P.D *ᵥ p.1.ofLp) i + p.2.ofLp i =
    (L *ᵥ ((EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin k) (κ := Fin n)).symm p).ofLp) i + P.c i
  rw [hLp]; ring

/-- Pushing $(\bm{f}_{t+1}, \bm{\epsilon}_{t+1}) \sim \mathrm{priorFactorLaw}(\bm{f}) \otimes
\mathcal{N}(\bm{0}, \bm{\Sigma}_{\bm{\epsilon}})$ forward along
$\bm{c} + \bm{D}\bm{f}_{t+1} + \bm{\epsilon}_{t+1}$ gives `priorReturnLaw P f`. -/
theorem map_priorReturnLaw (f : Fin k → ℝ) :
    ((P.priorFactorLaw f).prod (multivariateGaussian 0 P.sigmaEps)).map
        (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) ↦
          WithLp.toLp 2 (P.c + P.D *ᵥ p.1.ofLp + p.2.ofLp)) =
      P.priorReturnLaw f := by
  simpa only [priorFactorLaw_def, priorReturnLaw_def, priorReturnMean_def, priorReturnCov_def] using
    P.map_factor_eps_return (P.priorFactorMean f) P.sigmaEta_posSemidef

/-- Pushing $(\bm{f}_{t+1}, \bm{\epsilon}_{t+1}) \sim \mathrm{postFactorLaw}(\bm{\lambda}, \bm{f},
\tilde{\bm{s}}) \otimes \mathcal{N}(\bm{0}, \bm{\Sigma}_{\bm{\epsilon}})$ forward along
$\bm{c} + \bm{D}\bm{f}_{t+1} + \bm{\epsilon}_{t+1}$ gives `postReturnLaw P lam f sNorm`. -/
theorem map_postReturnLaw (lam f sNorm : Fin k → ℝ) :
    ((P.postFactorLaw lam f sNorm).prod (multivariateGaussian 0 P.sigmaEps)).map
        (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) ↦
          WithLp.toLp 2 (P.c + P.D *ᵥ p.1.ofLp + p.2.ofLp)) =
      P.postReturnLaw lam f sNorm := by
  simpa only [postFactorLaw_def, postReturnLaw_def, postReturnMean_def, postReturnCov_def] using
    P.map_factor_eps_return (P.postFactorMean f sNorm lam) (P.posSemidef_postFactorCov lam)

/-- Two-stage Gaussian disintegration: integrating a nonnegative measurable function of
`(fNext, sNorm, eps)` against `(η, ε, ṽ) ~ N(0, Σ_η) ⊗ N(0, Σ_ε) ⊗ N(0, R)` equals first
integrating `fNext` against the Kalman posterior `postFactorLaw P lam f sNorm` and `ε ~ N(0, Σ_ε)`,
and then integrating `sNorm` against `signalLaw P lam f`. -/
theorem lintegral_shockTriple_eq_signalLaw_postFactorLaw
    (lam f : Fin k → ℝ) {g : (Fin k → ℝ) → (Fin k → ℝ) → (Fin n → ℝ) → ENNReal}
    (hg : Measurable (fun z : ((Fin k → ℝ) × (Fin k → ℝ)) × (Fin n → ℝ) ↦ g z.1.1 z.1.2 z.2)) :
    ∫⁻ t : PeriodShockSpace n k,
        let fNext := P.priorFactorMean f + t.1.ofLp
        let sNorm := signalObsMat P.theta lam *ᵥ fNext + t.2.2.ofLp
        g sNorm fNext (P.c + P.D *ᵥ fNext + t.2.1.ofLp)
        ∂periodShockLaw P =
      ∫⁻ sVec : EuclideanSpace ℝ (Fin k),
        ∫⁻ fVec : EuclideanSpace ℝ (Fin k),
          ∫⁻ epsVec : EuclideanSpace ℝ (Fin n),
            g sVec.ofLp fVec.ofLp (P.c + P.D *ᵥ fVec.ofLp + epsVec.ofLp)
            ∂(multivariateGaussian 0 P.sigmaEps)
          ∂(P.postFactorLaw lam f sVec.ofLp)
        ∂(P.signalLaw lam f) := by
  let μEta := multivariateGaussian 0 P.sigmaEta
  let μEps := multivariateGaussian 0 P.sigmaEps
  let μV := multivariateGaussian 0 P.signalBaseCov
  let J := multivariateGaussian (P.jointFactorSignalMean lam f) (P.jointFactorSignalCov lam)
  let Φ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin k ⊕ Fin k) := fun p ↦
    let fNext := P.priorFactorMean f + p.1.ofLp
    let sNorm := signalObsMat P.theta lam *ᵥ fNext + p.2.ofLp
    (EuclideanSpace.sumEquivProd (ι := Fin k) (κ := Fin k)).symm
      (WithLp.toLp 2 fNext, WithLp.toLp 2 sNorm)
  have hΦ : Measurable Φ := by
    have hf : Measurable (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
        WithLp.toLp 2 (P.priorFactorMean f + p.1.ofLp)) := by
      have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
          P.priorFactorMean f + p.1.ofLp) := by fun_prop
      exact (WithLp.measurable_toLp 2 _).comp h1
    have hs : Measurable (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
        WithLp.toLp 2
          (signalObsMat P.theta lam *ᵥ (P.priorFactorMean f + p.1.ofLp) + p.2.ofLp)) := by
      have hmul : Measurable (fun v : Fin k → ℝ ↦ signalObsMat P.theta lam *ᵥ v) :=
        (continuous_const.matrix_mulVec continuous_id).measurable
      have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
          P.priorFactorMean f + p.1.ofLp) := by fun_prop
      exact (WithLp.measurable_toLp 2 _).comp ((hmul.comp h1).add (by fun_prop))
    exact (by fun_prop : Measurable
      (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin k) (κ := Fin k)).symm).comp
      (hf.prodMk hs)
  have hΦ_eq : Φ = fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      let fNext := P.priorFactorMean f + p.1.ofLp
      let sNorm := signalObsMat P.theta lam *ᵥ fNext + p.2.ofLp
      WithLp.toLp 2 (Sum.elim fNext sNorm) := by
    funext p; ext (i | i) <;> rfl
  let ψ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) → ENNReal := fun q ↦
    ∫⁻ epsVec : EuclideanSpace ℝ (Fin n),
      g q.1.ofLp q.2.ofLp (P.c + P.D *ᵥ q.2.ofLp + epsVec.ofLp) ∂μEps
  have hinner_meas : Measurable (fun p : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) ×
      EuclideanSpace ℝ (Fin n) ↦
        g p.1.1.ofLp p.1.2.ofLp (P.c + P.D *ᵥ p.1.2.ofLp + p.2.ofLp)) := by
    have hs : Measurable (fun p : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) ×
        EuclideanSpace ℝ (Fin n) ↦ p.1.1.ofLp) := by fun_prop
    have hf : Measurable (fun p : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) ×
        EuclideanSpace ℝ (Fin n) ↦ p.1.2.ofLp) := by fun_prop
    have hb : Measurable (fun p : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) ×
        EuclideanSpace ℝ (Fin n) ↦ P.c + P.D *ᵥ p.1.2.ofLp + p.2.ofLp) := by
      have hm1 : Measurable (fun v : Fin k → ℝ ↦ P.c + P.D *ᵥ v) :=
        (continuous_const.add (continuous_const.matrix_mulVec continuous_id)).measurable
      exact (hm1.comp hf).add (by fun_prop)
    exact hg.comp ((hs.prodMk hf).prodMk hb)
  have hψ : Measurable ψ := Measurable.lintegral_prod_right hinner_meas
  have hLHS :
      (∫⁻ t : PeriodShockSpace n k,
        let fNext := P.priorFactorMean f + t.1.ofLp
        let sNorm := signalObsMat P.theta lam *ᵥ fNext + t.2.2.ofLp
        g sNorm fNext (P.c + P.D *ᵥ fNext + t.2.1.ofLp)
        ∂periodShockLaw P) =
      ∫⁻ p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k),
        ψ ((EuclideanSpace.sumEquivProd (Φ p)).2, (EuclideanSpace.sumEquivProd (Φ p)).1)
        ∂(μEta.prod μV) := by
    have hm_trip : Measurable (fun t : PeriodShockSpace n k ↦
        g (signalObsMat P.theta lam *ᵥ (P.priorFactorMean f + t.1.ofLp) + t.2.2.ofLp)
          (P.priorFactorMean f + t.1.ofLp)
          (P.c + P.D *ᵥ (P.priorFactorMean f + t.1.ofLp) + t.2.1.ofLp)) := by
      let mapT : PeriodShockSpace n k → ((Fin k → ℝ) × (Fin k → ℝ)) × (Fin n → ℝ) := fun t ↦
        let fNext := P.priorFactorMean f + t.1.ofLp
        ((signalObsMat P.theta lam *ᵥ fNext + t.2.2.ofLp, fNext),
          P.c + P.D *ᵥ fNext + t.2.1.ofLp)
      have hmT : Measurable mapT := by
        have hf : Measurable (fun t : PeriodShockSpace n k ↦ P.priorFactorMean f + t.1.ofLp) := by
          fun_prop
        have hs : Measurable (fun t : PeriodShockSpace n k ↦
            signalObsMat P.theta lam *ᵥ (P.priorFactorMean f + t.1.ofLp) + t.2.2.ofLp) :=
          ((continuous_const.matrix_mulVec continuous_id).measurable.comp hf).add (by fun_prop)
        have hb : Measurable (fun t : PeriodShockSpace n k ↦
            P.c + P.D *ᵥ (P.priorFactorMean f + t.1.ofLp) + t.2.1.ofLp) :=
          ((continuous_const.add (continuous_const.matrix_mulVec continuous_id)).measurable.comp
            hf).add (by fun_prop)
        exact (hs.prodMk hf).prodMk hb
      exact hg.comp hmT
    rw [periodShockLaw_def]
    change ∫⁻ t, _ ∂(μEta.prod (μEps.prod μV)) = _
    rw [MeasureTheory.lintegral_prod _ hm_trip.aemeasurable]
    have hinner : ∀ x : EuclideanSpace ℝ (Fin k),
        (∫⁻ y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k),
          g (signalObsMat P.theta lam *ᵥ (P.priorFactorMean f + x.ofLp) + y.2.ofLp)
            (P.priorFactorMean f + x.ofLp)
            (P.c + P.D *ᵥ (P.priorFactorMean f + x.ofLp) + y.1.ofLp)
          ∂(μEps.prod μV)) =
        ∫⁻ v : EuclideanSpace ℝ (Fin k),
          ∫⁻ e : EuclideanSpace ℝ (Fin n),
            g (signalObsMat P.theta lam *ᵥ (P.priorFactorMean f + x.ofLp) + v.ofLp)
              (P.priorFactorMean f + x.ofLp)
              (P.c + P.D *ᵥ (P.priorFactorMean f + x.ofLp) + e.ofLp)
            ∂μEps ∂μV := by
      intro x
      have hmy : Measurable (fun y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) ↦
          g (signalObsMat P.theta lam *ᵥ (P.priorFactorMean f + x.ofLp) + y.2.ofLp)
            (P.priorFactorMean f + x.ofLp)
            (P.c + P.D *ᵥ (P.priorFactorMean f + x.ofLp) + y.1.ofLp)) :=
        hm_trip.comp (measurable_const.prodMk measurable_id)
      rw [MeasureTheory.lintegral_prod_symm _ hmy.aemeasurable]
    simp_rw [hinner]
    have hswap : Measurable (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
        ψ ((EuclideanSpace.sumEquivProd (Φ p)).2, (EuclideanSpace.sumEquivProd (Φ p)).1)) :=
      hψ.comp ((by fun_prop : Measurable
        (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
          ((EuclideanSpace.sumEquivProd (Φ p)).2, (EuclideanSpace.sumEquivProd (Φ p)).1))))
    have hprod_eq := MeasureTheory.lintegral_prod
      (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
        ψ ((EuclideanSpace.sumEquivProd (Φ p)).2, (EuclideanSpace.sumEquivProd (Φ p)).1))
      hswap.aemeasurable (μ := μEta) (ν := μV)
    exact hprod_eq.symm
  rw [hLHS]
  have hmap_Φ : (μEta.prod μV).map Φ = J := by
    rw [hΦ_eq]
    exact P.map_factorSignal_eq_jointGaussian lam f
  have hstep2 :
      (∫⁻ p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k),
        ψ ((EuclideanSpace.sumEquivProd (Φ p)).2, (EuclideanSpace.sumEquivProd (Φ p)).1)
        ∂(μEta.prod μV)) =
      ∫⁻ x : EuclideanSpace ℝ (Fin k ⊕ Fin k),
        ψ ((EuclideanSpace.sumEquivProd x).2, (EuclideanSpace.sumEquivProd x).1) ∂J := by
    rw [← hmap_Φ, MeasureTheory.lintegral_map _ hΦ]
    exact hψ.comp (by fun_prop)
  rw [hstep2]
  have hpi₁ : Measurable (fun x : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦
      (EuclideanSpace.sumEquivProd x).1) := by fun_prop
  have hpi₂ : Measurable (fun x : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦
      (EuclideanSpace.sumEquivProd x).2) := by fun_prop
  have hdisint : J.map (fun x ↦ ((EuclideanSpace.sumEquivProd x).2,
        (EuclideanSpace.sumEquivProd x).1)) =
      P.signalLaw lam f ⊗ₘ (condDistrib (fun x ↦ (EuclideanSpace.sumEquivProd x).1)
        (fun x ↦ (EuclideanSpace.sumEquivProd x).2) J) := by
    rw [← P.map_snd_jointFactorSignal lam f,
      compProd_map_condDistrib hpi₂.aemeasurable hpi₁.aemeasurable]
  calc ∫⁻ x : EuclideanSpace ℝ (Fin k ⊕ Fin k),
        ψ ((EuclideanSpace.sumEquivProd x).2, (EuclideanSpace.sumEquivProd x).1) ∂J
    _ = ∫⁻ q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k), ψ q
          ∂(J.map (fun x ↦ ((EuclideanSpace.sumEquivProd x).2,
            (EuclideanSpace.sumEquivProd x).1))) := by
          rw [MeasureTheory.lintegral_map hψ (hpi₂.prodMk hpi₁)]
    _ = ∫⁻ q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k), ψ q
          ∂(P.signalLaw lam f ⊗ₘ condDistrib (fun x ↦ (EuclideanSpace.sumEquivProd x).1)
            (fun x ↦ (EuclideanSpace.sumEquivProd x).2) J) := by
          rw [hdisint]
    _ = ∫⁻ sVec : EuclideanSpace ℝ (Fin k), ∫⁻ fVec : EuclideanSpace ℝ (Fin k), ψ (sVec, fVec)
          ∂(condDistrib (fun x ↦ (EuclideanSpace.sumEquivProd x).1)
            (fun x ↦ (EuclideanSpace.sumEquivProd x).2) J sVec)
          ∂(P.signalLaw lam f) := by
          rw [Measure.lintegral_compProd hψ]
    _ = ∫⁻ sVec : EuclideanSpace ℝ (Fin k), ∫⁻ fVec : EuclideanSpace ℝ (Fin k), ψ (sVec, fVec)
          ∂(P.postFactorLaw lam f sVec.ofLp)
          ∂(P.signalLaw lam f) := by
          refine MeasureTheory.lintegral_congr_ae ?_
          have hcond : condDistrib (fun x ↦ (EuclideanSpace.sumEquivProd x).1)
              (fun x ↦ (EuclideanSpace.sumEquivProd x).2) J =ᵐ[P.signalLaw lam f]
              fun sVec ↦ P.postFactorLaw lam f sVec.ofLp := by
            simpa only [P.map_snd_jointFactorSignal lam f] using
              P.condDistrib_jointFactorSignal lam f
          filter_upwards [hcond] with sVec hsVec
          rw [hsVec]

end AttentionLQProblem

end ConditionalGaussianLaws

namespace GaussianShockSpace

open AttentionLQProblem

variable {n k T : ℕ} {P : AttentionLQProblem n k T} (S : GaussianShockSpace P)

/-- Under a joint `GaussianShockSpace P`, any measurable nonnegative function of the period-`t`
pre-state `(x_t, Λ_t, f_t)` and period-`t` shocks `(η_{t+1}, ε_{t+1}, ṽ_{t+1})` integrates by
first disintegrated-integrating the period-`t` shocks against `signalLaw`, `postFactorLaw`, and
`N(0, Σ_ε)`, then integrating the pre-state under `S.prob`. -/
theorem lintegral_periodStep_disintegrate (pol : AdmissiblePolicy n k T) (t : Fin T)
    {g : ℝ → ℝ → (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → (Fin n → ℝ) → ENNReal}
    (hg : Measurable (fun z : (((ℝ × ℝ) × (Fin k → ℝ)) ×
        ((Fin k → ℝ) × (Fin k → ℝ))) × (Fin n → ℝ) ↦
      g z.1.1.1.1 z.1.1.1.2 z.1.1.2 z.1.2.1 z.1.2.2 z.2)) :
    (∫⁻ ω : S.Ω,
        g (S.statePath pol ω t.1) (S.remBudget pol.attn ω t.1) (S.factor ω t.1)
          (S.periodSignal pol.attn t ω) (S.factor ω (t.1 + 1)) (S.returnVec t ω) ∂S.prob) =
      ∫⁻ ω : S.Ω,
        let xt := S.statePath pol ω t.1
        let Λt := S.remBudget pol.attn ω t.1
        let ft := S.factor ω t.1
        let lam := pol.attn.alloc t Λt ft
        ∫⁻ sVec : EuclideanSpace ℝ (Fin k),
          ∫⁻ fVec : EuclideanSpace ℝ (Fin k),
            ∫⁻ epsVec : EuclideanSpace ℝ (Fin n),
              g xt Λt ft sVec.ofLp fVec.ofLp (P.c + P.D *ᵥ fVec.ofLp + epsVec.ofLp)
              ∂(multivariateGaussian 0 P.sigmaEps)
            ∂(P.postFactorLaw lam ft sVec.ofLp)
          ∂(P.signalLaw lam ft) ∂S.prob := by
  let X : S.Ω → (ℝ × ℝ) × (Fin k → ℝ) := fun ω ↦
    ((S.statePath pol ω t.1, S.remBudget pol.attn ω t.1), S.factor ω t.1)
  have hX_meas : Measurable[S.shockSigmaBefore t.1] X :=
    ((S.measurable_statePath_before pol t.1).prodMk
      (S.measurable_remBudget pol.attn t.1)).prodMk (S.measurable_factor t.1)
  have hX_amb : Measurable X := hX_meas.mono (S.shockSigmaBefore_le t.1) le_rfl
  let F : ((ℝ × ℝ) × (Fin k → ℝ)) × PeriodShockSpace n k → ENNReal := fun z ↦
    let lam := pol.attn.alloc t z.1.1.2 z.1.2
    let fNext := P.priorFactorMean z.1.2 + z.2.1.ofLp
    let sNorm := signalObsMat P.theta lam *ᵥ fNext + z.2.2.2.ofLp
    g z.1.1.1 z.1.1.2 z.1.2 sNorm fNext (P.c + P.D *ᵥ fNext + z.2.2.1.ofLp)
  have hF_meas : Measurable F := by
    have hlam : Measurable (fun z : ((ℝ × ℝ) × (Fin k → ℝ)) × PeriodShockSpace n k ↦
        pol.attn.alloc t z.1.1.2 z.1.2) :=
      (pol.attn.measurable_alloc t).comp
        ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_fst))
    have hf1 : Measurable (fun z : ((ℝ × ℝ) × (Fin k → ℝ)) × PeriodShockSpace n k ↦
        P.priorFactorMean z.1.2 + z.2.1.ofLp) := by
      have hphi : Measurable (fun f : Fin k → ℝ ↦ P.priorFactorMean f) :=
        (continuous_const.matrix_mulVec continuous_id).measurable
      exact (hphi.comp (measurable_snd.comp measurable_fst)).add (by fun_prop)
    have hs1 : Measurable (fun z : ((ℝ × ℝ) × (Fin k → ℝ)) × PeriodShockSpace n k ↦
        signalObsMat P.theta (pol.attn.alloc t z.1.1.2 z.1.2) *ᵥ
          (P.priorFactorMean z.1.2 + z.2.1.ofLp) + z.2.2.2.ofLp) :=
      ((measurable_fin_matrix_mulVec k).comp
        (((continuous_signalObsMat P.theta).measurable.comp hlam).prodMk hf1)).add (by fun_prop)
    have hb1 : Measurable (fun z : ((ℝ × ℝ) × (Fin k → ℝ)) × PeriodShockSpace n k ↦
        P.c + P.D *ᵥ (P.priorFactorMean z.1.2 + z.2.1.ofLp) + z.2.2.1.ofLp) := by
      have hD : Measurable (fun f : Fin k → ℝ ↦ P.c + P.D *ᵥ f) :=
        (continuous_const.add (continuous_const.matrix_mulVec continuous_id)).measurable
      exact (hD.comp hf1).add (by fun_prop)
    exact hg.comp ((measurable_fst.prodMk (hs1.prodMk hf1)).prodMk hb1)
  have hprod : S.prob.map (fun ω ↦ (X ω, S.periodShock t ω)) =
      (S.prob.map X).prod (S.prob.map (S.periodShock t)) := by
    have h := TauCeti.Probability.map_restrict_prodMk_eq_prod_of_indep
      (S.shockSigmaBefore_le t.1) hX_meas (S.measurable_periodShock t)
      (S.indep_periodShock_shockSigmaBefore t) MeasurableSet.univ
    simpa only [Measure.restrict_univ] using h
  have hlaw : S.prob.map (S.periodShock t) = periodShockLaw P := (S.hasLaw_period t).map_eq
  have hmatch : ∀ ω, F (X ω, S.periodShock t ω) =
      g (S.statePath pol ω t.1) (S.remBudget pol.attn ω t.1) (S.factor ω t.1)
        (S.periodSignal pol.attn t ω) (S.factor ω (t.1 + 1)) (S.returnVec t ω) := by
    intro ω
    have hf_next : S.factor ω (t.1 + 1) = P.priorFactorMean (S.factor ω t.1) + S.eta t ω := by
      rw [S.factor_succ ω t.isLt, priorFactorMean_def]
    dsimp only [F, X]
    rw [S.periodShock_def t ω]
    dsimp only
    rw [← hf_next, ← S.chosenAttn_def, ← S.periodSignal_def, ← S.returnVec_def]
  have hLHS :
      (∫⁻ ω : S.Ω,
        g (S.statePath pol ω t.1) (S.remBudget pol.attn ω t.1) (S.factor ω t.1)
          (S.periodSignal pol.attn t ω) (S.factor ω (t.1 + 1)) (S.returnVec t ω) ∂S.prob) =
      ∫⁻ x, ∫⁻ sh, F (x, sh) ∂(periodShockLaw P) ∂(S.prob.map X) := by
    simp_rw [← hmatch]
    rw [← MeasureTheory.lintegral_map hF_meas (hX_amb.prodMk (S.measurable_periodShock t)),
      hprod, hlaw, MeasureTheory.lintegral_prod _ hF_meas.aemeasurable]
  rw [hLHS]
  let innerG : ((ℝ × ℝ) × (Fin k → ℝ)) → ENNReal := fun x ↦
    let lam := pol.attn.alloc t x.1.2 x.2
    ∫⁻ sVec : EuclideanSpace ℝ (Fin k),
      ∫⁻ fVec : EuclideanSpace ℝ (Fin k),
        ∫⁻ epsVec : EuclideanSpace ℝ (Fin n),
          g x.1.1 x.1.2 x.2 sVec.ofLp fVec.ofLp (P.c + P.D *ᵥ fVec.ofLp + epsVec.ofLp)
          ∂(multivariateGaussian 0 P.sigmaEps)
        ∂(P.postFactorLaw lam x.2 sVec.ofLp)
      ∂(P.signalLaw lam x.2)
  have hinner_eq : (fun x ↦ ∫⁻ sh, F (x, sh) ∂(periodShockLaw P)) = innerG := by
    funext x
    let gx : (Fin k → ℝ) → (Fin k → ℝ) → (Fin n → ℝ) → ENNReal := fun s f b ↦
      g x.1.1 x.1.2 x.2 s f b
    have hgx : Measurable (fun z : ((Fin k → ℝ) × (Fin k → ℝ)) × (Fin n → ℝ) ↦
        gx z.1.1 z.1.2 z.2) :=
      hg.comp (measurable_const.prodMk measurable_fst |>.prodMk measurable_snd)
    exact P.lintegral_shockTriple_eq_signalLaw_postFactorLaw
      (pol.attn.alloc t x.1.2 x.2) x.2 hgx
  have hinner_meas : Measurable innerG := by
    rw [← hinner_eq]
    exact Measurable.lintegral_prod_right hF_meas
  rw [hinner_eq, MeasureTheory.lintegral_map hinner_meas hX_amb]

end GaussianShockSpace

end Papers.arxiv_2403_18528
