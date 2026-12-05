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

public import Papers.arxiv_2403_18528.DynamicProgramming
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Monte Carlo Simulation and Empirical Bellman Consistency

Formalizes the Monte Carlo simulation and empirical optimization core of Algorithm 3.1 (`algo:1`,
Section 3 of Cui, Gao, and Kong, `arXiv:2403.18528`): independent standard-normal sample generators
for the signal, conditional factor, and return draws, empirical moment averages and the nested
Monte Carlo Bellman objective, existence of simplex minimizers, and strong-law consistency of the
empirical moments and Bellman objectives as $L \to \infty$. Piecewise-multilinear grid
interpolation and the backward value-policy recursion are formalized in
`Papers.arxiv_2403_18528.GridInterpolation`.

## Main declarations

- `Papers.arxiv_2403_18528.AttentionLQProblem.mcNormSignalSample`,
  `Papers.arxiv_2403_18528.AttentionLQProblem.mcSignalSample`,
  `Papers.arxiv_2403_18528.AttentionLQProblem.mcFactorSample`,
  `Papers.arxiv_2403_18528.AttentionLQProblem.mcReturnSample`: Monte Carlo sample transforms
  whose pushforward Gaussian distributions match `signalLaw`, `postFactorLaw`, and
  `returnGivenFactorLaw`.
- `Papers.arxiv_2403_18528.AttentionLQProblem.mcPaperLiteralSignalSample`: literal un-rooted
  signal simulation formula producing covariance $(\Sigma_{\bm{\eta}} +
  \Sigma_{\bm{v}}(\bm{\lambda}))^2$ instead of $\Sigma_{\bm{\eta}} +
  \Sigma_{\bm{v}}(\bm{\lambda})$.
- `Papers.arxiv_2403_18528.AttentionLQProblem.mcEmpiricalWeight`,
  `Papers.arxiv_2403_18528.AttentionLQProblem.mcEmpiricalFirstMoment`,
  `Papers.arxiv_2403_18528.AttentionLQProblem.mcEmpiricalSecondMoment`,
  `Papers.arxiv_2403_18528.AttentionLQProblem.mcPostObj`,
  `Papers.arxiv_2403_18528.AttentionLQProblem.mcPreObj`: empirical conditional moments and nested
  empirical Bellman objective, continuity, nonnegativity and upper bounds, existence of simplex
  minimizer `exists_mcOptAttnAlloc`, and strong-law consistency (`tendsto_mcPostObj_ae`,
  `tendsto_mcPreObj_outer_ae`).

## Source correspondence

- Section 3, Algorithm 3.1 (`algo:1`), Steps 1 and 3: all declarations in this module.

## Formalization Notes

- Step 3 omits the matrix square root $^{1/2}$ on $(\bm{\Sigma}_{\bm{\eta}} +
  \bm{\Sigma}_{\bm{v}}(\bm{\lambda}_t))$ in the simulated signal equation. Using
  `mcPaperLiteralSignalSample` yields covariance $(\bm{\Sigma}_{\bm{\eta}} +
  \bm{\Sigma}_{\bm{v}}(\bm{\lambda}_t))^2$ rather than
  $\bm{\Sigma}_{\bm{\eta}} + \bm{\Sigma}_{\bm{v}}(\bm{\lambda}_t)$; see
  `map_mcPaperLiteralSignalSample` and `map_signalObsMat_mcSignalSample`.
-/

public section

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2403_18528

section MonteCarloSimulation

namespace AttentionLQProblem

variable {n k T : ℕ} (P : AttentionLQProblem n k T)

/-- Normalized signal sample generator
$\tilde{\bm{s}}_{t+}(\bm{\lambda}, \bm{f}, \bm{\varepsilon}_1) =
\bm{H}(\bm{\lambda})(\bm{I}-\bm{\Phi})\bm{f} + \bm{R}_e(\bm{\lambda})^{1/2}\bm{\varepsilon}_1$,
continuously defined for all $\bm{\lambda} \ge 0$. -/
noncomputable def mcNormSignalSample (lam f eps1 : Fin k → ℝ) : Fin k → ℝ :=
  signalObsMat P.theta lam *ᵥ P.priorFactorMean f + CFC.sqrt (P.signalInnovCov lam) *ᵥ eps1

/-- Definitional unfolding of `mcNormSignalSample`. -/
lemma mcNormSignalSample_def (lam f eps1 : Fin k → ℝ) :
    P.mcNormSignalSample lam f eps1 =
      signalObsMat P.theta lam *ᵥ P.priorFactorMean f +
        CFC.sqrt (P.signalInnovCov lam) *ᵥ eps1 := by rfl

/-- Repaired raw signal sample generator (with matrix square root $^{1/2}$):
$\bm{s}_{t+}(\bm{\lambda}, \bm{f}, \bm{\varepsilon}_1) =
(\bm{I}-\bm{\Phi})\bm{f} + (\bm{\Sigma}_{\bm{\eta}} +
\bm{\Sigma}_{\bm{v}}(\bm{\lambda}))^{1/2}\bm{\varepsilon}_1$. -/
noncomputable def mcSignalSample (lam f eps1 : Fin k → ℝ) : Fin k → ℝ :=
  P.priorFactorMean f + CFC.sqrt (P.sigmaEta + P.signalNoiseCov lam) *ᵥ eps1

/-- Definitional unfolding of `mcSignalSample`. -/
lemma mcSignalSample_def (lam f eps1 : Fin k → ℝ) :
    P.mcSignalSample lam f eps1 =
      P.priorFactorMean f + CFC.sqrt (P.sigmaEta + P.signalNoiseCov lam) *ᵥ eps1 := by rfl

/-- Un-rooted signal sample formula (omitting the matrix square root $^{1/2}$):
$(\bm{I}-\bm{\Phi})\bm{f} + (\bm{\Sigma}_{\bm{\eta}} +
\bm{\Sigma}_{\bm{v}}(\bm{\lambda}))\bm{\varepsilon}_1$. -/
noncomputable def mcPaperLiteralSignalSample (lam f eps1 : Fin k → ℝ) : Fin k → ℝ :=
  P.priorFactorMean f + (P.sigmaEta + P.signalNoiseCov lam) *ᵥ eps1

/-- Definitional unfolding of `mcPaperLiteralSignalSample`. -/
lemma mcPaperLiteralSignalSample_def (lam f eps1 : Fin k → ℝ) :
    P.mcPaperLiteralSignalSample lam f eps1 =
      P.priorFactorMean f + (P.sigmaEta + P.signalNoiseCov lam) *ᵥ eps1 := by rfl

/-- Conditional posterior factor sample generator:
$\bm{f}_{t+1} = \bm{\mu}_{\bm{f},t+}(\bm{\lambda}, \bm{f}, \tilde{\bm{s}}) +
\bm{\Sigma}_{\bm{f},t+}(\bm{\lambda})^{1/2}\bm{\varepsilon}_2$. -/
noncomputable def mcFactorSample (lam f sNorm eps2 : Fin k → ℝ) : Fin k → ℝ :=
  P.postFactorMean f sNorm lam + CFC.sqrt (P.postFactorCov lam) *ᵥ eps2

/-- Definitional unfolding of `mcFactorSample`. -/
lemma mcFactorSample_def (lam f sNorm eps2 : Fin k → ℝ) :
    P.mcFactorSample lam f sNorm eps2 =
      P.postFactorMean f sNorm lam + CFC.sqrt (P.postFactorCov lam) *ᵥ eps2 := by rfl

/-- Conditional excess-return sample generator:
$\bm{b}_{t+1} = \bm{c} + \bm{D}\bm{f}_{t+1} + \bm{\Sigma}_{\bm{\epsilon}}^{1/2}\bm{\varepsilon}_3$.
-/
noncomputable def mcReturnSample (fNext : Fin k → ℝ) (eps3 : Fin n → ℝ) : Fin n → ℝ :=
  P.c + P.D *ᵥ fNext + CFC.sqrt P.sigmaEps *ᵥ eps3

/-- Definitional unfolding of `mcReturnSample`. -/
lemma mcReturnSample_def (fNext : Fin k → ℝ) (eps3 : Fin n → ℝ) :
    P.mcReturnSample fNext eps3 = P.c + P.D *ᵥ fNext + CFC.sqrt P.sigmaEps *ᵥ eps3 := by rfl

private lemma map_stdGaussian_affine {m : ℕ} (μ : Fin m → ℝ) (M : Matrix (Fin m) (Fin m) ℝ) :
    (stdGaussian (EuclideanSpace ℝ (Fin m))).map
        (fun z : EuclideanSpace ℝ (Fin m) ↦ WithLp.toLp 2 (μ + M *ᵥ z.ofLp)) =
      multivariateGaussian (WithLp.toLp 2 μ) (M * Mᵀ) := by
  have heq : (fun z : EuclideanSpace ℝ (Fin m) ↦ WithLp.toLp 2 (μ + M *ᵥ z.ofLp)) =
      fun z ↦ M.toEuclideanLin z + WithLp.toLp 2 μ := by
    ext z i; simp [add_comm]
  rw [heq, ← multivariateGaussian_zero_one (ι := Fin m)]
  simpa using TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin m)) (Matrix.PosSemidef.one) M (WithLp.toLp 2 μ)

private lemma map_stdGaussian_sqrt_affine {m : ℕ} (μ : Fin m → ℝ)
    {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosSemidef) :
    (stdGaussian (EuclideanSpace ℝ (Fin m))).map
        (fun z : EuclideanSpace ℝ (Fin m) ↦ WithLp.toLp 2 (μ + CFC.sqrt S *ᵥ z.ofLp)) =
      multivariateGaussian (WithLp.toLp 2 μ) S := by
  rw [map_stdGaussian_affine]
  have hsymm : (CFC.sqrt S)ᵀ = CFC.sqrt S :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.isSymm
  rw [hsymm, CFC.sqrt_mul_sqrt_self S hS.nonneg]

/-- Pushing `stdGaussian` forward along `P.mcNormSignalSample lam f` gives `P.signalLaw lam f`. -/
theorem map_mcNormSignalSample (lam f : Fin k → ℝ) :
    (stdGaussian (EuclideanSpace ℝ (Fin k))).map
        (fun eps1 : EuclideanSpace ℝ (Fin k) ↦
          WithLp.toLp 2 (P.mcNormSignalSample lam f eps1.ofLp)) =
      P.signalLaw lam f := by
  rw [signalLaw_def]
  exact map_stdGaussian_sqrt_affine _ (P.posDef_signalInnovCov lam).posSemidef

/-- Pushing `stdGaussian` forward along `P.mcFactorSample lam f sNorm` gives
`P.postFactorLaw lam f sNorm`. -/
theorem map_mcFactorSample (lam f sNorm : Fin k → ℝ) :
    (stdGaussian (EuclideanSpace ℝ (Fin k))).map
        (fun eps2 : EuclideanSpace ℝ (Fin k) ↦
          WithLp.toLp 2 (P.mcFactorSample lam f sNorm eps2.ofLp)) =
      P.postFactorLaw lam f sNorm := by
  rw [postFactorLaw_def]
  exact map_stdGaussian_sqrt_affine _ (P.posSemidef_postFactorCov lam)

/-- Pushing `stdGaussian` forward along `P.mcReturnSample fNext` gives
`P.returnGivenFactorLaw fNext`. -/
theorem map_mcReturnSample (fNext : Fin k → ℝ) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).map
        (fun eps3 : EuclideanSpace ℝ (Fin n) ↦
          WithLp.toLp 2 (P.mcReturnSample fNext eps3.ofLp)) =
      P.returnGivenFactorLaw fNext := by
  rw [returnGivenFactorLaw_def]
  exact map_stdGaussian_sqrt_affine _ P.sigmaEps_posSemidef

/-- Pushing `stdGaussian` forward along the repaired raw signal generator `P.mcSignalSample`
yields `N((I - Φ)f, Σ_η + Σ_v(λ))` for any strictly positive attention allocation
$\bm{\lambda} > 0$, and multiplying by $\bm{H}(\bm{\lambda})$ recovers `P.signalLaw lam f`
identically. -/
theorem map_signalObsMat_mcSignalSample (f : Fin k → ℝ) {lam : Fin k → ℝ} (hpos : ∀ j, 0 < lam j) :
    let H := signalObsMat P.theta lam
    (stdGaussian (EuclideanSpace ℝ (Fin k))).map
        (fun eps1 : EuclideanSpace ℝ (Fin k) ↦
          WithLp.toLp 2 (P.mcSignalSample lam f eps1.ofLp)) =
        multivariateGaussian (WithLp.toLp 2 (P.priorFactorMean f))
          (P.sigmaEta + P.signalNoiseCov lam) ∧
      (stdGaussian (EuclideanSpace ℝ (Fin k))).map
          (fun eps1 : EuclideanSpace ℝ (Fin k) ↦
            WithLp.toLp 2 (H *ᵥ P.mcSignalSample lam f eps1.ofLp)) =
        P.signalLaw lam f := by
  intro H
  have hS : (P.sigmaEta + P.signalNoiseCov lam).PosSemidef :=
    P.sigmaEta_posSemidef.add (P.posDef_signalNoiseCov hpos).posSemidef
  have h1 := map_stdGaussian_sqrt_affine (P.priorFactorMean f) hS
  refine ⟨h1, ?_⟩
  have hcomp : (fun eps1 : EuclideanSpace ℝ (Fin k) ↦
        WithLp.toLp 2 (H *ᵥ P.mcSignalSample lam f eps1.ofLp)) =
      (fun x : EuclideanSpace ℝ (Fin k) ↦ H.toEuclideanLin x) ∘
        (fun eps1 ↦ WithLp.toLp 2 (P.mcSignalSample lam f eps1.ofLp)) := by
    ext eps1 i; rfl
  have hmeas_samp : Measurable (fun eps1 : EuclideanSpace ℝ (Fin k) ↦
      WithLp.toLp 2 (P.mcSignalSample lam f eps1.ofLp)) := by
    simp only [mcSignalSample_def]; fun_prop
  rw [hcomp, ← Measure.map_map (by fun_prop) hmeas_samp]
  simp only [mcSignalSample_def]
  rw [h1]
  have hlin := TauCeti.Probability.map_affine_multivariateGaussian
    (WithLp.toLp 2 (P.priorFactorMean f)) hS H 0
  have hcov : H * (P.sigmaEta + P.signalNoiseCov lam) * Hᵀ = P.signalInnovCov lam := by
    have hH_symm : Hᵀ = H := transpose_signalObsMat P.theta lam
    have hHRH : H * P.signalNoiseCov lam * H = P.signalBaseCov := by
      ext i j
      by_cases hij : i = j
      · subst hij
        have hlt : 0 < lam i * P.theta i := mul_pos (hpos i) (P.theta_pos i)
        have hsub : 0 < Real.exp (lam i * P.theta i) - 1 := by
          linarith [Real.one_lt_exp_iff.mpr hlt]
        simp only [H, signalObsMat_def, signalNoiseCov_def, signalBaseCov_def,
          Matrix.mul_diagonal, Matrix.diagonal_apply_eq]
        rw [mul_comm _ (Real.sqrt _), ← mul_assoc, Real.mul_self_sqrt hsub.le,
          mul_div_cancel₀ _ hsub.ne']
      · simp [H, signalObsMat_def, signalNoiseCov_def, signalBaseCov_def, hij]
    dsimp only [H]
    rw [hH_symm, Matrix.mul_add, Matrix.add_mul, hHRH, signalInnovCov_def, kalmanInnovCov_def,
      ← hH_symm, Matrix.mul_assoc]
  have hmean : H.toEuclideanLin (WithLp.toLp 2 (P.priorFactorMean f)) + 0 =
      WithLp.toLp 2 (H *ᵥ P.priorFactorMean f) := by
    ext i; simp
  simpa [signalLaw_def, hmean, hcov] using hlin

/-- Pushing `stdGaussian` forward along the un-rooted formula `mcPaperLiteralSignalSample`
(omitting $^{1/2}$) gives covariance
$(\bm{\Sigma}_{\bm{\eta}} + \bm{\Sigma}_{\bm{v}}(\bm{\lambda}))^2$ instead of
$\bm{\Sigma}_{\bm{\eta}} + \bm{\Sigma}_{\bm{v}}(\bm{\lambda})$. -/
theorem map_mcPaperLiteralSignalSample (lam f : Fin k → ℝ) :
    (stdGaussian (EuclideanSpace ℝ (Fin k))).map
        (fun eps1 : EuclideanSpace ℝ (Fin k) ↦
          WithLp.toLp 2 (P.mcPaperLiteralSignalSample lam f eps1.ofLp)) =
      multivariateGaussian (WithLp.toLp 2 (P.priorFactorMean f))
        ((P.sigmaEta + P.signalNoiseCov lam) ^ 2) := by
  have hSymm : (P.sigmaEta + P.signalNoiseCov lam)ᵀ = P.sigmaEta + P.signalNoiseCov lam := by
    rw [Matrix.transpose_add, P.sigmaEta_posSemidef.isHermitian.isSymm]
    ext i j; simp [signalNoiseCov_def]
  simpa only [mcPaperLiteralSignalSample_def, pow_two, hSymm] using
    map_stdGaussian_affine (P.priorFactorMean f) (P.sigmaEta + P.signalNoiseCov lam)

end AttentionLQProblem

end MonteCarloSimulation

section EmpiricalBellmanObjective

namespace AttentionLQProblem

variable {n k T : ℕ} (P : AttentionLQProblem n k T)

/-- Inner empirical expectation $\frac{1}{L}\sum_{\ell_2=1}^L h_{t+1}(\Lambda',
\bm{f}_{t+1}^{(\ell_2)})$. -/
noncomputable def mcEmpiricalWeight {L : ℕ} (hNext : ℝ → (Fin k → ℝ) → ℝ)
    (ΛNext : ℝ) (lam f sNorm : Fin k → ℝ) (eps2 : Fin L → Fin k → ℝ) : ℝ :=
  (L : ℝ)⁻¹ * ∑ l2 : Fin L, hNext ΛNext (P.mcFactorSample lam f sNorm (eps2 l2))

/-- Definitional unfolding of `mcEmpiricalWeight`. -/
lemma mcEmpiricalWeight_def {L : ℕ} (hNext : ℝ → (Fin k → ℝ) → ℝ)
    (ΛNext : ℝ) (lam f sNorm : Fin k → ℝ) (eps2 : Fin L → Fin k → ℝ) :
    P.mcEmpiricalWeight hNext ΛNext lam f sNorm eps2 =
      (L : ℝ)⁻¹ * ∑ l2 : Fin L, hNext ΛNext (P.mcFactorSample lam f sNorm (eps2 l2)) := by rfl

/-- Inner empirical first moment $\frac{1}{L}\sum_{\ell_2=1}^L h_{t+1}(\Lambda',
\bm{f}_{t+1}^{(\ell_2)}) \bm{b}_{t+1}^{(\ell_2)}$. -/
noncomputable def mcEmpiricalFirstMoment {L : ℕ} (hNext : ℝ → (Fin k → ℝ) → ℝ)
    (ΛNext : ℝ) (lam f sNorm : Fin k → ℝ) (eps2 : Fin L → Fin k → ℝ)
    (eps3 : Fin L → Fin n → ℝ) : Fin n → ℝ :=
  (L : ℝ)⁻¹ • ∑ l2 : Fin L,
    hNext ΛNext (P.mcFactorSample lam f sNorm (eps2 l2)) •
      P.mcReturnSample (P.mcFactorSample lam f sNorm (eps2 l2)) (eps3 l2)

/-- Definitional unfolding of `mcEmpiricalFirstMoment`. -/
lemma mcEmpiricalFirstMoment_def {L : ℕ} (hNext : ℝ → (Fin k → ℝ) → ℝ)
    (ΛNext : ℝ) (lam f sNorm : Fin k → ℝ) (eps2 : Fin L → Fin k → ℝ)
    (eps3 : Fin L → Fin n → ℝ) :
    P.mcEmpiricalFirstMoment hNext ΛNext lam f sNorm eps2 eps3 =
      (L : ℝ)⁻¹ • ∑ l2 : Fin L,
        hNext ΛNext (P.mcFactorSample lam f sNorm (eps2 l2)) •
          P.mcReturnSample (P.mcFactorSample lam f sNorm (eps2 l2)) (eps3 l2) := by rfl

/-- Inner empirical second moment $\frac{1}{L}\sum_{\ell_2=1}^L h_{t+1}(\Lambda',
\bm{f}_{t+1}^{(\ell_2)}) \bm{b}_{t+1}^{(\ell_2)} (\bm{b}_{t+1}^{(\ell_2)})^\top$. -/
noncomputable def mcEmpiricalSecondMoment {L : ℕ} (hNext : ℝ → (Fin k → ℝ) → ℝ)
    (ΛNext : ℝ) (lam f sNorm : Fin k → ℝ) (eps2 : Fin L → Fin k → ℝ)
    (eps3 : Fin L → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (L : ℝ)⁻¹ • ∑ l2 : Fin L,
    hNext ΛNext (P.mcFactorSample lam f sNorm (eps2 l2)) •
      Matrix.vecMulVec
        (P.mcReturnSample (P.mcFactorSample lam f sNorm (eps2 l2)) (eps3 l2))
        (P.mcReturnSample (P.mcFactorSample lam f sNorm (eps2 l2)) (eps3 l2))

/-- Definitional unfolding of `mcEmpiricalSecondMoment`. -/
lemma mcEmpiricalSecondMoment_def {L : ℕ} (hNext : ℝ → (Fin k → ℝ) → ℝ)
    (ΛNext : ℝ) (lam f sNorm : Fin k → ℝ) (eps2 : Fin L → Fin k → ℝ)
    (eps3 : Fin L → Fin n → ℝ) :
    P.mcEmpiricalSecondMoment hNext ΛNext lam f sNorm eps2 eps3 =
      (L : ℝ)⁻¹ • ∑ l2 : Fin L,
        hNext ΛNext (P.mcFactorSample lam f sNorm (eps2 l2)) •
          Matrix.vecMulVec
            (P.mcReturnSample (P.mcFactorSample lam f sNorm (eps2 l2)) (eps3 l2))
            (P.mcReturnSample (P.mcFactorSample lam f sNorm (eps2 l2)) (eps3 l2)) := by rfl

/-- Empirical post-signal Schur-complement cost
$g(\bm{\lambda}; \Lambda, \bm{f}, \tilde{\bm{s}})$. -/
noncomputable def mcPostObj {L : ℕ} (t : Fin T) (hNext : ℝ → (Fin k → ℝ) → ℝ)
    (ΛNext : ℝ) (lam f sNorm : Fin k → ℝ) (eps2 : Fin L → Fin k → ℝ)
    (eps3 : Fin L → Fin n → ℝ) : ℝ :=
  let m0 := P.mcEmpiricalWeight hNext ΛNext lam f sNorm eps2
  let m1 := P.mcEmpiricalFirstMoment hNext ΛNext lam f sNorm eps2 eps3
  let M2 := P.mcEmpiricalSecondMoment hNext ΛNext lam f sNorm eps2 eps3
  let M22 := P.A t + M2
  let v1 := P.p t + P.a t • m1
  (P.q t + P.a t ^ 2 * m0) - v1 ⬝ᵥ (M22⁻¹ *ᵥ v1)

/-- Definitional unfolding of `mcPostObj`. -/
lemma mcPostObj_def {L : ℕ} (t : Fin T) (hNext : ℝ → (Fin k → ℝ) → ℝ)
    (ΛNext : ℝ) (lam f sNorm : Fin k → ℝ) (eps2 : Fin L → Fin k → ℝ)
    (eps3 : Fin L → Fin n → ℝ) :
    P.mcPostObj t hNext ΛNext lam f sNorm eps2 eps3 =
      (P.q t + P.a t ^ 2 * P.mcEmpiricalWeight hNext ΛNext lam f sNorm eps2) -
        (P.p t + P.a t • P.mcEmpiricalFirstMoment hNext ΛNext lam f sNorm eps2 eps3) ⬝ᵥ
          ((P.A t + P.mcEmpiricalSecondMoment hNext ΛNext lam f sNorm eps2 eps3)⁻¹ *ᵥ
            (P.p t + P.a t • P.mcEmpiricalFirstMoment hNext ΛNext lam f sNorm eps2 eps3)) := by rfl

/-- Outer empirical Bellman objective $\frac{1}{L}\sum_{\ell_1=1}^L g(\bm{\lambda}; \Lambda,
\bm{f}, \tilde{\bm{s}}^{(\ell_1)})$ minimized over $\Delta_{\mathrm{att}}(\Lambda)$. -/
noncomputable def mcPreObj {L1 L2 : ℕ} (t : Fin T) (hNext : ℝ → (Fin k → ℝ) → ℝ)
    (Λ : ℝ) (lam f : Fin k → ℝ) (eps1 : Fin L1 → Fin k → ℝ)
    (eps2 : Fin L2 → Fin k → ℝ) (eps3 : Fin L2 → Fin n → ℝ) : ℝ :=
  let ΛNext := max 0 (Λ - ∑ j, lam j)
  (L1 : ℝ)⁻¹ * ∑ l1 : Fin L1,
    P.mcPostObj t hNext ΛNext lam f (P.mcNormSignalSample lam f (eps1 l1)) eps2 eps3

/-- Definitional unfolding of `mcPreObj`. -/
lemma mcPreObj_def {L1 L2 : ℕ} (t : Fin T) (hNext : ℝ → (Fin k → ℝ) → ℝ)
    (Λ : ℝ) (lam f : Fin k → ℝ) (eps1 : Fin L1 → Fin k → ℝ)
    (eps2 : Fin L2 → Fin k → ℝ) (eps3 : Fin L2 → Fin n → ℝ) :
    P.mcPreObj t hNext Λ lam f eps1 eps2 eps3 =
      (L1 : ℝ)⁻¹ * ∑ l1 : Fin L1,
        P.mcPostObj t hNext (max 0 (Λ - ∑ j, lam j)) lam f
          (P.mcNormSignalSample lam f (eps1 l1)) eps2 eps3 := by rfl

private lemma matrix_sum_apply {α β R ι : Type*} [AddCommMonoid R]
    (s : Finset ι) (M : ι → Matrix α β R) (a : α) (b : β) :
    (∑ x ∈ s, M x) a b = ∑ x ∈ s, M x a b := by
  classical
  refine Finset.induction_on s (by simp) fun x s hx _ ↦ ?_
  simp [hx]

private lemma posSemidef_vecMulVec_self {ι : Type*} [Finite ι] (v : ι → ℝ) :
    (Matrix.vecMulVec v v).PosSemidef := by
  have := Fintype.ofFinite ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext a b; simp [Matrix.vecMulVec_apply, mul_comm]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
    have heq : (∑ i : ι, x i * ∑ j : ι, v i * v j * x j) = (∑ i : ι, v i * x i) ^ 2 := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq]; exact sq_nonneg _

private lemma posSemidef_rankOne_mc {L : ℕ} (_hL : 0 < L)
    (t : Fin T) {hNext : ℝ → (Fin k → ℝ) → ℝ} {ΛNext : ℝ}
    (hh_nn : ∀ f', 0 ≤ hNext ΛNext f') (lam f sNorm : Fin k → ℝ)
    (eps2 : Fin L → Fin k → ℝ) (eps3 : Fin L → Fin n → ℝ) :
    let m0 := P.mcEmpiricalWeight hNext ΛNext lam f sNorm eps2
    let m1 := P.mcEmpiricalFirstMoment hNext ΛNext lam f sNorm eps2 eps3
    let M2 := P.mcEmpiricalSecondMoment hNext ΛNext lam f sNorm eps2 eps3
    (stageCostMatrix (P.A t + M2) (P.p t + P.a t • m1) (P.q t + P.a t ^ 2 * m0)).PosSemidef := by
  intro m0 m1 M2
  have hB : (stageCostMatrix (P.A t) (P.p t) (P.q t)).PosSemidef := P.B_posSemidef t
  have hsum : (stageCostMatrix M2 (P.a t • m1) (P.a t ^ 2 * m0)).PosSemidef := by
    have hLnn : (0 : ℝ) ≤ (L : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg L)
    have hblock :
        stageCostMatrix M2 (P.a t • m1) (P.a t ^ 2 * m0) =
          (L : ℝ)⁻¹ • ∑ l2 : Fin L,
            let f' := P.mcFactorSample lam f sNorm (eps2 l2)
            let b' := P.mcReturnSample f' (eps3 l2)
            hNext ΛNext f' • Matrix.vecMulVec (Sum.elim b' (fun _ ↦ P.a t))
              (Sum.elim b' (fun _ ↦ P.a t)) := by
      ext (i | _) (j | _)
      · simp only [stageCostMatrix_def, Matrix.fromBlocks_apply₁₁, M2, mcEmpiricalSecondMoment_def,
          Matrix.smul_apply, smul_eq_mul, matrix_sum_apply, Matrix.vecMulVec_apply, Sum.elim_inl]
      · simp only [stageCostMatrix_def, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, m1,
          mcEmpiricalFirstMoment_def, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
          Matrix.smul_apply, matrix_sum_apply, Matrix.vecMulVec_apply, Sum.elim_inl, Sum.elim_inr,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun l2 _ ↦ ?_; ring
      · simp only [stageCostMatrix_def, Matrix.fromBlocks_apply₂₁, Matrix.of_apply, m1,
          mcEmpiricalFirstMoment_def, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
          Matrix.smul_apply, matrix_sum_apply, Matrix.vecMulVec_apply, Sum.elim_inl, Sum.elim_inr,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun l2 _ ↦ ?_; ring
      · simp only [stageCostMatrix_def, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, m0,
          mcEmpiricalWeight_def, Matrix.smul_apply, smul_eq_mul, matrix_sum_apply,
          Matrix.vecMulVec_apply, Sum.elim_inr, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l2 _ ↦ ?_; ring
    rw [hblock]
    refine Matrix.PosSemidef.smul ?_ hLnn
    refine Finset.sum_induction _ (fun (A : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) ↦
        A.PosSemidef) (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun l2 _ ↦ ?_
    exact (posSemidef_vecMulVec_self _).smul (hh_nn _)
  have hadd : stageCostMatrix (P.A t + M2) (P.p t + P.a t • m1) (P.q t + P.a t ^ 2 * m0) =
      stageCostMatrix (P.A t) (P.p t) (P.q t) +
        stageCostMatrix M2 (P.a t • m1) (P.a t ^ 2 * m0) := by
    ext (i | _) (j | _) <;> simp [stageCostMatrix_def]
  rw [hadd]; exact hB.add hsum

/-- Continuity of the empirical post-signal objective `lam ↦ P.mcPostObj ...` when `hNext` is
continuous and the empirical gain matrix `P.A t + M2` is positive definite at `lam`. -/
lemma continuousAt_mcPostObj {L : ℕ} (t : Fin T) {hNext : ℝ → (Fin k → ℝ) → ℝ}
    (hh_cont : Continuous (Function.uncurry hNext))
    (eps2 : Fin L → Fin k → ℝ) (eps3 : Fin L → Fin n → ℝ)
    {p₀ : ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) × (Fin k → ℝ)}
    (hPD : (P.A t + P.mcEmpiricalSecondMoment hNext (max 0 (p₀.1.1.1 - ∑ j, p₀.1.2 j))
      p₀.1.2 p₀.1.1.2 p₀.2 eps2 eps3).PosDef) :
    ContinuousAt (fun q : ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) × (Fin k → ℝ) ↦
      P.mcPostObj t hNext (max 0 (q.1.1.1 - ∑ j, q.1.2 j)) q.1.2 q.1.1.2 q.2 eps2 eps3) p₀ := by
  have hΛ : Continuous (fun q : ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) × (Fin k → ℝ) ↦
      max 0 (q.1.1.1 - ∑ j, q.1.2 j)) :=
    continuous_const.max ((continuous_fst.comp (continuous_fst.comp continuous_fst)).sub
      (continuous_finsetSum _ fun j _ ↦
        (continuous_apply j).comp (continuous_snd.comp continuous_fst)))
  have hfSamp (l2 : Fin L) :
      Continuous (fun q : ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) × (Fin k → ℝ) ↦
        P.mcFactorSample q.1.2 q.1.1.2 q.2 (eps2 l2)) := by
    simp only [mcFactorSample_def]
    have hmean : Continuous (fun q : ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) × (Fin k → ℝ) ↦
        P.postFactorMean q.1.1.2 q.2 q.1.2) :=
      P.continuous_postFactorMean.comp
        (((continuous_snd.comp (continuous_fst.comp continuous_fst)).prodMk
          continuous_snd).prodMk (continuous_snd.comp continuous_fst))
    have hsqrt : Continuous (fun q : ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) × (Fin k → ℝ) ↦
        CFC.sqrt (P.postFactorCov q.1.2) *ᵥ eps2 l2) :=
      (P.continuous_sqrt_postFactorCov.comp
        (continuous_snd.comp continuous_fst)).matrix_mulVec continuous_const
    exact hmean.add hsqrt
  have hbSamp (l2 : Fin L) :
      Continuous (fun q : ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) × (Fin k → ℝ) ↦
        P.mcReturnSample (P.mcFactorSample q.1.2 q.1.1.2 q.2 (eps2 l2)) (eps3 l2)) :=
    (continuous_const.add (continuous_const.matrix_mulVec (hfSamp l2))).add continuous_const
  have hw (l2 : Fin L) :
      Continuous (fun q : ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) × (Fin k → ℝ) ↦
        hNext (max 0 (q.1.1.1 - ∑ j, q.1.2 j))
          (P.mcFactorSample q.1.2 q.1.1.2 q.2 (eps2 l2))) :=
    hh_cont.comp (hΛ.prodMk (hfSamp l2))
  have hm0 : Continuous (fun q : ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) × (Fin k → ℝ) ↦
      P.mcEmpiricalWeight hNext (max 0 (q.1.1.1 - ∑ j, q.1.2 j))
        q.1.2 q.1.1.2 q.2 eps2) :=
    continuous_const.mul (continuous_finsetSum _ fun l2 _ ↦ hw l2)
  have hm1 : Continuous (fun q : ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) × (Fin k → ℝ) ↦
      P.mcEmpiricalFirstMoment hNext (max 0 (q.1.1.1 - ∑ j, q.1.2 j))
        q.1.2 q.1.1.2 q.2 eps2 eps3) :=
    (continuous_const : Continuous (fun _ :
      ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) × (Fin k → ℝ) ↦ (L : ℝ)⁻¹)).smul
        (continuous_finsetSum _ fun l2 _ ↦ (hw l2).smul (hbSamp l2))
  have hM2 : Continuous (fun q : ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) × (Fin k → ℝ) ↦
      P.A t + P.mcEmpiricalSecondMoment hNext (max 0 (q.1.1.1 - ∑ j, q.1.2 j))
        q.1.2 q.1.1.2 q.2 eps2 eps3) := by
    refine continuous_const.add ((continuous_const : Continuous (fun _ :
      ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) × (Fin k → ℝ) ↦ (L : ℝ)⁻¹)).smul
        (continuous_finsetSum _ fun l2 _ ↦ ?_))
    refine (hw l2).smul (continuous_matrix fun i j ↦ ?_)
    exact ((continuous_apply i).comp (hbSamp l2)).mul ((continuous_apply j).comp (hbSamp l2))
  have hInv : ContinuousAt (fun q : ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) × (Fin k → ℝ) ↦
      (P.A t + P.mcEmpiricalSecondMoment hNext (max 0 (q.1.1.1 - ∑ j, q.1.2 j))
        q.1.2 q.1.1.2 q.2 eps2 eps3)⁻¹) p₀ := by
    have heq : (fun q : ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) × (Fin k → ℝ) ↦
        (P.A t + P.mcEmpiricalSecondMoment hNext (max 0 (q.1.1.1 - ∑ j, q.1.2 j))
          q.1.2 q.1.1.2 q.2 eps2 eps3)⁻¹) =
        fun q ↦ (P.A t + P.mcEmpiricalSecondMoment hNext (max 0 (q.1.1.1 - ∑ j, q.1.2 j))
            q.1.2 q.1.1.2 q.2 eps2 eps3).det⁻¹ •
          (P.A t + P.mcEmpiricalSecondMoment hNext (max 0 (q.1.1.1 - ∑ j, q.1.2 j))
            q.1.2 q.1.1.2 q.2 eps2 eps3).adjugate := by
      ext q i j; simp [Matrix.inv_def]
    rw [heq]
    exact (hM2.matrix_det.continuousAt.inv₀ hPD.det_pos.ne').smul
      hM2.matrix_adjugate.continuousAt
  have hv1 : Continuous (fun q : ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) × (Fin k → ℝ) ↦
      P.p t + P.a t • P.mcEmpiricalFirstMoment hNext (max 0 (q.1.1.1 - ∑ j, q.1.2 j))
        q.1.2 q.1.1.2 q.2 eps2 eps3) :=
    continuous_const.add ((continuous_const : Continuous (fun _ :
      ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) × (Fin k → ℝ) ↦ P.a t)).smul hm1)
  have hq0 : Continuous (fun q : ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) × (Fin k → ℝ) ↦
      P.q t + P.a t ^ 2 * P.mcEmpiricalWeight hNext (max 0 (q.1.1.1 - ∑ j, q.1.2 j))
        q.1.2 q.1.1.2 q.2 eps2) :=
    continuous_const.add (continuous_const.mul hm0)
  have hdot : Continuous (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦ q.1 ⬝ᵥ q.2) :=
    continuous_fst.dotProduct continuous_snd
  have hmulV : Continuous (fun q : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦ q.1 *ᵥ q.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  exact hq0.continuousAt.sub
    (hdot.continuousAt.comp (hv1.continuousAt.prodMk
      (hmulV.continuousAt.comp (hInv.prodMk hv1.continuousAt))))

/-- Nonnegativity and uniform upper bound for `mcPostObj` when `hNext` takes values in `[0, C]`
and the empirical gain matrix is positive definite. -/
theorem mcPostObj_nonneg_and_le {L : ℕ} (hL : 0 < L) (t : Fin T)
    {hNext : ℝ → (Fin k → ℝ) → ℝ} {C : ℝ} {ΛNext : ℝ}
    (hh_bound : ∀ f', 0 ≤ hNext ΛNext f' ∧ hNext ΛNext f' ≤ C)
    (lam f sNorm : Fin k → ℝ) (eps2 : Fin L → Fin k → ℝ) (eps3 : Fin L → Fin n → ℝ)
    (hPD : (P.A t + P.mcEmpiricalSecondMoment hNext ΛNext lam f sNorm eps2 eps3).PosDef) :
    0 ≤ P.mcPostObj t hNext ΛNext lam f sNorm eps2 eps3 ∧
      P.mcPostObj t hNext ΛNext lam f sNorm eps2 eps3 ≤ P.q t + P.a t ^ 2 * C := by
  have hB := P.posSemidef_rankOne_mc hL t (fun f' ↦ (hh_bound f').1) lam f sNorm eps2 eps3
  have hSchur_nn : 0 ≤ P.mcPostObj t hNext ΛNext lam f sNorm eps2 eps3 := by
    have hquad := hB.dotProduct_mulVec_nonneg (Sum.elim
      (-((P.A t + P.mcEmpiricalSecondMoment hNext ΛNext lam f sNorm eps2 eps3)⁻¹ *ᵥ
        (P.p t + P.a t • P.mcEmpiricalFirstMoment hNext ΛNext lam f sNorm eps2 eps3)))
      (fun _ ↦ (1 : ℝ)))
    simp only [star_trivial] at hquad
    rw [dotProduct_stageCostMatrix_mulVec] at hquad
    let M22 := P.A t + P.mcEmpiricalSecondMoment hNext ΛNext lam f sNorm eps2 eps3
    let v1 := P.p t + P.a t • P.mcEmpiricalFirstMoment hNext ΛNext lam f sNorm eps2 eps3
    have hM : M22 *ᵥ (M22⁻¹ *ᵥ v1) = v1 := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M22 (isUnit_iff_ne_zero.mpr hPD.det_pos.ne'),
        one_mulVec]
    have hneg : (-(M22⁻¹ *ᵥ v1)) ⬝ᵥ (M22 *ᵥ (-(M22⁻¹ *ᵥ v1))) = v1 ⬝ᵥ (M22⁻¹ *ᵥ v1) := by
      rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg, hM, dotProduct_comm]
    have heq : (-(M22⁻¹ *ᵥ v1)) ⬝ᵥ (M22 *ᵥ (-(M22⁻¹ *ᵥ v1))) +
        2 * (-(M22⁻¹ *ᵥ v1) ⬝ᵥ v1) * 1 +
        (P.q t + P.a t ^ 2 * P.mcEmpiricalWeight hNext ΛNext lam f sNorm eps2) * 1 ^ 2 =
        P.mcPostObj t hNext ΛNext lam f sNorm eps2 eps3 := by
      rw [hneg, neg_dotProduct, dotProduct_comm (M22⁻¹ *ᵥ v1) v1, mcPostObj_def]
      dsimp only [M22, v1]; ring
    linarith
  have hm0_le : P.mcEmpiricalWeight hNext ΛNext lam f sNorm eps2 ≤ C := by
    rw [mcEmpiricalWeight_def]
    calc (L : ℝ)⁻¹ * ∑ l2 : Fin L, hNext ΛNext (P.mcFactorSample lam f sNorm (eps2 l2))
        ≤ (L : ℝ)⁻¹ * ∑ _l2 : Fin L, C := by gcongr with l2 _; exact (hh_bound _).2
      _ = C := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hL.ne'), one_mul]
  have hquad_nn : 0 ≤ (P.p t + P.a t • P.mcEmpiricalFirstMoment hNext ΛNext lam f sNorm eps2 eps3)
      ⬝ᵥ ((P.A t + P.mcEmpiricalSecondMoment hNext ΛNext lam f sNorm eps2 eps3)⁻¹ *ᵥ
        (P.p t + P.a t • P.mcEmpiricalFirstMoment hNext ΛNext lam f sNorm eps2 eps3)) := by
    simpa only [star_trivial] using hPD.inv.posSemidef.dotProduct_mulVec_nonneg _
  have hle : P.mcPostObj t hNext ΛNext lam f sNorm eps2 eps3 ≤ P.q t + P.a t ^ 2 * C := by
    rw [mcPostObj_def]; nlinarith [sq_nonneg (P.a t)]
  exact ⟨hSchur_nn, hle⟩

/-- Existence of a minimizer $\bm{\lambda}_t^{\mathrm{MC}} \in \Delta_{\mathrm{att}}(\Lambda)$
of `mcPreObj` whenever the empirical gain matrix is positive definite on the simplex. -/
theorem exists_mcOptAttnAlloc {L1 L2 : ℕ} (t : Fin T)
    {hNext : ℝ → (Fin k → ℝ) → ℝ} (hh_cont : Continuous (Function.uncurry hNext))
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (f : Fin k → ℝ)
    (eps1 : Fin L1 → Fin k → ℝ) (eps2 : Fin L2 → Fin k → ℝ) (eps3 : Fin L2 → Fin n → ℝ)
    (hPD : ∀ lam ∈ attentionSimplex k Λ, ∀ l1 : Fin L1,
      (P.A t + P.mcEmpiricalSecondMoment hNext (max 0 (Λ - ∑ j, lam j)) lam f
        (P.mcNormSignalSample lam f (eps1 l1)) eps2 eps3).PosDef) :
    ∃ lamOpt ∈ attentionSimplex k Λ, ∀ lam ∈ attentionSimplex k Λ,
      P.mcPreObj t hNext Λ lamOpt f eps1 eps2 eps3 ≤
        P.mcPreObj t hNext Λ lam f eps1 eps2 eps3 := by
  let objPost : ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) × (Fin k → ℝ) → ℝ := fun q ↦
    P.mcPostObj t hNext (max 0 (q.1.1.1 - ∑ j, q.1.2 j)) q.1.2 q.1.1.2 q.2 eps2 eps3
  have hContOn : ContinuousOn (fun lam ↦ P.mcPreObj t hNext Λ lam f eps1 eps2 eps3)
      (attentionSimplex k Λ) := by
    intro lam hlam
    refine ContinuousAt.continuousWithinAt ?_
    simp only [mcPreObj_def]
    refine continuousAt_const.mul ?_
    have hterm (l1 : Fin L1) : ContinuousAt
        (fun mu : Fin k → ℝ ↦ objPost (((Λ, f), mu), P.mcNormSignalSample mu f (eps1 l1))) lam := by
      let φ : (Fin k → ℝ) → ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) × (Fin k → ℝ) :=
        fun mu ↦ (((Λ, f), mu), P.mcNormSignalSample mu f (eps1 l1))
      have hφ : Continuous φ := by
        refine (continuous_const.prodMk continuous_id).prodMk ?_
        simp only [mcNormSignalSample_def]
        exact ((continuous_signalObsMat P.theta).matrix_mulVec continuous_const).add
          ((P.continuous_sqrt_signalInnovCov.comp continuous_id).matrix_mulVec continuous_const)
      have hAt : ContinuousAt objPost (φ lam) :=
        P.continuousAt_mcPostObj t hh_cont eps2 eps3 (hPD lam hlam l1)
      exact hAt.comp hφ.continuousAt
    have hsum : ∀ s : Finset (Fin L1), ContinuousAt
        (fun mu : Fin k → ℝ ↦ ∑ l1 ∈ s, objPost (((Λ, f), mu), P.mcNormSignalSample mu f (eps1 l1)))
        lam := by
      intro s
      refine Finset.induction_on s continuousAt_const fun a s ha ih ↦ ?_
      simp_rw [Finset.sum_insert ha]
      exact (hterm a).add ih
    exact hsum Finset.univ
  exact (isCompact_attentionSimplex k Λ).exists_isMinOn (nonempty_attentionSimplex hΛ) hContOn

end AttentionLQProblem

end EmpiricalBellmanObjective

section StrongLawConsistency

namespace AttentionLQProblem

variable {n k T : ℕ} (P : AttentionLQProblem n k T)

private lemma memLp_prod_of_memLp_stdGaussian_factor {m : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))}
    (hμ : μ = stdGaussian (EuclideanSpace ℝ (Fin m))) (i : Fin m) :
    MemLp (fun z : EuclideanSpace ℝ (Fin m) ↦ z.ofLp i) 2 μ := by
  subst hμ
  rw [← multivariateGaussian_zero_one]
  simpa using IsGaussian.memLp_dual
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) 1) (EuclideanSpace.proj i) 2 (by simp)

/-- Almost-sure convergence (Strong Law of Large Numbers) of the inner empirical moments
`(mcEmpiricalWeight, mcEmpiricalFirstMoment, mcEmpiricalSecondMoment)` and hence of `mcPostObj`
to `dpPostVal` as the inner Monte Carlo sample size $L \to \infty$. -/
theorem tendsto_mcPostObj_ae [HasPosDefPostReturnCov P] (t : Fin T)
    {hNext : ℝ → (Fin k → ℝ) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hh_cont : Continuous (Function.uncurry hNext))
    (hh_bound : ∀ Λ f, 0 ≤ Λ → 0 ≤ hNext Λ f ∧ hNext Λ f ≤ C)
    (hh_pos : ∀ Λ f, 0 ≤ Λ → 0 < hNext Λ f)
    {Λ : ℝ} (lam f sNorm : Fin k → ℝ)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {prob : Measure Ω}
    (Z : ℕ → Ω → EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))
    (hZ_law : ∀ l, HasLaw (Z l)
      ((stdGaussian (EuclideanSpace ℝ (Fin k))).prod (stdGaussian (EuclideanSpace ℝ (Fin n))))
      prob)
    (hZ_indep : iIndepFun Z prob) :
    let ΛNext := max 0 (Λ - ∑ j, lam j)
    ∀ᵐ ω ∂prob, Tendsto (fun L : ℕ ↦
        P.mcPostObj t hNext ΛNext lam f sNorm
          (fun l : Fin L ↦ (Z l.1 ω).1.ofLp) (fun l : Fin L ↦ (Z l.1 ω).2.ofLp))
      atTop (𝓝 (P.dpPostVal t hNext Λ lam f sNorm)) := by
  intro ΛNext
  have hΛNext : 0 ≤ ΛNext := le_max_left 0 _
  let μprod : Measure (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) :=
    (stdGaussian (EuclideanSpace ℝ (Fin k))).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))
  let fSamp : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) → Fin k → ℝ :=
    fun z ↦ P.mcFactorSample lam f sNorm z.1.ofLp
  let bSamp : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) → Fin n → ℝ :=
    fun z ↦ P.mcReturnSample (fSamp z) z.2.ofLp
  have hfSamp_cont : Continuous fSamp := by
    simp only [fSamp, mcFactorSample_def]
    exact continuous_const.add (continuous_const.matrix_mulVec (by fun_prop))
  have hbSamp_cont : Continuous bSamp := by
    simp only [bSamp, mcReturnSample_def]
    exact (continuous_const.add (continuous_const.matrix_mulVec hfSamp_cont)).add
      (continuous_const.matrix_mulVec (by fun_prop))
  have hm0_cont : Continuous (fun z ↦ hNext ΛNext (fSamp z)) :=
    hh_cont.comp (continuous_const.prodMk hfSamp_cont)
  have hm0_int : Integrable (fun z ↦ hNext ΛNext (fSamp z)) μprod := by
    refine (integrable_const C).mono' hm0_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ ?_)
    have hb := hh_bound ΛNext (fSamp z) hΛNext
    rw [Real.norm_of_nonneg hb.1]; exact hb.2
  have hz1 (m : Fin k) : MemLp (fun z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) ↦
      z.1.ofLp m) 2 μprod :=
    (memLp_prod_of_memLp_stdGaussian_factor rfl m).comp_measurePreserving
      (measurePreserving_fst (μ := stdGaussian _) (ν := stdGaussian _))
  have hz2 (l : Fin n) : MemLp (fun z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) ↦
      z.2.ofLp l) 2 μprod :=
    (memLp_prod_of_memLp_stdGaussian_factor rfl l).comp_measurePreserving
      (measurePreserving_snd (μ := stdGaussian _) (ν := stdGaussian _))
  have hf_mem (l : Fin k) : MemLp (fun z ↦ fSamp z l) 2 μprod := by
    have heq : (fun z ↦ fSamp z l) = fun z ↦ P.postFactorMean f sNorm lam l +
        ∑ m : Fin k, CFC.sqrt (P.postFactorCov lam) l m * z.1.ofLp m := by
      ext z; simp [fSamp, mcFactorSample_def, Matrix.mulVec, dotProduct]
    rw [heq]
    exact (memLp_const _).add (memLp_finsetSum _ fun m _ ↦ (hz1 m).const_mul _)
  have hb_memLp (i : Fin n) : MemLp (fun z ↦ bSamp z i) 2 μprod := by
    have heq : (fun z ↦ bSamp z i) = fun z ↦ P.c i + (∑ l : Fin k, P.D i l * fSamp z l) +
        ∑ l : Fin n, CFC.sqrt P.sigmaEps i l * z.2.ofLp l := by
      ext z; simp [bSamp, mcReturnSample_def, Matrix.mulVec, dotProduct]
    rw [heq]
    exact ((memLp_const _).add (memLp_finsetSum _ fun l _ ↦ (hf_mem l).const_mul _)).add
      (memLp_finsetSum _ fun l _ ↦ (hz2 l).const_mul _)
  have hm1_int (i : Fin n) : Integrable (fun z ↦ hNext ΛNext (fSamp z) * bSamp z i) μprod := by
    have hcont : Continuous (fun z ↦ hNext ΛNext (fSamp z) * bSamp z i) :=
      hm0_cont.mul ((continuous_apply i).comp hbSamp_cont)
    refine (((hb_memLp i).integrable one_le_two).abs.const_mul C).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
    have hb := hh_bound ΛNext (fSamp z) hΛNext
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb.1]
    exact mul_le_mul_of_nonneg_right hb.2 (abs_nonneg _)
  have hm2_int (i j : Fin n) :
      Integrable (fun z ↦ hNext ΛNext (fSamp z) * (bSamp z i * bSamp z j)) μprod := by
    have hcont : Continuous (fun z ↦ hNext ΛNext (fSamp z) * (bSamp z i * bSamp z j)) :=
      hm0_cont.mul (((continuous_apply i).comp hbSamp_cont).mul
        ((continuous_apply j).comp hbSamp_cont))
    refine (((hb_memLp i).integrable_mul (hb_memLp j)).abs.const_mul C).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
    have hb := hh_bound ΛNext (fSamp z) hΛNext
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb.1]
    exact mul_le_mul_of_nonneg_right hb.2 (abs_nonneg _)
  have hprod_map (g : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) → ℝ)
      (hg_int : Integrable g μprod) :
      ∫ z, g z ∂μprod = ∫ z1 : EuclideanSpace ℝ (Fin k),
        ∫ z2 : EuclideanSpace ℝ (Fin n), g (z1, z2) ∂(stdGaussian (EuclideanSpace ℝ (Fin n)))
        ∂(stdGaussian (EuclideanSpace ℝ (Fin k))) :=
    integral_prod g hg_int
  have hE0 : ∫ z, hNext ΛNext (fSamp z) ∂μprod = P.dpWeightExpectation hNext lam f sNorm ΛNext := by
    rw [hprod_map _ hm0_int]
    have hμu : (stdGaussian (EuclideanSpace ℝ (Fin n))).real Set.univ = 1 := by simp
    simp only [integral_const, smul_eq_mul, hμu, one_mul, fSamp]
    have hfcont : Continuous (fun v : Fin k → ℝ ↦ hNext ΛNext v) :=
      hh_cont.comp (continuous_const.prodMk continuous_id)
    exact (P.postFactorLaw_integral_eq_stdGaussian hfcont lam f sNorm).symm
  have hE1 (i : Fin n) : ∫ z, hNext ΛNext (fSamp z) * bSamp z i ∂μprod =
      P.dpReturnFirstMoment hNext lam f sNorm ΛNext i := by
    rw [hprod_map _ (hm1_int i)]
    have hinner (z1 : EuclideanSpace ℝ (Fin k)) :
        ∫ z2 : EuclideanSpace ℝ (Fin n), hNext ΛNext (fSamp (z1, z2)) * bSamp (z1, z2) i
          ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) =
        hNext ΛNext (fSamp (z1, 0)) * (P.c + P.D *ᵥ fSamp (z1, 0)) i := by
      have hint_e (l : Fin n) : Integrable (fun z2 : EuclideanSpace ℝ (Fin n) ↦
          (CFC.sqrt P.sigmaEps i l * z2.ofLp l)) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
        ((memLp_prod_of_memLp_stdGaussian_factor rfl l).integrable one_le_two).const_mul _
      have hint_z2 : Integrable (fun z2 : EuclideanSpace ℝ (Fin n) ↦
          (CFC.sqrt P.sigmaEps *ᵥ z2.ofLp) i) (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
        simp only [Matrix.mulVec, dotProduct]; exact integrable_finsetSum _ fun l _ ↦ hint_e l
      have heq_f : (fun z2 : EuclideanSpace ℝ (Fin n) ↦
            hNext ΛNext (fSamp (z1, z2)) * bSamp (z1, z2) i) =
          fun z2 ↦ hNext ΛNext (fSamp (z1, 0)) * ((P.c + P.D *ᵥ fSamp (z1, 0)) i +
            (CFC.sqrt P.sigmaEps *ᵥ z2.ofLp) i) := funext fun z2 ↦ by
        simp [bSamp, mcReturnSample_def, fSamp]
      rw [heq_f, integral_const_mul]
      have hzero : ∫ z2 : EuclideanSpace ℝ (Fin n), (CFC.sqrt P.sigmaEps *ᵥ z2.ofLp) i
          ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) = 0 := by
        simp only [Matrix.mulVec, dotProduct]
        rw [integral_finsetSum _ fun l _ ↦ hint_e l]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        rw [integral_const_mul]
        have hm := TauCeti.Probability.integral_eval_multivariateGaussian
          (0 : EuclideanSpace ℝ (Fin n)) (1 : Matrix (Fin n) (Fin n) ℝ) l
        rw [multivariateGaussian_zero_one] at hm
        change _ * ∫ z2 : EuclideanSpace ℝ (Fin n), z2.ofLp l
          ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) = 0
        rw [hm]; simp
      have hμu : (stdGaussian (EuclideanSpace ℝ (Fin n))).real Set.univ = 1 := by simp
      rw [integral_add (integrable_const _) hint_z2, hzero, add_zero, integral_const,
        hμu, smul_eq_mul, one_mul]
    simp_rw [hinner]
    rw [dpReturnFirstMoment_def]
    have hg : Continuous (fun v : Fin k → ℝ ↦ hNext ΛNext v * (P.c + P.D *ᵥ v) i) :=
      (hh_cont.comp (continuous_const.prodMk continuous_id)).mul
        ((continuous_apply i).comp
          (continuous_const.add (continuous_const.matrix_mulVec continuous_id)))
    have hpf := P.postFactorLaw_integral_eq_stdGaussian hg lam f sNorm
    change ∫ z1 : EuclideanSpace ℝ (Fin k),
        hNext ΛNext (fSamp (z1, 0)) * (P.c + P.D *ᵥ fSamp (z1, 0)) i
        ∂(stdGaussian (EuclideanSpace ℝ (Fin k))) =
      ∫ fVec : EuclideanSpace ℝ (Fin k),
        hNext ΛNext fVec.ofLp * (P.c + P.D *ᵥ fVec.ofLp) i ∂(P.postFactorLaw lam f sNorm)
    rw [hpf]; rfl
  have hE2 (i j : Fin n) : ∫ z, hNext ΛNext (fSamp z) * (bSamp z i * bSamp z j) ∂μprod =
      P.dpReturnSecondMoment hNext lam f sNorm ΛNext i j := by
    rw [hprod_map _ (hm2_int i j)]
    have hinner (z1 : EuclideanSpace ℝ (Fin k)) :
        ∫ z2 : EuclideanSpace ℝ (Fin n),
          hNext ΛNext (fSamp (z1, z2)) * (bSamp (z1, z2) i * bSamp (z1, z2) j)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) =
        hNext ΛNext (fSamp (z1, 0)) * (P.sigmaEps i j +
          (P.c + P.D *ᵥ fSamp (z1, 0)) i * (P.c + P.D *ᵥ fSamp (z1, 0)) j) := by
      let w0 := (P.c + P.D *ᵥ fSamp (z1, 0))
      have hint_l (r : Fin n) : Integrable (fun z2 : EuclideanSpace ℝ (Fin n) ↦
          (CFC.sqrt P.sigmaEps *ᵥ z2.ofLp) r) (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
        simp only [Matrix.mulVec, dotProduct]
        exact integrable_finsetSum _ fun l _ ↦
          ((memLp_prod_of_memLp_stdGaussian_factor rfl l).integrable one_le_two).const_mul _
      have hint_2 : Integrable (fun z2 : EuclideanSpace ℝ (Fin n) ↦
          (CFC.sqrt P.sigmaEps *ᵥ z2.ofLp) i * (CFC.sqrt P.sigmaEps *ᵥ z2.ofLp) j)
          (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
        have hmi (r : Fin n) : MemLp (fun z2 : EuclideanSpace ℝ (Fin n) ↦
            (CFC.sqrt P.sigmaEps *ᵥ z2.ofLp) r) 2 (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
          simp only [Matrix.mulVec, dotProduct]
          exact memLp_finsetSum _ fun l _ ↦
            (memLp_prod_of_memLp_stdGaussian_factor rfl l).const_mul _
        exact (hmi i).integrable_mul (hmi j)
      have hlin0 (r : Fin n) : ∫ z2 : EuclideanSpace ℝ (Fin n),
          (CFC.sqrt P.sigmaEps *ᵥ z2.ofLp) r ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) = 0 := by
        simp only [Matrix.mulVec, dotProduct]
        rw [integral_finsetSum _ fun l _ ↦
          ((memLp_prod_of_memLp_stdGaussian_factor rfl l).integrable one_le_two).const_mul _]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        rw [integral_const_mul]
        have hm := TauCeti.Probability.integral_eval_multivariateGaussian
          (0 : EuclideanSpace ℝ (Fin n)) (1 : Matrix (Fin n) (Fin n) ℝ) l
        rw [multivariateGaussian_zero_one] at hm
        change _ * ∫ z2 : EuclideanSpace ℝ (Fin n), z2.ofLp l
          ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) = 0
        rw [hm]; simp
      have hcov : ∫ z2 : EuclideanSpace ℝ (Fin n),
          (CFC.sqrt P.sigmaEps *ᵥ z2.ofLp) i * (CFC.sqrt P.sigmaEps *ᵥ z2.ofLp) j
          ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) = P.sigmaEps i j := by
        have hmap : (stdGaussian (EuclideanSpace ℝ (Fin n))).map
            (fun z2 : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (CFC.sqrt P.sigmaEps *ᵥ z2.ofLp)) =
            multivariateGaussian 0 P.sigmaEps := by
          simpa using map_stdGaussian_sqrt_affine (0 : Fin n → ℝ) P.sigmaEps_posSemidef
        have hcont_prod : Continuous (fun e : EuclideanSpace ℝ (Fin n) ↦ e.ofLp i * e.ofLp j) :=
          (by fun_prop : Continuous fun e : EuclideanSpace ℝ (Fin n) ↦ e.ofLp i).mul
            (by fun_prop)
        have heq_m : ∫ z2 : EuclideanSpace ℝ (Fin n),
            (CFC.sqrt P.sigmaEps *ᵥ z2.ofLp) i * (CFC.sqrt P.sigmaEps *ᵥ z2.ofLp) j
            ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) =
            ∫ e : EuclideanSpace ℝ (Fin n), e.ofLp i * e.ofLp j
              ∂(multivariateGaussian 0 P.sigmaEps) := by
          rw [← hmap, integral_map (by fun_prop) hcont_prod.aestronglyMeasurable]
        rw [heq_m]
        have hmem_e (r : Fin n) : MemLp (fun e : EuclideanSpace ℝ (Fin n) ↦ e.ofLp r) 2
            (multivariateGaussian 0 P.sigmaEps) := by
          simpa using IsGaussian.memLp_dual (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
            P.sigmaEps) (EuclideanSpace.proj r) 2 (by simp)
        have hce := covariance_eq_sub (hmem_e i) (hmem_e j)
        have hce2 := covariance_eval_multivariateGaussian
          (μ := (0 : EuclideanSpace ℝ (Fin n))) P.sigmaEps_posSemidef i j
        have hi0 := TauCeti.Probability.integral_eval_multivariateGaussian
          (0 : EuclideanSpace ℝ (Fin n)) P.sigmaEps i
        have hj0 := TauCeti.Probability.integral_eval_multivariateGaussian
          (0 : EuclideanSpace ℝ (Fin n)) P.sigmaEps j
        change cov[fun e : EuclideanSpace ℝ (Fin n) ↦ e.ofLp i,
          fun e : EuclideanSpace ℝ (Fin n) ↦ e.ofLp j; multivariateGaussian 0 P.sigmaEps] =
          P.sigmaEps i j at hce2
        change ∫ e : EuclideanSpace ℝ (Fin n), e.ofLp i
          ∂multivariateGaussian 0 P.sigmaEps = 0 at hi0
        change ∫ e : EuclideanSpace ℝ (Fin n), e.ofLp j
          ∂multivariateGaussian 0 P.sigmaEps = 0 at hj0
        dsimp only [Pi.mul_apply] at hce
        rw [hce2, hi0, hj0] at hce
        linarith
      have hsplit : (fun z2 : EuclideanSpace ℝ (Fin n) ↦
            hNext ΛNext (fSamp (z1, z2)) * (bSamp (z1, z2) i * bSamp (z1, z2) j)) =
          fun z2 ↦ hNext ΛNext (fSamp (z1, 0)) * (w0 i * w0 j +
            w0 i * (CFC.sqrt P.sigmaEps *ᵥ z2.ofLp) j +
            w0 j * (CFC.sqrt P.sigmaEps *ᵥ z2.ofLp) i +
            (CFC.sqrt P.sigmaEps *ᵥ z2.ofLp) i * (CFC.sqrt P.sigmaEps *ᵥ z2.ofLp) j) := by
        ext z2
        have hbi : bSamp (z1, z2) i = w0 i + (CFC.sqrt P.sigmaEps *ᵥ z2.ofLp) i := by
          simp [bSamp, mcReturnSample_def, fSamp, w0]
        have hbj : bSamp (z1, z2) j = w0 j + (CFC.sqrt P.sigmaEps *ᵥ z2.ofLp) j := by
          simp [bSamp, mcReturnSample_def, fSamp, w0]
        have hf0 : fSamp (z1, z2) = fSamp (z1, 0) := rfl
        rw [hf0, hbi, hbj]; ring
      rw [hsplit, integral_const_mul]
      have h01 : Integrable (fun z2 : EuclideanSpace ℝ (Fin n) ↦
          w0 i * w0 j + w0 i * (CFC.sqrt P.sigmaEps *ᵥ z2.ofLp) j)
          (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
        (integrable_const _).add ((hint_l j).const_mul _)
      have h012 : Integrable (fun z2 : EuclideanSpace ℝ (Fin n) ↦
          w0 i * w0 j + w0 i * (CFC.sqrt P.sigmaEps *ᵥ z2.ofLp) j +
          w0 j * (CFC.sqrt P.sigmaEps *ᵥ z2.ofLp) i) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
        h01.add ((hint_l i).const_mul _)
      have hμu : (stdGaussian (EuclideanSpace ℝ (Fin n))).real Set.univ = 1 := by simp
      rw [integral_add h012 hint_2, integral_add h01 ((hint_l i).const_mul _),
        integral_add (integrable_const _) ((hint_l j).const_mul _),
        integral_const, integral_const_mul, integral_const_mul, hlin0 i, hlin0 j, hcov,
        hμu, smul_eq_mul, one_mul]
      ring
    simp_rw [hinner]
    rw [dpReturnSecondMoment_def, Matrix.of_apply]
    have hg : Continuous (fun v : Fin k → ℝ ↦
        hNext ΛNext v * (P.sigmaEps i j + (P.c + P.D *ᵥ v) i * (P.c + P.D *ᵥ v) j)) :=
      (hh_cont.comp (continuous_const.prodMk continuous_id)).mul
        (continuous_const.add (((continuous_apply i).comp
          (continuous_const.add (continuous_const.matrix_mulVec continuous_id))).mul
          ((continuous_apply j).comp
            (continuous_const.add (continuous_const.matrix_mulVec continuous_id)))))
    rw [P.postFactorLaw_integral_eq_stdGaussian hg lam f sNorm]
    rfl
  have hslln (g : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) → ℝ)
      (hg_meas : Measurable g) (hg_int : Integrable g μprod) :
      ∀ᵐ ω ∂prob, Tendsto (fun L : ℕ ↦ (L : ℝ)⁻¹ * ∑ l ∈ Finset.range L, g (Z l ω))
        atTop (𝓝 (∫ z, g z ∂μprod)) := by
    have hident : ∀ l, IdentDistrib (fun ω ↦ g (Z l ω)) (fun ω ↦ g (Z 0 ω)) prob prob := fun l ↦
      ((hZ_law l).identDistrib (hZ_law 0)).comp hg_meas
    have hind : Pairwise (fun l1 l2 ↦ (fun ω ↦ g (Z l1 ω)) ⟂ᵢ[prob] (fun ω ↦ g (Z l2 ω))) :=
      fun _ _ hne ↦ (hZ_indep.indepFun hne).comp hg_meas hg_meas
    have hint0 : Integrable (fun ω ↦ g (Z 0 ω)) prob :=
      (integrable_map_measure hg_meas.aestronglyMeasurable (hZ_law 0).aemeasurable).mp
        (by simpa only [(hZ_law 0).map_eq] using hg_int)
    have hmean0 : ∫ ω, g (Z 0 ω) ∂prob = ∫ z, g z ∂μprod := by
      rw [← integral_map (hZ_law 0).aemeasurable hg_meas.aestronglyMeasurable, (hZ_law 0).map_eq]
    simpa only [smul_eq_mul, hmean0] using strong_law_ae _ hint0 hind hident
  have hS0 : ∀ᵐ ω ∂prob, Tendsto (fun L : ℕ ↦
      P.mcEmpiricalWeight hNext ΛNext lam f sNorm (fun l : Fin L ↦ (Z l.1 ω).1.ofLp))
      atTop (𝓝 (P.dpWeightExpectation hNext lam f sNorm ΛNext)) := by
    filter_upwards [hslln (fun z ↦ hNext ΛNext (fSamp z)) hm0_cont.measurable hm0_int] with ω hω
    have heq : (fun L : ℕ ↦ P.mcEmpiricalWeight hNext ΛNext lam f sNorm
          (fun l : Fin L ↦ (Z l.1 ω).1.ofLp)) =
        fun L : ℕ ↦ (L : ℝ)⁻¹ * ∑ l ∈ Finset.range L, hNext ΛNext (fSamp (Z l ω)) :=
      funext fun L ↦ by
        simp only [mcEmpiricalWeight_def, fSamp]
        rw [Fin.sum_univ_eq_sum_range
          (fun l ↦ hNext ΛNext (P.mcFactorSample lam f sNorm (Z l ω).1.ofLp))]
    rw [heq, ← hE0]; exact hω
  have hS1 (i : Fin n) : ∀ᵐ ω ∂prob, Tendsto (fun L : ℕ ↦
      P.mcEmpiricalFirstMoment hNext ΛNext lam f sNorm
        (fun l : Fin L ↦ (Z l.1 ω).1.ofLp) (fun l : Fin L ↦ (Z l.1 ω).2.ofLp) i)
      atTop (𝓝 (P.dpReturnFirstMoment hNext lam f sNorm ΛNext i)) := by
    have hg_m : Measurable (fun z ↦ hNext ΛNext (fSamp z) * bSamp z i) :=
      (hm0_cont.mul ((continuous_apply i).comp hbSamp_cont)).measurable
    filter_upwards [hslln _ hg_m (hm1_int i)] with ω hω
    have heq : (fun L : ℕ ↦ P.mcEmpiricalFirstMoment hNext ΛNext lam f sNorm
          (fun l : Fin L ↦ (Z l.1 ω).1.ofLp) (fun l : Fin L ↦ (Z l.1 ω).2.ofLp) i) =
        fun L : ℕ ↦ (L : ℝ)⁻¹ * ∑ l ∈ Finset.range L,
          hNext ΛNext (fSamp (Z l ω)) * bSamp (Z l ω) i :=
      funext fun L ↦ by
        simp only [mcEmpiricalFirstMoment_def, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
          fSamp, bSamp]
        rw [Fin.sum_univ_eq_sum_range (fun l ↦
          hNext ΛNext (P.mcFactorSample lam f sNorm (Z l ω).1.ofLp) *
            P.mcReturnSample (P.mcFactorSample lam f sNorm (Z l ω).1.ofLp) (Z l ω).2.ofLp i)]
    rw [heq, ← hE1 i]; exact hω
  have hS2 (i j : Fin n) : ∀ᵐ ω ∂prob, Tendsto (fun L : ℕ ↦
      P.mcEmpiricalSecondMoment hNext ΛNext lam f sNorm
        (fun l : Fin L ↦ (Z l.1 ω).1.ofLp) (fun l : Fin L ↦ (Z l.1 ω).2.ofLp) i j)
      atTop (𝓝 (P.dpReturnSecondMoment hNext lam f sNorm ΛNext i j)) := by
    have hg_m : Measurable (fun z ↦ hNext ΛNext (fSamp z) * (bSamp z i * bSamp z j)) :=
      (hm0_cont.mul (((continuous_apply i).comp hbSamp_cont).mul
        ((continuous_apply j).comp hbSamp_cont))).measurable
    filter_upwards [hslln _ hg_m (hm2_int i j)] with ω hω
    have heq : (fun L : ℕ ↦ P.mcEmpiricalSecondMoment hNext ΛNext lam f sNorm
          (fun l : Fin L ↦ (Z l.1 ω).1.ofLp) (fun l : Fin L ↦ (Z l.1 ω).2.ofLp) i j) =
        fun L : ℕ ↦ (L : ℝ)⁻¹ * ∑ l ∈ Finset.range L,
          hNext ΛNext (fSamp (Z l ω)) * (bSamp (Z l ω) i * bSamp (Z l ω) j) :=
      funext fun L ↦ by
        simp only [mcEmpiricalSecondMoment_def, Matrix.smul_apply, smul_eq_mul, fSamp, bSamp]
        congr 1
        rw [matrix_sum_apply Finset.univ]
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
        rw [Fin.sum_univ_eq_sum_range (fun l ↦
          hNext ΛNext (P.mcFactorSample lam f sNorm (Z l ω).1.ofLp) *
            (P.mcReturnSample (P.mcFactorSample lam f sNorm (Z l ω).1.ofLp) (Z l ω).2.ofLp i *
             P.mcReturnSample (P.mcFactorSample lam f sNorm (Z l ω).1.ofLp) (Z l ω).2.ofLp j))]
    rw [heq, ← hE2 i j]; exact hω
  have hS1_all : ∀ᵐ ω ∂prob, ∀ i, Tendsto (fun L : ℕ ↦
      P.mcEmpiricalFirstMoment hNext ΛNext lam f sNorm
        (fun l : Fin L ↦ (Z l.1 ω).1.ofLp) (fun l : Fin L ↦ (Z l.1 ω).2.ofLp) i)
      atTop (𝓝 (P.dpReturnFirstMoment hNext lam f sNorm ΛNext i)) := ae_all_iff.mpr hS1
  have hS2_all : ∀ᵐ ω ∂prob, ∀ i j, Tendsto (fun L : ℕ ↦
      P.mcEmpiricalSecondMoment hNext ΛNext lam f sNorm
        (fun l : Fin L ↦ (Z l.1 ω).1.ofLp) (fun l : Fin L ↦ (Z l.1 ω).2.ofLp) i j)
      atTop (𝓝 (P.dpReturnSecondMoment hNext lam f sNorm ΛNext i j)) :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hS2 i)
  have hPD : (P.dpGainMatrix t hNext lam f sNorm ΛNext).PosDef := by
    have hblock := P.posDef_dpBlockCost_all t hC hh_cont hh_bound hh_pos lam f sNorm hΛNext
    have hsub : (stageCostMatrix (P.dpGainMatrix t hNext lam f sNorm ΛNext)
        (P.dpCrossVec t hNext lam f sNorm ΛNext)
        (P.dpStateCoeff t hNext lam f sNorm ΛNext)).submatrix Sum.inl Sum.inl =
        P.dpGainMatrix t hNext lam f sNorm ΛNext := by ext i j; simp [stageCostMatrix_def]
    rw [← hsub]; exact hblock.submatrix Sum.inl_injective
  let F : ℝ × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ → ℝ := fun p ↦
    (P.q t + P.a t ^ 2 * p.1) - (P.p t + P.a t • p.2.1) ⬝ᵥ
      ((P.A t + p.2.2)⁻¹ *ᵥ (P.p t + P.a t • p.2.1))
  have hF_cont : ContinuousAt F
      (P.dpWeightExpectation hNext lam f sNorm ΛNext,
        P.dpReturnFirstMoment hNext lam f sNorm ΛNext,
        P.dpReturnSecondMoment hNext lam f sNorm ΛNext) := by
    have hM22 : Continuous (fun p : ℝ × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦ P.A t + p.2.2) :=
      continuous_const.add (continuous_snd.comp continuous_snd)
    have hdet_ne : (P.A t + P.dpReturnSecondMoment hNext lam f sNorm ΛNext).det ≠ 0 := by
      rw [← dpGainMatrix_def]; exact hPD.det_pos.ne'
    have hInv : ContinuousAt
        (fun p : ℝ × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦ (P.A t + p.2.2)⁻¹)
        (P.dpWeightExpectation hNext lam f sNorm ΛNext,
          P.dpReturnFirstMoment hNext lam f sNorm ΛNext,
          P.dpReturnSecondMoment hNext lam f sNorm ΛNext) := by
      have heq : (fun p : ℝ × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦ (P.A t + p.2.2)⁻¹) =
          fun p ↦ (P.A t + p.2.2).det⁻¹ • (P.A t + p.2.2).adjugate := by
        ext p i j; simp [Matrix.inv_def]
      rw [heq]
      exact (hM22.matrix_det.continuousAt.inv₀ hdet_ne).smul hM22.matrix_adjugate.continuousAt
    have hv1 : Continuous (fun p : ℝ × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦
        P.p t + P.a t • p.2.1) :=
      continuous_const.add ((continuous_const : Continuous (fun _ :
        ℝ × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦ P.a t)).smul
          (continuous_fst.comp continuous_snd))
    have hq0 : Continuous (fun p : ℝ × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦
        P.q t + P.a t ^ 2 * p.1) :=
      continuous_const.add (continuous_const.mul continuous_fst)
    have hdot : Continuous (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦ q.1 ⬝ᵥ q.2) :=
      continuous_fst.dotProduct continuous_snd
    have hmulV : Continuous (fun q : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦ q.1 *ᵥ q.2) :=
      continuous_fst.matrix_mulVec continuous_snd
    exact hq0.continuousAt.sub
      (hdot.continuousAt.comp (hv1.continuousAt.prodMk
        (hmulV.continuousAt.comp (hInv.prodMk hv1.continuousAt))))
  filter_upwards [hS0, hS1_all, hS2_all] with ω hω0 hω1 hω2
  have htend_m1 : Tendsto (fun L : ℕ ↦
      P.mcEmpiricalFirstMoment hNext ΛNext lam f sNorm
        (fun l : Fin L ↦ (Z l.1 ω).1.ofLp) (fun l : Fin L ↦ (Z l.1 ω).2.ofLp))
      atTop (𝓝 (P.dpReturnFirstMoment hNext lam f sNorm ΛNext)) := tendsto_pi_nhds.mpr hω1
  have htend_M2 : Tendsto (fun L : ℕ ↦
      P.mcEmpiricalSecondMoment hNext ΛNext lam f sNorm
        (fun l : Fin L ↦ (Z l.1 ω).1.ofLp) (fun l : Fin L ↦ (Z l.1 ω).2.ofLp))
      atTop (𝓝 (P.dpReturnSecondMoment hNext lam f sNorm ΛNext)) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr (hω2 i)
  have hpair := hω0.prodMk (htend_m1.prodMk htend_M2)
  rw [← nhds_prod_eq, ← nhds_prod_eq] at hpair
  exact hF_cont.tendsto.comp hpair

/-- Almost-sure convergence of the outer signal-level sample average of `dpPostVal` to `dpPreVal`
as $L \to \infty$. -/
theorem tendsto_mcPreObj_outer_ae [HasPosDefPostReturnCov P] (t : Fin T)
    {hNext : ℝ → (Fin k → ℝ) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hh_cont : Continuous (Function.uncurry hNext))
    (hh_bound : ∀ Λ f, 0 ≤ Λ → 0 ≤ hNext Λ f ∧ hNext Λ f ≤ C)
    (hh_pos : ∀ Λ f, 0 ≤ Λ → 0 < hNext Λ f)
    (Λ : ℝ) (f lam : Fin k → ℝ)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {prob : Measure Ω}
    (E1 : ℕ → Ω → EuclideanSpace ℝ (Fin k))
    (hE1_law : ∀ l, HasLaw (E1 l) (stdGaussian (EuclideanSpace ℝ (Fin k))) prob)
    (hE1_indep : iIndepFun E1 prob) :
    ∀ᵐ ω ∂prob, Tendsto (fun L : ℕ ↦
        (L : ℝ)⁻¹ * ∑ l1 : Fin L, P.dpPostVal t hNext (max 0 Λ) lam f
          (P.mcNormSignalSample lam f (E1 l1.1 ω).ofLp))
      atTop (𝓝 (P.dpPreVal t hNext Λ f lam)) := by
  let g : EuclideanSpace ℝ (Fin k) → ℝ := fun z ↦
    P.dpPostVal t hNext (max 0 Λ) lam f (P.mcNormSignalSample lam f z.ofLp)
  have hg0 : Continuous (fun sNorm : Fin k → ℝ ↦ P.dpPostVal t hNext (max 0 Λ) lam f sNorm) := by
    have hPostCont : Continuous (fun q : ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) × (Fin k → ℝ) ↦
        P.dpPostVal t hNext q.1.1.1 q.1.2 q.1.1.2 q.2) :=
      P.continuous_dpPostVal t hC hh_cont hh_bound hh_pos
    let φ : (Fin k → ℝ) → ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) × (Fin k → ℝ) :=
      fun sNorm ↦ (((max 0 Λ, f), lam), sNorm)
    have hEq : (fun sNorm : Fin k → ℝ ↦ P.dpPostVal t hNext (max 0 Λ) lam f sNorm) =
        (fun q : ((ℝ × (Fin k → ℝ)) × (Fin k → ℝ)) × (Fin k → ℝ) ↦
          P.dpPostVal t hNext q.1.1.1 q.1.2 q.1.1.2 q.2) ∘ φ := rfl
    rw [hEq]; exact hPostCont.comp (continuous_const.prodMk continuous_id)
  have hg_cont : Continuous g := by
    have hof : Continuous (fun z : EuclideanSpace ℝ (Fin k) ↦ z.ofLp) := by fun_prop
    let ψ : EuclideanSpace ℝ (Fin k) → Fin k → ℝ := fun z ↦ P.mcNormSignalSample lam f z.ofLp
    have hs : Continuous ψ := by
      dsimp only [ψ]; simp only [mcNormSignalSample_def]
      exact continuous_const.add (continuous_const.matrix_mulVec hof)
    have hEq : g = (fun sNorm : Fin k → ℝ ↦ P.dpPostVal t hNext (max 0 Λ) lam f sNorm) ∘ ψ := rfl
    rw [hEq]; exact hg0.comp hs
  have hg_int : Integrable g (stdGaussian (EuclideanSpace ℝ (Fin k))) := by
    refine (integrable_const (P.q t + P.a t ^ 2 * C)).mono' hg_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ ?_)
    have hb := P.dpPostVal_bounds t hC hh_cont hh_bound hh_pos (max 0 Λ) lam f
      (P.mcNormSignalSample lam f z.ofLp)
    rw [Real.norm_of_nonneg hb.1.le]; exact hb.2
  have hmean : ∫ z, g z ∂(stdGaussian (EuclideanSpace ℝ (Fin k))) = P.dpPreVal t hNext Λ f lam := by
    rw [dpPreVal_def, P.signalLaw_integral_eq_stdGaussian hg0 lam f]; rfl
  have hident : ∀ l, IdentDistrib (fun ω ↦ g (E1 l ω)) (fun ω ↦ g (E1 0 ω)) prob prob := fun l ↦
    ((hE1_law l).identDistrib (hE1_law 0)).comp hg_cont.measurable
  have hind : Pairwise (fun l1 l2 ↦ (fun ω ↦ g (E1 l1 ω)) ⟂ᵢ[prob] (fun ω ↦ g (E1 l2 ω))) :=
    fun _ _ hne ↦ (hE1_indep.indepFun hne).comp hg_cont.measurable hg_cont.measurable
  have hint0 : Integrable (fun ω ↦ g (E1 0 ω)) prob :=
    (integrable_map_measure hg_cont.aestronglyMeasurable (hE1_law 0).aemeasurable).mp
      ((hE1_law 0).map_eq ▸ hg_int)
  have hmean0 : ∫ ω, g (E1 0 ω) ∂prob = P.dpPreVal t hNext Λ f lam := by
    rw [← integral_map (hE1_law 0).aemeasurable hg_cont.aestronglyMeasurable,
      (hE1_law 0).map_eq, hmean]
  have hslln := strong_law_ae _ hint0 hind hident
  filter_upwards [hslln] with ω hω
  have heq : (fun L : ℕ ↦ (L : ℝ)⁻¹ * ∑ l1 : Fin L, P.dpPostVal t hNext (max 0 Λ) lam f
        (P.mcNormSignalSample lam f (E1 l1.1 ω).ofLp)) =
      fun L : ℕ ↦ (L : ℝ)⁻¹ * ∑ l1 ∈ Finset.range L, g (E1 l1 ω) :=
    funext fun L ↦ by
      simp only [g]
      rw [Fin.sum_univ_eq_sum_range (fun l1 ↦
        P.dpPostVal t hNext (max 0 Λ) lam f (P.mcNormSignalSample lam f (E1 l1 ω).ofLp)) L]
  rw [heq, ← hmean0]; exact hω

end AttentionLQProblem

end StrongLawConsistency

end Papers.arxiv_2403_18528

