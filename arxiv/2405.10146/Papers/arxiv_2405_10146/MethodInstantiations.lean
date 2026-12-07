module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arne Bouillon, Toon Ingelaere, Giovanni
   Samaey, "Single-ensemble multilevel Monte Carlo for discrete ensemble Kalman methods",
   arXiv:2405.10146, https://arxiv.org/abs/2405.10146. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10146.EksVerification
public import Papers.arxiv_2405_10146.MultilevelCost
public import Papers.arxiv_2405_10146.SingleLevelConvergence

/-!
# End-to-End Instantiations of Theorems 1–2 and Remark 3 for Ensemble Kalman Methods

Combines estimator regularity (`EstimatorVerification`), update Lipschitz regularity
(`MethodVerification`, `EksVerification`), and abstract multilevel and single-level convergence
theorems (`MultilevelRates`, `MultilevelCost`, `SingleLevelConvergence`) of Arne Bouillon, Toon
Ingelaere, and Giovanni Samaey, *Single-ensemble multilevel Monte Carlo for discrete ensemble Kalman
methods* (`arXiv:2405.10146v2`, `ms.tex`), proved under standard
Lean axioms:

1. **Single-level positive-semidefinite covariance identity**:
   on any finite sample ensemble, `selfAdjointSampleCov` is everywhere positive semidefinite, so
   `I⁺` acts as the identity in `enkfUpdate`, `denkfUpdate`, `ekiUpdate`, `eksUpdate`, and
   `eksImplicitUpdate`.
2. **Canonical method parameter functionals & estimators**: transparent abbreviations `enkfTheta`,
   `enkfThetaHat`, `denkfTheta`, `denkfThetaHat`, `ekiTheta`, `ekiThetaHat`, `eksTheta`, and
   `eksThetaHat`.
3. **End-to-end Theorems 1–2 and Remark 3**: full instantiations for EnKF, DEnKF, EKI,
stabilized explicit
   EKS (`eksUpdate`), and exact implicit EKS (`eksImplicitUpdate`).

## Source correspondence

Anchored to `ms.tex`, Section 1.1, Section 4, and Appendix A:
* Remark 5 (`ms.tex:540`): `enkfUpdate_selfAdjointSampleCov_eq`,
  `denkfUpdate_selfAdjointSampleCov_eq`, `ekiUpdate_selfAdjointSampleCov_eq`,
  `eksUpdate_selfAdjointSampleCov_eq`, `eksImplicitUpdate_selfAdjointSampleCov_eq`.
* Example 1 (`ms.tex:80`) and Theorem 2 (`ms.tex:293`): `enkf_multilevel_convergence_and_cost`,
  `enkf_mlEnsembleQoI_error_asymptoticLe_rpow_one_sub`, `enkf_singleLevel_convergence_and_cost`.
* Example 2 (`ms.tex:87`): `denkf_multilevel_convergence_and_cost`,
  `denkf_mlEnsembleQoI_error_asymptoticLe_rpow_one_sub`, `denkf_singleLevel_convergence_and_cost`.
* Example 3 (`ms.tex:106`): `eki_multilevel_convergence_and_cost`,
  `eki_mlEnsembleQoI_error_asymptoticLe_rpow_one_sub`, `eki_singleLevel_convergence_and_cost`.
* Example 4 (`ms.tex:113`): `eks_multilevel_convergence_and_cost`,
  `eks_mlEnsembleQoI_error_asymptoticLe_rpow_one_sub`, `eks_singleLevel_convergence_and_cost`,
  `eksImplicit_multilevel_convergence_and_cost`,
  `eksImplicit_mlEnsembleQoI_error_asymptoticLe_rpow_one_sub`,
  `eksImplicit_singleLevel_convergence_and_cost`.

## Formalization Notes

None. (See `MultilevelCost.lean` for Eq. (18) when `β = γ`, and `EksVerification.lean` /
`SqrtPerturbation.lean` for Appendix A EKS discrepancies.)
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal Matrix Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2405_10146

open ProbabilityTheory

universe u

private lemma memLpGeTwo_evalModel_exact_of_isModelHierarchy {Ω : Type u} [MeasurableSpace Ω]
    {du dg : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {G : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ} (hG : IsModelHierarchy P G G_approx cost β γ)
    {u₀ : Ω → EuclideanSpace ℝ (Fin du)} (hu₀ : MemLpGeTwo P u₀) :
    MemLpGeTwo P (evalModel G id u₀) := by
  obtain ⟨d, hd, _, _, _, _, _, _, _, _, r, hr, hbound⟩ :=
    (isModelHierarchy_iff.mp hG).2.2 2 le_rfl hu₀
  have hball : rvLpNorm P r (u₀ - u₀ ∘ id) ≤ d := by
    rw [show u₀ - u₀ ∘ id = 0 from funext fun _ ↦ sub_self _, rvLpNorm_zero (by linarith)]
    exact hd.le
  exact (hbound Ω P id (MeasurePreserving.id P) hu₀ hu₀ hball hball 0).2.1

/-! ### 1. Single-Level Positive Semidefinite Sample-Covariance Identities -/

section SampleCovIdentities

/-- On any finite sample ensemble `v`, `selfAdjointSampleCov v ω'` is positive semidefinite, so
`I⁺` acts as the identity inside `enkfUpdate`. -/
theorem enkfUpdate_selfAdjointSampleCov_eq {Ω' : Type*} {J d dy : ℕ}
    (H : Matrix (Fin dy) (Fin d) ℝ) (Γ : Matrix (Fin dy) (Fin dy) ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin dy)) (n : ℕ)
    (u g : EuclideanSpace ℝ (Fin d)) (v : Fin J → Ω' → EuclideanSpace ℝ (Fin d))
    (ω' : Ω') (ξ : EuclideanSpace ℝ (Fin dy)) :
    enkfUpdate H Γ y n u g (selfAdjointSampleCov v ω') ξ =
      g + WithLp.toLp 2 ((sampleCov v ω' * Hᵀ * (H * sampleCov v ω' * Hᵀ + Γ)⁻¹) *ᵥ
        ((y (n + 1)).ofLp - H *ᵥ g.ofLp + CFC.sqrt Γ *ᵥ ξ.ofLp)) := by
  simpa only [selfAdjointSampleCov_apply_coe] using
    enkfUpdate_eq_of_posSemidef H Γ y n u g (posSemidef_selfAdjointSampleCov v ω') ξ

/-- On any finite sample ensemble, `I⁺` acts as the identity inside `denkfUpdate`. -/
theorem denkfUpdate_selfAdjointSampleCov_eq {Ω' : Type*} {J d dy dξ : ℕ}
    (H : Matrix (Fin dy) (Fin d) ℝ) (Γ : Matrix (Fin dy) (Fin dy) ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin dy)) (n : ℕ)
    (u g : EuclideanSpace ℝ (Fin d)) (m v : Fin J → Ω' → EuclideanSpace ℝ (Fin d))
    (ω' : Ω') (ξ : EuclideanSpace ℝ (Fin dξ)) :
    denkfUpdate H Γ y n u g (sampleMeanVec m ω', selfAdjointSampleCov v ω') ξ =
      g + WithLp.toLp 2 ((sampleCov v ω' * Hᵀ * (H * sampleCov v ω' * Hᵀ + Γ)⁻¹) *ᵥ
        ((y (n + 1)).ofLp - ((1 / 2 : ℝ) • H) *ᵥ (g + sampleMeanVec m ω').ofLp)) := by
  simpa only [selfAdjointSampleCov_apply_coe] using
    denkfUpdate_eq_of_posSemidef H Γ y n u g
      (θ := (sampleMeanVec m ω', selfAdjointSampleCov v ω'))
      (posSemidef_selfAdjointSampleCov v ω') ξ

/-- On any finite sample ensemble, `I⁺` acts as the identity inside `ekiUpdate`. -/
theorem ekiUpdate_selfAdjointSampleCov_eq {Ω' : Type*} {J du dg : ℕ}
    (τ : ℕ → ℝ) (Γ : Matrix (Fin dg) (Fin dg) ℝ) (y : EuclideanSpace ℝ (Fin dg)) (n : ℕ)
    (u : EuclideanSpace ℝ (Fin du)) (g : EuclideanSpace ℝ (Fin dg))
    (uEns : Fin J → Ω' → EuclideanSpace ℝ (Fin du))
    (gEns : Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) (ω' : Ω')
    (ξ : EuclideanSpace ℝ (Fin dg)) :
    ekiUpdate τ Γ y n u g (selfAdjointSampleCov gEns ω', sampleCrossCov uEns gEns ω') ξ =
      u + WithLp.toLp 2 ((τ n • sampleCrossCov uEns gEns ω' *
          (τ n • sampleCov gEns ω' + Γ)⁻¹) *ᵥ
        (y.ofLp - g.ofLp + CFC.sqrt ((τ n)⁻¹ • Γ) *ᵥ ξ.ofLp)) := by
  simpa only [selfAdjointSampleCov_apply_coe] using
    ekiUpdate_eq_of_posSemidef τ Γ y n u g
      (θ := (selfAdjointSampleCov gEns ω', sampleCrossCov uEns gEns ω'))
      (posSemidef_selfAdjointSampleCov gEns ω') ξ

/-- On any finite sample ensemble, `I⁺` acts as the identity inside `eksUpdate`. -/
theorem eksUpdate_selfAdjointSampleCov_eq {Ω' : Type*} {J d dg : ℕ}
    (τ : ℕ → ℝ) (Γ : Matrix (Fin dg) (Fin dg) ℝ) (Γ₀ : Matrix (Fin d) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin dg)) (n : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin dg))
    (uEns : Fin J → Ω' → EuclideanSpace ℝ (Fin d))
    (gEns : Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) (ω' : Ω')
    (ξ : EuclideanSpace ℝ (Fin d)) :
    eksUpdate τ Γ Γ₀ y n u g (selfAdjointSampleCov uEns ω', sampleCrossCov uEns gEns ω') ξ =
      WithLp.toLp 2 ((1 + τ n • sampleCov uEns ω' * Γ₀⁻¹)⁻¹ *ᵥ
        (u.ofLp + (τ n • sampleCrossCov uEns gEns ω' * Γ⁻¹) *ᵥ (y.ofLp - g.ofLp)) +
        CFC.sqrt ((2 * τ n) • sampleCov uEns ω') *ᵥ ξ.ofLp) := by
  simpa only [selfAdjointSampleCov_apply_coe] using
    eksUpdate_eq_of_posSemidef τ Γ Γ₀ y n u g
      (θ := (selfAdjointSampleCov uEns ω', sampleCrossCov uEns gEns ω'))
      (posSemidef_selfAdjointSampleCov uEns ω') ξ

/-- On any finite sample ensemble, `I⁺` acts as the identity inside `eksImplicitUpdate`. -/
theorem eksImplicitUpdate_selfAdjointSampleCov_eq {Ω' : Type*} {J d dg : ℕ}
    (τ : ℕ → ℝ) (Γ : Matrix (Fin dg) (Fin dg) ℝ) (Γ₀ : Matrix (Fin d) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin dg)) (n : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin dg))
    (uEns : Fin J → Ω' → EuclideanSpace ℝ (Fin d))
    (gEns : Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) (ω' : Ω')
    (ξ : EuclideanSpace ℝ (Fin d)) :
    eksImplicitUpdate τ Γ Γ₀ y n u g
        (selfAdjointSampleCov uEns ω', sampleCrossCov uEns gEns ω') ξ =
      WithLp.toLp 2 ((1 + τ n • sampleCov uEns ω' * Γ₀⁻¹)⁻¹ *ᵥ
        (u.ofLp + (τ n • sampleCrossCov uEns gEns ω' * Γ⁻¹) *ᵥ (y.ofLp - g.ofLp) +
          CFC.sqrt ((2 * τ n) • sampleCov uEns ω') *ᵥ ξ.ofLp)) := by
  simpa only [selfAdjointSampleCov_apply_coe] using
    eksImplicitUpdate_eq_of_posSemidef τ Γ Γ₀ y n u g
      (θ := (selfAdjointSampleCov uEns ω', sampleCrossCov uEns gEns ω'))
      (posSemidef_selfAdjointSampleCov uEns ω') ξ

end SampleCovIdentities

/-! ### 2. Canonical Method Parameter Functionals and Estimators -/

section MethodParameters

/-- Canonical EnKF mean-field covariance functional `\mathbb{C}[g(u)]`. -/
abbrev enkfTheta {Ω : Type u} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω) :
    (Ω → EuclideanSpace ℝ (Fin d)) → (Ω → EuclideanSpace ℝ (Fin d)) →
      selfAdjoint (Matrix (Fin d) (Fin d) ℝ) :=
  fun _ gu ↦ selfAdjointCov P gu

/-- Canonical EnKF empirical sample covariance estimator `C(g(\bm u))`. -/
abbrev enkfThetaHat {Ω' : Type u} {J d : ℕ} :
    (Fin J → Ω' → EuclideanSpace ℝ (Fin d)) → (Fin J → Ω' → EuclideanSpace ℝ (Fin d)) →
      Ω' → selfAdjoint (Matrix (Fin d) (Fin d) ℝ) :=
  fun _ gu ↦ selfAdjointSampleCov gu

/-- Canonical DEnKF mean-field parameter functional `(\mathbb{E}[g(u)], \mathbb{C}[g(u)])`. -/
abbrev denkfTheta {Ω : Type u} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω) :
    (Ω → EuclideanSpace ℝ (Fin d)) → (Ω → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) × selfAdjoint (Matrix (Fin d) (Fin d) ℝ) :=
  fun _ gu ↦ (meanVec P gu, selfAdjointCov P gu)

/-- Canonical DEnKF empirical parameter estimator `(E(g(\bm u)), C(g(\bm u)))`. -/
abbrev denkfThetaHat {Ω' : Type u} {J d : ℕ} :
    (Fin J → Ω' → EuclideanSpace ℝ (Fin d)) → (Fin J → Ω' → EuclideanSpace ℝ (Fin d)) →
      Ω' → EuclideanSpace ℝ (Fin d) × selfAdjoint (Matrix (Fin d) (Fin d) ℝ) :=
  fun _ gu ω' ↦ (sampleMeanVec gu ω', selfAdjointSampleCov gu ω')

/-- Canonical EKI mean-field parameter functional `(\mathbb{C}[g(u)], \mathbb{C}[u, g(u)])`. -/
abbrev ekiTheta {Ω : Type u} [MeasurableSpace Ω] {du dg : ℕ} (P : Measure Ω) :
    (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) →
      selfAdjoint (Matrix (Fin dg) (Fin dg) ℝ) × Matrix (Fin du) (Fin dg) ℝ :=
  fun u gu ↦ (selfAdjointCov P gu, crossCovMatrix P u gu)

/-- Canonical EKI empirical parameter estimator `(C(g(\bm u)), C(\bm u, g(\bm u)))`. -/
abbrev ekiThetaHat {Ω' : Type u} {J du dg : ℕ} :
    (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) → (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) →
      Ω' → selfAdjoint (Matrix (Fin dg) (Fin dg) ℝ) × Matrix (Fin du) (Fin dg) ℝ :=
  fun u gu ω' ↦ (selfAdjointSampleCov gu ω', sampleCrossCov u gu ω')

/-- Canonical EKS mean-field parameter functional `(\mathbb{C}[u], \mathbb{C}[u, g(u)])`. -/
abbrev eksTheta {Ω : Type u} [MeasurableSpace Ω] {d dg : ℕ} (P : Measure Ω) :
    (Ω → EuclideanSpace ℝ (Fin d)) → (Ω → EuclideanSpace ℝ (Fin dg)) →
      selfAdjoint (Matrix (Fin d) (Fin d) ℝ) × Matrix (Fin d) (Fin dg) ℝ :=
  fun u gu ↦ (selfAdjointCov P u, crossCovMatrix P u gu)

/-- Canonical EKS empirical parameter estimator `(C(\bm u), C(\bm u, g(\bm u)))`. -/
abbrev eksThetaHat {Ω' : Type u} {J d dg : ℕ} :
    (Fin J → Ω' → EuclideanSpace ℝ (Fin d)) → (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) →
      Ω' → selfAdjoint (Matrix (Fin d) (Fin d) ℝ) × Matrix (Fin d) (Fin dg) ℝ :=
  fun u gu ω' ↦ (selfAdjointSampleCov u ω', sampleCrossCov u gu ω')

end MethodParameters

/-! ### 3. Transparent Statement Abbreviations for End-to-End Instantiations -/

section StatementAbbrevs

variable {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ}
  {Eθ Edag : Type*} [AddCommGroup Eθ] [NormedAddCommGroup Edag] (P : Measure Ω)
  (G : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
  (G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
  (Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ)
  (thetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
    (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
    (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ)
  (Θdag : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Edag)
  (thetaHatDag : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
    (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
    (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Edag)
  (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
    EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du))
  (u₀ : Ω → EuclideanSpace ℝ (Fin du)) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ))

/-- Canonical multilevel $L^p$ error bound (`Theorem 1`). -/
abbrev mlConvergenceErrorProp (N : ℕ) (β γ cJ : ℝ) : Prop :=
  ∀ p : ℝ, 2 ≤ p →
    AsymptoticLe
      (fun ε ↦ rvLpNorm (mlEnsembleMeasure P (mlNumLevels β ε) (mlSampleCount cJ β γ ε)) p
        (fun ωs ↦ mlEnsembleQoI G_approx thetaHat thetaHatDag Ψ u₀ ξ
          (mlNumLevels β ε) (mlSampleCount cJ β γ ε) N ωs -
          meanFieldQoI G Θ Θdag Ψ u₀ ξ N))
      (fun ε ↦ ε * (Real.logb 2 ε⁻¹) ^ N)

/-- Canonical three-regime multilevel cost bounds under `mlSampleCount cJ β γ`
(`Theorem 1`). -/
abbrev mlCostScalingProp (cost : ℕ → ℝ) (N : ℕ) (β γ cJ : ℝ) : Prop :=
  (γ < β → AsymptoticEquiv (fun ε ↦ mlAlgorithmCost cost N (mlNumLevels β ε)
    (mlSampleCount cJ β γ ε)) (fun ε ↦ ε ^ (-2 : ℝ))) ∧
  (β < γ → AsymptoticEquiv (fun ε ↦ mlAlgorithmCost cost N (mlNumLevels β ε)
    (mlSampleCount cJ β γ ε)) (fun ε ↦ ε ^ (-2 * γ / β))) ∧
  (β = γ → AsymptoticEquiv (fun ε ↦ mlAlgorithmCost cost N (mlNumLevels β ε)
      (mlSampleCount cJ β γ ε)) (fun ε ↦ ε ^ (-2 : ℝ) * (Real.logb 2 ε⁻¹) ^ 3) ∧
    ∀ δ > (0 : ℝ), AsymptoticLe (fun ε ↦ mlAlgorithmCost cost N (mlNumLevels β ε)
      (mlSampleCount cJ β γ ε)) (fun ε ↦ ε ^ (-(2 + δ))))

/-- Canonical polynomial multilevel $L^p$ error bound `≲ ε ^ (1 - δ)`
(`Remark 3`). -/
abbrev mlConvergenceRpowProp (N : ℕ) (β γ cJ p δ : ℝ) : Prop :=
  AsymptoticLe
    (fun ε ↦ rvLpNorm (mlEnsembleMeasure P (mlNumLevels β ε) (mlSampleCount cJ β γ ε)) p
      (fun ωs ↦ mlEnsembleQoI G_approx thetaHat thetaHatDag Ψ u₀ ξ
        (mlNumLevels β ε) (mlSampleCount cJ β γ ε) N ωs -
        meanFieldQoI G Θ Θdag Ψ u₀ ξ N))
    (fun ε ↦ ε ^ (1 - δ))

/-- Canonical single-level $L^p$ convergence rate `≲ ε` and cost `≂ ε ^ (-(2 + 2γ/β))`
(`Theorem 2`). -/
abbrev slConvergenceAndCostProp (cost : ℕ → ℝ) (N : ℕ) (β γ cJ : ℝ) : Prop :=
  (∀ p : ℝ, 2 ≤ p →
    AsymptoticLe
      (fun ε ↦ rvLpNorm (slEnsembleMeasure P (slSampleCount cJ ε)) p
        (fun ωs ↦ slEnsembleQoI G_approx thetaHat thetaHatDag Ψ u₀ ξ
          (mlNumLevels β ε) (slSampleCount cJ ε) N ωs -
          meanFieldQoI G Θ Θdag Ψ u₀ ξ N))
      id) ∧
  AsymptoticEquiv
    (fun ε ↦ slAlgorithmCost cost N (mlNumLevels β ε) (slSampleCount cJ ε))
    (fun ε ↦ ε ^ (-(2 + 2 * γ / β)))

end StatementAbbrevs

section StepStatementAbbrevs

variable {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ}
  {Eθ Edag : Type*} [AddCommGroup Eθ] [NormedAddCommGroup Edag] (P : Measure Ω)
  (G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
  (G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
  (Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ)
  (thetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
    (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
    (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ)
  (Θdag : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Edag)
  (thetaHatDag : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
    (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
    (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Edag)
  (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
    EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du))
  (u₀ : Ω → EuclideanSpace ℝ (Fin du)) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ))

/-- Canonical step-indexed multilevel $L^p$ error bound (`Theorem 1`). -/
abbrev mlConvergenceErrorPropStep (N : ℕ) (β γ cJ : ℝ) : Prop :=
  ∀ p : ℝ, 2 ≤ p →
    AsymptoticLe
      (fun ε ↦ rvLpNorm (mlEnsembleMeasure P (mlNumLevels β ε) (mlSampleCount cJ β γ ε)) p
        (fun ωs ↦ mlEnsembleQoIStep G_approx thetaHat thetaHatDag Ψ u₀ ξ
          (mlNumLevels β ε) (mlSampleCount cJ β γ ε) N ωs -
          meanFieldQoIStep G Θ Θdag Ψ u₀ ξ N))
      (fun ε ↦ ε * (Real.logb 2 ε⁻¹) ^ N)

/-- Canonical step-indexed polynomial multilevel $L^p$ error bound `≲ ε ^ (1 - δ)`
(`Remark 3`). -/
abbrev mlConvergenceRpowPropStep (N : ℕ) (β γ cJ p δ : ℝ) : Prop :=
  AsymptoticLe
    (fun ε ↦ rvLpNorm (mlEnsembleMeasure P (mlNumLevels β ε) (mlSampleCount cJ β γ ε)) p
      (fun ωs ↦ mlEnsembleQoIStep G_approx thetaHat thetaHatDag Ψ u₀ ξ
        (mlNumLevels β ε) (mlSampleCount cJ β γ ε) N ωs -
        meanFieldQoIStep G Θ Θdag Ψ u₀ ξ N))
    (fun ε ↦ ε ^ (1 - δ))

/-- Canonical step-indexed single-level $L^p$ convergence rate `≲ ε` and cost
`≂ ε ^ (-(2 + 2γ/β))` (`Theorem 2`). -/
abbrev slConvergenceAndCostPropStep (cost : ℕ → ℝ) (N : ℕ) (β γ cJ : ℝ) : Prop :=
  (∀ p : ℝ, 2 ≤ p →
    AsymptoticLe
      (fun ε ↦ rvLpNorm (slEnsembleMeasure P (slSampleCount cJ ε)) p
        (fun ωs ↦ slEnsembleQoIStep G_approx thetaHat thetaHatDag Ψ u₀ ξ
          (mlNumLevels β ε) (slSampleCount cJ ε) N ωs -
          meanFieldQoIStep G Θ Θdag Ψ u₀ ξ N))
      id) ∧
  AsymptoticEquiv
    (fun ε ↦ slAlgorithmCost cost N (mlNumLevels β ε) (slSampleCount cJ ε))
    (fun ε ↦ ε ^ (-(2 + 2 * γ / β)))

end StepStatementAbbrevs

/-! ### 4. End-to-End Instantiations for EnKF, DEnKF, and EKI -/

section UnrestrictedEndToEndHelpers

/-- Admissibility predicate for a finite-horizon step-indexed model hierarchy
`(G n, G_approx n)` over `n ≤ N`. -/
def IsStepHierarchyMember {Ω : Type u} {du dg : ℕ} (N : ℕ)
    (G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (g : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) : Prop :=
  ∃ n ≤ N, g = G n ∨ ∃ ℓ : ℕ, g = G_approx n ℓ

/-- Definitional expansion of `IsStepHierarchyMember`. -/
theorem isStepHierarchyMember_def {Ω : Type u} {du dg : ℕ} (N : ℕ)
    (G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (g : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) :
    IsStepHierarchyMember N G G_approx g =
      (∃ n ≤ N, g = G n ∨ ∃ ℓ : ℕ, g = G_approx n ℓ) := by
  unfold IsStepHierarchyMember; rfl

/-- Equivalence characterization of `IsStepHierarchyMember`. -/
theorem isStepHierarchyMember_iff {Ω : Type u} {du dg : ℕ} (N : ℕ)
    (G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (g : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) :
    IsStepHierarchyMember N G G_approx g ↔
      (∃ n ≤ N, g = G n ∨ ∃ ℓ : ℕ, g = G_approx n ℓ) := by
  unfold IsStepHierarchyMember; rfl

private lemma isStepHierarchyMember_exact {Ω : Type u} {du dg : ℕ} (N : ℕ)
    (G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    {n : ℕ} (hn : n ≤ N) : IsStepHierarchyMember N G G_approx (G n) :=
  ⟨n, hn, Or.inl rfl⟩

private lemma isStepHierarchyMember_approx {Ω : Type u} {du dg : ℕ} (N : ℕ)
    (G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    {n : ℕ} (hn : n ≤ N) (ℓ : ℕ) : IsStepHierarchyMember N G G_approx (G_approx n ℓ) :=
  ⟨n, hn, Or.inr ⟨ℓ, rfl⟩⟩

private lemma isLocallyBoundedFamily_isStepHierarchyMember {Ω : Type u} [MeasurableSpace Ω]
    {du dg : ℕ} {P : Measure Ω} {N : ℕ}
    {G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ}
    (hG : ∀ n ≤ N, IsModelHierarchy P (G n) (G_approx n) cost β γ) :
    IsLocallyBoundedFamily P (IsStepHierarchyMember N G G_approx) := by
  rw [isLocallyBoundedFamily_iff]
  intro q hq u₀ hu₀
  have hloc : ∀ n : Fin (N + 1), ∃ d₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ r₀ ≥ (2 : ℝ),
      ∀ {Ω' : Type u} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        (π : Ω' → Ω), MeasurePreserving π P' P →
        ∀ {g : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)},
          IsHierarchyMember (G n.1) (G_approx n.1) g →
          ∀ {u : Ω' → EuclideanSpace ℝ (Fin du)}, MemLpGeTwo P' u →
            rvLpNorm P' r₀ (u - u₀ ∘ π) ≤ d₀ → rvLpNorm P' q (evalModel g π u) ≤ C := by
    intro n
    exact (isLocallyBoundedFamily_iff.mp
      (hG n.1 (Nat.lt_succ_iff.mp n.isLt)).isLocallyBoundedFamily) q hq hu₀
  choose d hd C hC r hr hb using hloc
  have hne : (Finset.univ : Finset (Fin (N + 1))).Nonempty := ⟨0, Finset.mem_univ _⟩
  let d₀ : ℝ := Finset.univ.inf' hne d
  let C₀ : ℝ := Finset.univ.sup' hne C
  let r₀ : ℝ := Finset.univ.sup' hne r
  have hd₀ : 0 < d₀ := (Finset.lt_inf'_iff hne).mpr fun n _ ↦ hd n
  have hC₀ : 0 < C₀ := lt_of_lt_of_le (hC 0) (Finset.le_sup' C (Finset.mem_univ 0))
  have hr₀ : 2 ≤ r₀ := le_trans (hr 0) (Finset.le_sup' r (Finset.mem_univ 0))
  refine ⟨d₀, hd₀, C₀, hC₀, r₀, hr₀, fun {Ω'} _ {P'} _ π hπ {g} hg {u} hu hball ↦ ?_⟩
  rcases hg with ⟨n, hn, hgn⟩
  let n' : Fin (N + 1) := ⟨n, Nat.lt_succ_of_le hn⟩
  have hg_mem : IsHierarchyMember (G n'.1) (G_approx n'.1) g := by
    simpa [isHierarchyMember_iff, n'] using hgn
  have hball_n : rvLpNorm P' (r n') (u - u₀ ∘ π) ≤ d n' := by
    have hr_le : r n' ≤ r₀ := Finset.le_sup' r (Finset.mem_univ n')
    have hd_le : d₀ ≤ d n' := Finset.inf'_le d (Finset.mem_univ n')
    exact (rvLpNorm_le_of_le (by linarith [hr n']) hr_le
      ((hu.sub (hu₀.comp_measurePreserving hπ)).memLp r₀ (by linarith))).trans
      (hball.trans hd_le)
  exact (hb n' π hπ hg_mem hu hball_n).trans (Finset.le_sup' C (Finset.mem_univ n'))

private lemma unrestricted_mlConvergence_and_cost_step
    {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ}
    {Eθ Edag : Type*} [NormedAddCommGroup Eθ] [NormedAddCommGroup Edag]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ cJ : ℝ} {N : ℕ}
    (hG : ∀ n ≤ N, IsModelHierarchy P (G n) (G_approx n) cost β γ)
    (hcost_lo : IsModelHierarchyCostLower cost γ)
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {thetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ}
    {Θdag : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Edag}
    {thetaHatDag : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Edag}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}
    (hΨ : IsUpdateLipschitz P (IsStepHierarchyMember N G G_approx) Ψ N)
    (hΘ : IsEstimatorRegular P (IsStepHierarchyMember N G G_approx) Θ thetaHat)
    (hΘdag : IsEstimatorRegular P (IsStepHierarchyMember N G G_approx) Θdag thetaHatDag)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (hN : 0 < N) (hcJ : 0 < cJ) :
    mlConvergenceErrorPropStep P G G_approx Θ thetaHat Θdag thetaHatDag Ψ u₀ ξ N β γ cJ ∧
    mlCostScalingProp cost N β γ cJ :=
  multilevel_convergence_and_cost_mlSampleCount_step hG hcost_lo
    (fun _ hn ↦ isStepHierarchyMember_exact N G G_approx hn)
    (fun _ hn ↦ isStepHierarchyMember_approx N G G_approx hn)
    (isUpdateLipschitz_iff.mp hΨ) (fun _ _ ↦ trivial) hΘ hΘdag hu₀ hξ hN hcJ

private lemma unrestricted_mlConvergenceRpow_step
    {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ}
    {Eθ Edag : Type*} [NormedAddCommGroup Eθ] [NormedAddCommGroup Edag]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ cJ : ℝ} {N : ℕ}
    (hG : ∀ n ≤ N, IsModelHierarchy P (G n) (G_approx n) cost β γ)
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {thetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ}
    {Θdag : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Edag}
    {thetaHatDag : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Edag}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}
    (hΨ : IsUpdateLipschitz P (IsStepHierarchyMember N G G_approx) Ψ N)
    (hΘ : IsEstimatorRegular P (IsStepHierarchyMember N G G_approx) Θ thetaHat)
    (hΘdag : IsEstimatorRegular P (IsStepHierarchyMember N G G_approx) Θdag thetaHatDag)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (hcJ : 0 < cJ) {p : ℝ} (hp : 2 ≤ p) {δ : ℝ} (hδ : 0 < δ) :
    mlConvergenceRpowPropStep P G G_approx Θ thetaHat Θdag thetaHatDag Ψ u₀ ξ N β γ cJ p δ :=
  mlEnsembleQoIStep_error_asymptoticLe_rpow_one_sub hG
    (fun _ hn ↦ isStepHierarchyMember_exact N G G_approx hn)
    (fun _ hn ↦ isStepHierarchyMember_approx N G G_approx hn)
    (isUpdateLipschitz_iff.mp hΨ) (fun _ _ ↦ trivial) hΘ hΘdag hu₀ hξ
    (isMlSampleAllocation_mlSampleCount hcJ (isModelHierarchy_iff.mp (hG 0 (Nat.zero_le N))).1)
    hp hδ

private lemma unrestricted_slConvergence_and_cost_step
    {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ}
    {Eθ Edag : Type*} [NormedAddCommGroup Eθ] [NormedAddCommGroup Edag]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ cJ : ℝ} {N : ℕ}
    (hG : ∀ n ≤ N, IsModelHierarchy P (G n) (G_approx n) cost β γ)
    (hcost_lo : IsModelHierarchyCostLower cost γ)
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {thetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ}
    {Θdag : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Edag}
    {thetaHatDag : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Edag}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}
    (hΨ : IsUpdateLipschitz P (IsStepHierarchyMember N G G_approx) Ψ N)
    (hΘ : IsEstimatorRegular P (IsStepHierarchyMember N G G_approx) Θ thetaHat)
    (hΘdag : IsEstimatorRegular P (IsStepHierarchyMember N G G_approx) Θdag thetaHatDag)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (hN : 0 < N) (hcJ : 0 < cJ) :
    slConvergenceAndCostPropStep P G G_approx Θ thetaHat Θdag thetaHatDag Ψ u₀ ξ cost N β γ cJ :=
  singleLevel_convergence_and_cost_slSampleCount_step hG hcost_lo
    (fun _ hn ↦ isStepHierarchyMember_exact N G G_approx hn)
    (fun _ hn ↦ isStepHierarchyMember_approx N G G_approx hn)
    (isUpdateLipschitz_iff.mp hΨ) (fun _ _ ↦ trivial) hΘ hΘdag hu₀ hξ hN hcJ

private lemma unrestricted_mlConvergence_and_cost
    {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ}
    {Eθ Edag : Type*} [NormedAddCommGroup Eθ] [NormedAddCommGroup Edag]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {G : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ cJ : ℝ}
    (hG : IsModelHierarchy P G G_approx cost β γ) (hcost_lo : IsModelHierarchyCostLower cost γ)
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {thetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ}
    {Θdag : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Edag}
    {thetaHatDag : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Edag}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)} {N : ℕ}
    (hΨ : IsUpdateLipschitz P (IsHierarchyMember G G_approx) Ψ N)
    (hΘ : IsEstimatorRegular P (IsHierarchyMember G G_approx) Θ thetaHat)
    (hΘdag : IsEstimatorRegular P (IsHierarchyMember G G_approx) Θdag thetaHatDag)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (hN : 0 < N) (hcJ : 0 < cJ) :
    mlConvergenceErrorProp P G G_approx Θ thetaHat Θdag thetaHatDag Ψ u₀ ξ N β γ cJ ∧
    mlCostScalingProp cost N β γ cJ :=
  multilevel_convergence_and_cost_mlSampleCount hG hcost_lo
    (isHierarchyMember_exact G G_approx) (isHierarchyMember_approx G G_approx)
    (isUpdateLipschitz_iff.mp hΨ) (fun _ _ ↦ trivial) hΘ hΘdag hu₀ hξ hN hcJ

private lemma unrestricted_mlConvergenceRpow
    {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ}
    {Eθ Edag : Type*} [NormedAddCommGroup Eθ] [NormedAddCommGroup Edag]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {G : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ cJ : ℝ}
    (hG : IsModelHierarchy P G G_approx cost β γ)
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {thetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ}
    {Θdag : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Edag}
    {thetaHatDag : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Edag}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)} {N : ℕ}
    (hΨ : IsUpdateLipschitz P (IsHierarchyMember G G_approx) Ψ N)
    (hΘ : IsEstimatorRegular P (IsHierarchyMember G G_approx) Θ thetaHat)
    (hΘdag : IsEstimatorRegular P (IsHierarchyMember G G_approx) Θdag thetaHatDag)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (hcJ : 0 < cJ) {p : ℝ} (hp : 2 ≤ p) {δ : ℝ} (hδ : 0 < δ) :
    mlConvergenceRpowProp P G G_approx Θ thetaHat Θdag thetaHatDag Ψ u₀ ξ N β γ cJ p δ :=
  mlEnsembleQoI_error_asymptoticLe_rpow_one_sub hG
    (isHierarchyMember_exact G G_approx) (isHierarchyMember_approx G G_approx)
    (isUpdateLipschitz_iff.mp hΨ) (fun _ _ ↦ trivial) hΘ hΘdag hu₀ hξ
    (isMlSampleAllocation_mlSampleCount hcJ (isModelHierarchy_iff.mp hG).1) hp hδ

private lemma unrestricted_slConvergence_and_cost
    {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ}
    {Eθ Edag : Type*} [NormedAddCommGroup Eθ] [NormedAddCommGroup Edag]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {G : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ cJ : ℝ}
    (hG : IsModelHierarchy P G G_approx cost β γ) (hcost_lo : IsModelHierarchyCostLower cost γ)
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {thetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ}
    {Θdag : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Edag}
    {thetaHatDag : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Edag}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)} {N : ℕ}
    (hΨ : IsUpdateLipschitz P (IsHierarchyMember G G_approx) Ψ N)
    (hΘ : IsEstimatorRegular P (IsHierarchyMember G G_approx) Θ thetaHat)
    (hΘdag : IsEstimatorRegular P (IsHierarchyMember G G_approx) Θdag thetaHatDag)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (hN : 0 < N) (hcJ : 0 < cJ) :
    slConvergenceAndCostProp P G G_approx Θ thetaHat Θdag thetaHatDag Ψ u₀ ξ cost N β γ cJ :=
  singleLevel_convergence_and_cost_slSampleCount hG hcost_lo
    (isHierarchyMember_exact G G_approx) (isHierarchyMember_approx G G_approx)
    (isUpdateLipschitz_iff.mp hΨ) (fun _ _ ↦ trivial) hΘ hΘdag hu₀ hξ hN hcJ

end UnrestrictedEndToEndHelpers

section EnkfEndToEnd

variable {Ω : Type u} [MeasurableSpace Ω] {d dy : ℕ}
  {Edag : Type*} [NormedAddCommGroup Edag] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
  {G_approx : ℕ → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
  {cost : ℕ → ℝ} {β γ cJ : ℝ}
  {Θdag : (Ω → EuclideanSpace ℝ (Fin d)) → (Ω → EuclideanSpace ℝ (Fin d)) → Edag}
  {thetaHatDag : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
    (Fin J → Ω' → EuclideanSpace ℝ (Fin d)) →
    (Fin J → Ω' → EuclideanSpace ℝ (Fin d)) → Ω' → Edag}
  {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dy)}

/-- **End-to-end Theorem 1 for EnKF**:
any model hierarchy satisfying Assumption 1 with positive definite observation noise `Γ` and any
regular QoI estimator `(Θdag, thetaHatDag)` achieves the full multilevel convergence and cost
scaling rates under `mlSampleCount cJ β γ`. -/
theorem enkf_multilevel_convergence_and_cost
    (hG : IsModelHierarchy P G G_approx cost β γ) (hcost_lo : IsModelHierarchyCostLower cost γ)
    (H : Matrix (Fin dy) (Fin d) ℝ) {Γ : Matrix (Fin dy) (Fin dy) ℝ} (hΓ : Γ.PosDef)
    (y : ℕ → EuclideanSpace ℝ (Fin dy))
    (hΘdag : IsEstimatorRegular P (IsHierarchyMember G G_approx) Θdag thetaHatDag)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dy))) P)
    (hN : 0 < N) (hcJ : 0 < cJ) :
    let Ψ := enkfUpdate H Γ y
    mlConvergenceErrorProp P G G_approx (enkfTheta P) (fun {_} _ {_} ↦ enkfThetaHat)
      Θdag thetaHatDag Ψ u₀ ξ N β γ cJ ∧
    mlCostScalingProp cost N β γ cJ :=
  unrestricted_mlConvergence_and_cost hG hcost_lo
    (isUpdateLipschitz_enkfUpdate hG.isLocallyBoundedFamily H hΓ y N)
    (isEstimatorRegular_selfAdjointCov_model hG.isLocallyBoundedFamily) hΘdag hu₀ hξ hN hcJ

/-- **End-to-end Remark 3 for EnKF**: error rate `≲ ε ^ (1 - δ)`. -/
theorem enkf_mlEnsembleQoI_error_asymptoticLe_rpow_one_sub
    (hG : IsModelHierarchy P G G_approx cost β γ)
    (H : Matrix (Fin dy) (Fin d) ℝ) {Γ : Matrix (Fin dy) (Fin dy) ℝ} (hΓ : Γ.PosDef)
    (y : ℕ → EuclideanSpace ℝ (Fin dy))
    (hΘdag : IsEstimatorRegular P (IsHierarchyMember G G_approx) Θdag thetaHatDag)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dy))) P)
    (hcJ : 0 < cJ) {p : ℝ} (hp : 2 ≤ p) {δ : ℝ} (hδ : 0 < δ) :
    let Ψ := enkfUpdate H Γ y
    mlConvergenceRpowProp P G G_approx (enkfTheta P) (fun {_} _ {_} ↦ enkfThetaHat)
      Θdag thetaHatDag Ψ u₀ ξ N β γ cJ p δ :=
  unrestricted_mlConvergenceRpow hG
    (isUpdateLipschitz_enkfUpdate hG.isLocallyBoundedFamily H hΓ y N)
    (isEstimatorRegular_selfAdjointCov_model hG.isLocallyBoundedFamily) hΘdag hu₀ hξ hcJ hp hδ

/-- **End-to-end Theorem 2 for EnKF**: single-level $L^p$ convergence
rate `≲ ε` and cost `≂ ε ^ (-(2 + 2γ/β))` under `slSampleCount cJ`. -/
theorem enkf_singleLevel_convergence_and_cost
    (hG : IsModelHierarchy P G G_approx cost β γ) (hcost_lo : IsModelHierarchyCostLower cost γ)
    (H : Matrix (Fin dy) (Fin d) ℝ) {Γ : Matrix (Fin dy) (Fin dy) ℝ} (hΓ : Γ.PosDef)
    (y : ℕ → EuclideanSpace ℝ (Fin dy))
    (hΘdag : IsEstimatorRegular P (IsHierarchyMember G G_approx) Θdag thetaHatDag)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dy))) P)
    (hN : 0 < N) (hcJ : 0 < cJ) :
    let Ψ := enkfUpdate H Γ y
    slConvergenceAndCostProp P G G_approx (enkfTheta P) (fun {_} _ {_} ↦ enkfThetaHat)
      Θdag thetaHatDag Ψ u₀ ξ cost N β γ cJ :=
  unrestricted_slConvergence_and_cost hG hcost_lo
    (isUpdateLipschitz_enkfUpdate hG.isLocallyBoundedFamily H hΓ y N)
    (isEstimatorRegular_selfAdjointCov_model hG.isLocallyBoundedFamily) hΘdag hu₀ hξ hN hcJ

end EnkfEndToEnd

section DenkfEndToEnd

variable {Ω : Type u} [MeasurableSpace Ω] {d dy dξ : ℕ}
  {Edag : Type*} [NormedAddCommGroup Edag] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
  {G_approx : ℕ → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
  {cost : ℕ → ℝ} {β γ cJ : ℝ}
  {Θdag : (Ω → EuclideanSpace ℝ (Fin d)) → (Ω → EuclideanSpace ℝ (Fin d)) → Edag}
  {thetaHatDag : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
    (Fin J → Ω' → EuclideanSpace ℝ (Fin d)) →
    (Fin J → Ω' → EuclideanSpace ℝ (Fin d)) → Ω' → Edag}
  {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}

/-- **End-to-end Theorem 1 for DEnKF**. -/
theorem denkf_multilevel_convergence_and_cost
    (hG : IsModelHierarchy P G G_approx cost β γ) (hcost_lo : IsModelHierarchyCostLower cost γ)
    (H : Matrix (Fin dy) (Fin d) ℝ) {Γ : Matrix (Fin dy) (Fin dy) ℝ} (hΓ : Γ.PosDef)
    (y : ℕ → EuclideanSpace ℝ (Fin dy))
    (hΘdag : IsEstimatorRegular P (IsHierarchyMember G G_approx) Θdag thetaHatDag)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (hN : 0 < N) (hcJ : 0 < cJ) :
    let Ψ := denkfUpdate (dξ := dξ) H Γ y
    mlConvergenceErrorProp P G G_approx (denkfTheta P) (fun {_} _ {_} ↦ denkfThetaHat)
      Θdag thetaHatDag Ψ u₀ ξ N β γ cJ ∧
    mlCostScalingProp cost N β γ cJ :=
  unrestricted_mlConvergence_and_cost hG hcost_lo
    (isUpdateLipschitz_denkfUpdate (dξ := dξ) hG.isLocallyBoundedFamily H hΓ y N)
    (isEstimatorRegular_denkfTheta hG.isLocallyBoundedFamily) hΘdag hu₀ hξ hN hcJ

/-- **End-to-end Remark 3 for DEnKF**: error rate `≲ ε ^ (1 - δ)`. -/
theorem denkf_mlEnsembleQoI_error_asymptoticLe_rpow_one_sub
    (hG : IsModelHierarchy P G G_approx cost β γ)
    (H : Matrix (Fin dy) (Fin d) ℝ) {Γ : Matrix (Fin dy) (Fin dy) ℝ} (hΓ : Γ.PosDef)
    (y : ℕ → EuclideanSpace ℝ (Fin dy))
    (hΘdag : IsEstimatorRegular P (IsHierarchyMember G G_approx) Θdag thetaHatDag)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (hcJ : 0 < cJ) {p : ℝ} (hp : 2 ≤ p) {δ : ℝ} (hδ : 0 < δ) :
    let Ψ := denkfUpdate (dξ := dξ) H Γ y
    mlConvergenceRpowProp P G G_approx (denkfTheta P) (fun {_} _ {_} ↦ denkfThetaHat)
      Θdag thetaHatDag Ψ u₀ ξ N β γ cJ p δ :=
  unrestricted_mlConvergenceRpow hG
    (isUpdateLipschitz_denkfUpdate (dξ := dξ) hG.isLocallyBoundedFamily H hΓ y N)
    (isEstimatorRegular_denkfTheta hG.isLocallyBoundedFamily) hΘdag hu₀ hξ hcJ hp hδ

/-- **End-to-end Theorem 2 for DEnKF**: single-level $L^p$ convergence
rate `≲ ε` and cost `≂ ε ^ (-(2 + 2γ/β))`. -/
theorem denkf_singleLevel_convergence_and_cost
    (hG : IsModelHierarchy P G G_approx cost β γ) (hcost_lo : IsModelHierarchyCostLower cost γ)
    (H : Matrix (Fin dy) (Fin d) ℝ) {Γ : Matrix (Fin dy) (Fin dy) ℝ} (hΓ : Γ.PosDef)
    (y : ℕ → EuclideanSpace ℝ (Fin dy))
    (hΘdag : IsEstimatorRegular P (IsHierarchyMember G G_approx) Θdag thetaHatDag)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (hN : 0 < N) (hcJ : 0 < cJ) :
    let Ψ := denkfUpdate (dξ := dξ) H Γ y
    slConvergenceAndCostProp P G G_approx (denkfTheta P) (fun {_} _ {_} ↦ denkfThetaHat)
      Θdag thetaHatDag Ψ u₀ ξ cost N β γ cJ :=
  unrestricted_slConvergence_and_cost hG hcost_lo
    (isUpdateLipschitz_denkfUpdate (dξ := dξ) hG.isLocallyBoundedFamily H hΓ y N)
    (isEstimatorRegular_denkfTheta hG.isLocallyBoundedFamily) hΘdag hu₀ hξ hN hcJ

/-- Step-indexed version of `denkf_singleLevel_convergence_and_cost`. -/
theorem denkf_singleLevel_convergence_and_cost_step
    {G : ℕ → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    {G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    (hG : ∀ n ≤ N, IsModelHierarchy P (G n) (G_approx n) cost β γ)
    (hcost_lo : IsModelHierarchyCostLower cost γ)
    (H : Matrix (Fin dy) (Fin d) ℝ) {Γ : Matrix (Fin dy) (Fin dy) ℝ} (hΓ : Γ.PosDef)
    (y : ℕ → EuclideanSpace ℝ (Fin dy))
    (hΘdag : IsEstimatorRegular P (IsStepHierarchyMember N G G_approx) Θdag thetaHatDag)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (hN : 0 < N) (hcJ : 0 < cJ) :
    let Ψ := denkfUpdate (dξ := dξ) H Γ y
    slConvergenceAndCostPropStep P G G_approx (denkfTheta P) (fun {_} _ {_} ↦ denkfThetaHat)
      Θdag thetaHatDag Ψ u₀ ξ cost N β γ cJ :=
  unrestricted_slConvergence_and_cost_step hG hcost_lo
    (isUpdateLipschitz_denkfUpdate (dξ := dξ) (isLocallyBoundedFamily_isStepHierarchyMember hG)
      H hΓ y N)
    (isEstimatorRegular_denkfTheta (isLocallyBoundedFamily_isStepHierarchyMember hG))
    hΘdag hu₀ hξ hN hcJ

/-- Step-indexed version of `denkf_multilevel_convergence_and_cost`. -/
theorem denkf_multilevel_convergence_and_cost_step
    {G : ℕ → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    {G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    (hG : ∀ n ≤ N, IsModelHierarchy P (G n) (G_approx n) cost β γ)
    (hcost_lo : IsModelHierarchyCostLower cost γ)
    (H : Matrix (Fin dy) (Fin d) ℝ) {Γ : Matrix (Fin dy) (Fin dy) ℝ} (hΓ : Γ.PosDef)
    (y : ℕ → EuclideanSpace ℝ (Fin dy))
    (hΘdag : IsEstimatorRegular P (IsStepHierarchyMember N G G_approx) Θdag thetaHatDag)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (hN : 0 < N) (hcJ : 0 < cJ) :
    let Ψ := denkfUpdate (dξ := dξ) H Γ y
    mlConvergenceErrorPropStep P G G_approx (denkfTheta P) (fun {_} _ {_} ↦ denkfThetaHat)
      Θdag thetaHatDag Ψ u₀ ξ N β γ cJ ∧
    mlCostScalingProp cost N β γ cJ :=
  unrestricted_mlConvergence_and_cost_step hG hcost_lo
    (isUpdateLipschitz_denkfUpdate (dξ := dξ) (isLocallyBoundedFamily_isStepHierarchyMember hG)
      H hΓ y N)
    (isEstimatorRegular_denkfTheta (isLocallyBoundedFamily_isStepHierarchyMember hG))
    hΘdag hu₀ hξ hN hcJ

/-- Step-indexed version of `denkf_mlEnsembleQoI_error_asymptoticLe_rpow_one_sub`. -/
theorem denkf_mlEnsembleQoI_error_asymptoticLe_rpow_one_sub_step
    {G : ℕ → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    {G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    (hG : ∀ n ≤ N, IsModelHierarchy P (G n) (G_approx n) cost β γ)
    (H : Matrix (Fin dy) (Fin d) ℝ) {Γ : Matrix (Fin dy) (Fin dy) ℝ} (hΓ : Γ.PosDef)
    (y : ℕ → EuclideanSpace ℝ (Fin dy))
    (hΘdag : IsEstimatorRegular P (IsStepHierarchyMember N G G_approx) Θdag thetaHatDag)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (hcJ : 0 < cJ) {p : ℝ} (hp : 2 ≤ p) {δ : ℝ} (hδ : 0 < δ) :
    let Ψ := denkfUpdate (dξ := dξ) H Γ y
    mlConvergenceRpowPropStep P G G_approx (denkfTheta P) (fun {_} _ {_} ↦ denkfThetaHat)
      Θdag thetaHatDag Ψ u₀ ξ N β γ cJ p δ :=
  unrestricted_mlConvergenceRpow_step hG
    (isUpdateLipschitz_denkfUpdate (dξ := dξ) (isLocallyBoundedFamily_isStepHierarchyMember hG)
      H hΓ y N)
    (isEstimatorRegular_denkfTheta (isLocallyBoundedFamily_isStepHierarchyMember hG))
    hΘdag hu₀ hξ hcJ hp hδ

end DenkfEndToEnd

section EkiEndToEnd

variable {Ω : Type u} [MeasurableSpace Ω] {du dg : ℕ}
  {Edag : Type*} [NormedAddCommGroup Edag] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
  {G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
  {cost : ℕ → ℝ} {β γ cJ : ℝ}
  {Θdag : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Edag}
  {thetaHatDag : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
    (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
    (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Edag}
  {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dg)}

/-- **End-to-end Theorem 1 for non-adaptive EKI**. -/
theorem eki_multilevel_convergence_and_cost
    (hG : IsModelHierarchy P G G_approx cost β γ) (hcost_lo : IsModelHierarchyCostLower cost γ)
    {τ : ℕ → ℝ} (hτ : ∀ n < N, 0 < τ n) {Γ : Matrix (Fin dg) (Fin dg) ℝ} (hΓ : Γ.PosDef)
    (y : EuclideanSpace ℝ (Fin dg))
    (hΘdag : IsEstimatorRegular P (IsHierarchyMember G G_approx) Θdag thetaHatDag)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dg))) P)
    (hN : 0 < N) (hcJ : 0 < cJ) :
    let Ψ := ekiUpdate τ Γ y
    mlConvergenceErrorProp P G G_approx (ekiTheta P) (fun {_} _ {_} ↦ ekiThetaHat)
      Θdag thetaHatDag Ψ u₀ ξ N β γ cJ ∧
    mlCostScalingProp cost N β γ cJ :=
  unrestricted_mlConvergence_and_cost hG hcost_lo
    (isUpdateLipschitz_ekiUpdate hG.isLocallyBoundedFamily hτ hΓ y)
    (isEstimatorRegular_ekiTheta hG.isLocallyBoundedFamily) hΘdag hu₀ hξ hN hcJ

/-- **End-to-end Remark 3 for EKI**: error rate `≲ ε ^ (1 - δ)`. -/
theorem eki_mlEnsembleQoI_error_asymptoticLe_rpow_one_sub
    (hG : IsModelHierarchy P G G_approx cost β γ)
    {τ : ℕ → ℝ} (hτ : ∀ n < N, 0 < τ n) {Γ : Matrix (Fin dg) (Fin dg) ℝ} (hΓ : Γ.PosDef)
    (y : EuclideanSpace ℝ (Fin dg))
    (hΘdag : IsEstimatorRegular P (IsHierarchyMember G G_approx) Θdag thetaHatDag)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dg))) P)
    (hcJ : 0 < cJ) {p : ℝ} (hp : 2 ≤ p) {δ : ℝ} (hδ : 0 < δ) :
    let Ψ := ekiUpdate τ Γ y
    mlConvergenceRpowProp P G G_approx (ekiTheta P) (fun {_} _ {_} ↦ ekiThetaHat)
      Θdag thetaHatDag Ψ u₀ ξ N β γ cJ p δ :=
  unrestricted_mlConvergenceRpow hG
    (isUpdateLipschitz_ekiUpdate hG.isLocallyBoundedFamily hτ hΓ y)
    (isEstimatorRegular_ekiTheta hG.isLocallyBoundedFamily) hΘdag hu₀ hξ hcJ hp hδ

/-- **End-to-end Theorem 2 for EKI**: single-level $L^p$ convergence rate
`≲ ε` and cost `≂ ε ^ (-(2 + 2γ/β))`. -/
theorem eki_singleLevel_convergence_and_cost
    (hG : IsModelHierarchy P G G_approx cost β γ) (hcost_lo : IsModelHierarchyCostLower cost γ)
    {τ : ℕ → ℝ} (hτ : ∀ n < N, 0 < τ n) {Γ : Matrix (Fin dg) (Fin dg) ℝ} (hΓ : Γ.PosDef)
    (y : EuclideanSpace ℝ (Fin dg))
    (hΘdag : IsEstimatorRegular P (IsHierarchyMember G G_approx) Θdag thetaHatDag)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dg))) P)
    (hN : 0 < N) (hcJ : 0 < cJ) :
    let Ψ := ekiUpdate τ Γ y
    slConvergenceAndCostProp P G G_approx (ekiTheta P) (fun {_} _ {_} ↦ ekiThetaHat)
      Θdag thetaHatDag Ψ u₀ ξ cost N β γ cJ :=
  unrestricted_slConvergence_and_cost hG hcost_lo
    (isUpdateLipschitz_ekiUpdate hG.isLocallyBoundedFamily hτ hΓ y)
    (isEstimatorRegular_ekiTheta hG.isLocallyBoundedFamily) hΘdag hu₀ hξ hN hcJ

end EkiEndToEnd

/-! ### 5. End-to-End Instantiations for Explicit and Implicit EKS -/

section EksEndToEnd

variable {Ω : Type u} [MeasurableSpace Ω] {d dg : ℕ}
  {Edag : Type*} [NormedAddCommGroup Edag] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin dg)}
  {G_approx : ℕ → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin dg)}
  {cost : ℕ → ℝ} {β γ cJ : ℝ}
  {Θdag : (Ω → EuclideanSpace ℝ (Fin d)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Edag}
  {thetaHatDag : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
    (Fin J → Ω' → EuclideanSpace ℝ (Fin d)) →
    (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Edag}
  {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}

private lemma eks_posDef_witness (hG : IsModelHierarchy P G G_approx cost β γ)
    {τ : ℕ → ℝ} {Γ : Matrix (Fin dg) (Fin dg) ℝ} {Γ₀ : Matrix (Fin d) (Fin d) ℝ}
    (hΓ₀ : Γ₀.PosDef) (y : EuclideanSpace ℝ (Fin dg)) (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hτ : ∀ n < N, 0 ≤ τ n) (hN : 1 < N) {μ : ℝ} (hμ : 0 < μ)
    (hpos : ∀ n, 0 < n → n < N →
      ((selfAdjointCov P (meanFieldParticle G (eksTheta P)
        (eksUpdate τ Γ Γ₀ y) u₀ ξ n) : Matrix (Fin d) (Fin d) ℝ) -
        μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef) :
    ∃ μ' > (0 : ℝ),
      IsUpdateLipschitzOn P (IsHierarchyMember G G_approx) (eksPosDefPred μ')
        (eksUpdate τ Γ Γ₀ y) N ∧
      (∀ n < N, eksPosDefPred μ' n
        (eksTheta P (meanFieldParticle G (eksTheta P) (eksUpdate τ Γ Γ₀ y) u₀ ξ n)
          (evalModel G id (meanFieldParticle G (eksTheta P) (eksUpdate τ Γ Γ₀ y) u₀ ξ n)))) := by
  have hN0 : 0 < N := Nat.zero_lt_of_lt hN
  obtain ⟨μ', hμ', hSθ⟩ := eks_meanField_forall_sub_smul_posSemidef G τ Γ hΓ₀ y hu₀
    (memLpGeTwo_evalModel_exact_of_isModelHierarchy hG hu₀) (hξ 0 hN0) (hτ 0 hN0) hN hμ hpos
  exact ⟨μ', hμ', isUpdateLipschitzOn_eksUpdate hG.isLocallyBoundedFamily hτ Γ hΓ₀ y hμ', hSθ⟩

private lemma eksImplicit_posDef_witness (hG : IsModelHierarchy P G G_approx cost β γ)
    {τ : ℕ → ℝ} {Γ : Matrix (Fin dg) (Fin dg) ℝ} {Γ₀ : Matrix (Fin d) (Fin d) ℝ}
    (hΓ₀ : Γ₀.PosDef) (y : EuclideanSpace ℝ (Fin dg)) (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hτ : ∀ n < N, 0 ≤ τ n) (hN : 1 < N) {μ : ℝ} (hμ : 0 < μ)
    (hpos : ∀ n, 0 < n → n < N →
      ((selfAdjointCov P (meanFieldParticle G (eksTheta P)
        (eksImplicitUpdate τ Γ Γ₀ y) u₀ ξ n) : Matrix (Fin d) (Fin d) ℝ) -
        μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef) :
    ∃ μ' > (0 : ℝ),
      IsUpdateLipschitzOn P (IsHierarchyMember G G_approx) (eksPosDefPred μ')
        (eksImplicitUpdate τ Γ Γ₀ y) N ∧
      (∀ n < N, eksPosDefPred μ' n
        (eksTheta P (meanFieldParticle G (eksTheta P) (eksImplicitUpdate τ Γ Γ₀ y) u₀ ξ n)
          (evalModel G id
            (meanFieldParticle G (eksTheta P) (eksImplicitUpdate τ Γ Γ₀ y) u₀ ξ n)))) := by
  have hN0 : 0 < N := Nat.zero_lt_of_lt hN
  obtain ⟨μ', hμ', hSθ⟩ := eksImplicitUpdate_meanField_forall_sub_smul_posSemidef G τ Γ hΓ₀ y hu₀
    (memLpGeTwo_evalModel_exact_of_isModelHierarchy hG hu₀) (hξ 0 hN0) (hτ 0 hN0) hN hμ hpos
  exact ⟨μ', hμ', isUpdateLipschitzOn_eksImplicitUpdate hG.isLocallyBoundedFamily hτ Γ hΓ₀ y hμ',
    hSθ⟩

/-- **End-to-end Theorem 1 for stabilized explicit EKS (`eksUpdate`)**. -/
theorem eks_multilevel_convergence_and_cost
    (hG : IsModelHierarchy P G G_approx cost β γ) (hcost_lo : IsModelHierarchyCostLower cost γ)
    {τ : ℕ → ℝ} (hτ : ∀ n < N, 0 ≤ τ n) (Γ : Matrix (Fin dg) (Fin dg) ℝ)
    {Γ₀ : Matrix (Fin d) (Fin d) ℝ} (hΓ₀ : Γ₀.PosDef) (y : EuclideanSpace ℝ (Fin dg))
    (hΘdag : IsEstimatorRegular P (IsHierarchyMember G G_approx) Θdag thetaHatDag)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hN : 1 < N) {μ : ℝ} (hμ : 0 < μ)
    (hpos : ∀ n, 0 < n → n < N →
      ((selfAdjointCov P (meanFieldParticle G (eksTheta P)
        (eksUpdate τ Γ Γ₀ y) u₀ ξ n) : Matrix (Fin d) (Fin d) ℝ) -
        μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    (hcJ : 0 < cJ) :
    let Ψ := eksUpdate τ Γ Γ₀ y
    mlConvergenceErrorProp P G G_approx (eksTheta P) (fun {_} _ {_} ↦ eksThetaHat)
      Θdag thetaHatDag Ψ u₀ ξ N β γ cJ ∧
    mlCostScalingProp cost N β γ cJ := by
  obtain ⟨_, _, hΨ, hSθ⟩ := eks_posDef_witness hG hΓ₀ y hu₀ hξ hτ hN hμ hpos
  exact multilevel_convergence_and_cost_mlSampleCount hG hcost_lo
    (isHierarchyMember_exact G G_approx) (isHierarchyMember_approx G G_approx) hΨ hSθ
    (isEstimatorRegular_eksTheta hG.isLocallyBoundedFamily) hΘdag hu₀ hξ (Nat.zero_lt_of_lt hN) hcJ

/-- **End-to-end Remark 3 for `eksUpdate`**: `≲ ε ^ (1 - δ)`. -/
theorem eks_mlEnsembleQoI_error_asymptoticLe_rpow_one_sub
    (hG : IsModelHierarchy P G G_approx cost β γ)
    {τ : ℕ → ℝ} (hτ : ∀ n < N, 0 ≤ τ n) (Γ : Matrix (Fin dg) (Fin dg) ℝ)
    {Γ₀ : Matrix (Fin d) (Fin d) ℝ} (hΓ₀ : Γ₀.PosDef) (y : EuclideanSpace ℝ (Fin dg))
    (hΘdag : IsEstimatorRegular P (IsHierarchyMember G G_approx) Θdag thetaHatDag)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hN : 1 < N) {μ : ℝ} (hμ : 0 < μ)
    (hpos : ∀ n, 0 < n → n < N →
      ((selfAdjointCov P (meanFieldParticle G (eksTheta P)
        (eksUpdate τ Γ Γ₀ y) u₀ ξ n) : Matrix (Fin d) (Fin d) ℝ) -
        μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    (hcJ : 0 < cJ) {p : ℝ} (hp : 2 ≤ p) {δ : ℝ} (hδ : 0 < δ) :
    let Ψ := eksUpdate τ Γ Γ₀ y
    mlConvergenceRpowProp P G G_approx (eksTheta P) (fun {_} _ {_} ↦ eksThetaHat)
      Θdag thetaHatDag Ψ u₀ ξ N β γ cJ p δ := by
  obtain ⟨_, _, hΨ, hSθ⟩ := eks_posDef_witness hG hΓ₀ y hu₀ hξ hτ hN hμ hpos
  exact mlEnsembleQoI_error_asymptoticLe_rpow_one_sub hG
    (isHierarchyMember_exact G G_approx) (isHierarchyMember_approx G G_approx) hΨ hSθ
    (isEstimatorRegular_eksTheta hG.isLocallyBoundedFamily) hΘdag hu₀ hξ
    (isMlSampleAllocation_mlSampleCount hcJ (isModelHierarchy_iff.mp hG).1) hp hδ

/-- **End-to-end Theorem 2 for stabilized explicit EKS (`eksUpdate`)**. -/
theorem eks_singleLevel_convergence_and_cost
    (hG : IsModelHierarchy P G G_approx cost β γ) (hcost_lo : IsModelHierarchyCostLower cost γ)
    {τ : ℕ → ℝ} (hτ : ∀ n < N, 0 ≤ τ n) (Γ : Matrix (Fin dg) (Fin dg) ℝ)
    {Γ₀ : Matrix (Fin d) (Fin d) ℝ} (hΓ₀ : Γ₀.PosDef) (y : EuclideanSpace ℝ (Fin dg))
    (hΘdag : IsEstimatorRegular P (IsHierarchyMember G G_approx) Θdag thetaHatDag)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hN : 1 < N) {μ : ℝ} (hμ : 0 < μ)
    (hpos : ∀ n, 0 < n → n < N →
      ((selfAdjointCov P (meanFieldParticle G (eksTheta P)
        (eksUpdate τ Γ Γ₀ y) u₀ ξ n) : Matrix (Fin d) (Fin d) ℝ) -
        μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    (hcJ : 0 < cJ) :
    let Ψ := eksUpdate τ Γ Γ₀ y
    slConvergenceAndCostProp P G G_approx (eksTheta P) (fun {_} _ {_} ↦ eksThetaHat)
      Θdag thetaHatDag Ψ u₀ ξ cost N β γ cJ := by
  obtain ⟨_, _, hΨ, hSθ⟩ := eks_posDef_witness hG hΓ₀ y hu₀ hξ hτ hN hμ hpos
  exact singleLevel_convergence_and_cost_slSampleCount hG hcost_lo
    (isHierarchyMember_exact G G_approx) (isHierarchyMember_approx G G_approx) hΨ hSθ
    (isEstimatorRegular_eksTheta hG.isLocallyBoundedFamily) hΘdag hu₀ hξ (Nat.zero_lt_of_lt hN) hcJ

/-- **End-to-end Theorem 1 for exact implicit EKS
(`eksImplicitUpdate`)**. -/
theorem eksImplicit_multilevel_convergence_and_cost
    (hG : IsModelHierarchy P G G_approx cost β γ) (hcost_lo : IsModelHierarchyCostLower cost γ)
    {τ : ℕ → ℝ} (hτ : ∀ n < N, 0 ≤ τ n) (Γ : Matrix (Fin dg) (Fin dg) ℝ)
    {Γ₀ : Matrix (Fin d) (Fin d) ℝ} (hΓ₀ : Γ₀.PosDef) (y : EuclideanSpace ℝ (Fin dg))
    (hΘdag : IsEstimatorRegular P (IsHierarchyMember G G_approx) Θdag thetaHatDag)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hN : 1 < N) {μ : ℝ} (hμ : 0 < μ)
    (hpos : ∀ n, 0 < n → n < N →
      ((selfAdjointCov P (meanFieldParticle G (eksTheta P)
        (eksImplicitUpdate τ Γ Γ₀ y) u₀ ξ n) : Matrix (Fin d) (Fin d) ℝ) -
        μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    (hcJ : 0 < cJ) :
    let Ψ := eksImplicitUpdate τ Γ Γ₀ y
    mlConvergenceErrorProp P G G_approx (eksTheta P) (fun {_} _ {_} ↦ eksThetaHat)
      Θdag thetaHatDag Ψ u₀ ξ N β γ cJ ∧
    mlCostScalingProp cost N β γ cJ := by
  obtain ⟨_, _, hΨ, hSθ⟩ := eksImplicit_posDef_witness hG hΓ₀ y hu₀ hξ hτ hN hμ hpos
  exact multilevel_convergence_and_cost_mlSampleCount hG hcost_lo
    (isHierarchyMember_exact G G_approx) (isHierarchyMember_approx G G_approx) hΨ hSθ
    (isEstimatorRegular_eksTheta hG.isLocallyBoundedFamily) hΘdag hu₀ hξ (Nat.zero_lt_of_lt hN) hcJ

/-- **End-to-end Remark 3 for `eksImplicitUpdate`**:
`≲ ε ^ (1 - δ)`. -/
theorem eksImplicit_mlEnsembleQoI_error_asymptoticLe_rpow_one_sub
    (hG : IsModelHierarchy P G G_approx cost β γ)
    {τ : ℕ → ℝ} (hτ : ∀ n < N, 0 ≤ τ n) (Γ : Matrix (Fin dg) (Fin dg) ℝ)
    {Γ₀ : Matrix (Fin d) (Fin d) ℝ} (hΓ₀ : Γ₀.PosDef) (y : EuclideanSpace ℝ (Fin dg))
    (hΘdag : IsEstimatorRegular P (IsHierarchyMember G G_approx) Θdag thetaHatDag)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hN : 1 < N) {μ : ℝ} (hμ : 0 < μ)
    (hpos : ∀ n, 0 < n → n < N →
      ((selfAdjointCov P (meanFieldParticle G (eksTheta P)
        (eksImplicitUpdate τ Γ Γ₀ y) u₀ ξ n) : Matrix (Fin d) (Fin d) ℝ) -
        μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    (hcJ : 0 < cJ) {p : ℝ} (hp : 2 ≤ p) {δ : ℝ} (hδ : 0 < δ) :
    let Ψ := eksImplicitUpdate τ Γ Γ₀ y
    mlConvergenceRpowProp P G G_approx (eksTheta P) (fun {_} _ {_} ↦ eksThetaHat)
      Θdag thetaHatDag Ψ u₀ ξ N β γ cJ p δ := by
  obtain ⟨_, _, hΨ, hSθ⟩ := eksImplicit_posDef_witness hG hΓ₀ y hu₀ hξ hτ hN hμ hpos
  exact mlEnsembleQoI_error_asymptoticLe_rpow_one_sub hG
    (isHierarchyMember_exact G G_approx) (isHierarchyMember_approx G G_approx) hΨ hSθ
    (isEstimatorRegular_eksTheta hG.isLocallyBoundedFamily) hΘdag hu₀ hξ
    (isMlSampleAllocation_mlSampleCount hcJ (isModelHierarchy_iff.mp hG).1) hp hδ

/-- **End-to-end Theorem 2 for exact implicit EKS
(`eksImplicitUpdate`)**. -/
theorem eksImplicit_singleLevel_convergence_and_cost
    (hG : IsModelHierarchy P G G_approx cost β γ) (hcost_lo : IsModelHierarchyCostLower cost γ)
    {τ : ℕ → ℝ} (hτ : ∀ n < N, 0 ≤ τ n) (Γ : Matrix (Fin dg) (Fin dg) ℝ)
    {Γ₀ : Matrix (Fin d) (Fin d) ℝ} (hΓ₀ : Γ₀.PosDef) (y : EuclideanSpace ℝ (Fin dg))
    (hΘdag : IsEstimatorRegular P (IsHierarchyMember G G_approx) Θdag thetaHatDag)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hN : 1 < N) {μ : ℝ} (hμ : 0 < μ)
    (hpos : ∀ n, 0 < n → n < N →
      ((selfAdjointCov P (meanFieldParticle G (eksTheta P)
        (eksImplicitUpdate τ Γ Γ₀ y) u₀ ξ n) : Matrix (Fin d) (Fin d) ℝ) -
        μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    (hcJ : 0 < cJ) :
    let Ψ := eksImplicitUpdate τ Γ Γ₀ y
    slConvergenceAndCostProp P G G_approx (eksTheta P) (fun {_} _ {_} ↦ eksThetaHat)
      Θdag thetaHatDag Ψ u₀ ξ cost N β γ cJ := by
  obtain ⟨_, _, hΨ, hSθ⟩ := eksImplicit_posDef_witness hG hΓ₀ y hu₀ hξ hτ hN hμ hpos
  exact singleLevel_convergence_and_cost_slSampleCount hG hcost_lo
    (isHierarchyMember_exact G G_approx) (isHierarchyMember_approx G G_approx) hΨ hSθ
    (isEstimatorRegular_eksTheta hG.isLocallyBoundedFamily) hΘdag hu₀ hξ (Nat.zero_lt_of_lt hN) hcJ

end EksEndToEnd

end Papers.arxiv_2405_10146
