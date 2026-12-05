module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arne Bouillon, Toon Ingelaere, Giovanni
   Samaey, "Single-ensemble multilevel Monte Carlo for discrete ensemble Kalman methods",
   arXiv:2405.10146 (2024), https://arxiv.org/abs/2405.10146. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4
   (licensed under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2405_10146/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2405_10146.LpTools

import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Single- and Multilevel Ensemble Kalman Framework, Assumptions, and Parameter Choices

Formalization of Sections 1.2, 3, and 4 together with the auxiliary
bridge particles from Section 5 of Arne Bouillon, Toon Ingelaere, and
Giovanni Samaey, *Single-ensemble multilevel Monte Carlo for discrete ensemble Kalman methods*
(`arXiv:2405.10146v1`, `ms.tex`).

## Main declarations

* **MLMC telescoping**: `mlmcTelescope_pointwise`, `mlmcTelescope_pointwise_Icc`,
  `mlmcTelescope_integral`, `mlmcTelescope_integral_Icc`.
* **Ensemble probability spaces**: `slEnsembleMeasure`, `measurePreserving_slParticleProj`,
  `iIndepFun_slParticleProj`, `mlEnsembleMeasure`, `measurePreserving_mlParticleProj`,
  `iIndepFun_mlParticleProj`, `iIndepFun_mlLevelProj`, `HasLaw.memLpGeTwo_stdGaussian`.
* **Framework dynamics**: `evalModel`, `meanFieldParticle`, `slEnsembleParticle`, `mlThetaHat`,
  `mlParticlePair`, `mlFineParticle`, `mlCoarseParticle`, `auxParticle`, `meanFieldQoI`,
  `slEnsembleQoI`, `mlEnsembleQoI`.
* **Assumptions 1–3 and Remark 2**: `IsModelHierarchy`, `IsModelHierarchyCostLower`,
  `IsUpdateLipschitzOn`, `IsUpdateLipschitz`, `IsEstimatorRegular`, `meanFieldTheta_sub_le`,
  `isEstimatorRegular_prod`.
* **Algorithm choices and costs**: `mlNumLevels`, `mlSampleCountIdeal`, `mlSampleCount`,
  `mlAlgorithmCost`, `slAlgorithmCost`.

## Source correspondence

* `\label{eq:intro:mlmc:mlmc}`: `mlmcTelescope_pointwise`, `mlmcTelescope_pointwise_Icc`,
  `mlmcTelescope_integral`, `mlmcTelescope_integral_Icc`.
* `\label{sec:frame:sl-mf}`, `\label{eq:frame:def:sl}`:
  `slEnsembleMeasure`, `meanFieldParticle`, `slEnsembleParticle`, `meanFieldQoI`,
  `slEnsembleQoI`.
* `\label{sec:frame:ml}`, `\label{eq:frame:def:thetaml}`:
  `mlEnsembleMeasure`, `mlThetaHat`, `mlParticlePair`, `mlFineParticle`, `mlCoarseParticle`,
  `mlEnsembleQoI`.
* `\label{sec:proof-ml}` ($\bar u_n^\ell$): `auxParticle`.
* `\label{ass:frame:def:G}`,
  `\label{rem:frame:def:theta}`: `IsModelHierarchy`, `IsModelHierarchyCostLower`,
  `IsUpdateLipschitzOn`, `IsUpdateLipschitz`, `IsEstimatorRegular`, `meanFieldTheta_sub_le`,
  `isEstimatorRegular_prod`.
* `\label{eq:thm:frame:ml:choices}`, `\label{eq:lmm:frame:sl:choices}`: `mlNumLevels`,
  `mlSampleCountIdeal`, `mlSampleCount`, `mlAlgorithmCost`, `slAlgorithmCost`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2405_10146

open ProbabilityTheory

universe u

/-! ### 1. MLMC Telescoping Identity -/

section Telescoping

/-- Pointwise MLMC telescoping identity over `Fin L`. -/
theorem mlmcTelescope_pointwise {Ω E : Type*} [AddCommGroup E] (x : ℕ → Ω → E) (L : ℕ)
    (ω : Ω) : x L ω = x 0 ω + ∑ ℓ : Fin L, (x (ℓ.1 + 1) ω - x ℓ.1 ω) := by
  induction L with
  | zero => simp
  | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [← add_assoc, ← ih]
      abel

/-- Pointwise MLMC telescoping identity over `Finset.Icc 1 L`. -/
theorem mlmcTelescope_pointwise_Icc {Ω E : Type*} [AddCommGroup E] (x : ℕ → Ω → E) (L : ℕ)
    (ω : Ω) : x L ω = x 0 ω + ∑ ℓ ∈ Finset.Icc 1 L, (x ℓ ω - x (ℓ - 1) ω) := by
  induction L with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ← add_assoc, ← ih]
      simp

/-- Bochner expectation MLMC telescoping identity over `Fin L`. -/
theorem mlmcTelescope_integral {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {x : ℕ → Ω → E} {L : ℕ}
    (hx : ∀ ℓ ≤ L, Integrable (x ℓ) P) :
    ∫ ω, x L ω ∂P = ∫ ω, x 0 ω ∂P + ∑ ℓ : Fin L, ∫ ω, (x (ℓ.1 + 1) ω - x ℓ.1 ω) ∂P := by
  have hdiff : ∀ ℓ : Fin L, Integrable (fun ω ↦ x (ℓ.1 + 1) ω - x ℓ.1 ω) P := fun ℓ ↦
    (hx (ℓ.1 + 1) (by omega)).sub (hx ℓ.1 (by omega))
  have h_pt : (fun ω ↦ x L ω) = fun ω ↦ x 0 ω + ∑ ℓ : Fin L, (x (ℓ.1 + 1) ω - x ℓ.1 ω) :=
    funext (mlmcTelescope_pointwise x L)
  rw [h_pt, integral_add (hx 0 (Nat.zero_le L)) (integrable_finsetSum _ fun ℓ _ ↦ hdiff ℓ),
    integral_finsetSum _ fun ℓ _ ↦ hdiff ℓ]

/-- Bochner expectation MLMC telescoping identity over `Finset.Icc 1 L`. -/
theorem mlmcTelescope_integral_Icc {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {x : ℕ → Ω → E} {L : ℕ}
    (hx : ∀ ℓ ≤ L, Integrable (x ℓ) P) :
    ∫ ω, x L ω ∂P =
      ∫ ω, x 0 ω ∂P + ∑ ℓ ∈ Finset.Icc 1 L, ∫ ω, (x ℓ ω - x (ℓ - 1) ω) ∂P := by
  have hdiff : ∀ ℓ ∈ Finset.Icc 1 L, Integrable (fun ω ↦ x ℓ ω - x (ℓ - 1) ω) P := fun ℓ hℓ ↦ by
    rw [Finset.mem_Icc] at hℓ
    exact (hx ℓ hℓ.2).sub (hx (ℓ - 1) (by omega))
  have h_pt : (fun ω ↦ x L ω) =
      fun ω ↦ x 0 ω + ∑ ℓ ∈ Finset.Icc 1 L, (x ℓ ω - x (ℓ - 1) ω) :=
    funext (mlmcTelescope_pointwise_Icc x L)
  rw [h_pt, integral_add (hx 0 (Nat.zero_le L)) (integrable_finsetSum _ hdiff),
    integral_finsetSum _ hdiff]

end Telescoping

/-! ### 2. Canonical Ensemble Probability Spaces and Gaussian Moments -/

section EnsembleSpaces

/-- Canonical product probability measure `Measure.pi (fun _ ↦ P)` on `Fin J → Ω`. -/
noncomputable def slEnsembleMeasure {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (J : ℕ) :
    Measure (Fin J → Ω) := Measure.pi (fun _ : Fin J ↦ P)

/-- Definitional expansion of `slEnsembleMeasure`. -/
theorem slEnsembleMeasure_def {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (J : ℕ) :
    slEnsembleMeasure P J = Measure.pi (fun _ : Fin J ↦ P) := rfl

instance instIsProbabilityMeasureSlEnsembleMeasure {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (J : ℕ) :
    IsProbabilityMeasure (slEnsembleMeasure P J) := by rw [slEnsembleMeasure]; infer_instance

/-- Coordinate projections `ωs ↦ ωs j` are measure-preserving from `slEnsembleMeasure P J` to `P`.
-/
theorem measurePreserving_slParticleProj {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (J : ℕ) (j : Fin J) :
    MeasurePreserving (fun ωs : Fin J → Ω ↦ ωs j) (slEnsembleMeasure P J) P :=
  measurePreserving_eval (fun _ : Fin J ↦ P) j

/-- Coordinate projections `(fun ωs ↦ ωs j)_{j : Fin J}` are independent under
`slEnsembleMeasure P J`. -/
theorem iIndepFun_slParticleProj {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (J : ℕ) :
    iIndepFun (fun (j : Fin J) (ωs : Fin J → Ω) ↦ ωs j) (slEnsembleMeasure P J) :=
  iIndepFun_pi (μ := fun _ : Fin J ↦ P) (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)

/-- Canonical product probability measure on `((ℓ : Fin (L + 1)) × Fin (J ℓ)) → Ω`. -/
noncomputable def mlEnsembleMeasure {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (L : ℕ) (J : ℕ → ℕ) : Measure (((ℓ : Fin (L + 1)) × Fin (J ℓ)) → Ω) :=
  Measure.pi (fun _ : (ℓ : Fin (L + 1)) × Fin (J ℓ) ↦ P)

/-- Definitional expansion of `mlEnsembleMeasure`. -/
theorem mlEnsembleMeasure_def {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (L : ℕ) (J : ℕ → ℕ) :
    mlEnsembleMeasure P L J = Measure.pi (fun _ : (ℓ : Fin (L + 1)) × Fin (J ℓ) ↦ P) := rfl

instance instIsProbabilityMeasureMlEnsembleMeasure {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (L : ℕ) (J : ℕ → ℕ) :
    IsProbabilityMeasure (mlEnsembleMeasure P L J) := by rw [mlEnsembleMeasure]; infer_instance

/-- Coordinate projections `ωs ↦ ωs ⟨ℓ, j⟩` are measure-preserving from `mlEnsembleMeasure P L J`
to `P`. -/
theorem measurePreserving_mlParticleProj {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (L : ℕ) (J : ℕ → ℕ) (ℓ : Fin (L + 1)) (j : Fin (J ℓ)) :
    MeasurePreserving (fun ωs : ((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω ↦ ωs ⟨ℓ, j⟩)
      (mlEnsembleMeasure P L J) P :=
  measurePreserving_eval (fun _ : (ℓ' : Fin (L + 1)) × Fin (J ℓ') ↦ P) ⟨ℓ, j⟩

/-- All coordinate projections across all levels `ℓ` and indices `j` are mutually independent under
`mlEnsembleMeasure P L J`. -/
theorem iIndepFun_mlParticleProj {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (L : ℕ) (J : ℕ → ℕ) :
    iIndepFun (fun (p : (ℓ : Fin (L + 1)) × Fin (J ℓ))
      (ωs : ((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω) ↦ ωs p) (mlEnsembleMeasure P L J) :=
  iIndepFun_pi (μ := fun _ : (ℓ : Fin (L + 1)) × Fin (J ℓ) ↦ P)
    (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)

/-- For fixed `ℓ : Fin (L + 1)`, the level-`ℓ` coordinate projections are mutually independent
under `mlEnsembleMeasure P L J`. -/
theorem iIndepFun_mlLevelProj {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (L : ℕ) (J : ℕ → ℕ) (ℓ : Fin (L + 1)) :
    iIndepFun (fun (j : Fin (J ℓ)) (ωs : ((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω) ↦ ωs ⟨ℓ, j⟩)
      (mlEnsembleMeasure P L J) :=
  (iIndepFun_mlParticleProj P L J).precomp (g := fun j : Fin (J ℓ) ↦ (⟨ℓ, j⟩ :
    (ℓ' : Fin (L + 1)) × Fin (J ℓ'))) (fun _ _ h ↦ by simpa using h)

/-- Any random vector with law `stdGaussian (EuclideanSpace ℝ (Fin d))` belongs to `MemLpGeTwo`.
-/
theorem HasLaw.memLpGeTwo_stdGaussian {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {d : ℕ} {ξ : Ω' → EuclideanSpace ℝ (Fin d)}
    (hξ : HasLaw ξ (stdGaussian (EuclideanSpace ℝ (Fin d))) P') : MemLpGeTwo P' ξ :=
  fun p _ ↦ hξ.memLp (IsGaussian.memLp_id _ (ENNReal.ofReal p) ENNReal.ofReal_ne_top)

private lemma iIndepFun_of_subsingleton {ι Ω' α : Type*} [Subsingleton ι] [MeasurableSpace Ω']
    [MeasurableSpace α] {P' : Measure Ω'} [IsProbabilityMeasure P'] (f : ι → Ω' → α) :
    iIndepFun f P' := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  by_cases hS : S = ∅
  · simp [hS]
  · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have hSeq : S = {i₀} := by
      ext j; simp only [Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim j i₀, fun hj ↦ hj ▸ hi₀⟩
    simp [hSeq]

end EnsembleSpaces

/-! ### 3. Mean-Field, Single-Level, Multilevel, and Auxiliary Framework Dynamics -/

section Dynamics

/-- Evaluation of a forward model `g : ℝ^{du} → Ω → ℝ^{dg}` on `u : Ω' → ℝ^{du}` coupled via
`π : Ω' → Ω`. -/
def evalModel {Ω : Type u} {Ω' : Type*} {du dg : ℕ}
    (g : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (π : Ω' → Ω) (u : Ω' → EuclideanSpace ℝ (Fin du)) :
    Ω' → EuclideanSpace ℝ (Fin dg) := fun ω' ↦ g (u ω') (π ω')

/-- Definitional expansion of `evalModel`. -/
theorem evalModel_def {Ω : Type u} {Ω' : Type*} {du dg : ℕ}
    (g : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (π : Ω' → Ω) (u : Ω' → EuclideanSpace ℝ (Fin du)) :
    evalModel g π u = fun ω' ↦ g (u ω') (π ω') := rfl

/-- Pointwise evaluation formula for `evalModel`. -/
@[simp, grind =]
theorem evalModel_apply {Ω : Type u} {Ω' : Type*} {du dg : ℕ}
    (g : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (π : Ω' → Ω) (u : Ω' → EuclideanSpace ℝ (Fin du)) (ω' : Ω') :
    evalModel g π u ω' = g (u ω') (π ω') := rfl

/-- Pullback identity for `evalModel`. -/
theorem evalModel_comp_id {Ω : Type u} {Ω' : Type*} {du dg : ℕ}
    (g : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (π : Ω' → Ω) (u : Ω → EuclideanSpace ℝ (Fin du)) :
    evalModel g id u ∘ π = evalModel g π (u ∘ π) := rfl

section MeanFieldAndAux

variable {Ω : Type u} {du dg dξ : ℕ} {Eθ : Type*}
  (G : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))

/-- Mean-field particle trajectory `\bar u_n`. -/
def meanFieldParticle
    (Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du))
    (u₀ : Ω → EuclideanSpace ℝ (Fin du)) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)) :
    ℕ → Ω → EuclideanSpace ℝ (Fin du)
  | 0 => u₀
  | n + 1 => fun ω ↦
      let u := meanFieldParticle Θ Ψ u₀ ξ n
      Ψ n (u ω) (evalModel G id u ω) (Θ u (evalModel G id u)) (ξ n ω)

/-- Initial condition of `meanFieldParticle`. -/
@[simp, grind =]
theorem meanFieldParticle_zero
    (Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du))
    (u₀ : Ω → EuclideanSpace ℝ (Fin du)) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)) :
    meanFieldParticle G Θ Ψ u₀ ξ 0 = u₀ := rfl

/-- One-step evolution of `meanFieldParticle`. -/
theorem meanFieldParticle_succ
    (Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du))
    (u₀ : Ω → EuclideanSpace ℝ (Fin du)) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ))
    (n : ℕ) (ω : Ω) :
    meanFieldParticle G Θ Ψ u₀ ξ (n + 1) ω =
      Ψ n (meanFieldParticle G Θ Ψ u₀ ξ n ω)
        (evalModel G id (meanFieldParticle G Θ Ψ u₀ ξ n) ω)
        (Θ (meanFieldParticle G Θ Ψ u₀ ξ n) (evalModel G id (meanFieldParticle G Θ Ψ u₀ ξ n)))
        (ξ n ω) := rfl

/-- Auxiliary bridge particle `\bar u_n^\ell`. -/
def auxParticle (G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du))
    (u₀ : Ω → EuclideanSpace ℝ (Fin du)) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)) (ℓ : ℕ) :
    ℕ → Ω → EuclideanSpace ℝ (Fin du)
  | 0 => u₀
  | n + 1 => fun ω ↦
      let uBar := meanFieldParticle G Θ Ψ u₀ ξ n
      let uAux := auxParticle G_approx Θ Ψ u₀ ξ ℓ n
      Ψ n (uAux ω) (evalModel (G_approx ℓ) id uAux ω) (Θ uBar (evalModel G id uBar)) (ξ n ω)

/-- Initial condition of `auxParticle`. -/
@[simp, grind =]
theorem auxParticle_zero
    (G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du))
    (u₀ : Ω → EuclideanSpace ℝ (Fin du)) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)) (ℓ : ℕ) :
    auxParticle G G_approx Θ Ψ u₀ ξ ℓ 0 = u₀ := rfl

/-- One-step evolution of `auxParticle`. -/
theorem auxParticle_succ
    (G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du))
    (u₀ : Ω → EuclideanSpace ℝ (Fin du)) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ))
    (ℓ n : ℕ) (ω : Ω) :
    auxParticle G G_approx Θ Ψ u₀ ξ ℓ (n + 1) ω =
      let uBar := meanFieldParticle G Θ Ψ u₀ ξ n
      let uAux := auxParticle G G_approx Θ Ψ u₀ ξ ℓ n
      Ψ n (uAux ω) (evalModel (G_approx ℓ) id uAux ω) (Θ uBar (evalModel G id uBar)) (ξ n ω) := rfl

/-- Mean-field quantity of interest `\bar\theta_N^\dagger`. -/
def meanFieldQoI {Edag : Type*}
    (Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ)
    (Θdag : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Edag)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du))
    (u₀ : Ω → EuclideanSpace ℝ (Fin du)) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ))
    (N : ℕ) : Edag :=
  let uN := meanFieldParticle G Θ Ψ u₀ ξ N
  Θdag uN (evalModel G id uN)

/-- Definitional expansion of `meanFieldQoI`. -/
theorem meanFieldQoI_def {Edag : Type*}
    (Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ)
    (Θdag : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Edag)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du))
    (u₀ : Ω → EuclideanSpace ℝ (Fin du)) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ))
    (N : ℕ) :
    meanFieldQoI G Θ Θdag Ψ u₀ ξ N =
      let uN := meanFieldParticle G Θ Ψ u₀ ξ N; Θdag uN (evalModel G id uN) := rfl

end MeanFieldAndAux

section SingleLevel

variable {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ} {Eθ : Type*}
  (G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
  (thetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
    (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
    (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ)
  (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
    EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du))
  (u₀ : Ω → EuclideanSpace ℝ (Fin du)) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ))

/-- Single-level ensemble particle trajectories `u_n^{L, j}`. -/
def slEnsembleParticle (L J : ℕ) : ℕ → Fin J → (Fin J → Ω) → EuclideanSpace ℝ (Fin du)
  | 0 => fun j ωs ↦ u₀ (ωs j)
  | n + 1 => fun j ωs ↦
      let u := slEnsembleParticle L J n
      let gU : Fin J → (Fin J → Ω) → EuclideanSpace ℝ (Fin dg) :=
        fun k ↦ evalModel (G_approx L) (fun ωs' ↦ ωs' k) (u k)
      Ψ n (u j ωs) (gU j ωs) (thetaHat u gU ωs) (ξ n (ωs j))

/-- Initial condition of `slEnsembleParticle`. -/
@[simp, grind =]
theorem slEnsembleParticle_zero (L J : ℕ) (j : Fin J) (ωs : Fin J → Ω) :
    slEnsembleParticle G_approx thetaHat Ψ u₀ ξ L J 0 j ωs = u₀ (ωs j) := rfl

/-- One-step evolution of `slEnsembleParticle`. -/
theorem slEnsembleParticle_succ (L J n : ℕ) (j : Fin J) (ωs : Fin J → Ω) :
    slEnsembleParticle G_approx thetaHat Ψ u₀ ξ L J (n + 1) j ωs =
      let u := slEnsembleParticle G_approx thetaHat Ψ u₀ ξ L J n
      let gU := fun k ↦ evalModel (G_approx L) (fun ωs' ↦ ωs' k) (u k)
      Ψ n (u j ωs) (gU j ωs) (thetaHat u gU ωs) (ξ n (ωs j)) := rfl

end SingleLevel

section SingleLevelQoI

/-- Single-level ensemble QoI estimator `\hat\theta_N^{\dagger, L}`. -/
def slEnsembleQoI {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ} {Eθ Edag : Type*}
    (G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (thetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ)
    (thetaHatDag : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Edag)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du))
    (u₀ : Ω → EuclideanSpace ℝ (Fin du)) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ))
    (L J N : ℕ) : (Fin J → Ω) → Edag :=
  let uN := slEnsembleParticle G_approx thetaHat Ψ u₀ ξ L J N
  thetaHatDag uN (fun j ↦ evalModel (G_approx L) (fun ωs ↦ ωs j) (uN j))

/-- Definitional expansion of `slEnsembleQoI`. -/
theorem slEnsembleQoI_def {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ} {Eθ Edag : Type*}
    (G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (thetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ)
    (thetaHatDag : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Edag)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du))
    (u₀ : Ω → EuclideanSpace ℝ (Fin du)) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ))
    (L J N : ℕ) :
    slEnsembleQoI G_approx thetaHat thetaHatDag Ψ u₀ ξ L J N =
      let uN := slEnsembleParticle G_approx thetaHat Ψ u₀ ξ L J N
      thetaHatDag uN (fun j ↦ evalModel (G_approx L) (fun ωs ↦ ωs j) (uN j)) := rfl

/-- Pointwise evaluation formula for `slEnsembleQoI`. -/
@[simp, grind =]
theorem slEnsembleQoI_apply {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ} {Eθ Edag : Type*}
    (G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (thetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ)
    (thetaHatDag : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Edag)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du))
    (u₀ : Ω → EuclideanSpace ℝ (Fin du)) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ))
    (L J N : ℕ) (ωs : Fin J → Ω) :
    slEnsembleQoI G_approx thetaHat thetaHatDag Ψ u₀ ξ L J N ωs =
      let uN := slEnsembleParticle G_approx thetaHat Ψ u₀ ξ L J N
      thetaHatDag uN (fun j ↦ evalModel (G_approx L) (fun ωs' ↦ ωs' j) (uN j)) ωs := rfl

end SingleLevelQoI

section Multilevel

variable {Ω : Type u} [MeasurableSpace Ω] {du dg : ℕ} {Eθ : Type*} [AddCommGroup Eθ]
  (G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
  (thetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
    (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
    (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ)

/-- Multilevel sample statistic `\widehat\Theta^{\mathrm{ML}}`. -/
def mlThetaHat (L : ℕ) (J : ℕ → ℕ)
    (uF : (ℓ : Fin (L + 1)) → Fin (J ℓ) →
      (((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω) → EuclideanSpace ℝ (Fin du))
    (uC : (ℓ : Fin L) → Fin (J (ℓ.1 + 1)) →
      (((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω) → EuclideanSpace ℝ (Fin du)) :
    (((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω) → Eθ :=
  fun ωs ↦
    thetaHat (uF 0) (fun j ↦ evalModel (G_approx 0) (fun ωs' ↦ ωs' ⟨0, j⟩) (uF 0 j)) ωs +
      ∑ ℓ : Fin L,
        (thetaHat (uF ℓ.succ)
            (fun j ↦
              evalModel (G_approx (ℓ.1 + 1)) (fun ωs' ↦ ωs' ⟨ℓ.succ, j⟩) (uF ℓ.succ j)) ωs -
         thetaHat (uC ℓ)
            (fun j ↦ evalModel (G_approx ℓ.1) (fun ωs' ↦ ωs' ⟨ℓ.succ, j⟩) (uC ℓ j)) ωs)

/-- Definitional expansion of `mlThetaHat`. -/
theorem mlThetaHat_def (L : ℕ) (J : ℕ → ℕ)
    (uF : (ℓ : Fin (L + 1)) → Fin (J ℓ) →
      (((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω) → EuclideanSpace ℝ (Fin du))
    (uC : (ℓ : Fin L) → Fin (J (ℓ.1 + 1)) →
      (((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω) → EuclideanSpace ℝ (Fin du)) :
    mlThetaHat G_approx thetaHat L J uF uC = fun ωs ↦
      thetaHat (uF 0) (fun j ↦ evalModel (G_approx 0) (fun ωs' ↦ ωs' ⟨0, j⟩) (uF 0 j)) ωs +
        ∑ ℓ : Fin L,
          (thetaHat (uF ℓ.succ)
              (fun j ↦
                evalModel (G_approx (ℓ.1 + 1)) (fun ωs' ↦ ωs' ⟨ℓ.succ, j⟩) (uF ℓ.succ j)) ωs -
           thetaHat (uC ℓ)
              (fun j ↦ evalModel (G_approx ℓ.1) (fun ωs' ↦ ωs' ⟨ℓ.succ, j⟩) (uC ℓ j)) ωs) := rfl

/-- Pointwise evaluation formula for `mlThetaHat`. -/
@[simp, grind =]
theorem mlThetaHat_apply (L : ℕ) (J : ℕ → ℕ)
    (uF : (ℓ : Fin (L + 1)) → Fin (J ℓ) →
      (((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω) → EuclideanSpace ℝ (Fin du))
    (uC : (ℓ : Fin L) → Fin (J (ℓ.1 + 1)) →
      (((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω) → EuclideanSpace ℝ (Fin du))
    (ωs : ((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω) :
    mlThetaHat G_approx thetaHat L J uF uC ωs =
      thetaHat (uF 0) (fun j ↦ evalModel (G_approx 0) (fun ωs' ↦ ωs' ⟨0, j⟩) (uF 0 j)) ωs +
        ∑ ℓ : Fin L,
          (thetaHat (uF ℓ.succ)
              (fun j ↦
                evalModel (G_approx (ℓ.1 + 1)) (fun ωs' ↦ ωs' ⟨ℓ.succ, j⟩) (uF ℓ.succ j)) ωs -
           thetaHat (uC ℓ)
              (fun j ↦ evalModel (G_approx ℓ.1) (fun ωs' ↦ ωs' ⟨ℓ.succ, j⟩) (uC ℓ j)) ωs) := rfl

section Particles

variable {dξ : ℕ}
  (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
    EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du))
  (u₀ : Ω → EuclideanSpace ℝ (Fin du)) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ))

/-- Joint fine and coarse multilevel particle trajectories. -/
def mlParticlePair (L : ℕ) (J : ℕ → ℕ) :
    ℕ →
      ((ℓ : Fin (L + 1)) → Fin (J ℓ) →
        (((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω) → EuclideanSpace ℝ (Fin du)) ×
      ((ℓ : Fin L) → Fin (J (ℓ.1 + 1)) →
        (((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω) → EuclideanSpace ℝ (Fin du))
  | 0 => (fun ℓ j ωs ↦ u₀ (ωs ⟨ℓ, j⟩), fun ℓ j ωs ↦ u₀ (ωs ⟨ℓ.succ, j⟩))
  | n + 1 =>
      let prev := mlParticlePair L J n
      let θML := mlThetaHat G_approx thetaHat L J prev.1 prev.2
      (fun ℓ j ωs ↦ Ψ n (prev.1 ℓ j ωs)
        (evalModel (G_approx ℓ.1) (fun ωs' ↦ ωs' ⟨ℓ, j⟩) (prev.1 ℓ j) ωs)
        (θML ωs) (ξ n (ωs ⟨ℓ, j⟩)),
       fun ℓ j ωs ↦ Ψ n (prev.2 ℓ j ωs)
        (evalModel (G_approx ℓ.1) (fun ωs' ↦ ωs' ⟨ℓ.succ, j⟩) (prev.2 ℓ j) ωs)
        (θML ωs) (ξ n (ωs ⟨ℓ.succ, j⟩)))

/-- Fine multilevel ensemble particle `u_n^{ℓ, F, j}`. -/
def mlFineParticle (L : ℕ) (J : ℕ → ℕ) (n : ℕ) :
    (ℓ : Fin (L + 1)) → Fin (J ℓ) →
      (((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω) → EuclideanSpace ℝ (Fin du) :=
  (mlParticlePair G_approx thetaHat Ψ u₀ ξ L J n).1

/-- Coarse multilevel ensemble particle `u_n^{ℓ, C, j}`. -/
def mlCoarseParticle (L : ℕ) (J : ℕ → ℕ) (n : ℕ) :
    (ℓ : Fin L) → Fin (J (ℓ.1 + 1)) →
      (((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω) → EuclideanSpace ℝ (Fin du) :=
  (mlParticlePair G_approx thetaHat Ψ u₀ ξ L J n).2

/-- Initial condition of `mlFineParticle`. -/
@[simp, grind =]
theorem mlFineParticle_zero (L : ℕ) (J : ℕ → ℕ) (ℓ : Fin (L + 1)) (j : Fin (J ℓ))
    (ωs : ((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω) :
    mlFineParticle G_approx thetaHat Ψ u₀ ξ L J 0 ℓ j ωs = u₀ (ωs ⟨ℓ, j⟩) := rfl

/-- Initial condition of `mlCoarseParticle`. -/
@[simp, grind =]
theorem mlCoarseParticle_zero (L : ℕ) (J : ℕ → ℕ) (ℓ : Fin L) (j : Fin (J (ℓ.1 + 1)))
    (ωs : ((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω) :
    mlCoarseParticle G_approx thetaHat Ψ u₀ ξ L J 0 ℓ j ωs = u₀ (ωs ⟨ℓ.succ, j⟩) := rfl

/-- One-step evolution of `mlFineParticle`. -/
theorem mlFineParticle_succ (L : ℕ) (J : ℕ → ℕ) (n : ℕ) (ℓ : Fin (L + 1)) (j : Fin (J ℓ))
    (ωs : ((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω) :
    mlFineParticle G_approx thetaHat Ψ u₀ ξ L J (n + 1) ℓ j ωs =
      let uF := mlFineParticle G_approx thetaHat Ψ u₀ ξ L J n
      let uC := mlCoarseParticle G_approx thetaHat Ψ u₀ ξ L J n
      Ψ n (uF ℓ j ωs) (evalModel (G_approx ℓ.1) (fun ωs' ↦ ωs' ⟨ℓ, j⟩) (uF ℓ j) ωs)
        (mlThetaHat G_approx thetaHat L J uF uC ωs) (ξ n (ωs ⟨ℓ, j⟩)) := rfl

/-- One-step evolution of `mlCoarseParticle`. -/
theorem mlCoarseParticle_succ (L : ℕ) (J : ℕ → ℕ) (n : ℕ) (ℓ : Fin L) (j : Fin (J (ℓ.1 + 1)))
    (ωs : ((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω) :
    mlCoarseParticle G_approx thetaHat Ψ u₀ ξ L J (n + 1) ℓ j ωs =
      let uF := mlFineParticle G_approx thetaHat Ψ u₀ ξ L J n
      let uC := mlCoarseParticle G_approx thetaHat Ψ u₀ ξ L J n
      Ψ n (uC ℓ j ωs) (evalModel (G_approx ℓ.1) (fun ωs' ↦ ωs' ⟨ℓ.succ, j⟩) (uC ℓ j) ωs)
        (mlThetaHat G_approx thetaHat L J uF uC ωs) (ξ n (ωs ⟨ℓ.succ, j⟩)) := rfl

end Particles

end Multilevel

section MultilevelQoI

/-- Multilevel ensemble QoI estimator `\hat\theta_N^{\dagger, \mathrm{ML}}`. -/
def mlEnsembleQoI {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ} {Eθ Edag : Type*}
    [AddCommGroup Eθ] [AddCommGroup Edag]
    (G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (thetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ)
    (thetaHatDag : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Edag)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du))
    (u₀ : Ω → EuclideanSpace ℝ (Fin du)) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ))
    (L : ℕ) (J : ℕ → ℕ) (N : ℕ) :
    (((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω) → Edag :=
  mlThetaHat G_approx thetaHatDag L J
    (mlFineParticle G_approx thetaHat Ψ u₀ ξ L J N)
    (mlCoarseParticle G_approx thetaHat Ψ u₀ ξ L J N)

/-- Definitional expansion of `mlEnsembleQoI`. -/
theorem mlEnsembleQoI_def {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ} {Eθ Edag : Type*}
    [AddCommGroup Eθ] [AddCommGroup Edag]
    (G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (thetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ)
    (thetaHatDag : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Edag)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du))
    (u₀ : Ω → EuclideanSpace ℝ (Fin du)) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ))
    (L : ℕ) (J : ℕ → ℕ) (N : ℕ) :
    mlEnsembleQoI G_approx thetaHat thetaHatDag Ψ u₀ ξ L J N =
      mlThetaHat G_approx thetaHatDag L J
        (mlFineParticle G_approx thetaHat Ψ u₀ ξ L J N)
        (mlCoarseParticle G_approx thetaHat Ψ u₀ ξ L J N) := rfl

/-- Pointwise evaluation formula for `mlEnsembleQoI`. -/
@[simp, grind =]
theorem mlEnsembleQoI_apply {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ} {Eθ Edag : Type*}
    [AddCommGroup Eθ] [AddCommGroup Edag]
    (G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (thetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ)
    (thetaHatDag : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Edag)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du))
    (u₀ : Ω → EuclideanSpace ℝ (Fin du)) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ))
    (L : ℕ) (J : ℕ → ℕ) (N : ℕ) (ωs : ((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω) :
    mlEnsembleQoI G_approx thetaHat thetaHatDag Ψ u₀ ξ L J N ωs =
      mlThetaHat G_approx thetaHatDag L J
        (mlFineParticle G_approx thetaHat Ψ u₀ ξ L J N)
        (mlCoarseParticle G_approx thetaHat Ψ u₀ ξ L J N) ωs := rfl

end MultilevelQoI

end Dynamics

/-! ### 4. Assumptions 1–3, Remark 2, and Product Closure -/

section Assumptions

/-- **Assumption 1**: local Lipschitz, boundedness, approximation rate
`β > 0`, and cost upper scaling `γ` for `G_approx` approximating `G`. -/
def IsModelHierarchy {Ω : Type u} [MeasurableSpace Ω] {du dg : ℕ} (P : Measure Ω)
    (G : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (cost : ℕ → ℝ) (β γ : ℝ) : Prop :=
  0 < β ∧ (∀ ℓ : ℕ, 0 ≤ cost ℓ) ∧
  (∀ p : ℝ, 2 ≤ p → ∀ {u₀ : Ω → EuclideanSpace ℝ (Fin du)}, MemLpGeTwo P u₀ →
    ∃ d > (0 : ℝ), ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ c₃ > (0 : ℝ), ∃ c₄ > (0 : ℝ), ∃ r ≥ (2 : ℝ),
      ∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        (π : Ω' → Ω), MeasurePreserving π P' P →
        ∀ {u₁ u₂ : Ω' → EuclideanSpace ℝ (Fin du)}, MemLpGeTwo P' u₁ → MemLpGeTwo P' u₂ →
          rvLpNorm P' r (u₁ - u₀ ∘ π) ≤ d → rvLpNorm P' r (u₂ - u₀ ∘ π) ≤ d → ∀ ℓ : ℕ,
            MemLpGeTwo P' (evalModel (G_approx ℓ) π u₁) ∧ MemLpGeTwo P' (evalModel G π u₁) ∧
            rvLpNorm P' p (evalModel (G_approx ℓ) π u₁ - evalModel (G_approx ℓ) π u₂) ≤
              c₁ * rvLpNorm P' r (u₁ - u₂) ∧
            rvLpNorm P' p (evalModel (G_approx ℓ) π u₁) ≤ c₂ ∧
            rvLpNorm P' p (evalModel (G_approx ℓ) π u₁ - evalModel G π u₁) ≤
              c₃ * (2 : ℝ) ^ (-β * (ℓ : ℝ) / 2) ∧
            cost ℓ ≤ c₄ * (2 : ℝ) ^ (γ * (ℓ : ℝ)))

/-- Equivalence characterization of `IsModelHierarchy`. -/
theorem isModelHierarchy_iff {Ω : Type u} [MeasurableSpace Ω] {du dg : ℕ} {P : Measure Ω}
    {G : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ} :
    IsModelHierarchy P G G_approx cost β γ ↔
      (0 < β ∧ (∀ ℓ : ℕ, 0 ≤ cost ℓ) ∧
      (∀ p : ℝ, 2 ≤ p → ∀ {u₀ : Ω → EuclideanSpace ℝ (Fin du)}, MemLpGeTwo P u₀ →
        ∃ d > (0 : ℝ), ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ c₃ > (0 : ℝ), ∃ c₄ > (0 : ℝ),
          ∃ r ≥ (2 : ℝ),
            ∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
              (π : Ω' → Ω), MeasurePreserving π P' P →
              ∀ {u₁ u₂ : Ω' → EuclideanSpace ℝ (Fin du)}, MemLpGeTwo P' u₁ → MemLpGeTwo P' u₂ →
                rvLpNorm P' r (u₁ - u₀ ∘ π) ≤ d → rvLpNorm P' r (u₂ - u₀ ∘ π) ≤ d → ∀ ℓ : ℕ,
                  MemLpGeTwo P' (evalModel (G_approx ℓ) π u₁) ∧ MemLpGeTwo P' (evalModel G π u₁) ∧
                  rvLpNorm P' p (evalModel (G_approx ℓ) π u₁ - evalModel (G_approx ℓ) π u₂) ≤
                    c₁ * rvLpNorm P' r (u₁ - u₂) ∧
                  rvLpNorm P' p (evalModel (G_approx ℓ) π u₁) ≤ c₂ ∧
                  rvLpNorm P' p (evalModel (G_approx ℓ) π u₁ - evalModel G π u₁) ≤
                    c₃ * (2 : ℝ) ^ (-β * (ℓ : ℝ) / 2) ∧
                  cost ℓ ≤ c₄ * (2 : ℝ) ^ (γ * (ℓ : ℝ)))) := Iff.rfl

/-- Lower cost scaling `c_lo * 2 ^ (γ * ℓ) ≤ cost ℓ` for two-sided cost equivalence. -/
def IsModelHierarchyCostLower (cost : ℕ → ℝ) (γ : ℝ) : Prop :=
  ∃ c_lo > (0 : ℝ), ∀ ℓ : ℕ, c_lo * (2 : ℝ) ^ (γ * (ℓ : ℝ)) ≤ cost ℓ

/-- Equivalence characterization of `IsModelHierarchyCostLower`. -/
@[simp, grind =]
theorem isModelHierarchyCostLower_iff {cost : ℕ → ℝ} {γ : ℝ} :
    IsModelHierarchyCostLower cost γ ↔
      ∃ c_lo > (0 : ℝ), ∀ ℓ : ℕ, c_lo * (2 : ℝ) ^ (γ * (ℓ : ℝ)) ≤ cost ℓ := Iff.rfl

/-- **Assumption 2** (`\label{ass:frame:def:psi}`, constrained horizon form): `MemLpGeTwo`
preservation and local Lipschitz bound for `Ψ n` (`n < N`) under `IsAdmissible` and `Sθ n θ₁`. -/
def IsUpdateLipschitzOn {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ} {Eθ : Type*}
    [NormedAddCommGroup Eθ] (P : Measure Ω)
    (IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop)
    (Sθ : ℕ → Eθ → Prop)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)) (N : ℕ) : Prop :=
  (∀ {n : ℕ}, n < N →
    ∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (π : Ω' → Ω), MeasurePreserving π P' P →
      ∀ {g : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}, IsAdmissible g →
        ∀ {u : Ω' → EuclideanSpace ℝ (Fin du)}, MemLpGeTwo P' u →
          MemLpGeTwo P' (evalModel g π u) → ∀ {θ : Ω' → Eθ}, MemLpGeTwo P' θ →
            ∀ {ξ : Ω' → EuclideanSpace ℝ (Fin dξ)},
              HasLaw ξ (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P' →
              MemLpGeTwo P' (fun ω' ↦ Ψ n (u ω') (evalModel g π u ω') (θ ω') (ξ ω'))) ∧
  (∀ {u₀ : Ω → EuclideanSpace ℝ (Fin du)}, MemLpGeTwo P u₀ →
    ∀ {θ₀ : Ω → Eθ}, MemLpGeTwo P θ₀ → ∀ p : ℝ, 2 ≤ p →
      ∃ d > (0 : ℝ), ∃ cψ > (0 : ℝ), ∃ r ≥ (2 : ℝ),
        ∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
          (π : Ω' → Ω), MeasurePreserving π P' P → ∀ {n : ℕ}, n < N →
            ∀ {g₁ g₂ : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)},
              IsAdmissible g₁ → IsAdmissible g₂ →
              ∀ {u₁ u₂ : Ω' → EuclideanSpace ℝ (Fin du)}, MemLpGeTwo P' u₁ → MemLpGeTwo P' u₂ →
                MemLpGeTwo P' (evalModel g₁ π u₁) → MemLpGeTwo P' (evalModel g₂ π u₂) →
                ∀ {θ₁ : Eθ} {θ₂ : Ω' → Eθ}, Sθ n θ₁ → MemLpGeTwo P' θ₂ →
                  ∀ {ξ : Ω' → EuclideanSpace ℝ (Fin dξ)},
                    HasLaw ξ (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P' →
                    rvLpNorm P' r (u₁ - u₀ ∘ π) ≤ d → rvLpNorm P' r (u₂ - u₀ ∘ π) ≤ d →
                    rvLpNorm P' r ((fun _ ↦ θ₁) - θ₀ ∘ π) ≤ d →
                    rvLpNorm P' r (θ₂ - θ₀ ∘ π) ≤ d →
                    rvLpNorm P' p (fun ω' ↦
                      Ψ n (u₁ ω') (evalModel g₁ π u₁ ω') θ₁ (ξ ω') -
                      Ψ n (u₂ ω') (evalModel g₂ π u₂ ω') (θ₂ ω') (ξ ω')) ≤
                    cψ * (rvLpNorm P' r (u₁ - u₂) + rvLpNorm P' r (fun ω' ↦ θ₁ - θ₂ ω') +
                      rvLpNorm P' r (evalModel g₁ π u₁ - evalModel g₂ π u₂)))

/-- Equivalence characterization of `IsUpdateLipschitzOn`. -/
theorem isUpdateLipschitzOn_iff {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ} {Eθ : Type*}
    [NormedAddCommGroup Eθ] {P : Measure Ω}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Sθ : ℕ → Eθ → Prop}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)} {N : ℕ} :
    IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N ↔
      ((∀ {n : ℕ}, n < N →
        ∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
          (π : Ω' → Ω), MeasurePreserving π P' P →
          ∀ {g : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}, IsAdmissible g →
            ∀ {u : Ω' → EuclideanSpace ℝ (Fin du)}, MemLpGeTwo P' u →
              MemLpGeTwo P' (evalModel g π u) → ∀ {θ : Ω' → Eθ}, MemLpGeTwo P' θ →
                ∀ {ξ : Ω' → EuclideanSpace ℝ (Fin dξ)},
                  HasLaw ξ (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P' →
                  MemLpGeTwo P' (fun ω' ↦ Ψ n (u ω') (evalModel g π u ω') (θ ω') (ξ ω'))) ∧
      (∀ {u₀ : Ω → EuclideanSpace ℝ (Fin du)}, MemLpGeTwo P u₀ →
        ∀ {θ₀ : Ω → Eθ}, MemLpGeTwo P θ₀ → ∀ p : ℝ, 2 ≤ p →
          ∃ d > (0 : ℝ), ∃ cψ > (0 : ℝ), ∃ r ≥ (2 : ℝ),
            ∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
              (π : Ω' → Ω), MeasurePreserving π P' P → ∀ {n : ℕ}, n < N →
                ∀ {g₁ g₂ : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)},
                  IsAdmissible g₁ → IsAdmissible g₂ →
                  ∀ {u₁ u₂ : Ω' → EuclideanSpace ℝ (Fin du)}, MemLpGeTwo P' u₁ → MemLpGeTwo P' u₂ →
                    MemLpGeTwo P' (evalModel g₁ π u₁) → MemLpGeTwo P' (evalModel g₂ π u₂) →
                    ∀ {θ₁ : Eθ} {θ₂ : Ω' → Eθ}, Sθ n θ₁ → MemLpGeTwo P' θ₂ →
                      ∀ {ξ : Ω' → EuclideanSpace ℝ (Fin dξ)},
                        HasLaw ξ (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P' →
                        rvLpNorm P' r (u₁ - u₀ ∘ π) ≤ d → rvLpNorm P' r (u₂ - u₀ ∘ π) ≤ d →
                        rvLpNorm P' r ((fun _ ↦ θ₁) - θ₀ ∘ π) ≤ d →
                        rvLpNorm P' r (θ₂ - θ₀ ∘ π) ≤ d →
                        rvLpNorm P' p (fun ω' ↦
                          Ψ n (u₁ ω') (evalModel g₁ π u₁ ω') θ₁ (ξ ω') -
                          Ψ n (u₂ ω') (evalModel g₂ π u₂ ω') (θ₂ ω') (ξ ω')) ≤
                        cψ * (rvLpNorm P' r (u₁ - u₂) + rvLpNorm P' r (fun ω' ↦ θ₁ - θ₂ ω') +
                          rvLpNorm P' r (evalModel g₁ π u₁ - evalModel g₂ π u₂)))) := Iff.rfl

/-- Unrestricted specialization of `IsUpdateLipschitzOn`. -/
def IsUpdateLipschitz {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ} {Eθ : Type*}
    [NormedAddCommGroup Eθ] (P : Measure Ω)
    (IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)) (N : ℕ) : Prop :=
  IsUpdateLipschitzOn P IsAdmissible (fun _ _ ↦ True) Ψ N

/-- Equivalence characterization of `IsUpdateLipschitz`. -/
@[simp, grind =]
theorem isUpdateLipschitz_iff {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ} {Eθ : Type*}
    [NormedAddCommGroup Eθ] {P : Measure Ω}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)} {N : ℕ} :
    IsUpdateLipschitz P IsAdmissible Ψ N ↔
      IsUpdateLipschitzOn P IsAdmissible (fun _ _ ↦ True) Ψ N := Iff.rfl

/-- **Assumption 3**: local Lipschitz stability, i.i.d.
difference estimation, i.i.d. single-model estimation, and boundedness of `(Θ, thetaHat)`. -/
def IsEstimatorRegular {Ω : Type u} [MeasurableSpace Ω] {du dg : ℕ} {Eθ : Type*}
    [NormedAddCommGroup Eθ] (P : Measure Ω)
    (IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop)
    (Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ)
    (thetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ) : Prop :=
  ∀ {u₀ : Ω → EuclideanSpace ℝ (Fin du)}, MemLpGeTwo P u₀ → ∀ p : ℝ, 2 ≤ p →
    ∃ r ≥ (2 : ℝ), ∃ d > (0 : ℝ), ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ c₃ > (0 : ℝ), ∃ c₄ > (0 : ℝ),
      (∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        {J : ℕ} (hJ : 0 < J) (π : Fin J → Ω' → Ω), (∀ j, MeasurePreserving (π j) P' P) →
        ∀ {g₁ g₂ : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)},
          IsAdmissible g₁ → IsAdmissible g₂ → ∀ {u₁ u₂ : Fin J → Ω' → EuclideanSpace ℝ (Fin du)},
            (∀ j, MemLpGeTwo P' (u₁ j)) → (∀ j, MemLpGeTwo P' (u₂ j)) →
            (∀ j, MemLpGeTwo P' (evalModel g₁ (π j) (u₁ j))) →
            (∀ j, MemLpGeTwo P' (evalModel g₂ (π j) (u₂ j))) →
            (∀ j, rvLpNorm P' r (u₁ j - u₀ ∘ π j) ≤ d) →
            (∀ j, rvLpNorm P' r (u₂ j - u₀ ∘ π j) ≤ d) →
            MemLpGeTwo P' (thetaHat u₁ (fun j ↦ evalModel g₁ (π j) (u₁ j))) ∧
            rvLpNorm P' p (thetaHat u₁ (fun j ↦ evalModel g₁ (π j) (u₁ j)) -
              thetaHat u₂ (fun j ↦ evalModel g₂ (π j) (u₂ j))) ≤
              c₁ * (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hJ))
                  (fun j ↦ rvLpNorm P' r (u₁ j - u₂ j)) +
                Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hJ))
                  (fun j ↦ rvLpNorm P' r (evalModel g₁ (π j) (u₁ j) -
                    evalModel g₂ (π j) (u₂ j))))) ∧
      (∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        {J : ℕ}, 0 < J → ∀ (π : Fin J → Ω' → Ω), iIndepFun π P' →
        (∀ j, MeasurePreserving (π j) P' P) →
        ∀ {g₁ g₂ : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)},
          IsAdmissible g₁ → IsAdmissible g₂ → ∀ {u₁ u₂ : Ω → EuclideanSpace ℝ (Fin du)},
            MemLpGeTwo P u₁ → MemLpGeTwo P u₂ →
            MemLpGeTwo P (evalModel g₁ id u₁) → MemLpGeTwo P (evalModel g₂ id u₂) →
            rvLpNorm P r (u₁ - u₀) ≤ d → rvLpNorm P r (u₂ - u₀) ≤ d →
            rvLpNorm P' p (fun ω' ↦
              (thetaHat (fun j ω'' ↦ u₁ (π j ω''))
                 (fun j ω'' ↦ evalModel g₁ id u₁ (π j ω'')) ω' -
               thetaHat (fun j ω'' ↦ u₂ (π j ω''))
                 (fun j ω'' ↦ evalModel g₂ id u₂ (π j ω'')) ω') -
              (Θ u₁ (evalModel g₁ id u₁) - Θ u₂ (evalModel g₂ id u₂))) ≤
              c₂ * (J : ℝ) ^ (-(1 / 2 : ℝ)) *
                (rvLpNorm P r (u₁ - u₂) + rvLpNorm P r (evalModel g₁ id u₁ - evalModel g₂ id u₂))) ∧
      (∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        {J : ℕ}, 0 < J → ∀ (π : Fin J → Ω' → Ω), iIndepFun π P' →
        (∀ j, MeasurePreserving (π j) P' P) →
        ∀ {g₁ : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}, IsAdmissible g₁ →
          ∀ {u₁ : Ω → EuclideanSpace ℝ (Fin du)}, MemLpGeTwo P u₁ →
            MemLpGeTwo P (evalModel g₁ id u₁) → rvLpNorm P r (u₁ - u₀) ≤ d →
            rvLpNorm P' p (fun ω' ↦
              thetaHat (fun j ω'' ↦ u₁ (π j ω''))
                (fun j ω'' ↦ evalModel g₁ id u₁ (π j ω'')) ω' - Θ u₁ (evalModel g₁ id u₁)) ≤
              c₃ * (J : ℝ) ^ (-(1 / 2 : ℝ))) ∧
      ((∀ {g₁ : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}, IsAdmissible g₁ →
          ∀ {u₁ : Ω → EuclideanSpace ℝ (Fin du)}, MemLpGeTwo P u₁ →
            MemLpGeTwo P (evalModel g₁ id u₁) → rvLpNorm P r (u₁ - u₀) ≤ d →
            ‖Θ u₁ (evalModel g₁ id u₁)‖ ≤ c₄) ∧
       (∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
          {J : ℕ}, 0 < J → ∀ (π : Fin J → Ω' → Ω), (∀ j, MeasurePreserving (π j) P' P) →
          ∀ {g₁ : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}, IsAdmissible g₁ →
            ∀ {u₁ : Fin J → Ω' → EuclideanSpace ℝ (Fin du)}, (∀ j, MemLpGeTwo P' (u₁ j)) →
              (∀ j, MemLpGeTwo P' (evalModel g₁ (π j) (u₁ j))) →
              (∀ j, rvLpNorm P' r (u₁ j - u₀ ∘ π j) ≤ d) →
              rvLpNorm P' p (thetaHat u₁ (fun j ↦ evalModel g₁ (π j) (u₁ j))) ≤ c₄))

/-- Equivalence characterization of `IsEstimatorRegular`. -/
theorem isEstimatorRegular_iff {Ω : Type u} [MeasurableSpace Ω] {du dg : ℕ} {Eθ : Type*}
    [NormedAddCommGroup Eθ] {P : Measure Ω}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {thetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ} :
    IsEstimatorRegular P IsAdmissible Θ thetaHat ↔
      ∀ {u₀ : Ω → EuclideanSpace ℝ (Fin du)}, MemLpGeTwo P u₀ → ∀ p : ℝ, 2 ≤ p →
        ∃ r ≥ (2 : ℝ), ∃ d > (0 : ℝ), ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ c₃ > (0 : ℝ),
          ∃ c₄ > (0 : ℝ),
          (∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
            {J : ℕ} (hJ : 0 < J) (π : Fin J → Ω' → Ω), (∀ j, MeasurePreserving (π j) P' P) →
            ∀ {g₁ g₂ : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)},
              IsAdmissible g₁ → IsAdmissible g₂ →
              ∀ {u₁ u₂ : Fin J → Ω' → EuclideanSpace ℝ (Fin du)},
                (∀ j, MemLpGeTwo P' (u₁ j)) → (∀ j, MemLpGeTwo P' (u₂ j)) →
                (∀ j, MemLpGeTwo P' (evalModel g₁ (π j) (u₁ j))) →
                (∀ j, MemLpGeTwo P' (evalModel g₂ (π j) (u₂ j))) →
                (∀ j, rvLpNorm P' r (u₁ j - u₀ ∘ π j) ≤ d) →
                (∀ j, rvLpNorm P' r (u₂ j - u₀ ∘ π j) ≤ d) →
                MemLpGeTwo P' (thetaHat u₁ (fun j ↦ evalModel g₁ (π j) (u₁ j))) ∧
                rvLpNorm P' p (thetaHat u₁ (fun j ↦ evalModel g₁ (π j) (u₁ j)) -
                  thetaHat u₂ (fun j ↦ evalModel g₂ (π j) (u₂ j))) ≤
                  c₁ * (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hJ))
                      (fun j ↦ rvLpNorm P' r (u₁ j - u₂ j)) +
                    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hJ))
                      (fun j ↦ rvLpNorm P' r (evalModel g₁ (π j) (u₁ j) -
                        evalModel g₂ (π j) (u₂ j))))) ∧
          (∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
            {J : ℕ}, 0 < J → ∀ (π : Fin J → Ω' → Ω), iIndepFun π P' →
            (∀ j, MeasurePreserving (π j) P' P) →
            ∀ {g₁ g₂ : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)},
              IsAdmissible g₁ → IsAdmissible g₂ → ∀ {u₁ u₂ : Ω → EuclideanSpace ℝ (Fin du)},
                MemLpGeTwo P u₁ → MemLpGeTwo P u₂ →
                MemLpGeTwo P (evalModel g₁ id u₁) → MemLpGeTwo P (evalModel g₂ id u₂) →
                rvLpNorm P r (u₁ - u₀) ≤ d → rvLpNorm P r (u₂ - u₀) ≤ d →
                rvLpNorm P' p (fun ω' ↦
                  (thetaHat (fun j ω'' ↦ u₁ (π j ω''))
                     (fun j ω'' ↦ evalModel g₁ id u₁ (π j ω'')) ω' -
                   thetaHat (fun j ω'' ↦ u₂ (π j ω''))
                     (fun j ω'' ↦ evalModel g₂ id u₂ (π j ω'')) ω') -
                  (Θ u₁ (evalModel g₁ id u₁) - Θ u₂ (evalModel g₂ id u₂))) ≤
                  c₂ * (J : ℝ) ^ (-(1 / 2 : ℝ)) *
                    (rvLpNorm P r (u₁ - u₂) +
                      rvLpNorm P r (evalModel g₁ id u₁ - evalModel g₂ id u₂))) ∧
          (∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
            {J : ℕ}, 0 < J → ∀ (π : Fin J → Ω' → Ω), iIndepFun π P' →
            (∀ j, MeasurePreserving (π j) P' P) →
            ∀ {g₁ : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}, IsAdmissible g₁ →
              ∀ {u₁ : Ω → EuclideanSpace ℝ (Fin du)}, MemLpGeTwo P u₁ →
                MemLpGeTwo P (evalModel g₁ id u₁) → rvLpNorm P r (u₁ - u₀) ≤ d →
                rvLpNorm P' p (fun ω' ↦
                  thetaHat (fun j ω'' ↦ u₁ (π j ω''))
                    (fun j ω'' ↦ evalModel g₁ id u₁ (π j ω'')) ω' - Θ u₁ (evalModel g₁ id u₁)) ≤
                  c₃ * (J : ℝ) ^ (-(1 / 2 : ℝ))) ∧
          ((∀ {g₁ : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}, IsAdmissible g₁ →
              ∀ {u₁ : Ω → EuclideanSpace ℝ (Fin du)}, MemLpGeTwo P u₁ →
                MemLpGeTwo P (evalModel g₁ id u₁) → rvLpNorm P r (u₁ - u₀) ≤ d →
                ‖Θ u₁ (evalModel g₁ id u₁)‖ ≤ c₄) ∧
           (∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
              {J : ℕ}, 0 < J → ∀ (π : Fin J → Ω' → Ω), (∀ j, MeasurePreserving (π j) P' P) →
              ∀ {g₁ : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}, IsAdmissible g₁ →
                ∀ {u₁ : Fin J → Ω' → EuclideanSpace ℝ (Fin du)}, (∀ j, MemLpGeTwo P' (u₁ j)) →
                  (∀ j, MemLpGeTwo P' (evalModel g₁ (π j) (u₁ j))) →
                  (∀ j, rvLpNorm P' r (u₁ j - u₀ ∘ π j) ≤ d) →
                  rvLpNorm P' p (thetaHat u₁ (fun j ↦ evalModel g₁ (π j) (u₁ j))) ≤ c₄)) := Iff.rfl

/-- **Remark 2**: specializing Assumption 3(i–ii) to `J = 1` on
`Ω' = Ω` with `π 0 = id` yields local Lipschitz continuity of the mean-field parameter `Θ`. -/
theorem meanFieldTheta_sub_le {Ω : Type u} [MeasurableSpace Ω] {du dg : ℕ} {Eθ : Type*}
    [NormedAddCommGroup Eθ] {P : Measure Ω} [IsProbabilityMeasure P]
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {thetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ}
    (hΘ : IsEstimatorRegular P IsAdmissible Θ thetaHat)
    {u₀ : Ω → EuclideanSpace ℝ (Fin du)} (hu₀ : MemLpGeTwo P u₀) :
    ∃ r ≥ (2 : ℝ), ∃ d > (0 : ℝ), ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ),
      ∀ {g₁ g₂ : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)},
        IsAdmissible g₁ → IsAdmissible g₂ →
        ∀ {u₁ u₂ : Ω → EuclideanSpace ℝ (Fin du)}, MemLpGeTwo P u₁ → MemLpGeTwo P u₂ →
          MemLpGeTwo P (evalModel g₁ id u₁) → MemLpGeTwo P (evalModel g₂ id u₂) →
          rvLpNorm P r (u₁ - u₀) ≤ d → rvLpNorm P r (u₂ - u₀) ≤ d →
          ‖Θ u₁ (evalModel g₁ id u₁) - Θ u₂ (evalModel g₂ id u₂)‖ ≤
            (c₁ + c₂) * (rvLpNorm P r (u₁ - u₂) +
              rvLpNorm P r (evalModel g₁ id u₁ - evalModel g₂ id u₂)) := by
  obtain ⟨r, hr, d, hd, c₁, hc₁, c₂, hc₂, _, _, _, _, h_i, h_ii, -, -⟩ := hΘ hu₀ 2 le_rfl
  refine ⟨r, hr, d, hd, c₁, hc₁, c₂, hc₂, ?_⟩
  intro g₁ g₂ hg₁ hg₂ u₁ u₂ hu₁ hu₂ hgu₁ hgu₂ hball₁ hball₂
  let π : Fin 1 → Ω → Ω := fun _ ↦ id
  have hπ_mp : ∀ j : Fin 1, MeasurePreserving (π j) P P := fun _ ↦ MeasurePreserving.id P
  have h1 := h_i Ω P zero_lt_one π hπ_mp hg₁ hg₂ (fun _ ↦ hu₁) (fun _ ↦ hu₂)
    (fun _ ↦ hgu₁) (fun _ ↦ hgu₂) (fun _ ↦ hball₁) (fun _ ↦ hball₂)
  have h1s := h_i Ω P zero_lt_one π hπ_mp hg₂ hg₁ (fun _ ↦ hu₂) (fun _ ↦ hu₁)
    (fun _ ↦ hgu₂) (fun _ ↦ hgu₁) (fun _ ↦ hball₂) (fun _ ↦ hball₁)
  have h2 := h_ii Ω P zero_lt_one π (iIndepFun_of_subsingleton π) hπ_mp hg₁ hg₂ hu₁ hu₂
    hgu₁ hgu₂ hball₁ hball₂
  have hne : (Finset.univ : Finset (Fin 1)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp zero_lt_one)
  have hle1 : rvLpNorm P 2
      (thetaHat (fun _ : Fin 1 ↦ u₁) (fun _ : Fin 1 ↦ evalModel g₁ id u₁) -
       thetaHat (fun _ : Fin 1 ↦ u₂) (fun _ : Fin 1 ↦ evalModel g₂ id u₂)) ≤
      c₁ * (rvLpNorm P r (u₁ - u₂) + rvLpNorm P r (evalModel g₁ id u₁ - evalModel g₂ id u₂)) := by
    simpa only [π, Finset.sup'_const hne] using h1.2
  have hle2 : rvLpNorm P 2 (fun ω ↦
      (thetaHat (fun _ : Fin 1 ↦ u₁) (fun _ : Fin 1 ↦ evalModel g₁ id u₁) ω -
       thetaHat (fun _ : Fin 1 ↦ u₂) (fun _ : Fin 1 ↦ evalModel g₂ id u₂) ω) -
      (Θ u₁ (evalModel g₁ id u₁) - Θ u₂ (evalModel g₂ id u₂))) ≤
      c₂ * (rvLpNorm P r (u₁ - u₂) + rvLpNorm P r (evalModel g₁ id u₁ - evalModel g₂ id u₂)) := by
    simpa only [π, id_eq, Nat.cast_one, Real.one_rpow, mul_one] using h2
  have htri : rvLpNorm P 2 (fun _ : Ω ↦ Θ u₁ (evalModel g₁ id u₁) - Θ u₂ (evalModel g₂ id u₂)) ≤
      rvLpNorm P 2 (thetaHat (fun _ : Fin 1 ↦ u₁) (fun _ : Fin 1 ↦ evalModel g₁ id u₁) -
        thetaHat (fun _ : Fin 1 ↦ u₂) (fun _ : Fin 1 ↦ evalModel g₂ id u₂)) +
      rvLpNorm P 2 (fun ω ↦
        (thetaHat (fun _ : Fin 1 ↦ u₁) (fun _ : Fin 1 ↦ evalModel g₁ id u₁) ω -
         thetaHat (fun _ : Fin 1 ↦ u₂) (fun _ : Fin 1 ↦ evalModel g₂ id u₂) ω) -
        (Θ u₁ (evalModel g₁ id u₁) - Θ u₂ (evalModel g₂ id u₂))) := by
    have h_eq : (fun _ : Ω ↦ Θ u₁ (evalModel g₁ id u₁) - Θ u₂ (evalModel g₂ id u₂)) =
        fun ω ↦ (thetaHat (fun _ : Fin 1 ↦ u₁) (fun _ : Fin 1 ↦ evalModel g₁ id u₁) ω -
          thetaHat (fun _ : Fin 1 ↦ u₂) (fun _ : Fin 1 ↦ evalModel g₂ id u₂) ω) -
          ((thetaHat (fun _ : Fin 1 ↦ u₁) (fun _ : Fin 1 ↦ evalModel g₁ id u₁) ω -
            thetaHat (fun _ : Fin 1 ↦ u₂) (fun _ : Fin 1 ↦ evalModel g₂ id u₂) ω) -
           (Θ u₁ (evalModel g₁ id u₁) - Θ u₂ (evalModel g₂ id u₂))) := by ext ω; abel
    rw [h_eq]
    exact rvLpNorm_sub_le (by norm_num) ((h1.1.sub h1s.1).memLp 2 le_rfl)
      (((h1.1.sub h1s.1).sub (MemLpGeTwo.const _)).memLp 2 le_rfl)
  rw [rvLpNorm_const (P := P) zero_lt_two] at htri
  calc ‖Θ u₁ (evalModel g₁ id u₁) - Θ u₂ (evalModel g₂ id u₂)‖
      ≤ _ := htri
    _ ≤ c₁ * _ + c₂ * _ := add_le_add hle1 hle2
    _ = (c₁ + c₂) * _ := (add_mul c₁ c₂ _).symm

private lemma rvLpNorm_ball_mono {Ω' E : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [NormedAddCommGroup E] {r r' d d' : ℝ}
    (hr : 2 ≤ r) (hrr : r ≤ r') (hdd : d' ≤ d) {u v : Ω' → E}
    (hu : MemLpGeTwo P' u) (hv : MemLpGeTwo P' v) (hb : rvLpNorm P' r' (u - v) ≤ d') :
    rvLpNorm P' r (u - v) ≤ d :=
  (rvLpNorm_le_of_le (by linarith) hrr ((hu.sub hv).memLp r' (hr.trans hrr))).trans (hb.trans hdd)

private lemma rvLpNorm_sup'_mono {Ω' E : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [NormedAddCommGroup E] {J : ℕ}
    (hne : (Finset.univ : Finset (Fin J)).Nonempty) {r r' : ℝ} (hr : 2 ≤ r) (hrr : r ≤ r')
    {f g : Fin J → Ω' → E} (hf : ∀ j, MemLpGeTwo P' (f j)) (hg : ∀ j, MemLpGeTwo P' (g j)) :
    Finset.univ.sup' hne (fun j ↦ rvLpNorm P' r (f j - g j)) ≤
      Finset.univ.sup' hne (fun j ↦ rvLpNorm P' r' (f j - g j)) :=
  Finset.sup'_le hne _ fun j hj ↦
    (rvLpNorm_le_of_le (by linarith) hrr
      (((hf j).sub (hg j)).memLp r' (hr.trans hrr))).trans
      (Finset.le_sup' (fun k ↦ rvLpNorm P' r' (f k - g k)) hj)

private lemma rvLpNorm_ball_pi {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [NormedAddCommGroup E] {J : ℕ}
    {π : Fin J → Ω' → Ω} (hπ : ∀ j, MeasurePreserving (π j) P' P) {r d : ℝ}
    {u u₀ : Ω → E} (hu : MemLpGeTwo P u) (hu₀ : MemLpGeTwo P u₀)
    (hb : rvLpNorm P r (u - u₀) ≤ d) (j : Fin J) :
    rvLpNorm P' r ((fun ω'' ↦ u (π j ω'')) - u₀ ∘ π j) ≤ d := by
  have h_eq : (fun ω'' ↦ u (π j ω'')) - u₀ ∘ π j = (fun ω ↦ u ω - u₀ ω) ∘ π j := rfl
  rw [h_eq, rvLpNorm_comp_measurePreserving (hu.sub hu₀).aestronglyMeasurable (hπ j)]
  exact hb

/-- Product closure of `IsEstimatorRegular` on `Eθ₁ × Eθ₂`. -/
theorem isEstimatorRegular_prod {Ω : Type u} [MeasurableSpace Ω] {du dg : ℕ}
    {Eθ₁ Eθ₂ : Type*} [NormedAddCommGroup Eθ₁] [NormedAddCommGroup Eθ₂]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Θ₁ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ₁}
    {thetaHat₁ : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ₁}
    {Θ₂ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ₂}
    {thetaHat₂ : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ₂}
    (h₁ : IsEstimatorRegular P IsAdmissible Θ₁ thetaHat₁)
    (h₂ : IsEstimatorRegular P IsAdmissible Θ₂ thetaHat₂) :
    IsEstimatorRegular P IsAdmissible
      (fun u gu ↦ (Θ₁ u gu, Θ₂ u gu))
      (fun u gu ω' ↦ (thetaHat₁ u gu ω', thetaHat₂ u gu ω')) := by
  intro u₀ hu₀ p hp
  have hp1 : 1 ≤ p := by linarith
  obtain ⟨r₁, hr₁, d₁, hd₁, c₁₁, hc₁₁, c₂₁, hc₂₁, c₃₁, hc₃₁, c₄₁, hc₄₁,
    h₁_i, h₁_ii, h₁_iii, h₁_iv⟩ := h₁ hu₀ p hp
  obtain ⟨r₂, hr₂, d₂, hd₂, c₁₂, hc₁₂, c₂₂, hc₂₂, c₃₂, hc₃₂, c₄₂, hc₄₂,
    h₂_i, h₂_ii, h₂_iii, h₂_iv⟩ := h₂ hu₀ p hp
  refine ⟨max r₁ r₂, le_trans hr₁ (le_max_left _ _), min d₁ d₂, lt_min hd₁ hd₂,
    c₁₁ + c₁₂, add_pos hc₁₁ hc₁₂, c₂₁ + c₂₂, add_pos hc₂₁ hc₂₂,
    c₃₁ + c₃₂, add_pos hc₃₁ hc₃₂, c₄₁ + c₄₂, add_pos hc₄₁ hc₄₂, ?_, ?_, ?_, ?_⟩
  · intro Ω' _ P' _ J hJ π hπ g₁ g₂ hg₁ hg₂ u₁ u₂ hu₁ hu₂ hgu₁ hgu₂ hb₁ hb₂
    have hb₁₁ := fun j ↦ rvLpNorm_ball_mono hr₁ (le_max_left r₁ r₂) (min_le_left d₁ d₂) (hu₁ j)
      (hu₀.comp_measurePreserving (hπ j)) (hb₁ j)
    have hb₁₂ := fun j ↦ rvLpNorm_ball_mono hr₁ (le_max_left r₁ r₂) (min_le_left d₁ d₂) (hu₂ j)
      (hu₀.comp_measurePreserving (hπ j)) (hb₂ j)
    have hb₂₁ := fun j ↦ rvLpNorm_ball_mono hr₂ (le_max_right r₁ r₂) (min_le_right d₁ d₂) (hu₁ j)
      (hu₀.comp_measurePreserving (hπ j)) (hb₁ j)
    have hb₂₂ := fun j ↦ rvLpNorm_ball_mono hr₂ (le_max_right r₁ r₂) (min_le_right d₁ d₂) (hu₂ j)
      (hu₀.comp_measurePreserving (hπ j)) (hb₂ j)
    have ha₁ := h₁_i Ω' P' hJ π hπ hg₁ hg₂ hu₁ hu₂ hgu₁ hgu₂ hb₁₁ hb₁₂
    have ha₁s := h₁_i Ω' P' hJ π hπ hg₂ hg₁ hu₂ hu₁ hgu₂ hgu₁ hb₁₂ hb₁₁
    have ha₂ := h₂_i Ω' P' hJ π hπ hg₁ hg₂ hu₁ hu₂ hgu₁ hgu₂ hb₂₁ hb₂₂
    have ha₂s := h₂_i Ω' P' hJ π hπ hg₂ hg₁ hu₂ hu₁ hgu₂ hgu₁ hb₂₂ hb₂₁
    refine ⟨ha₁.1.prod ha₂.1, ?_⟩
    have hprod := rvLpNorm_prod_le_add hp1 ((ha₁.1.sub ha₁s.1).memLp p hp)
      ((ha₂.1.sub ha₂s.1).memLp p hp)
    have hne : (Finset.univ : Finset (Fin J)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hJ)
    have hle1 := ha₁.2.trans (mul_le_mul_of_nonneg_left (add_le_add
      (rvLpNorm_sup'_mono hne hr₁ (le_max_left r₁ r₂) hu₁ hu₂)
      (rvLpNorm_sup'_mono hne hr₁ (le_max_left r₁ r₂) hgu₁ hgu₂)) hc₁₁.le)
    have hle2 := ha₂.2.trans (mul_le_mul_of_nonneg_left (add_le_add
      (rvLpNorm_sup'_mono hne hr₂ (le_max_right r₁ r₂) hu₁ hu₂)
      (rvLpNorm_sup'_mono hne hr₂ (le_max_right r₁ r₂) hgu₁ hgu₂)) hc₁₂.le)
    calc rvLpNorm P' p (fun ω' ↦
          (thetaHat₁ u₁ (fun j ↦ evalModel g₁ (π j) (u₁ j)) ω',
           thetaHat₂ u₁ (fun j ↦ evalModel g₁ (π j) (u₁ j)) ω') -
          (thetaHat₁ u₂ (fun j ↦ evalModel g₂ (π j) (u₂ j)) ω',
           thetaHat₂ u₂ (fun j ↦ evalModel g₂ (π j) (u₂ j)) ω'))
        ≤ _ := hprod
      _ ≤ c₁₁ * _ + c₁₂ * _ := add_le_add hle1 hle2
      _ = (c₁₁ + c₁₂) * _ := (add_mul c₁₁ c₁₂ _).symm
  · intro Ω' _ P' _ J hJ π hindep hπ g₁ g₂ hg₁ hg₂ u₁ u₂ hu₁ hu₂ hgu₁ hgu₂ hb₁ hb₂
    have hb₁₁ := rvLpNorm_ball_mono hr₁ (le_max_left r₁ r₂) (min_le_left d₁ d₂) hu₁ hu₀ hb₁
    have hb₁₂ := rvLpNorm_ball_mono hr₁ (le_max_left r₁ r₂) (min_le_left d₁ d₂) hu₂ hu₀ hb₂
    have hb₂₁ := rvLpNorm_ball_mono hr₂ (le_max_right r₁ r₂) (min_le_right d₁ d₂) hu₁ hu₀ hb₁
    have hb₂₂ := rvLpNorm_ball_mono hr₂ (le_max_right r₁ r₂) (min_le_right d₁ d₂) hu₂ hu₀ hb₂
    have hm₁₁ := (h₁_i Ω' P' hJ π hπ hg₁ hg₁
      (fun j ↦ hu₁.comp_measurePreserving (hπ j)) (fun j ↦ hu₁.comp_measurePreserving (hπ j))
      (fun j ↦ hgu₁.comp_measurePreserving (hπ j)) (fun j ↦ hgu₁.comp_measurePreserving (hπ j))
      (rvLpNorm_ball_pi hπ hu₁ hu₀ hb₁₁) (rvLpNorm_ball_pi hπ hu₁ hu₀ hb₁₁)).1
    have hm₁₂ := (h₁_i Ω' P' hJ π hπ hg₂ hg₂
      (fun j ↦ hu₂.comp_measurePreserving (hπ j)) (fun j ↦ hu₂.comp_measurePreserving (hπ j))
      (fun j ↦ hgu₂.comp_measurePreserving (hπ j)) (fun j ↦ hgu₂.comp_measurePreserving (hπ j))
      (rvLpNorm_ball_pi hπ hu₂ hu₀ hb₁₂) (rvLpNorm_ball_pi hπ hu₂ hu₀ hb₁₂)).1
    have hm₂₁ := (h₂_i Ω' P' hJ π hπ hg₁ hg₁
      (fun j ↦ hu₁.comp_measurePreserving (hπ j)) (fun j ↦ hu₁.comp_measurePreserving (hπ j))
      (fun j ↦ hgu₁.comp_measurePreserving (hπ j)) (fun j ↦ hgu₁.comp_measurePreserving (hπ j))
      (rvLpNorm_ball_pi hπ hu₁ hu₀ hb₂₁) (rvLpNorm_ball_pi hπ hu₁ hu₀ hb₂₁)).1
    have hm₂₂ := (h₂_i Ω' P' hJ π hπ hg₂ hg₂
      (fun j ↦ hu₂.comp_measurePreserving (hπ j)) (fun j ↦ hu₂.comp_measurePreserving (hπ j))
      (fun j ↦ hgu₂.comp_measurePreserving (hπ j)) (fun j ↦ hgu₂.comp_measurePreserving (hπ j))
      (rvLpNorm_ball_pi hπ hu₂ hu₀ hb₂₂) (rvLpNorm_ball_pi hπ hu₂ hu₀ hb₂₂)).1
    have hprod := rvLpNorm_prod_le_add hp1
      (((hm₁₁.sub hm₁₂).sub
        (MemLpGeTwo.const (Θ₁ u₁ (evalModel g₁ id u₁) - Θ₁ u₂ (evalModel g₂ id u₂)))).memLp p hp)
      (((hm₂₁.sub hm₂₂).sub
        (MemLpGeTwo.const (Θ₂ u₁ (evalModel g₁ id u₁) - Θ₂ u₂ (evalModel g₂ id u₂)))).memLp p hp)
    have hJnn : 0 ≤ (J : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg J) _
    have hle₁ := (h₁_ii Ω' P' hJ π hindep hπ hg₁ hg₂ hu₁ hu₂ hgu₁ hgu₂ hb₁₁ hb₁₂).trans
      (mul_le_mul_of_nonneg_left (add_le_add
        (rvLpNorm_le_of_le (by linarith) (le_max_left r₁ r₂)
          ((hu₁.sub hu₂).memLp (max r₁ r₂) (le_trans hr₁ (le_max_left r₁ r₂))))
        (rvLpNorm_le_of_le (by linarith) (le_max_left r₁ r₂)
          ((hgu₁.sub hgu₂).memLp (max r₁ r₂) (le_trans hr₁ (le_max_left r₁ r₂)))))
        (mul_nonneg hc₂₁.le hJnn))
    have hle₂ := (h₂_ii Ω' P' hJ π hindep hπ hg₁ hg₂ hu₁ hu₂ hgu₁ hgu₂ hb₂₁ hb₂₂).trans
      (mul_le_mul_of_nonneg_left (add_le_add
        (rvLpNorm_le_of_le (by linarith) (le_max_right r₁ r₂)
          ((hu₁.sub hu₂).memLp (max r₁ r₂) (le_trans hr₂ (le_max_right r₁ r₂))))
        (rvLpNorm_le_of_le (by linarith) (le_max_right r₁ r₂)
          ((hgu₁.sub hgu₂).memLp (max r₁ r₂) (le_trans hr₂ (le_max_right r₁ r₂)))))
        (mul_nonneg hc₂₂.le hJnn))
    calc rvLpNorm P' p (fun ω' ↦
          ((thetaHat₁ (fun j ω'' ↦ u₁ (π j ω'')) (fun j ω'' ↦ evalModel g₁ id u₁ (π j ω'')) ω',
            thetaHat₂ (fun j ω'' ↦ u₁ (π j ω'')) (fun j ω'' ↦ evalModel g₁ id u₁ (π j ω'')) ω') -
           (thetaHat₁ (fun j ω'' ↦ u₂ (π j ω'')) (fun j ω'' ↦ evalModel g₂ id u₂ (π j ω'')) ω',
            thetaHat₂ (fun j ω'' ↦ u₂ (π j ω'')) (fun j ω'' ↦ evalModel g₂ id u₂ (π j ω'')) ω')) -
          ((Θ₁ u₁ (evalModel g₁ id u₁), Θ₂ u₁ (evalModel g₁ id u₁)) -
           (Θ₁ u₂ (evalModel g₂ id u₂), Θ₂ u₂ (evalModel g₂ id u₂))))
        ≤ _ := hprod
      _ ≤ c₂₁ * (J : ℝ) ^ (-(1 / 2 : ℝ)) * _ + c₂₂ * (J : ℝ) ^ (-(1 / 2 : ℝ)) * _ :=
          add_le_add hle₁ hle₂
      _ = (c₂₁ + c₂₂) * (J : ℝ) ^ (-(1 / 2 : ℝ)) * _ := by ring
  · intro Ω' _ P' _ J hJ π hindep hπ g₁ hg₁ u₁ hu₁ hgu₁ hb₁
    have hb₁₁ := rvLpNorm_ball_mono hr₁ (le_max_left r₁ r₂) (min_le_left d₁ d₂) hu₁ hu₀ hb₁
    have hb₂₁ := rvLpNorm_ball_mono hr₂ (le_max_right r₁ r₂) (min_le_right d₁ d₂) hu₁ hu₀ hb₁
    have hm₁ := (h₁_i Ω' P' hJ π hπ hg₁ hg₁
      (fun j ↦ hu₁.comp_measurePreserving (hπ j)) (fun j ↦ hu₁.comp_measurePreserving (hπ j))
      (fun j ↦ hgu₁.comp_measurePreserving (hπ j)) (fun j ↦ hgu₁.comp_measurePreserving (hπ j))
      (rvLpNorm_ball_pi hπ hu₁ hu₀ hb₁₁) (rvLpNorm_ball_pi hπ hu₁ hu₀ hb₁₁)).1
    have hm₂ := (h₂_i Ω' P' hJ π hπ hg₁ hg₁
      (fun j ↦ hu₁.comp_measurePreserving (hπ j)) (fun j ↦ hu₁.comp_measurePreserving (hπ j))
      (fun j ↦ hgu₁.comp_measurePreserving (hπ j)) (fun j ↦ hgu₁.comp_measurePreserving (hπ j))
      (rvLpNorm_ball_pi hπ hu₁ hu₀ hb₂₁) (rvLpNorm_ball_pi hπ hu₁ hu₀ hb₂₁)).1
    have hprod := rvLpNorm_prod_le_add hp1
      ((hm₁.sub (MemLpGeTwo.const (Θ₁ u₁ (evalModel g₁ id u₁)))).memLp p hp)
      ((hm₂.sub (MemLpGeTwo.const (Θ₂ u₁ (evalModel g₁ id u₁)))).memLp p hp)
    calc rvLpNorm P' p (fun ω' ↦
          (thetaHat₁ (fun j ω'' ↦ u₁ (π j ω'')) (fun j ω'' ↦ evalModel g₁ id u₁ (π j ω'')) ω',
           thetaHat₂ (fun j ω'' ↦ u₁ (π j ω'')) (fun j ω'' ↦ evalModel g₁ id u₁ (π j ω'')) ω') -
          (Θ₁ u₁ (evalModel g₁ id u₁), Θ₂ u₁ (evalModel g₁ id u₁)))
        ≤ _ := hprod
      _ ≤ c₃₁ * (J : ℝ) ^ (-(1 / 2 : ℝ)) + c₃₂ * (J : ℝ) ^ (-(1 / 2 : ℝ)) :=
          add_le_add (h₁_iii Ω' P' hJ π hindep hπ hg₁ hu₁ hgu₁ hb₁₁)
            (h₂_iii Ω' P' hJ π hindep hπ hg₁ hu₁ hgu₁ hb₂₁)
      _ = (c₃₁ + c₃₂) * (J : ℝ) ^ (-(1 / 2 : ℝ)) := (add_mul c₃₁ c₃₂ _).symm
  · refine ⟨?_, ?_⟩
    · intro g₁ hg₁ u₁ hu₁ hgu₁ hb₁
      have h1 := h₁_iv.1 hg₁ hu₁ hgu₁
        (rvLpNorm_ball_mono hr₁ (le_max_left r₁ r₂) (min_le_left d₁ d₂) hu₁ hu₀ hb₁)
      have h2 := h₂_iv.1 hg₁ hu₁ hgu₁
        (rvLpNorm_ball_mono hr₂ (le_max_right r₁ r₂) (min_le_right d₁ d₂) hu₁ hu₀ hb₁)
      rw [Prod.norm_def]
      exact max_le (h1.trans (le_add_of_nonneg_right hc₄₂.le))
        (h2.trans (le_add_of_nonneg_left hc₄₁.le))
    · intro Ω' _ P' _ J hJ π hπ g₁ hg₁ u₁ hu₁ hgu₁ hb₁
      have hb₁₁ := fun j ↦ rvLpNorm_ball_mono hr₁ (le_max_left r₁ r₂) (min_le_left d₁ d₂) (hu₁ j)
        (hu₀.comp_measurePreserving (hπ j)) (hb₁ j)
      have hb₂₁ := fun j ↦ rvLpNorm_ball_mono hr₂ (le_max_right r₁ r₂) (min_le_right d₁ d₂) (hu₁ j)
        (hu₀.comp_measurePreserving (hπ j)) (hb₁ j)
      have hm₁ := (h₁_i Ω' P' hJ π hπ hg₁ hg₁ hu₁ hu₁ hgu₁ hgu₁ hb₁₁ hb₁₁).1
      have hm₂ := (h₂_i Ω' P' hJ π hπ hg₁ hg₁ hu₁ hu₁ hgu₁ hgu₁ hb₂₁ hb₂₁).1
      exact (rvLpNorm_prod_le_add hp1 (hm₁.memLp p hp) (hm₂.memLp p hp)).trans
        (add_le_add (h₁_iv.2 Ω' P' hJ π hπ hg₁ hu₁ hgu₁ hb₁₁)
          (h₂_iv.2 Ω' P' hJ π hπ hg₁ hu₁ hgu₁ hb₂₁))

end Assumptions

/-! ### 5. Algorithm Choices and Cost Definitions -/

section AlgorithmChoices

/-- Number of multilevel levels `L = ⌊2 log₂(ε⁻¹) / β⌋`. -/
noncomputable def mlNumLevels (β ε : ℝ) : ℕ := Nat.floor (2 * Real.logb 2 ε⁻¹ / β)

/-- Definitional expansion of `mlNumLevels`. -/
theorem mlNumLevels_def (β ε : ℝ) : mlNumLevels β ε = Nat.floor (2 * Real.logb 2 ε⁻¹ / β) := rfl

/-- Upper bound `(mlNumLevels β ε : ℝ) ≤ 2 log₂(ε⁻¹) / β` for `β > 0` and `0 < ε ≤ 1`. -/
theorem mlNumLevels_cast_le {β ε : ℝ} (hβ : 0 < β) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (mlNumLevels β ε : ℝ) ≤ 2 * Real.logb 2 ε⁻¹ / β :=
  Nat.floor_le (div_nonneg (mul_nonneg zero_le_two
    (Real.logb_nonneg one_lt_two ((one_le_inv₀ hε0).mpr hε1))) hβ.le)

/-- Strict lower bound `2 log₂(ε⁻¹) / β < mlNumLevels β ε + 1`. -/
theorem lt_mlNumLevels_cast_add_one (β ε : ℝ) :
    2 * Real.logb 2 ε⁻¹ / β < (mlNumLevels β ε : ℝ) + 1 :=
  Nat.lt_floor_add_one _

/-- Approximation-error scaling bound at level `L = mlNumLevels β ε`: for `β > 0` and `0 < ε ≤ 1`,
`ε ≤ 2^(-β L / 2) ≤ 2^(β / 2) * ε`. -/
theorem two_rpow_neg_half_beta_mlNumLevels_bounds {β ε : ℝ} (hβ : 0 < β) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) :
    ε ≤ (2 : ℝ) ^ (-β * (mlNumLevels β ε : ℝ) / 2) ∧
      (2 : ℝ) ^ (-β * (mlNumLevels β ε : ℝ) / 2) ≤ (2 : ℝ) ^ (β / 2) * ε := by
  have h_le := mlNumLevels_cast_le hβ hε0 hε1
  have h_lt := lt_mlNumLevels_cast_add_one β ε
  have hlog_eq : (2 : ℝ) ^ (Real.logb 2 ε⁻¹) = ε⁻¹ :=
    Real.rpow_logb zero_lt_two (by norm_num) (inv_pos.mpr hε0)
  have h_eps_eq : ε = (2 : ℝ) ^ (-Real.logb 2 ε⁻¹) := by
    rw [Real.rpow_neg zero_le_two, hlog_eq, inv_inv]
  have h1 : -Real.logb 2 ε⁻¹ ≤ -β * (mlNumLevels β ε : ℝ) / 2 := by
    have hmul : β * (mlNumLevels β ε : ℝ) ≤ 2 * Real.logb 2 ε⁻¹ := by
      have := mul_le_mul_of_nonneg_left h_le hβ.le
      rwa [mul_div_cancel₀ _ hβ.ne'] at this
    linarith
  have h2 : -β * (mlNumLevels β ε : ℝ) / 2 ≤ β / 2 - Real.logb 2 ε⁻¹ := by
    have hmul : 2 * Real.logb 2 ε⁻¹ ≤ β * ((mlNumLevels β ε : ℝ) + 1) := by
      have := mul_le_mul_of_nonneg_left h_lt.le hβ.le
      rwa [mul_div_cancel₀ _ hβ.ne'] at this
    linarith
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [h_eps_eq]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two h1
  · calc (2 : ℝ) ^ (-β * (mlNumLevels β ε : ℝ) / 2)
        ≤ (2 : ℝ) ^ (β / 2 - Real.logb 2 ε⁻¹) := Real.rpow_le_rpow_of_exponent_le one_le_two h2
      _ = (2 : ℝ) ^ (β / 2) * (2 : ℝ) ^ (-Real.logb 2 ε⁻¹) := by
          rw [sub_eq_add_neg, Real.rpow_add zero_lt_two]
      _ = (2 : ℝ) ^ (β / 2) * ε := by rw [← h_eps_eq]

/-- Ideal real sample allocation `J_ℓ`. -/
noncomputable def mlSampleCountIdeal (β γ ε : ℝ) (ℓ : ℕ) : ℝ :=
  let L : ℕ := mlNumLevels β ε
  (2 : ℝ) ^ (-((β + 2 * γ) / 3) * (ℓ : ℝ)) *
    if γ < β then (2 : ℝ) ^ (β * (L : ℝ))
    else if β = γ then (L : ℝ) ^ 2 * (2 : ℝ) ^ (β * (L : ℝ))
    else (2 : ℝ) ^ (((β + 2 * γ) / 3) * (L : ℝ))

/-- Definitional expansion of `mlSampleCountIdeal`. -/
theorem mlSampleCountIdeal_def (β γ ε : ℝ) (ℓ : ℕ) :
    mlSampleCountIdeal β γ ε ℓ =
      let L : ℕ := mlNumLevels β ε
      (2 : ℝ) ^ (-((β + 2 * γ) / 3) * (ℓ : ℝ)) *
        if γ < β then (2 : ℝ) ^ (β * (L : ℝ))
        else if β = γ then (L : ℝ) ^ 2 * (2 : ℝ) ^ (β * (L : ℝ))
        else (2 : ℝ) ^ (((β + 2 * γ) / 3) * (L : ℝ)) := rfl

/-- `mlSampleCountIdeal` is always nonnegative. -/
theorem mlSampleCountIdeal_nonneg (β γ ε : ℝ) (ℓ : ℕ) : 0 ≤ mlSampleCountIdeal β γ ε ℓ := by
  rw [mlSampleCountIdeal_def]
  refine mul_nonneg (Real.rpow_nonneg zero_le_two _) ?_
  split_ifs
  · exact Real.rpow_nonneg zero_le_two _
  · exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg zero_le_two _)
  · exact Real.rpow_nonneg zero_le_two _

/-- Positivity of `mlSampleCountIdeal` when `γ ≠ β` or `0 < mlNumLevels β ε`.
-/
theorem mlSampleCountIdeal_pos {β γ ε : ℝ} (hL : γ ≠ β ∨ 0 < mlNumLevels β ε) (ℓ : ℕ) :
    0 < mlSampleCountIdeal β γ ε ℓ := by
  rw [mlSampleCountIdeal_def]
  refine mul_pos (Real.rpow_pos_of_pos zero_lt_two _) ?_
  split_ifs with h1 h2
  · exact Real.rpow_pos_of_pos zero_lt_two _
  · have hpos : 0 < mlNumLevels β ε := by
      rcases hL with hne | hpos
      · exact absurd h2.symm hne
      · exact hpos
    exact mul_pos (pow_pos (Nat.cast_pos.mpr hpos) 2) (Real.rpow_pos_of_pos zero_lt_two _)
  · exact Real.rpow_pos_of_pos zero_lt_two _

/-- Integer sample allocation `J_ℓ = max 1 ⌈cJ * mlSampleCountIdeal β γ ε ℓ⌉`. -/
noncomputable def mlSampleCount (cJ β γ ε : ℝ) (ℓ : ℕ) : ℕ :=
  max 1 (Nat.ceil (cJ * mlSampleCountIdeal β γ ε ℓ))

/-- Definitional expansion of `mlSampleCount`. -/
theorem mlSampleCount_def (cJ β γ ε : ℝ) (ℓ : ℕ) :
    mlSampleCount cJ β γ ε ℓ = max 1 (Nat.ceil (cJ * mlSampleCountIdeal β γ ε ℓ)) := rfl

/-- Every level sample count `mlSampleCount` is strictly positive. -/
theorem mlSampleCount_pos (cJ β γ ε : ℝ) (ℓ : ℕ) : 0 < mlSampleCount cJ β γ ε ℓ := by
  rw [mlSampleCount_def]
  exact Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

/-- Lower bound `cJ * mlSampleCountIdeal β γ ε ℓ ≤ mlSampleCount cJ β γ ε ℓ`. -/
theorem le_mlSampleCount (cJ β γ ε : ℝ) (ℓ : ℕ) :
    cJ * mlSampleCountIdeal β γ ε ℓ ≤ (mlSampleCount cJ β γ ε ℓ : ℝ) := by
  rw [mlSampleCount_def]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))

/-- Upper bound `mlSampleCount cJ β γ ε ℓ ≤ cJ * mlSampleCountIdeal β γ ε ℓ + 1` for `0 ≤ cJ`. -/
theorem mlSampleCount_le {cJ : ℝ} (hcJ : 0 ≤ cJ) (β γ ε : ℝ) (ℓ : ℕ) :
    (mlSampleCount cJ β γ ε ℓ : ℝ) ≤ cJ * mlSampleCountIdeal β γ ε ℓ + 1 := by
  rw [mlSampleCount_def, Nat.cast_max, Nat.cast_one]
  refine max_le ?_ (Nat.ceil_lt_add_one (mul_nonneg hcJ (mlSampleCountIdeal_nonneg β γ ε ℓ))).le
  exact le_add_of_nonneg_left (mul_nonneg hcJ (mlSampleCountIdeal_nonneg β γ ε ℓ))

/-- Total computational cost of the multilevel simulation algorithm over `N` steps. -/
def mlAlgorithmCost (cost : ℕ → ℝ) (N : ℕ) (L : ℕ) (J : ℕ → ℕ) : ℝ :=
  (N : ℝ) * ((J 0 : ℝ) * cost 0 + ∑ ℓ : Fin L, (J (ℓ.1 + 1) : ℝ) * (cost (ℓ.1 + 1) + cost ℓ.1))

/-- Definitional expansion of `mlAlgorithmCost`. -/
theorem mlAlgorithmCost_def (cost : ℕ → ℝ) (N : ℕ) (L : ℕ) (J : ℕ → ℕ) :
    mlAlgorithmCost cost N L J =
      (N : ℝ) *
        ((J 0 : ℝ) * cost 0 + ∑ ℓ : Fin L, (J (ℓ.1 + 1) : ℝ) * (cost (ℓ.1 + 1) + cost ℓ.1)) := rfl

/-- Nonnegativity of `mlAlgorithmCost` under nonnegative level costs. -/
theorem mlAlgorithmCost_nonneg {cost : ℕ → ℝ} {N L : ℕ} (J : ℕ → ℕ)
    (hcost : ∀ ℓ ≤ L, 0 ≤ cost ℓ) : 0 ≤ mlAlgorithmCost cost N L J := by
  rw [mlAlgorithmCost_def]
  refine mul_nonneg (Nat.cast_nonneg N) (add_nonneg ?_ ?_)
  · exact mul_nonneg (Nat.cast_nonneg _) (hcost 0 (Nat.zero_le L))
  · refine Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (Nat.cast_nonneg _) ?_
    exact add_nonneg (hcost (ℓ.1 + 1) (by omega)) (hcost ℓ.1 (by omega))

/-- Total computational cost of the single-level simulation algorithm over `N` steps. -/
def slAlgorithmCost (cost : ℕ → ℝ) (N L J : ℕ) : ℝ := (N : ℝ) * (J : ℝ) * cost L

/-- Definitional expansion of `slAlgorithmCost`. -/
theorem slAlgorithmCost_def (cost : ℕ → ℝ) (N L J : ℕ) :
    slAlgorithmCost cost N L J = (N : ℝ) * (J : ℝ) * cost L := rfl

/-- Nonnegativity of `slAlgorithmCost` when `0 ≤ cost L`. -/
theorem slAlgorithmCost_nonneg {cost : ℕ → ℝ} {N L J : ℕ} (hcost : 0 ≤ cost L) :
    0 ≤ slAlgorithmCost cost N L J := by
  rw [slAlgorithmCost_def]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg J)) hcost

end AlgorithmChoices

end Papers.arxiv_2405_10146
