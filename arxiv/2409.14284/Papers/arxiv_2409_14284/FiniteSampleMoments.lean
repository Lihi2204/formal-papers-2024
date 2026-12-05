module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Flood, Sayed Mostafa, "Survey Data
   Integration for Distribution Function Estimation", arXiv:2409.14284,
   https://arxiv.org/abs/2409.14284. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_14284.Defs

import PaperLib.Statistics.Nonparametric.EmpiricalCdf
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Uniform
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Finite-Sample Moments of the Residual-Based CDF Estimator

This module formalizes the conditional i.i.d. pseudo-residual assumption and the exact
finite-sample expectation, bias, and variance decomposition (Theorem 1 and off-parameter
counterexample) from Section 3.2 and the Appendix of Flood and Mostafa, *Survey Data Integration
for Distribution Function Estimation* (`arXiv:2409.14284`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_14284.HasCondIIDPseudoResiduals`,
  `Papers.arxiv_2409_14284.hasCondIIDPseudoResiduals_of_indepFun`,
  `Papers.arxiv_2409_14284.hasCondIIDPseudoResiduals_of_indepFun_const_shift`: conditional
  i.i.d. pseudo-residual structure given sample selections `(A, B)`.
* `Papers.arxiv_2409_14284.residualCdfVarComp1`,
  `Papers.arxiv_2409_14284.residualCdfVarComp2`,
  `Papers.arxiv_2409_14284.memLp_residualCdfEstAt`,
  `Papers.arxiv_2409_14284.integrable_residualCdfEstAt`,
  `Papers.arxiv_2409_14284.integrable_popCdf`: variance components and `L²`/integrability.
* `Papers.arxiv_2409_14284.integral_residualCdfEstAt_eq`,
  `Papers.arxiv_2409_14284.bias_residualCdfEstAt_eq`,
  `Papers.arxiv_2409_14284.bias_residualCdfEstAt_eq_zero`,
  `Papers.arxiv_2409_14284.variance_residualCdfEstAt_eq`,
  `Papers.arxiv_2409_14284.variance_residualCdfEstAt_eq_of_true_param`,
  `Papers.arxiv_2409_14284.exists_counterexample_theorem1_literal`: exact finite-sample
  expectation, bias, variance decomposition, true-parameter specialization, and off-parameter
  counterexample.

## Source correspondence

Source file: `manuscript.tex`.

* `\label{a3}`, `\label{theorem_1}`: `HasCondIIDPseudoResiduals`, `residualCdfVarComp1`,
  `residualCdfVarComp2`, `integral_residualCdfEstAt_eq`, `bias_residualCdfEstAt_eq`,
  `variance_residualCdfEstAt_eq`.

## Formalization Notes

In `arXiv:2409.14284` (`manuscript.tex`, 2025-10-30 revision),
Theorem 1 writes the bias and variance formulas
of `F̂_R(t; β*)` in terms of the true error distribution function `G` (the law of `ε`), whereas
the proof (lines 938--993) assumes the limiting pseudo-residuals
`ε*_j = (Y_j - m(X_j; β*)) / ν(X_j)` are i.i.d. with distribution `G*` (Assumption 5). When
`β* ≠ β` (e.g., under nonignorable selection), `G*` differs from `G`, and both the bias and
variance formulas hold with `G*` in place of `G`, as shown in `bias_residualCdfEstAt_eq`,
`variance_residualCdfEstAt_eq`, and `exists_counterexample_theorem1_literal`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2409_14284

/-! ### 1. Conditional i.i.d. Pseudo-Residuals and Variance Components -/

section PseudoResiduals

/-- Conditional i.i.d. pseudo-residual structure given sample realizations `(A, B)`: on every
positive-measure realization `(sA, sB)` of `(A, B)`, the pseudo-residuals
`j ↦ modelResidual (Y ω) X m ν j β_star` for `j ∈ sB` are mutually independent with common
conditional marginal law `μ_ε_star` under `μ[| {ω | A ω = sA ∧ B ω = sB}]`. -/
def HasCondIIDPseudoResiduals {Ω U : Type*} [MeasurableSpace Ω] {p q : ℕ}
    (μ : Measure Ω) (A B : Ω → Finset U) (Y : Ω → U → ℝ)
    (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ)
    (β_star : EuclideanSpace ℝ (Fin q)) (μ_ε_star : Measure ℝ) : Prop :=
  ∀ sA sB : Finset U, μ {ω | A ω = sA ∧ B ω = sB} ≠ 0 →
    ProbabilityTheory.iIndepFun
      (fun (j : sB) ω ↦ modelResidual (Y ω) X m ν j.1 β_star)
      (μ[| {ω | A ω = sA ∧ B ω = sB}]) ∧
    ∀ j : sB, ProbabilityTheory.HasLaw
      (fun ω ↦ modelResidual (Y ω) X m ν j.1 β_star) μ_ε_star
      (μ[| {ω | A ω = sA ∧ B ω = sB}])

/-- Definitional unfolding of `HasCondIIDPseudoResiduals`. -/
theorem hasCondIIDPseudoResiduals_def {Ω U : Type*} [MeasurableSpace Ω] {p q : ℕ}
    (μ : Measure Ω) (A B : Ω → Finset U) (Y : Ω → U → ℝ)
    (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ)
    (β_star : EuclideanSpace ℝ (Fin q)) (μ_ε_star : Measure ℝ) :
    HasCondIIDPseudoResiduals μ A B Y X m ν β_star μ_ε_star =
      (∀ sA sB : Finset U, μ {ω | A ω = sA ∧ B ω = sB} ≠ 0 →
        ProbabilityTheory.iIndepFun
          (fun (j : sB) ω ↦ modelResidual (Y ω) X m ν j.1 β_star)
          (μ[| {ω | A ω = sA ∧ B ω = sB}]) ∧
        ∀ j : sB, ProbabilityTheory.HasLaw
          (fun ω ↦ modelResidual (Y ω) X m ν j.1 β_star) μ_ε_star
          (μ[| {ω | A ω = sA ∧ B ω = sB}])) := rfl

/-- Characterization of `HasCondIIDPseudoResiduals`. -/
@[simp, grind =]
theorem hasCondIIDPseudoResiduals_iff {Ω U : Type*} [MeasurableSpace Ω] {p q : ℕ}
    {μ : Measure Ω} {A B : Ω → Finset U} {Y : Ω → U → ℝ}
    {X : U → EuclideanSpace ℝ (Fin p)}
    {m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ}
    {ν : EuclideanSpace ℝ (Fin p) → ℝ}
    {β_star : EuclideanSpace ℝ (Fin q)} {μ_ε_star : Measure ℝ} :
    HasCondIIDPseudoResiduals μ A B Y X m ν β_star μ_ε_star ↔
      ∀ sA sB : Finset U, μ {ω | A ω = sA ∧ B ω = sB} ≠ 0 →
        ProbabilityTheory.iIndepFun
          (fun (j : sB) ω ↦ modelResidual (Y ω) X m ν j.1 β_star)
          (μ[| {ω | A ω = sA ∧ B ω = sB}]) ∧
        ∀ j : sB, ProbabilityTheory.HasLaw
          (fun ω ↦ modelResidual (Y ω) X m ν j.1 β_star) μ_ε_star
          (μ[| {ω | A ω = sA ∧ B ω = sB}]) := Iff.rfl

private lemma measurableSet_finset_eq {α U : Type*} [MeasurableSpace α] [Finite U]
    {C : α → Finset U} (hC : ∀ u : U, MeasurableSet {a | u ∈ C a}) (s : Finset U) :
    MeasurableSet {a | C a = s} := by
  classical
  let _ := Fintype.ofFinite U
  have hC_eq : {a | C a = s} =
      (⋂ u ∈ s, {a | u ∈ C a}) ∩ (⋂ u ∈ (Finset.univ \ s), {a | u ∈ C a}ᶜ) := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_sdiff,
      Finset.mem_univ, true_and, Set.mem_compl_iff]
    exact ⟨fun h ↦ h ▸ ⟨fun _ h ↦ h, fun _ h ↦ h⟩,
      fun ⟨h1, h2⟩ ↦ Finset.ext fun u ↦ ⟨fun hu ↦ by_contra fun hus ↦ h2 u hus hu, h1 u⟩⟩
  rw [hC_eq]
  exact (MeasurableSet.biInter s.countable_toSet fun u _ ↦ hC u).inter
    (MeasurableSet.biInter (Finset.univ \ s).countable_toSet fun u _ ↦ (hC u).compl)

/-- Under the superpopulation model `Y ω u = m (X u) β + ν (X u) * ε ω u` with i.i.d. errors
`ε` independent of `(A, B)`, if the model discrepancy `(m (X u) β - m (X u) β_star) / ν (X u)` is
constant equal to `c`, then the pseudo-residuals at `β_star` satisfy `HasCondIIDPseudoResiduals`
with shifted error law `μ_ε.map (c + ·)`. -/
theorem hasCondIIDPseudoResiduals_of_indepFun_const_shift {Ω U : Type*} [MeasurableSpace Ω]
    [Finite U] {p q : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] {μ_ε : Measure ℝ}
    {A B : Ω → Finset U} {Y ε : Ω → U → ℝ} (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β β_star : EuclideanSpace ℝ (Fin q)) (c : ℝ)
    (hIndepAB : ProbabilityTheory.IndepFun (fun ω ↦ (A ω, B ω)) ε μ)
    (hIndepε : ProbabilityTheory.iIndepFun (fun u ω ↦ ε ω u) μ)
    (hLaw : ∀ u, ProbabilityTheory.HasLaw (fun ω ↦ ε ω u) μ_ε μ)
    (hν : ∀ u, 0 < ν (X u)) (hY : ∀ ω u, Y ω u = m (X u) β + ν (X u) * ε ω u)
    (hshift : ∀ u, (m (X u) β - m (X u) β_star) / ν (X u) = c) :
    HasCondIIDPseudoResiduals μ A B Y X m ν β_star (μ_ε.map (c + ·)) := by
  classical
  let _ := Fintype.ofFinite U
  have hε_aem : AEMeasurable ε μ := AEMeasurable.of_eval fun u ↦ (hLaw u).aemeasurable
  let ε' : Ω → U → ℝ := hε_aem.mk ε
  have hε'_meas : Measurable ε' := hε_aem.measurable_mk
  have hεu_ae : ∀ u, (fun ω ↦ ε ω u) =ᵐ[μ] (fun ω ↦ ε' ω u) := fun u ↦
    hε_aem.ae_eq_mk.mono fun ω hω ↦ congrFun hω u
  have hIndepAB' := hIndepAB.congr EventuallyEq.rfl hε_aem.ae_eq_mk
  have hIndepε' := hIndepε.congr hεu_ae
  have hres_eq : ∀ ω u, modelResidual (Y ω) X m ν u β_star = c + ε ω u := fun ω u ↦ by
    rw [modelResidual_apply, hY ω u, show m (X u) β + ν (X u) * ε ω u - m (X u) β_star =
      (m (X u) β - m (X u) β_star) + ν (X u) * ε ω u by ring, add_div, hshift u,
      mul_div_cancel_left₀ _ (hν u).ne']
  rw [hasCondIIDPseudoResiduals_iff]
  intro sA sB hS0
  let S : Set Ω := {ω | A ω = sA ∧ B ω = sB}
  let μS : Measure Ω := μ[| S]
  have hS_pre : S = (fun ω ↦ (A ω, B ω)) ⁻¹' ({sA} ×ˢ {sB}) := by ext ω; simp [S]
  have hS_cod : MeasurableSet (({sA} : Set (Finset U)) ×ˢ ({sB} : Set (Finset U))) :=
    (measurableSet_finset_eq (fun u ↦ measurableSet_mem_finset u) sA).prod
      (measurableSet_finset_eq (fun u ↦ measurableSet_mem_finset u) sB)
  have hcond_eq : ∀ {E : Set (U → ℝ)}, MeasurableSet E → μS (ε' ⁻¹' E) = μ (ε' ⁻¹' E) := by
    intro E hE
    rw [ProbabilityTheory.cond_apply' (hε'_meas hE), hS_pre,
      hIndepAB'.measure_inter_preimage_eq_mul _ _ hS_cod hE, ← hS_pre, ← mul_assoc,
      ENNReal.inv_mul_cancel hS0 (measure_ne_top μ S), one_mul]
  have hεu_aeS : ∀ u, (fun ω ↦ ε ω u) =ᵐ[μS] (fun ω ↦ ε' ω u) := fun u ↦
    ProbabilityTheory.cond_absolutelyContinuous (hεu_ae u)
  have hLawεS : ∀ u, ProbabilityTheory.HasLaw (fun ω ↦ ε ω u) μ_ε μS := fun u ↦
    ({ aemeasurable := ((measurable_pi_apply u).comp hε'_meas).aemeasurable
       map_eq := by
         have hm : Measurable (fun ω ↦ ε' ω u) := (measurable_pi_apply u).comp hε'_meas
         ext t ht
         have hpre : (fun ω ↦ ε' ω u) ⁻¹' t = ε' ⁻¹' ((fun e : U → ℝ ↦ e u) ⁻¹' t) := rfl
         rw [Measure.map_apply hm ht, hpre, hcond_eq (measurable_pi_apply u ht), ← hpre,
           ← Measure.map_apply hm ht, ← Measure.map_congr (hεu_ae u), (hLaw u).map_eq] }
      : ProbabilityTheory.HasLaw (fun ω ↦ ε' ω u) μ_ε μS).congr (hεu_aeS u)
  have hiIndepεS : ProbabilityTheory.iIndepFun (fun (j : sB) ω ↦ ε ω j.1) μS := by
    refine (ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
      fun T sets hs ↦ ?_).congr fun j ↦ (hεu_aeS j.1).symm
    let E : Set (U → ℝ) := ⋂ j ∈ T, (fun e : U → ℝ ↦ e j.1) ⁻¹' sets j
    have hE : MeasurableSet E :=
      MeasurableSet.biInter T.countable_toSet fun j hj ↦ measurable_pi_apply j.1 (hs j hj)
    have hpre : (⋂ j ∈ T, (fun ω ↦ ε' ω j.1) ⁻¹' sets j) = ε' ⁻¹' E := by ext ω; simp [E]
    have hprej (j : sB) :
        (fun ω ↦ ε' ω j.1) ⁻¹' sets j = ε' ⁻¹' ((fun e : U → ℝ ↦ e j.1) ⁻¹' sets j) := rfl
    rw [hpre, hcond_eq hE, ← hpre, Finset.prod_congr rfl fun j hj ↦ by
      rw [hprej j, hcond_eq (measurable_pi_apply j.1 (hs j hj))]]
    exact (hIndepε'.precomp Subtype.coe_injective).measure_inter_preimage_eq_mul T hs
  refine ⟨?_, fun j ↦ ?_⟩
  · simp_rw [hres_eq]
    exact hiIndepεS.comp (fun (_ : sB) (x : ℝ) ↦ c + x)
      fun _ ↦ (continuous_const.add continuous_id).measurable
  · simp_rw [hres_eq]
    exact (⟨(continuous_const.add continuous_id).measurable.aemeasurable, rfl⟩
      : ProbabilityTheory.HasLaw (fun x : ℝ ↦ c + x) (μ_ε.map (c + ·)) μ_ε).fun_comp (hLawεS j.1)

/-- Specialization of `hasCondIIDPseudoResiduals_of_indepFun_const_shift` to the true parameter
`β_star = β`, where `c = 0` and the shifted error law reduces to `μ_ε`. -/
theorem hasCondIIDPseudoResiduals_of_indepFun {Ω U : Type*} [MeasurableSpace Ω] [Finite U]
    {p q : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] {μ_ε : Measure ℝ}
    {A B : Ω → Finset U} {Y ε : Ω → U → ℝ} (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β : EuclideanSpace ℝ (Fin q))
    (hIndepAB : ProbabilityTheory.IndepFun (fun ω ↦ (A ω, B ω)) ε μ)
    (hIndepε : ProbabilityTheory.iIndepFun (fun u ω ↦ ε ω u) μ)
    (hLaw : ∀ u, ProbabilityTheory.HasLaw (fun ω ↦ ε ω u) μ_ε μ)
    (hν : ∀ u, 0 < ν (X u)) (hY : ∀ ω u, Y ω u = m (X u) β + ν (X u) * ε ω u) :
    HasCondIIDPseudoResiduals μ A B Y X m ν β μ_ε := by
  have hshift := hasCondIIDPseudoResiduals_of_indepFun_const_shift X m ν β β 0 hIndepAB hIndepε
    hLaw hν hY (fun u ↦ by simp)
  simpa only [zero_add, Measure.map_id'] using hshift

/-- First variance component
`V_1(G_star; β_star) = N⁻² * ∑ u, ∑ v, (π_{u,v} / (π_u * π_v) - 1) * G*(R_u) * G*(R_v)`. -/
noncomputable def residualCdfVarComp1 {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] {p q : ℕ}
    (μ : Measure Ω) (A : Ω → Finset U) (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (G_star : ℝ → ℝ)
    (β_star : EuclideanSpace ℝ (Fin q)) (t : ℝ) : ℝ :=
  ((Fintype.card U : ℝ) ^ 2)⁻¹ * ∑ u : U, ∑ v : U,
    (jointInclusionProb μ A u v /
        (ProbabilityTheory.inclusionProb μ A u * ProbabilityTheory.inclusionProb μ A v) - 1) *
      G_star (stdThreshold X m ν u t β_star) * G_star (stdThreshold X m ν v t β_star)

/-- Function-level unfolding of `residualCdfVarComp1`. -/
theorem residualCdfVarComp1_def {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] {p q : ℕ}
    (μ : Measure Ω) (A : Ω → Finset U) (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (G_star : ℝ → ℝ) (β_star : EuclideanSpace ℝ (Fin q)) :
    residualCdfVarComp1 μ A X m ν G_star β_star = fun t ↦ ((Fintype.card U : ℝ) ^ 2)⁻¹ *
      ∑ u : U, ∑ v : U, (jointInclusionProb μ A u v /
        (ProbabilityTheory.inclusionProb μ A u * ProbabilityTheory.inclusionProb μ A v) - 1) *
        G_star (stdThreshold X m ν u t β_star) * G_star (stdThreshold X m ν v t β_star) := rfl

/-- Pointwise evaluation of `residualCdfVarComp1`. -/
@[simp, grind =] theorem residualCdfVarComp1_apply {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    {p q : ℕ} (μ : Measure Ω) (A : Ω → Finset U) (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (G_star : ℝ → ℝ)
    (β_star : EuclideanSpace ℝ (Fin q)) (t : ℝ) :
    residualCdfVarComp1 μ A X m ν G_star β_star t = ((Fintype.card U : ℝ) ^ 2)⁻¹ *
      ∑ u : U, ∑ v : U, (jointInclusionProb μ A u v /
        (ProbabilityTheory.inclusionProb μ A u * ProbabilityTheory.inclusionProb μ A v) - 1) *
        G_star (stdThreshold X m ν u t β_star) * G_star (stdThreshold X m ν v t β_star) := rfl

/-- Second variance component
`V_2(G*; β*) = (n_B * N²)⁻¹ * ∑ u, ∑ v, (π_{u,v} / (π_u * π_v)) *`
`(G*(min R_u R_v) - G*(R_u) G*(R_v))`. -/
noncomputable def residualCdfVarComp2 {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] {p q : ℕ}
    (μ : Measure Ω) (A : Ω → Finset U) (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (nB : ℕ) (G_star : ℝ → ℝ)
    (β_star : EuclideanSpace ℝ (Fin q)) (t : ℝ) : ℝ :=
  ((nB : ℝ) * (Fintype.card U : ℝ) ^ 2)⁻¹ * ∑ u : U, ∑ v : U,
    (jointInclusionProb μ A u v /
      (ProbabilityTheory.inclusionProb μ A u * ProbabilityTheory.inclusionProb μ A v)) *
      (G_star (min (stdThreshold X m ν u t β_star) (stdThreshold X m ν v t β_star)) -
        G_star (stdThreshold X m ν u t β_star) * G_star (stdThreshold X m ν v t β_star))

/-- Function-level unfolding of `residualCdfVarComp2`. -/
theorem residualCdfVarComp2_def {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] {p q : ℕ}
    (μ : Measure Ω) (A : Ω → Finset U) (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (nB : ℕ) (G_star : ℝ → ℝ)
    (β_star : EuclideanSpace ℝ (Fin q)) :
    residualCdfVarComp2 μ A X m ν nB G_star β_star = fun t ↦
      ((nB : ℝ) * (Fintype.card U : ℝ) ^ 2)⁻¹ * ∑ u : U, ∑ v : U, (jointInclusionProb μ A u v /
        (ProbabilityTheory.inclusionProb μ A u * ProbabilityTheory.inclusionProb μ A v)) *
        (G_star (min (stdThreshold X m ν u t β_star) (stdThreshold X m ν v t β_star)) -
          G_star (stdThreshold X m ν u t β_star) * G_star (stdThreshold X m ν v t β_star)) := rfl

/-- Pointwise evaluation of `residualCdfVarComp2`. -/
@[simp, grind =] theorem residualCdfVarComp2_apply {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    {p q : ℕ} (μ : Measure Ω) (A : Ω → Finset U) (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (nB : ℕ) (G_star : ℝ → ℝ)
    (β_star : EuclideanSpace ℝ (Fin q)) (t : ℝ) :
    residualCdfVarComp2 μ A X m ν nB G_star β_star t =
      ((nB : ℝ) * (Fintype.card U : ℝ) ^ 2)⁻¹ * ∑ u : U, ∑ v : U, (jointInclusionProb μ A u v /
        (ProbabilityTheory.inclusionProb μ A u * ProbabilityTheory.inclusionProb μ A v)) *
        (G_star (min (stdThreshold X m ν u t β_star) (stdThreshold X m ν v t β_star)) -
          G_star (stdThreshold X m ν u t β_star) * G_star (stdThreshold X m ν v t β_star)) := rfl

end PseudoResiduals

/-! ### 2. Measurability, Partition Helpers, and Exact Finite-Sample Moments (Theorem 1) -/

section Theorem1

/-- Rewrites a dependent sum over a sample `A ω` as a full-population indicator sum. -/
theorem sum_sample_eq_sum_indicator_dep {Ω U : Type*} [Fintype U]
    (A : Ω → Finset U) (f : Ω → U → ℝ) (ω : Ω) :
    ∑ i ∈ A ω, f ω i = ∑ u : U, {ω' | u ∈ A ω'}.indicator (fun ω' ↦ f ω' u) ω := by
  classical
  have hA : A ω = Finset.univ.filter (fun u : U ↦ u ∈ A ω) := by ext u; simp
  conv_lhs => rw [hA, Finset.sum_filter]
  exact Finset.sum_congr rfl fun u _ ↦ by by_cases hu : u ∈ A ω <;> simp [hu]

/-- Rewrites a dependent double sum over `A ω × A ω` as a double population indicator sum. -/
theorem double_sum_sample_eq_sum_indicator_dep {Ω U : Type*} [Fintype U]
    (A : Ω → Finset U) (g : Ω → U → U → ℝ) (ω : Ω) :
    ∑ h ∈ A ω, ∑ i ∈ A ω, g ω h i =
      ∑ u : U, ∑ v : U, {ω' | u ∈ A ω' ∧ v ∈ A ω'}.indicator (fun ω' ↦ g ω' u v) ω := by
  classical
  rw [sum_sample_eq_sum_indicator_dep A (fun ω' h ↦ ∑ i ∈ A ω', g ω' h i) ω]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : u ∈ A ω
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hu, ↓reduceIte,
      sum_sample_eq_sum_indicator_dep A (fun ω' i ↦ g ω' u i) ω, true_and]
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hu, ↓reduceIte, false_and,
      Finset.sum_const_zero]

/-- Measurability of the real-valued sample cardinality `ω ↦ (#(B ω) : ℝ)`. -/
theorem measurable_finset_card_real {Ω U : Type*} [MeasurableSpace Ω] [Finite U]
    {B : Ω → Finset U} (hB_meas : ∀ u : U, MeasurableSet {ω | u ∈ B ω}) :
    Measurable fun ω ↦ (#(B ω) : ℝ) := by
  let _ := Fintype.ofFinite U
  have hcard : ∀ ω, (#(B ω) : ℝ) = ∑ u : U, {ω' | u ∈ B ω'}.indicator (fun _ ↦ (1 : ℝ)) ω :=
    fun ω ↦ by rw [← sum_sample_eq_sum_indicator B (fun _ ↦ (1 : ℝ)) ω]; simp
  simp_rw [hcard]
  exact Finset.measurable_sum Finset.univ fun u _ ↦ measurable_const.indicator (hB_meas u)

/-- Measurability of `ω ↦ empResidualCdf (B ω) (Y ω) X m ν β r` for fixed threshold `r`. -/
theorem measurable_empResidualCdf_comp {Ω U : Type*} [MeasurableSpace Ω] [Finite U]
    {p q : ℕ} {B : Ω → Finset U} {Y : Ω → U → ℝ} (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β : EuclideanSpace ℝ (Fin q)) (r : ℝ)
    (hB_meas : ∀ u : U, MeasurableSet {ω | u ∈ B ω})
    (hY_meas : ∀ u : U, Measurable fun ω ↦ Y ω u) :
    Measurable fun ω ↦ empResidualCdf (B ω) (Y ω) X m ν β r := by
  let _ := Fintype.ofFinite U
  simp_rw [empResidualCdf_apply]
  refine (measurable_finset_card_real hB_meas).inv.mul ?_
  have hsum : ∀ ω, (∑ j ∈ B ω, if modelResidual (Y ω) X m ν j β ≤ r then (1 : ℝ) else 0) =
      ∑ u : U, {ω' | u ∈ B ω'}.indicator
        (fun ω' ↦ if modelResidual (Y ω') X m ν u β ≤ r then (1 : ℝ) else 0) ω :=
    fun ω ↦ sum_sample_eq_sum_indicator_dep B
      (fun ω' u ↦ if modelResidual (Y ω') X m ν u β ≤ r then (1 : ℝ) else 0) ω
  simp_rw [hsum]
  refine Finset.measurable_sum Finset.univ fun u _ ↦ Measurable.indicator ?_ (hB_meas u)
  have hres : Measurable fun ω ↦ modelResidual (Y ω) X m ν u β := by
    simp_rw [modelResidual_apply]; exact ((hY_meas u).sub measurable_const).div_const _
  have hind : (fun ω ↦ if modelResidual (Y ω) X m ν u β ≤ r then (1 : ℝ) else 0) =
      fun ω ↦ (Set.Iic r).indicator (fun _ ↦ (1 : ℝ)) (modelResidual (Y ω) X m ν u β) := by
    ext ω; simp only [Set.indicator_apply, Set.mem_Iic]
  rw [hind]; exact (measurable_const.indicator measurableSet_Iic).comp hres

private lemma measurable_residualCdfEstAt {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] {p q : ℕ}
    (μ : Measure Ω) (A B : Ω → Finset U) (Y : Ω → U → ℝ) (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β : EuclideanSpace ℝ (Fin q)) (t : ℝ)
    (hA_meas : ∀ u : U, MeasurableSet {ω | u ∈ A ω})
    (hB_meas : ∀ u : U, MeasurableSet {ω | u ∈ B ω})
    (hY_meas : ∀ u : U, Measurable fun ω ↦ Y ω u) :
    Measurable fun ω ↦ residualCdfEstAt μ A B Y X m ν β t ω := by
  simp_rw [residualCdfEstAt_apply]
  refine measurable_const.mul ?_
  have hsum : ∀ ω, (∑ i ∈ A ω, (ProbabilityTheory.inclusionProb μ A i)⁻¹ *
        empResidualCdf (B ω) (Y ω) X m ν β (stdThreshold X m ν i t β)) =
      ∑ u : U, {ω' | u ∈ A ω'}.indicator (fun ω' ↦ (ProbabilityTheory.inclusionProb μ A u)⁻¹ *
        empResidualCdf (B ω') (Y ω') X m ν β (stdThreshold X m ν u t β)) ω :=
    fun ω ↦ sum_sample_eq_sum_indicator_dep A (fun ω' u ↦
      (ProbabilityTheory.inclusionProb μ A u)⁻¹ *
        empResidualCdf (B ω') (Y ω') X m ν β (stdThreshold X m ν u t β)) ω
  simp_rw [hsum]
  exact Finset.measurable_sum Finset.univ fun u _ ↦
    (measurable_const.mul (measurable_empResidualCdf_comp X m ν β _ hB_meas hY_meas)).indicator
      (hA_meas u)

private lemma memLp_residualCdfEstAt_cond {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    {p q : ℕ} (μ : Measure Ω) {ν_meas : Measure Ω} [IsFiniteMeasure ν_meas]
    (A B : Ω → Finset U) (Y : Ω → U → ℝ) (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β : EuclideanSpace ℝ (Fin q)) (t : ℝ)
    (hA_meas : ∀ u : U, MeasurableSet {ω | u ∈ A ω})
    (hB_meas : ∀ u : U, MeasurableSet {ω | u ∈ B ω})
    (hY_meas : ∀ u : U, Measurable fun ω ↦ Y ω u) :
    MemLp (fun ω ↦ residualCdfEstAt μ A B Y X m ν β t ω) 2 ν_meas := by
  refine MemLp.of_bound
    (measurable_residualCdfEstAt μ A B Y X m ν β t hA_meas hB_meas hY_meas).aestronglyMeasurable
    ((Fintype.card U : ℝ)⁻¹ * ∑ u : U, (ProbabilityTheory.inclusionProb μ A u)⁻¹)
    (ae_of_all _ fun ω ↦ ?_)
  have hnonneg : 0 ≤ residualCdfEstAt μ A B Y X m ν β t ω := by
    rw [residualCdfEstAt_apply]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun u _ ↦
      mul_nonneg (inv_nonneg.mpr (ProbabilityTheory.inclusionProb_nonneg μ A u))
        (empResidualCdf_nonneg (B ω) (Y ω) X m ν β _))
  rw [Real.norm_of_nonneg hnonneg, residualCdfEstAt_apply]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  calc ∑ i ∈ A ω, (ProbabilityTheory.inclusionProb μ A i)⁻¹ *
        empResidualCdf (B ω) (Y ω) X m ν β (stdThreshold X m ν i t β)
      ≤ ∑ i ∈ A ω, (ProbabilityTheory.inclusionProb μ A i)⁻¹ :=
        Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right
          (inv_nonneg.mpr (ProbabilityTheory.inclusionProb_nonneg μ A i))
          (empResidualCdf_le_one (B ω) (Y ω) X m ν β _)
    _ ≤ ∑ u : U, (ProbabilityTheory.inclusionProb μ A u)⁻¹ :=
        Finset.sum_le_univ_sum_of_nonneg fun u ↦
          inv_nonneg.mpr (ProbabilityTheory.inclusionProb_nonneg μ A u)

/-- On any finite measure space, `ω ↦ residualCdfEstAt μ A B Y X m ν β t ω` belongs to `L²(μ)`. -/
theorem memLp_residualCdfEstAt {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] {p q : ℕ}
    {μ : Measure Ω} [IsFiniteMeasure μ] (A B : Ω → Finset U) (Y : Ω → U → ℝ)
    (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β : EuclideanSpace ℝ (Fin q)) (t : ℝ)
    (hA_meas : ∀ u : U, MeasurableSet {ω | u ∈ A ω})
    (hB_meas : ∀ u : U, MeasurableSet {ω | u ∈ B ω})
    (hY_meas : ∀ u : U, Measurable fun ω ↦ Y ω u) :
    MemLp (fun ω ↦ residualCdfEstAt μ A B Y X m ν β t ω) 2 μ :=
  memLp_residualCdfEstAt_cond μ A B Y X m ν β t hA_meas hB_meas hY_meas

/-- On any finite measure space, `ω ↦ residualCdfEstAt μ A B Y X m ν β t ω` is integrable. -/
theorem integrable_residualCdfEstAt {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] {p q : ℕ}
    {μ : Measure Ω} [IsFiniteMeasure μ] (A B : Ω → Finset U) (Y : Ω → U → ℝ)
    (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β : EuclideanSpace ℝ (Fin q)) (t : ℝ)
    (hA_meas : ∀ u : U, MeasurableSet {ω | u ∈ A ω})
    (hB_meas : ∀ u : U, MeasurableSet {ω | u ∈ B ω})
    (hY_meas : ∀ u : U, Measurable fun ω ↦ Y ω u) :
    Integrable (fun ω ↦ residualCdfEstAt μ A B Y X m ν β t ω) μ :=
  (memLp_residualCdfEstAt A B Y X m ν β t hA_meas hB_meas hY_meas).integrable one_le_two

/-- On any finite measure space, `ω ↦ popCdf (Y ω) t` is integrable whenever each `Y · u` is
measurable. -/
theorem integrable_popCdf {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    {μ : Measure Ω} [IsFiniteMeasure μ] (Y : Ω → U → ℝ) (t : ℝ)
    (hY_meas : ∀ u : U, Measurable fun ω ↦ Y ω u) :
    Integrable (fun ω ↦ popCdf (Y ω) t) μ := by
  have hmeas : Measurable fun ω ↦ popCdf (Y ω) t := by
    simp_rw [popCdf_apply]
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun u _ ↦ ?_)
    have hind : (fun ω ↦ if Y ω u ≤ t then (1 : ℝ) else 0) =
        fun ω ↦ (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (Y ω u) := by
      ext ω; by_cases h : Y ω u ≤ t <;> simp [h]
    rw [hind]; exact (measurable_const.indicator measurableSet_Iic).comp (hY_meas u)
  refine (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (popCdf_nonneg (Y ω) t)]; exact popCdf_le_one (Y ω) t

private def eventAB {Ω U : Type*} (A B : Ω → Finset U) (sA sB : Finset U) : Set Ω :=
  {ω | A ω = sA ∧ B ω = sB}

private lemma measurableSet_eventAB {Ω U : Type*} [MeasurableSpace Ω] [Finite U]
    {A B : Ω → Finset U} (hA_meas : ∀ u : U, MeasurableSet {ω | u ∈ A ω})
    (hB_meas : ∀ u : U, MeasurableSet {ω | u ∈ B ω}) (sA sB : Finset U) :
    MeasurableSet (eventAB A B sA sB) :=
  (measurableSet_finset_eq hA_meas sA).inter (measurableSet_finset_eq hB_meas sB)

private lemma integral_eq_sum_cond_eventAB {Ω U : Type*} [MeasurableSpace Ω] [Finite U]
    {μ : Measure Ω} [IsFiniteMeasure μ] {A B : Ω → Finset U}
    (hA_meas : ∀ u : U, MeasurableSet {ω | u ∈ A ω})
    (hB_meas : ∀ u : U, MeasurableSet {ω | u ∈ B ω})
    {f : Ω → ℝ} (hf : Integrable f μ) :
    ∫ ω, f ω ∂μ =
      let _ := Fintype.ofFinite U
      ∑ sA : Finset U, ∑ sB : Finset U,
        μ.real (eventAB A B sA sB) * ∫ ω, f ω ∂(μ[| eventAB A B sA sB]) := by
  classical
  let _ := Fintype.ofFinite U
  have hsum_pt : ∀ ω, f ω =
      ∑ sA : Finset U, ∑ sB : Finset U, (eventAB A B sA sB).indicator f ω := by
    intro ω; symm
    rw [Finset.sum_eq_single (A ω)]
    · rw [Finset.sum_eq_single (B ω)]
      · exact Set.indicator_of_mem (show ω ∈ eventAB A B (A ω) (B ω) from ⟨rfl, rfl⟩) f
      · intro sB _ hne
        exact Set.indicator_of_notMem (fun (h : ω ∈ eventAB A B (A ω) sB) ↦ hne h.2.symm) f
      · simp
    · intro sA _ hne
      exact Finset.sum_eq_zero fun sB _ ↦
        Set.indicator_of_notMem (fun (h : ω ∈ eventAB A B sA sB) ↦ hne h.1.symm) f
    · simp
  conv_lhs => rw [show f = fun ω ↦ ∑ sA : Finset U, ∑ sB : Finset U,
    (eventAB A B sA sB).indicator f ω from funext hsum_pt]
  rw [integral_finsetSum Finset.univ fun sA _ ↦ integrable_finsetSum Finset.univ fun sB _ ↦
    hf.indicator (measurableSet_eventAB hA_meas hB_meas sA sB)]
  refine Finset.sum_congr rfl fun sA _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun sB _ ↦
    hf.indicator (measurableSet_eventAB hA_meas hB_meas sA sB)]
  refine Finset.sum_congr rfl fun sB _ ↦ ?_
  rw [integral_indicator (measurableSet_eventAB hA_meas hB_meas sA sB)]
  by_cases h0 : μ (eventAB A B sA sB) = 0
  · simp [Measure.restrict_eq_zero.mpr h0, Measure.real, h0]
  · rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
      Measure.real_def, ← mul_assoc,
      mul_inv_cancel₀ (ENNReal.toReal_pos h0 (measure_ne_top _ _)).ne', one_mul]

private lemma integral_eq_of_cond_eventAB_eq {Ω U : Type*} [MeasurableSpace Ω] [Finite U]
    {μ : Measure Ω} [IsFiniteMeasure μ] {A B : Ω → Finset U}
    (hA_meas : ∀ u : U, MeasurableSet {ω | u ∈ A ω})
    (hB_meas : ∀ u : U, MeasurableSet {ω | u ∈ B ω})
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hcond : ∀ sA sB : Finset U, μ (eventAB A B sA sB) ≠ 0 →
      ∫ ω, f ω ∂(μ[| eventAB A B sA sB]) = ∫ ω, g ω ∂(μ[| eventAB A B sA sB])) :
    ∫ ω, f ω ∂μ = ∫ ω, g ω ∂μ := by
  rw [integral_eq_sum_cond_eventAB hA_meas hB_meas hf,
    integral_eq_sum_cond_eventAB hA_meas hB_meas hg]
  refine Finset.sum_congr rfl fun sA _ ↦ Finset.sum_congr rfl fun sB _ ↦ ?_
  by_cases hS0 : μ (eventAB A B sA sB) = 0
  · simp [Measure.real, hS0]
  · rw [hcond sA sB hS0]

private lemma card_eq_of_eventAB_ne_zero {Ω U : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A B : Ω → Finset U} {nB : ℕ} (hcardB : ∀ ω, #(B ω) = nB) {sA sB : Finset U}
    (hS0 : μ (eventAB A B sA sB) ≠ 0) : #sB = nB := by
  have hne : (eventAB A B sA sB).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measure_empty] at hS0
    exact hS0 rfl
  rcases hne with ⟨ω₀, _, hB₀⟩
  rw [← hB₀, hcardB ω₀]

private lemma empResidualCdf_eq_empiricalCdfOfFintype {U : Type*} {p q : ℕ} {sB : Finset U}
    (hsB : sB.Nonempty) (y : U → ℝ) (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β : EuclideanSpace ℝ (Fin q)) (r : ℝ) :
    let _ : Nonempty sB := hsB.coe_sort
    empResidualCdf sB y X m ν β r =
      ProbabilityTheory.empiricalCdfOfFintype (fun j : sB ↦ modelResidual y X m ν j.1 β) r := by
  intro _
  rw [empResidualCdf_apply, ProbabilityTheory.empiricalCdfOfFintype_apply, Fintype.card_coe,
    ← Finset.sum_coe_sort sB]
  simp only [Set.indicator_apply, Set.mem_Iic, Pi.one_apply]

private lemma memLp_empResidualCdf_cond {Ω U : Type*} [MeasurableSpace Ω] [Finite U]
    {p q : ℕ} {μ : Measure Ω} {A B : Ω → Finset U} {Y : Ω → U → ℝ}
    (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β_star : EuclideanSpace ℝ (Fin q))
    {sA sB : Finset U} (hB_meas : ∀ u : U, MeasurableSet {ω | u ∈ B ω})
    (hY_meas : ∀ u : U, Measurable fun ω ↦ Y ω u) (r : ℝ) :
    MemLp (fun ω ↦ empResidualCdf (B ω) (Y ω) X m ν β_star r) 2
      (μ[| eventAB A B sA sB]) := by
  refine MemLp.of_bound
    (measurable_empResidualCdf_comp X m ν β_star r hB_meas hY_meas).aestronglyMeasurable
    1 (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (empResidualCdf_nonneg _ _ _ _ _ _ _)]
  exact empResidualCdf_le_one _ _ _ _ _ _ _

private lemma integrable_empResidualCdf_cond {Ω U : Type*} [MeasurableSpace Ω] [Finite U]
    {p q : ℕ} {μ : Measure Ω} {A B : Ω → Finset U} {Y : Ω → U → ℝ}
    (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β_star : EuclideanSpace ℝ (Fin q))
    {sA sB : Finset U} (hB_meas : ∀ u : U, MeasurableSet {ω | u ∈ B ω})
    (hY_meas : ∀ u : U, Measurable fun ω ↦ Y ω u) (r : ℝ) :
    Integrable (fun ω ↦ empResidualCdf (B ω) (Y ω) X m ν β_star r)
      (μ[| eventAB A B sA sB]) :=
  (memLp_empResidualCdf_cond (μ := μ) X m ν β_star hB_meas hY_meas r (A := A) (sA := sA)
    (sB := sB)).integrable one_le_two

private lemma integrable_empResidualCdf_mul_cond {Ω U : Type*} [MeasurableSpace Ω] [Finite U]
    {p q : ℕ} {μ : Measure Ω} {A B : Ω → Finset U} {Y : Ω → U → ℝ}
    (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β_star : EuclideanSpace ℝ (Fin q))
    {sA sB : Finset U} (hB_meas : ∀ u : U, MeasurableSet {ω | u ∈ B ω})
    (hY_meas : ∀ u : U, Measurable fun ω ↦ Y ω u) (r₁ r₂ : ℝ) :
    Integrable (fun ω ↦ empResidualCdf (B ω) (Y ω) X m ν β_star r₁ *
        empResidualCdf (B ω) (Y ω) X m ν β_star r₂)
      (μ[| eventAB A B sA sB]) :=
  (memLp_empResidualCdf_cond (μ := μ) X m ν β_star hB_meas hY_meas r₁ (A := A) (sA := sA)
    (sB := sB)).integrable_mul
    (memLp_empResidualCdf_cond (μ := μ) X m ν β_star hB_meas hY_meas r₂ (A := A) (sA := sA)
      (sB := sB))

private lemma covariance_congr_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X X' Y Y' : Ω → ℝ} (hX : X =ᵐ[μ] X') (hY : Y =ᵐ[μ] Y') :
    cov[X, Y; μ] = cov[X', Y'; μ] := by
  simp only [ProbabilityTheory.covariance, integral_congr_ae hX, integral_congr_ae hY]
  exact integral_congr_ae (by filter_upwards [hX, hY] with ω hωX hωY using by rw [hωX, hωY])

private lemma integral_empResidualCdf_cond {Ω U : Type*} [MeasurableSpace Ω] [Finite U]
    {p q : ℕ} {μ : Measure Ω} [IsFiniteMeasure μ] {μ_ε_star : Measure ℝ}
    [IsProbabilityMeasure μ_ε_star] {A B : Ω → Finset U} {Y : Ω → U → ℝ}
    (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β_star : EuclideanSpace ℝ (Fin q))
    {nB : ℕ} (hnB : 1 ≤ nB) (hcardB : ∀ ω, #(B ω) = nB)
    (hA_meas : ∀ u : U, MeasurableSet {ω | u ∈ A ω})
    (hB_meas : ∀ u : U, MeasurableSet {ω | u ∈ B ω})
    (hY_meas : ∀ u : U, Measurable fun ω ↦ Y ω u)
    (hPseudo : HasCondIIDPseudoResiduals μ A B Y X m ν β_star μ_ε_star)
    {sA sB : Finset U} (hS0 : μ (eventAB A B sA sB) ≠ 0) (r : ℝ) :
    ∫ ω, empResidualCdf (B ω) (Y ω) X m ν β_star r ∂(μ[| eventAB A B sA sB]) =
      ProbabilityTheory.cdf μ_ε_star r := by
  have hsB : sB.Nonempty := Finset.card_pos.mp ((card_eq_of_eventAB_ne_zero hcardB hS0) ▸ hnB)
  have _ : Nonempty sB := hsB.coe_sort
  have _ : IsProbabilityMeasure (μ[| eventAB A B sA sB]) :=
    ProbabilityTheory.cond_isProbabilityMeasure hS0
  obtain ⟨_, hLaw⟩ := (hasCondIIDPseudoResiduals_iff.mp hPseudo) sA sB hS0
  change ∀ j : sB, ProbabilityTheory.HasLaw
    (fun ω ↦ modelResidual (Y ω) X m ν j.1 β_star) μ_ε_star (μ[| eventAB A B sA sB]) at hLaw
  have hae : (fun ω ↦ empResidualCdf (B ω) (Y ω) X m ν β_star r) =ᵐ[μ[| eventAB A B sA sB]]
      fun ω ↦ ProbabilityTheory.empiricalCdfOfFintype
        (fun j : sB ↦ modelResidual (Y ω) X m ν j.1 β_star) r := by
    filter_upwards [ProbabilityTheory.ae_cond_mem (measurableSet_eventAB hA_meas hB_meas sA sB)]
      with ω hω
    rw [hω.2, empResidualCdf_eq_empiricalCdfOfFintype hsB]
  rw [integral_congr_ae hae]
  exact ProbabilityTheory.integral_empiricalCdfOfFintype
    (X := fun (j : sB) ω ↦ modelResidual (Y ω) X m ν j.1 β_star)
    (fun j ↦ by
      simp_rw [modelResidual_apply]
      exact ((hY_meas j.1).sub measurable_const).div_const _)
    (fun j ↦ (hLaw j).map_eq) r

private lemma covariance_empResidualCdf_cond {Ω U : Type*} [MeasurableSpace Ω] [Finite U]
    {p q : ℕ} {μ : Measure Ω} [IsFiniteMeasure μ] {μ_ε_star : Measure ℝ}
    [IsProbabilityMeasure μ_ε_star] {A B : Ω → Finset U} {Y : Ω → U → ℝ}
    (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β_star : EuclideanSpace ℝ (Fin q))
    {nB : ℕ} (hnB : 1 ≤ nB) (hcardB : ∀ ω, #(B ω) = nB)
    (hA_meas : ∀ u : U, MeasurableSet {ω | u ∈ A ω})
    (hB_meas : ∀ u : U, MeasurableSet {ω | u ∈ B ω})
    (hY_meas : ∀ u : U, Measurable fun ω ↦ Y ω u)
    (hPseudo : HasCondIIDPseudoResiduals μ A B Y X m ν β_star μ_ε_star)
    {sA sB : Finset U} (hS0 : μ (eventAB A B sA sB) ≠ 0) (r₁ r₂ : ℝ) :
    cov[fun ω ↦ empResidualCdf (B ω) (Y ω) X m ν β_star r₁,
        fun ω ↦ empResidualCdf (B ω) (Y ω) X m ν β_star r₂;
        μ[| eventAB A B sA sB]] =
      (ProbabilityTheory.cdf μ_ε_star (min r₁ r₂) -
        ProbabilityTheory.cdf μ_ε_star r₁ * ProbabilityTheory.cdf μ_ε_star r₂) / (nB : ℝ) := by
  have hsB_card : #sB = nB := card_eq_of_eventAB_ne_zero hcardB hS0
  have hsB : sB.Nonempty := Finset.card_pos.mp (hsB_card ▸ hnB)
  have _ : Nonempty sB := hsB.coe_sort
  have _ : IsProbabilityMeasure (μ[| eventAB A B sA sB]) :=
    ProbabilityTheory.cond_isProbabilityMeasure hS0
  obtain ⟨hiIndep, hLaw⟩ := (hasCondIIDPseudoResiduals_iff.mp hPseudo) sA sB hS0
  change ProbabilityTheory.iIndepFun (fun (j : sB) ω ↦ modelResidual (Y ω) X m ν j.1 β_star)
    (μ[| eventAB A B sA sB]) at hiIndep
  change ∀ j : sB, ProbabilityTheory.HasLaw
    (fun ω ↦ modelResidual (Y ω) X m ν j.1 β_star) μ_ε_star (μ[| eventAB A B sA sB]) at hLaw
  have hae (r : ℝ) : (fun ω ↦ empResidualCdf (B ω) (Y ω) X m ν β_star r) =ᵐ[μ[| eventAB A B sA sB]]
      fun ω ↦ ProbabilityTheory.empiricalCdfOfFintype
        (fun j : sB ↦ modelResidual (Y ω) X m ν j.1 β_star) r := by
    filter_upwards [ProbabilityTheory.ae_cond_mem (measurableSet_eventAB hA_meas hB_meas sA sB)]
      with ω hω
    rw [hω.2, empResidualCdf_eq_empiricalCdfOfFintype hsB]
  rw [covariance_congr_ae (hae r₁) (hae r₂)]
  have hcov := ProbabilityTheory.covariance_empiricalCdfOfFintype (μ := μ[| eventAB A B sA sB])
    (Q := μ_ε_star) (X := fun j : sB ↦ fun ω ↦ modelResidual (Y ω) X m ν j.1 β_star)
    (fun j ↦ by
      simp_rw [modelResidual_apply]
      exact ((hY_meas j.1).sub measurable_const).div_const _)
    (fun j ↦ (hLaw j).map_eq) (fun _ _ hij ↦ hiIndep.indepFun hij) r₁ r₂
  simpa only [Fintype.card_coe, hsB_card] using hcov

/-- Measurability of the sample realization event `{ω | A ω = sA ∧ B ω = sB}`. -/
theorem measurableSet_condSampleEvent {Ω U : Type*} [MeasurableSpace Ω] [Finite U]
    {A B : Ω → Finset U} (hA_meas : ∀ u : U, MeasurableSet {ω | u ∈ A ω})
    (hB_meas : ∀ u : U, MeasurableSet {ω | u ∈ B ω}) (sA sB : Finset U) :
    MeasurableSet {ω | A ω = sA ∧ B ω = sB} :=
  measurableSet_eventAB hA_meas hB_meas sA sB

/-- Total-expectation equality from conditional expectations on every positive-probability
sample realization `{ω | A ω = sA ∧ B ω = sB}`. -/
theorem integral_eq_of_cond_sample_eq {Ω U : Type*} [MeasurableSpace Ω] [Finite U]
    {μ : Measure Ω} [IsFiniteMeasure μ] {A B : Ω → Finset U}
    (hA_meas : ∀ u : U, MeasurableSet {ω | u ∈ A ω})
    (hB_meas : ∀ u : U, MeasurableSet {ω | u ∈ B ω})
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hcond : ∀ sA sB : Finset U, μ {ω | A ω = sA ∧ B ω = sB} ≠ 0 →
      ∫ ω, f ω ∂(μ[| {ω | A ω = sA ∧ B ω = sB}]) =
        ∫ ω, g ω ∂(μ[| {ω | A ω = sA ∧ B ω = sB}])) :
    ∫ ω, f ω ∂μ = ∫ ω, g ω ∂μ :=
  integral_eq_of_cond_eventAB_eq hA_meas hB_meas hf hg hcond

/-- Conditional `L²` membership of `empResidualCdf` given `(A, B) = (sA, sB)`. -/
theorem memLp_empResidualCdf_cond_sample {Ω U : Type*} [MeasurableSpace Ω] [Finite U]
    {p q : ℕ} {μ : Measure Ω} {A B : Ω → Finset U} {Y : Ω → U → ℝ}
    (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β_star : EuclideanSpace ℝ (Fin q))
    {sA sB : Finset U} (hB_meas : ∀ u : U, MeasurableSet {ω | u ∈ B ω})
    (hY_meas : ∀ u : U, Measurable fun ω ↦ Y ω u) (r : ℝ) :
    MemLp (fun ω ↦ empResidualCdf (B ω) (Y ω) X m ν β_star r) 2
      (μ[| {ω | A ω = sA ∧ B ω = sB}]) :=
  memLp_empResidualCdf_cond X m ν β_star hB_meas hY_meas r

/-- Conditional integrability of `empResidualCdf` given `(A, B) = (sA, sB)`. -/
theorem integrable_empResidualCdf_cond_sample {Ω U : Type*} [MeasurableSpace Ω] [Finite U]
    {p q : ℕ} {μ : Measure Ω} {A B : Ω → Finset U} {Y : Ω → U → ℝ}
    (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β_star : EuclideanSpace ℝ (Fin q))
    {sA sB : Finset U} (hB_meas : ∀ u : U, MeasurableSet {ω | u ∈ B ω})
    (hY_meas : ∀ u : U, Measurable fun ω ↦ Y ω u) (r : ℝ) :
    Integrable (fun ω ↦ empResidualCdf (B ω) (Y ω) X m ν β_star r)
      (μ[| {ω | A ω = sA ∧ B ω = sB}]) :=
  integrable_empResidualCdf_cond X m ν β_star hB_meas hY_meas r

/-- Conditional integrability of products of `empResidualCdf` given `(A, B) = (sA, sB)`. -/
theorem integrable_empResidualCdf_mul_cond_sample {Ω U : Type*} [MeasurableSpace Ω] [Finite U]
    {p q : ℕ} {μ : Measure Ω} {A B : Ω → Finset U} {Y : Ω → U → ℝ}
    (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β_star : EuclideanSpace ℝ (Fin q))
    {sA sB : Finset U} (hB_meas : ∀ u : U, MeasurableSet {ω | u ∈ B ω})
    (hY_meas : ∀ u : U, Measurable fun ω ↦ Y ω u) (r₁ r₂ : ℝ) :
    Integrable (fun ω ↦ empResidualCdf (B ω) (Y ω) X m ν β_star r₁ *
        empResidualCdf (B ω) (Y ω) X m ν β_star r₂)
      (μ[| {ω | A ω = sA ∧ B ω = sB}]) :=
  integrable_empResidualCdf_mul_cond X m ν β_star hB_meas hY_meas r₁ r₂

/-- Conditional expectation of `empResidualCdf` given `(A, B) = (sA, sB)`. -/
theorem integral_empResidualCdf_cond_sample {Ω U : Type*} [MeasurableSpace Ω] [Finite U]
    {p q : ℕ} {μ : Measure Ω} [IsFiniteMeasure μ] {μ_ε_star : Measure ℝ}
    [IsProbabilityMeasure μ_ε_star] {A B : Ω → Finset U} {Y : Ω → U → ℝ}
    (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β_star : EuclideanSpace ℝ (Fin q))
    {nB : ℕ} (hnB : 1 ≤ nB) (hcardB : ∀ ω, #(B ω) = nB)
    (hA_meas : ∀ u : U, MeasurableSet {ω | u ∈ A ω})
    (hB_meas : ∀ u : U, MeasurableSet {ω | u ∈ B ω})
    (hY_meas : ∀ u : U, Measurable fun ω ↦ Y ω u)
    (hPseudo : HasCondIIDPseudoResiduals μ A B Y X m ν β_star μ_ε_star)
    {sA sB : Finset U} (hS0 : μ {ω | A ω = sA ∧ B ω = sB} ≠ 0) (r : ℝ) :
    ∫ ω, empResidualCdf (B ω) (Y ω) X m ν β_star r ∂(μ[| {ω | A ω = sA ∧ B ω = sB}]) =
      ProbabilityTheory.cdf μ_ε_star r :=
  integral_empResidualCdf_cond X m ν β_star hnB hcardB hA_meas hB_meas hY_meas hPseudo hS0 r

/-- Conditional covariance of `empResidualCdf` given `(A, B) = (sA, sB)`. -/
theorem covariance_empResidualCdf_cond_sample {Ω U : Type*} [MeasurableSpace Ω] [Finite U]
    {p q : ℕ} {μ : Measure Ω} [IsFiniteMeasure μ] {μ_ε_star : Measure ℝ}
    [IsProbabilityMeasure μ_ε_star] {A B : Ω → Finset U} {Y : Ω → U → ℝ}
    (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β_star : EuclideanSpace ℝ (Fin q))
    {nB : ℕ} (hnB : 1 ≤ nB) (hcardB : ∀ ω, #(B ω) = nB)
    (hA_meas : ∀ u : U, MeasurableSet {ω | u ∈ A ω})
    (hB_meas : ∀ u : U, MeasurableSet {ω | u ∈ B ω})
    (hY_meas : ∀ u : U, Measurable fun ω ↦ Y ω u)
    (hPseudo : HasCondIIDPseudoResiduals μ A B Y X m ν β_star μ_ε_star)
    {sA sB : Finset U} (hS0 : μ {ω | A ω = sA ∧ B ω = sB} ≠ 0) (r₁ r₂ : ℝ) :
    cov[fun ω ↦ empResidualCdf (B ω) (Y ω) X m ν β_star r₁,
        fun ω ↦ empResidualCdf (B ω) (Y ω) X m ν β_star r₂;
        μ[| {ω | A ω = sA ∧ B ω = sB}]] =
      (ProbabilityTheory.cdf μ_ε_star (min r₁ r₂) -
        ProbabilityTheory.cdf μ_ε_star r₁ * ProbabilityTheory.cdf μ_ε_star r₂) / (nB : ℝ) :=
  covariance_empResidualCdf_cond X m ν β_star hnB hcardB hA_meas hB_meas hY_meas hPseudo hS0 r₁ r₂

/-- Exact finite-sample expectation of the residual-based CDF estimator at fixed `β_star`:
`∫ ω, residualCdfEstAt μ A B Y X m ν β_star t ω ∂μ = N⁻¹ * ∑ u, cdf μ_ε_star (R_u(t; β_star))`. -/
theorem integral_residualCdfEstAt_eq {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] {p q : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ_ε_star : Measure ℝ}
    [IsProbabilityMeasure μ_ε_star] {A B : Ω → Finset U} {Y : Ω → U → ℝ}
    (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β_star : EuclideanSpace ℝ (Fin q)) (t : ℝ)
    {nB : ℕ} (hnB : 1 ≤ nB) (hcardB : ∀ ω, #(B ω) = nB)
    (hπ : ∀ u : U, 0 < ProbabilityTheory.inclusionProb μ A u)
    (hA_meas : ∀ u : U, MeasurableSet {ω | u ∈ A ω})
    (hB_meas : ∀ u : U, MeasurableSet {ω | u ∈ B ω})
    (hY_meas : ∀ u : U, Measurable fun ω ↦ Y ω u)
    (hPseudo : HasCondIIDPseudoResiduals μ A B Y X m ν β_star μ_ε_star) :
    ∫ ω, residualCdfEstAt μ A B Y X m ν β_star t ω ∂μ =
      (Fintype.card U : ℝ)⁻¹ *
        ∑ u : U, ProbabilityTheory.cdf μ_ε_star (stdThreshold X m ν u t β_star) := by
  let g : Ω → ℝ := fun ω ↦ (Fintype.card U : ℝ)⁻¹ *
    ∑ i ∈ A ω, (ProbabilityTheory.inclusionProb μ A i)⁻¹ *
      ProbabilityTheory.cdf μ_ε_star (stdThreshold X m ν i t β_star)
  have hfg := integral_eq_of_cond_eventAB_eq hA_meas hB_meas
    (integrable_residualCdfEstAt A B Y X m ν β_star t hA_meas hB_meas hY_meas)
    ((integrable_sum_sample hA_meas fun u ↦ (ProbabilityTheory.inclusionProb μ A u)⁻¹ *
      ProbabilityTheory.cdf μ_ε_star (stdThreshold X m ν u t β_star)).const_mul _)
    fun sA sB hS0 ↦ by
      have _ : IsProbabilityMeasure (μ[| eventAB A B sA sB]) :=
        ProbabilityTheory.cond_isProbabilityMeasure hS0
      have hfa : (fun ω ↦ residualCdfEstAt μ A B Y X m ν β_star t ω) =ᵐ[μ[| eventAB A B sA sB]]
          fun ω ↦ (Fintype.card U : ℝ)⁻¹ * ∑ i ∈ sA, (ProbabilityTheory.inclusionProb μ A i)⁻¹ *
            empResidualCdf (B ω) (Y ω) X m ν β_star (stdThreshold X m ν i t β_star) := by
        filter_upwards [ProbabilityTheory.ae_cond_mem (measurableSet_eventAB hA_meas hB_meas sA sB)]
          with ω hω using by simp only [residualCdfEstAt_apply, hω.1]
      have hga : g =ᵐ[μ[| eventAB A B sA sB]] fun _ ↦ (Fintype.card U : ℝ)⁻¹ *
          ∑ i ∈ sA, (ProbabilityTheory.inclusionProb μ A i)⁻¹ *
            ProbabilityTheory.cdf μ_ε_star (stdThreshold X m ν i t β_star) := by
        filter_upwards [ProbabilityTheory.ae_cond_mem (measurableSet_eventAB hA_meas hB_meas sA sB)]
          with ω hω using by simp only [g, hω.1]
      rw [integral_congr_ae hfa, integral_congr_ae hga, integral_const, probReal_univ, one_smul,
        integral_const_mul, integral_finsetSum sA fun i _ ↦
          (integrable_empResidualCdf_cond (μ := μ) X m ν β_star hB_meas hY_meas _).const_mul _]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_const_mul,
        integral_empResidualCdf_cond X m ν β_star hnB hcardB hA_meas hB_meas hY_meas hPseudo hS0]
  rw [hfg, integral_const_mul, integral_sum_sample_eq hA_meas]
  exact congrArg _ (Finset.sum_congr rfl fun u _ ↦
    by rw [← mul_assoc, mul_inv_cancel₀ (hπ u).ne', one_mul])

/-- Exact finite-sample bias of `residualCdfEstAt` at fixed `β_star` relative to `popCdf`:
`∫ ω, (residualCdfEstAt μ A B Y X m ν β_star t ω - popCdf (Y ω) t) ∂μ =`
`N⁻¹ * ∑ u, (cdf μ_ε_star (R_u(t; β_star)) - cdf μ_ε (R_u(t; β)))`. -/
theorem bias_residualCdfEstAt_eq {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] {p q : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ_ε μ_ε_star : Measure ℝ}
    [IsProbabilityMeasure μ_ε] [IsProbabilityMeasure μ_ε_star]
    {A B : Ω → Finset U} {Y ε : Ω → U → ℝ} (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β β_star : EuclideanSpace ℝ (Fin q)) (t : ℝ)
    {nB : ℕ} (hnB : 1 ≤ nB) (hcardB : ∀ ω, #(B ω) = nB)
    (hπ : ∀ u : U, 0 < ProbabilityTheory.inclusionProb μ A u)
    (hA_meas : ∀ u : U, MeasurableSet {ω | u ∈ A ω})
    (hB_meas : ∀ u : U, MeasurableSet {ω | u ∈ B ω})
    (hY_meas : ∀ u : U, Measurable fun ω ↦ Y ω u)
    (hPseudo : HasCondIIDPseudoResiduals μ A B Y X m ν β_star μ_ε_star)
    (hY : ∀ ω u, Y ω u = m (X u) β + ν (X u) * ε ω u) (hν : ∀ u, 0 < ν (X u))
    (hLaw : ∀ u, ProbabilityTheory.HasLaw (fun ω ↦ ε ω u) μ_ε μ) :
    ∫ ω, (residualCdfEstAt μ A B Y X m ν β_star t ω - popCdf (Y ω) t) ∂μ =
      (Fintype.card U : ℝ)⁻¹ * ∑ u : U,
        (ProbabilityTheory.cdf μ_ε_star (stdThreshold X m ν u t β_star) -
          ProbabilityTheory.cdf μ_ε (stdThreshold X m ν u t β)) := by
  rw [integral_sub
    (integrable_residualCdfEstAt A B Y X m ν β_star t hA_meas hB_meas hY_meas)
    (integrable_popCdf Y t hY_meas),
    integral_residualCdfEstAt_eq X m ν β_star t hnB hcardB hπ hA_meas hB_meas hY_meas hPseudo,
    integral_popCdf_eq X m ν β t hY hν hLaw, ← mul_sub, ← Finset.sum_sub_distrib]

/-- When `β_star = β` and `μ_ε_star = μ_ε`, `residualCdfEstAt` is finite-sample unbiased for
`popCdf`. -/
theorem bias_residualCdfEstAt_eq_zero {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] {p q : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ_ε μ_ε_star : Measure ℝ}
    [IsProbabilityMeasure μ_ε] [IsProbabilityMeasure μ_ε_star]
    {A B : Ω → Finset U} {Y ε : Ω → U → ℝ} (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β β_star : EuclideanSpace ℝ (Fin q)) (t : ℝ)
    {nB : ℕ} (hnB : 1 ≤ nB) (hcardB : ∀ ω, #(B ω) = nB)
    (hπ : ∀ u : U, 0 < ProbabilityTheory.inclusionProb μ A u)
    (hA_meas : ∀ u : U, MeasurableSet {ω | u ∈ A ω})
    (hB_meas : ∀ u : U, MeasurableSet {ω | u ∈ B ω})
    (hY_meas : ∀ u : U, Measurable fun ω ↦ Y ω u)
    (hPseudo : HasCondIIDPseudoResiduals μ A B Y X m ν β_star μ_ε_star)
    (hY : ∀ ω u, Y ω u = m (X u) β + ν (X u) * ε ω u) (hν : ∀ u, 0 < ν (X u))
    (hLaw : ∀ u, ProbabilityTheory.HasLaw (fun ω ↦ ε ω u) μ_ε μ)
    (hβ : β_star = β) (hμ : μ_ε_star = μ_ε) :
    ∫ ω, (residualCdfEstAt μ A B Y X m ν β_star t ω - popCdf (Y ω) t) ∂μ = 0 := by
  rw [bias_residualCdfEstAt_eq X m ν β β_star t hnB hcardB hπ hA_meas hB_meas hY_meas hPseudo
    hY hν hLaw, hβ, hμ]
  simp

/-- Exact finite-sample variance decomposition of `residualCdfEstAt` at fixed `β_star`:
`Var[residualCdfEstAt μ A B Y X m ν β_star t; μ] =`
`residualCdfVarComp1 μ A X m ν (cdf μ_ε_star) β_star t +`
`residualCdfVarComp2 μ A X m ν nB (cdf μ_ε_star) β_star t`. -/
theorem variance_residualCdfEstAt_eq {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] {p q : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ_ε_star : Measure ℝ}
    [IsProbabilityMeasure μ_ε_star] {A B : Ω → Finset U} {Y : Ω → U → ℝ}
    (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β_star : EuclideanSpace ℝ (Fin q)) (t : ℝ)
    {nB : ℕ} (hnB : 1 ≤ nB) (hcardB : ∀ ω, #(B ω) = nB)
    (hπ : ∀ u : U, 0 < ProbabilityTheory.inclusionProb μ A u)
    (hA_meas : ∀ u : U, MeasurableSet {ω | u ∈ A ω})
    (hB_meas : ∀ u : U, MeasurableSet {ω | u ∈ B ω})
    (hY_meas : ∀ u : U, Measurable fun ω ↦ Y ω u)
    (hPseudo : HasCondIIDPseudoResiduals μ A B Y X m ν β_star μ_ε_star) :
    Var[fun ω ↦ residualCdfEstAt μ A B Y X m ν β_star t ω; μ] =
      residualCdfVarComp1 μ A X m ν (ProbabilityTheory.cdf μ_ε_star) β_star t +
        residualCdfVarComp2 μ A X m ν nB (ProbabilityTheory.cdf μ_ε_star) β_star t := by
  let f : Ω → ℝ := fun ω ↦ residualCdfEstAt μ A B Y X m ν β_star t ω
  let G : ℝ → ℝ := ProbabilityTheory.cdf μ_ε_star
  let R : U → ℝ := fun u ↦ stdThreshold X m ν u t β_star
  let E_cond : Finset U → ℝ := fun sA ↦ (Fintype.card U : ℝ)⁻¹ *
    ∑ i ∈ sA, (ProbabilityTheory.inclusionProb μ A i)⁻¹ * G (R i)
  let V_cond : Finset U → ℝ := fun sA ↦ ((nB : ℝ) * (Fintype.card U : ℝ) ^ 2)⁻¹ *
    ∑ h ∈ sA, ∑ i ∈ sA,
      (ProbabilityTheory.inclusionProb μ A h)⁻¹ * (ProbabilityTheory.inclusionProb μ A i)⁻¹ *
        (G (min (R h) (R i)) - G (R h) * G (R i))
  have hf_Lp : MemLp f 2 μ :=
    memLp_residualCdfEstAt A B Y X m ν β_star t hA_meas hB_meas hY_meas
  have hmean : ∫ ω, f ω ∂μ = (Fintype.card U : ℝ)⁻¹ * ∑ u : U, G (R u) :=
    integral_residualCdfEstAt_eq X m ν β_star t hnB hcardB hπ hA_meas hB_meas hY_meas hPseudo
  have hcond_sq : ∀ sA sB : Finset U, μ (eventAB A B sA sB) ≠ 0 →
      ∫ ω, (f ω) ^ 2 ∂(μ[| eventAB A B sA sB]) = V_cond sA + (E_cond sA) ^ 2 := by
    intro sA sB hS0
    have _ : IsProbabilityMeasure (μ[| eventAB A B sA sB]) :=
      ProbabilityTheory.cond_isProbabilityMeasure hS0
    have hfa : f =ᵐ[μ[| eventAB A B sA sB]] fun ω ↦ ∑ i ∈ sA,
        ((Fintype.card U : ℝ)⁻¹ * (ProbabilityTheory.inclusionProb μ A i)⁻¹) *
          empResidualCdf (B ω) (Y ω) X m ν β_star (R i) := by
      filter_upwards [ProbabilityTheory.ae_cond_mem (measurableSet_eventAB hA_meas hB_meas sA sB)]
        with ω hω
      simp only [f, residualCdfEstAt_apply, R, hω.1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hcm : ∫ ω, f ω ∂(μ[| eventAB A B sA sB]) = E_cond sA := by
      rw [integral_congr_ae hfa, integral_finsetSum sA fun i _ ↦
        (integrable_empResidualCdf_cond (μ := μ) X m ν β_star hB_meas hY_meas _).const_mul _]
      dsimp only [E_cond]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_const_mul,
        integral_empResidualCdf_cond X m ν β_star hnB hcardB hA_meas hB_meas hY_meas hPseudo hS0,
        mul_assoc]
    have hcv : Var[f; μ[| eventAB A B sA sB]] = V_cond sA := by
      rw [ProbabilityTheory.variance_congr hfa, ProbabilityTheory.variance_fun_sum'
        (fun i _ ↦ (memLp_empResidualCdf_cond (μ := μ) X m ν β_star hB_meas hY_meas _
          (A := A) (sA := sA) (sB := sB)).const_mul _)]
      simp only [ProbabilityTheory.covariance_const_mul_left,
        ProbabilityTheory.covariance_const_mul_right]
      simp_rw [covariance_empResidualCdf_cond X m ν β_star hnB hcardB hA_meas hB_meas hY_meas
        hPseudo hS0]
      dsimp only [V_cond, G, R]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hvarS := ProbabilityTheory.variance_eq_sub
      (memLp_residualCdfEstAt_cond μ (ν_meas := μ[| eventAB A B sA sB]) A B Y X m ν β_star t
        hA_meas hB_meas hY_meas)
    rw [hcv, hcm] at hvarS
    change V_cond sA = (∫ ω, (f ω) ^ 2 ∂(μ[| eventAB A B sA sB])) - (E_cond sA) ^ 2 at hvarS
    linarith
  have hV_int : Integrable (fun ω ↦ V_cond (A ω)) μ :=
    (integrable_double_sum_sample hA_meas fun u v ↦
      (ProbabilityTheory.inclusionProb μ A u)⁻¹ * (ProbabilityTheory.inclusionProb μ A v)⁻¹ *
        (G (min (R u) (R v)) - G (R u) * G (R v))).const_mul _
  have hE_eq : (fun ω ↦ (E_cond (A ω)) ^ 2) = fun ω ↦ ((Fintype.card U : ℝ) ^ 2)⁻¹ *
      ∑ h ∈ A ω, ∑ i ∈ A ω, (ProbabilityTheory.inclusionProb μ A h)⁻¹ *
        (ProbabilityTheory.inclusionProb μ A i)⁻¹ * G (R h) * G (R i) := by
    ext ω; dsimp only [E_cond]; rw [mul_pow, inv_pow, sq (∑ i ∈ A ω, _), Finset.sum_mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring)
  have hE_int : Integrable (fun ω ↦ (E_cond (A ω)) ^ 2) μ := by
    rw [hE_eq]; exact (integrable_double_sum_sample hA_meas fun u v ↦
      (ProbabilityTheory.inclusionProb μ A u)⁻¹ * (ProbabilityTheory.inclusionProb μ A v)⁻¹ *
        G (R u) * G (R v)).const_mul _
  let rhsSq : Ω → ℝ := fun ω ↦ V_cond (A ω) + (E_cond (A ω)) ^ 2
  have hrhsSq_int : Integrable rhsSq μ := hV_int.add hE_int
  have hsq_eq := integral_eq_of_cond_eventAB_eq hA_meas hB_meas hf_Lp.integrable_sq
    hrhsSq_int fun sA sB hS0 ↦ by
      have _ : IsProbabilityMeasure (μ[| eventAB A B sA sB]) :=
        ProbabilityTheory.cond_isProbabilityMeasure hS0
      have hrhs_ae : rhsSq =ᵐ[μ[| eventAB A B sA sB]] fun _ ↦ V_cond sA + (E_cond sA) ^ 2 := by
        filter_upwards [ProbabilityTheory.ae_cond_mem (measurableSet_eventAB hA_meas hB_meas sA sB)]
          with ω hω using by simp only [rhsSq, hω.1]
      rw [hcond_sq sA sB hS0, integral_congr_ae hrhs_ae, integral_const, probReal_univ, one_smul]
  have hEV : ∫ ω, rhsSq ω ∂μ = residualCdfVarComp2 μ A X m ν nB G β_star t +
      ((Fintype.card U : ℝ) ^ 2)⁻¹ * ∑ u : U, ∑ v : U, (jointInclusionProb μ A u v /
        (ProbabilityTheory.inclusionProb μ A u * ProbabilityTheory.inclusionProb μ A v)) *
        G (R u) * G (R v) := by
    dsimp only [rhsSq]; rw [integral_add hV_int hE_int]; congr 1
    · dsimp only [V_cond]; rw [integral_const_mul, integral_double_sum_sample_eq hA_meas,
        residualCdfVarComp2_apply]
      exact congrArg _ (Finset.sum_congr rfl fun u _ ↦
        Finset.sum_congr rfl fun v _ ↦ by dsimp only [G, R]; ring)
    · rw [hE_eq, integral_const_mul, integral_double_sum_sample_eq hA_meas]
      exact congrArg _ (Finset.sum_congr rfl fun u _ ↦
        Finset.sum_congr rfl fun v _ ↦ by dsimp only [G, R]; ring)
  rw [ProbabilityTheory.variance_eq_sub hf_Lp]
  change (∫ ω, (f ω) ^ 2 ∂μ) - (∫ ω, f ω ∂μ) ^ 2 = _
  rw [hsq_eq, hEV, hmean]
  have hmean_sq : ((Fintype.card U : ℝ)⁻¹ * ∑ u : U, G (R u)) ^ 2 =
      ((Fintype.card U : ℝ) ^ 2)⁻¹ * ∑ u : U, ∑ v : U, 1 * G (R u) * G (R v) := by
    rw [mul_pow, inv_pow, sq (∑ u : U, _), Finset.sum_mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring)
  rw [hmean_sq, residualCdfVarComp1_apply]
  have hdiff : ((Fintype.card U : ℝ) ^ 2)⁻¹ * ∑ u : U, ∑ v : U, (jointInclusionProb μ A u v /
        (ProbabilityTheory.inclusionProb μ A u * ProbabilityTheory.inclusionProb μ A v)) *
        G (R u) * G (R v) -
      ((Fintype.card U : ℝ) ^ 2)⁻¹ * ∑ u : U, ∑ v : U, 1 * G (R u) * G (R v) =
      ((Fintype.card U : ℝ) ^ 2)⁻¹ * ∑ u : U, ∑ v : U, (jointInclusionProb μ A u v /
        (ProbabilityTheory.inclusionProb μ A u * ProbabilityTheory.inclusionProb μ A v) - 1) *
        G (R u) * G (R v) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun v _ ↦ by ring
  linarith

/-- True-parameter specialization of `variance_residualCdfEstAt_eq`: when `β_star = β` and
`μ_ε_star = μ_ε`, the variance equals `residualCdfVarComp1 + residualCdfVarComp2` evaluated at
`ProbabilityTheory.cdf μ_ε` and `β`. -/
theorem variance_residualCdfEstAt_eq_of_true_param {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    {p q : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] {μ_ε μ_ε_star : Measure ℝ}
    [IsProbabilityMeasure μ_ε_star]
    {A B : Ω → Finset U} {Y : Ω → U → ℝ} (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β β_star : EuclideanSpace ℝ (Fin q)) (t : ℝ)
    {nB : ℕ} (hnB : 1 ≤ nB) (hcardB : ∀ ω, #(B ω) = nB)
    (hπ : ∀ u : U, 0 < ProbabilityTheory.inclusionProb μ A u)
    (hA_meas : ∀ u : U, MeasurableSet {ω | u ∈ A ω})
    (hB_meas : ∀ u : U, MeasurableSet {ω | u ∈ B ω})
    (hY_meas : ∀ u : U, Measurable fun ω ↦ Y ω u)
    (hPseudo : HasCondIIDPseudoResiduals μ A B Y X m ν β_star μ_ε_star)
    (hβ : β_star = β) (hμ : μ_ε_star = μ_ε) :
    Var[fun ω ↦ residualCdfEstAt μ A B Y X m ν β_star t ω; μ] =
      residualCdfVarComp1 μ A X m ν (ProbabilityTheory.cdf μ_ε) β t +
        residualCdfVarComp2 μ A X m ν nB (ProbabilityTheory.cdf μ_ε) β t := by
  rw [variance_residualCdfEstAt_eq X m ν β_star t hnB hcardB hπ hA_meas hB_meas hY_meas hPseudo,
    hβ, hμ]

/-- Gaussian counterexample showing that when `β_star ≠ β` (so `μ_ε_star ≠ μ_ε`), replacing
`ProbabilityTheory.cdf μ_ε_star` by the true error distribution `ProbabilityTheory.cdf μ_ε`
invalidates both the finite-sample bias and variance formulas under all standing hypotheses
(`IsProbabilityMeasure`, SRS `n_A = n_B = 2` on `N = 4`, positive first- and second-order
inclusion probabilities, and `HasCondIIDPseudoResiduals`). -/
theorem exists_counterexample_theorem1_literal :
    ∃ (Ω U : Type) (_ : MeasurableSpace Ω) (_ : Fintype U) (_ : Nonempty U)
      (p q : ℕ) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (μ_ε μ_ε_star : Measure ℝ) (_ : IsProbabilityMeasure μ_ε)
      (_ : IsProbabilityMeasure μ_ε_star)
      (A B : Ω → Finset U) (Y ε : Ω → U → ℝ)
      (X : U → EuclideanSpace ℝ (Fin p))
      (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
      (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β β_star : EuclideanSpace ℝ (Fin q)) (t : ℝ)
      (nB : ℕ),
      1 ≤ nB ∧ (∀ ω, #(B ω) = nB) ∧
      (∀ u : U, 0 < ProbabilityTheory.inclusionProb μ A u) ∧
      (∀ u v : U, 0 < jointInclusionProb μ A u v) ∧
      (∀ u : U, MeasurableSet {ω | u ∈ A ω}) ∧
      (∀ u : U, MeasurableSet {ω | u ∈ B ω}) ∧
      (∀ u : U, Measurable fun ω ↦ Y ω u) ∧
      (∀ u, 0 < ν (X u)) ∧ (∀ ω u, Y ω u = m (X u) β + ν (X u) * ε ω u) ∧
      (∀ u, ProbabilityTheory.HasLaw (fun ω ↦ ε ω u) μ_ε μ) ∧
      HasCondIIDPseudoResiduals μ A B Y X m ν β_star μ_ε_star ∧
      (∫ ω, (residualCdfEstAt μ A B Y X m ν β_star t ω - popCdf (Y ω) t) ∂μ ≠
        (Fintype.card U : ℝ)⁻¹ * ∑ u : U,
          (ProbabilityTheory.cdf μ_ε (stdThreshold X m ν u t β_star) -
            ProbabilityTheory.cdf μ_ε (stdThreshold X m ν u t β))) ∧
      (Var[fun ω ↦ residualCdfEstAt μ A B Y X m ν β_star t ω; μ] ≠
        residualCdfVarComp1 μ A X m ν (ProbabilityTheory.cdf μ_ε) β_star t +
          residualCdfVarComp2 μ A X m ν nB (ProbabilityTheory.cdf μ_ε) β_star t) := by
  let pairs : Fin 6 → Finset (Fin 4) := ![{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}]
  let μ_d : Measure (Fin 6) := Measure.uniformOfFinset Finset.univ
  have _ : IsProbabilityMeasure μ_d := ⟨by
    rw [Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, filter_true, card_univ, Fintype.card_fin, Nat.cast_ofNat]
    exact ENNReal.div_self (by norm_num) (by norm_num)⟩
  let μ_e : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 ↦ gaussianReal 0 1
  let μ : Measure (Fin 6 × (Fin 4 → ℝ)) := μ_d.prod μ_e
  let A : Fin 6 × (Fin 4 → ℝ) → Finset (Fin 4) := fun ω ↦ pairs ω.1
  let ε : Fin 6 × (Fin 4 → ℝ) → Fin 4 → ℝ := Prod.snd
  let X : Fin 4 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1)
  let m : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun x b ↦ x 0 * b 0
  let ν : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
  let β : EuclideanSpace ℝ (Fin 1) := 0
  let β_star : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  let μ_ε : Measure ℝ := gaussianReal 0 1
  let μ_ε_star : Measure ℝ := μ_ε.map (-1 + ·)
  have hm_add : Measurable (fun x : ℝ ↦ -1 + x) := (continuous_const.add continuous_id).measurable
  have _ : IsProbabilityMeasure μ_ε_star := ⟨by
    dsimp only [μ_ε_star]; rw [Measure.map_apply hm_add MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hk2 : ∀ k : Fin 6, #(pairs k) = 2 := by decide
  have hcard : ∀ ω : Fin 6 × (Fin 4 → ℝ), #(A ω) = 2 := fun ω ↦ hk2 ω.1
  have hA_meas : ∀ u : Fin 4, MeasurableSet {ω : Fin 6 × (Fin 4 → ℝ) | u ∈ A ω} := fun u ↦
    measurable_fst (MeasurableSet.of_discrete : MeasurableSet {k : Fin 6 | u ∈ pairs k})
  have hY_meas : ∀ u : Fin 4, Measurable fun ω : Fin 6 × (Fin 4 → ℝ) ↦ ω.2 u := fun u ↦
    (continuous_apply u |>.comp continuous_snd).measurable
  have hLaw : ∀ u : Fin 4, ProbabilityTheory.HasLaw (fun ω : Fin 6 × (Fin 4 → ℝ) ↦ ε ω u) μ_ε μ :=
    fun u ↦ ((MeasureTheory.measurePreserving_eval (fun _ : Fin 4 ↦ gaussianReal 0 1) u).comp
      MeasureTheory.measurePreserving_snd).hasLaw
  have hIndepε : ProbabilityTheory.iIndepFun (fun u (ω : Fin 6 × (Fin 4 → ℝ)) ↦ ε ω u) μ :=
    (ProbabilityTheory.iIndepFun_iff_hasLaw_pi_pi hLaw).mpr
      (MeasureTheory.measurePreserving_snd).hasLaw
  have hIndepAB : ProbabilityTheory.IndepFun (fun ω : Fin 6 × (Fin 4 → ℝ) ↦ (A ω, A ω)) ε μ := by
    refine ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mpr fun s t _ ht ↦ ?_
    let S : Set (Fin 6) := (fun k ↦ (pairs k, pairs k)) ⁻¹' s
    have hpre₁ : (fun ω : Fin 6 × (Fin 4 → ℝ) ↦ (A ω, A ω)) ⁻¹' s = S ×ˢ Set.univ := by
      ext ω; simp [S, A]
    have hpre₂ : ε ⁻¹' t = Set.univ ×ˢ t := by ext ω; simp [ε]
    rw [hpre₁, hpre₂, Set.prod_inter_prod, Set.inter_univ, Set.univ_inter, Measure.prod_prod,
      Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one, one_mul]
  have hPseudo : HasCondIIDPseudoResiduals μ A A ε X m ν β_star μ_ε_star :=
    hasCondIIDPseudoResiduals_of_indepFun_const_shift X m ν β β_star (-1) hIndepAB hIndepε hLaw
      (fun _ ↦ zero_lt_one) (fun ω u ↦ by simp [X, m, ν, β, ε])
      (fun _ ↦ by simp [X, m, ν, β, β_star])
  have hπ_eq : ∀ u : Fin 4, ProbabilityTheory.inclusionProb μ A u = 1 / 2 := fun u ↦ by
    have hpre : {ω : Fin 6 × (Fin 4 → ℝ) | u ∈ A ω} =
        ({k : Fin 6 | u ∈ pairs k} : Set (Fin 6)) ×ˢ Set.univ := by ext ω; simp [A]
    rw [ProbabilityTheory.inclusionProb_def, Measure.real, hpre, Measure.prod_prod,
      measure_univ, mul_one, Measure.uniformOfFinset_apply]
    have hc : #{k ∈ (Finset.univ : Finset (Fin 6)) | u ∈ pairs k} = 3 := by
      fin_cases u <;> decide
    simp only [Set.mem_ofPred_eq, Finset.card_univ, Fintype.card_fin]
    rw [hc]; norm_num
  have hπ : ∀ u : Fin 4, 0 < ProbabilityTheory.inclusionProb μ A u := fun u ↦ by
    rw [hπ_eq u]; norm_num
  have hπ₂ : ∀ u v : Fin 4, 0 < jointInclusionProb μ A u v := fun u v ↦ by
    rcases (by fin_cases u <;> fin_cases v <;> decide : ∃ k : Fin 6, u ∈ pairs k ∧ v ∈ pairs k)
      with ⟨k, hk⟩
    have hsub : ({k} : Set (Fin 6)) ×ˢ Set.univ ⊆
        {ω : Fin 6 × (Fin 4 → ℝ) | u ∈ A ω ∧ v ∈ A ω} := fun ω hω ↦ by
      simp only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true] at hω
      simpa [Set.mem_ofPred_eq, A, hω] using hk
    have hpos : (0 : ℝ≥0∞) < μ (({k} : Set (Fin 6)) ×ˢ Set.univ) := by
      rw [Measure.prod_prod, measure_univ, mul_one, Measure.uniformOfFinset_apply_singleton]; simp
    exact ENNReal.toReal_pos ((hpos.trans_le (measure_mono hsub)).ne') (measure_ne_top _ _)
  have hsum_pi2 : (∑ u : Fin 4, ∑ v : Fin 4, jointInclusionProb μ A u v /
      (ProbabilityTheory.inclusionProb μ A u * ProbabilityTheory.inclusionProb μ A v)) = 16 := by
    have h4 : ∀ u v : Fin 4, jointInclusionProb μ A u v /
        (ProbabilityTheory.inclusionProb μ A u * ProbabilityTheory.inclusionProb μ A v) =
        jointInclusionProb μ A u v * 4 := fun u v ↦ by rw [hπ_eq u, hπ_eq v]; ring
    simp_rw [h4, ← integral_double_sum_sample_eq hA_meas (fun _ _ ↦ (4 : ℝ))]
    have hconst : (fun ω : Fin 6 × (Fin 4 → ℝ) ↦ ∑ _h ∈ A ω, ∑ _i ∈ A ω, (4 : ℝ)) =
        fun _ ↦ 16 := funext fun ω ↦ by simp [hcard ω]; norm_num
    rw [hconst, integral_const, probReal_univ, one_smul]
  have hGstar : ProbabilityTheory.cdf μ_ε_star (-1) = 1 / 2 := by
    have hm : Measurable (fun x : ℝ ↦ -1 + x) := (continuous_const.add continuous_id).measurable
    dsimp only [μ_ε_star]
    rw [ProbabilityTheory.cdf_eq_real, Measure.real, Measure.map_apply hm measurableSet_Iic,
      show ((-1 + ·) ⁻¹' Set.Iic (-1 : ℝ)) = Set.Iic (0 : ℝ) by ext x; simp,
      ← Measure.real_def, ← ProbabilityTheory.cdf_eq_real]
    exact TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
  have hG0 : ProbabilityTheory.cdf μ_ε 0 = 1 / 2 :=
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
  have hG_lt : ProbabilityTheory.cdf μ_ε (-1) < 1 / 2 :=
    hG0 ▸ TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (by norm_num)
  have hRstar : ∀ u : Fin 4, stdThreshold X m ν u 0 β_star = -1 := fun _ ↦ by
    simp [stdThreshold_apply, X, m, ν, β_star]
  have hR : ∀ u : Fin 4, stdThreshold X m ν u 0 β = 0 := fun _ ↦ by
    simp [stdThreshold_apply, X, m, ν, β]
  have hV1 : ∀ Gfn : ℝ → ℝ, residualCdfVarComp1 μ A X m ν Gfn β_star 0 = 0 := fun Gfn ↦ by
    rw [residualCdfVarComp1_apply]
    simp_rw [hRstar, mul_assoc _ (Gfn (-1)) (Gfn (-1)), ← Finset.sum_mul, Finset.sum_sub_distrib,
      hsum_pi2]
    norm_num
  have hV2 : ∀ Gfn : ℝ → ℝ,
      residualCdfVarComp2 μ A X m ν 2 Gfn β_star 0 = (Gfn (-1) - Gfn (-1) * Gfn (-1)) / 2 :=
    fun Gfn ↦ by
      rw [residualCdfVarComp2_apply]
      simp_rw [hRstar, min_self, ← Finset.sum_mul, hsum_pi2]
      norm_num; ring
  refine ⟨Fin 6 × (Fin 4 → ℝ), Fin 4, inferInstance, inferInstance, inferInstance, 1, 1,
    μ, inferInstance, μ_ε, μ_ε_star, inferInstance, inferInstance, A, A, ε, ε, X, m, ν, β,
    β_star, 0, 2, by omega, hcard, hπ, hπ₂, hA_meas, hA_meas, hY_meas, fun _ ↦ zero_lt_one,
    fun ω u ↦ by simp [X, m, ν, β, ε], hLaw, hPseudo, ?_, ?_⟩
  · rw [bias_residualCdfEstAt_eq X m ν β β_star 0 (by omega : 1 ≤ 2) hcard hπ hA_meas hA_meas
      hY_meas hPseudo (fun ω u ↦ by simp [X, m, ν, β, ε]) (fun _ ↦ zero_lt_one) hLaw]
    simp only [hRstar, hR, hGstar, hG0, sub_self, Finset.sum_const_zero, mul_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  · rw [variance_residualCdfEstAt_eq X m ν β_star 0 (by omega : 1 ≤ 2) hcard hπ hA_meas hA_meas
      hY_meas hPseudo, hV1, hV2, hV1, hV2, hGstar]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hG_lt.ne)]

end Theorem1

end Papers.arxiv_2409_14284
