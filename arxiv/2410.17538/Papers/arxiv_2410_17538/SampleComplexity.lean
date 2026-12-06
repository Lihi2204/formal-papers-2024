module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Hu, Tianyi Chen, Na Li, Kai Wang, Bo
   Dai, "Primal-Dual Spectral Representation for Off-policy Evaluation", arXiv:2410.17538 (v1),
   https://arxiv.org/abs/2410.17538. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2410_17538.RepLearn
public import Papers.arxiv_2410_17538.StatisticalError

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# SpectralDICE Sample Complexity and Trajectory Sampling

Formalizes the Main Theorem (`thm:main_theorem`) in semi-empirical, fully empirical (`alg:main`),
and finite-grid forms, the OLS and NCE sample complexity corollaries (`sections/A4-analysis.tex`),
and the geometric-horizon trajectory sampling identity (`Remark: Sampling the dataset`) from
`arXiv:2410.17538v1` under standard Lean axioms.

## Main declarations

* `spectralDICE_main_theorem`, `spectralDICE_main_theorem_fullEmpirical`,
  `spectralDICE_main_theorem_finite`, `spectralDICEStatError`: end-to-end OPE error bounds
  combining statistical, dataset, and representation learning errors (`thm:main_theorem`,
  `alg:main`).
* `spectralDICE_ols_sample_complexity_regression`, `spectralDICE_ols_sample_complexity_count`,
  `spectralDICE_ols_sample_complexity_contrastive`: OLS-based SpectralDICE sample complexity
  corollaries (`sections/A4-analysis.tex`).
* `spectralDICE_nce_sample_complexity`, `spectralDICE_nce_sample_complexity_count`: NCE-based
  SpectralDICE sample complexity corollaries (`sections/A4-analysis.tex`).
* `saTrajectoryLaw_map_eval_eq_withDensity`, `discounted_trajectory_sampling_eq_saOccupancy`,
  `discounted_trajectory_sampling_pair_eq`: equivalence between geometric-horizon trajectory
  sampling with weight $(1 - \gamma)\gamma^t$ and discounted occupancy / transition sampling.

## Source correspondence & errata

* `sections/04-analysis.tex`: Claim 3 (`claim:representation_learning_error`),
  Theorem 4 (`thm:main_theorem`).
* `sections/A4-analysis.tex`: restatement and proof of Theorem 4 (`thm:main_theorem`), OLS and NCE
  sample complexity corollaries, and Remark *"Sampling the dataset"*.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2410_17538

/-! ### Private Measure-Composition and Decomposition Helpers -/

private lemma measureReal_inter_compl_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G bad : Set Ω} {δ₁ δ₂ : ℝ} (hG : 1 - δ₁ ≤ P.real G)
    (hbad : P.real bad ≤ δ₂) : 1 - (δ₁ + δ₂) ≤ P.real (G ∩ badᶜ) := by
  have hsub : G ⊆ G ∩ badᶜ ∪ bad := fun ω hω ↦
    (em (ω ∈ bad)).elim Or.inr fun hb ↦ Or.inl ⟨hω, hb⟩
  have h1 : P.real G ≤ P.real (G ∩ badᶜ ∪ bad) := measureReal_mono hsub
  have h2 : P.real (G ∩ badᶜ ∪ bad) ≤ P.real (G ∩ badᶜ) + P.real bad :=
    measureReal_union_le (G ∩ badᶜ) bad
  linarith

private lemma pop_eval_sub_policyValue_le {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {d : ℕ} {νS : Measure S} [SigmaFinite νS] {νA : Measure A} [SigmaFinite νA]
    {P : S × A → S → ℝ} {r : S × A → ℝ} {μ₀ : S → ℝ} {γ : ℝ} {π πb : S → A → ℝ}
    {rep : (S × A → FeatureVec d) × (S × A → FeatureVec d)} {Θ Ω : Set (FeatureVec d)}
    {Cpi eps : ℝ} (hP : IsTransitionDensity νS P) (hr : IsBoundedReward r)
    (hμ₀ : IsProbDensity νS μ₀) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π)
    (hπb : IsPolicyDensity νA πb) (hCpi : 0 ≤ Cpi)
    (hconc : HasConcentratability (saOccupancy νS νA P μ₀ γ π)
      (saOccupancy νS νA P μ₀ γ πb) Cpi)
    (hrep_m : Measurable rep.1 ∧ Measurable rep.2)
    (hrep_prob : ∀ sa, IsProbDensity (νS.prod νA)
      (candidateSATransition (saOccupancy νS νA P μ₀ γ πb) rep sa))
    (hΘ : Θ.Nonempty) (hΩ : Ω.Nonempty) (hΘ_sub : Θ ⊆ dicePrimalDomain rep.1 γ)
    (hΩ_sub : Ω ⊆ diceDualDomain rep.2 Cpi)
    (hsaddle : IsCandidateSaddle νS νA (candidateSATransition (saOccupancy νS νA P μ₀ γ πb) rep)
      r μ₀ γ π (saOccupancy νS νA P μ₀ γ πb) rep.1 rep.2 Θ Ω)
    (hL1 : repLearnL1Error νS νA (saOccupancy νS νA P μ₀ γ πb) (saTransitionDensity P π)
      (candidateSATransition (saOccupancy νS νA P μ₀ γ πb) rep) ≤ eps) :
    |diceValueOf (spectralDICELagrangian νS νA P r μ₀ γ π πb rep.1 rep.2) Θ Ω -
        policyValue νS νA P r μ₀ γ π| ≤ (Cpi / (1 - γ) ^ 2) * eps := by
  let dPib := saOccupancy νS νA P μ₀ γ πb
  let K := candidateSATransition dPib rep
  have hKm := measurable_uncurry_candidateSATransition
    (isProbDensity_saOccupancy hP hμ₀ hγ₀ hγ₁ hπb).measurable hrep_m.1 hrep_m.2
  have hds := complexity_dataset_error_sa hP hKm hrep_prob hr hμ₀ hγ₀ hγ₁ hπ hπb hrep_m.1
    hrep_m.2 hCpi hΘ hΩ hΘ_sub hΩ_sub hsaddle hL1
  have hrp := (complexity_representation_error_sa hP hKm hrep_prob hr hμ₀ hγ₀ hγ₁ hπ hπb hconc
    hL1).2
  have hsum : (Cpi / (1 - γ)) * eps + (γ * Cpi / (1 - γ) ^ 2) * eps = (Cpi / (1 - γ) ^ 2) * eps :=
    by have h1γ : 1 - γ ≠ 0 := (sub_pos.mpr hγ₁).ne'; field_simp; ring
  calc |diceValueOf (spectralDICELagrangian νS νA P r μ₀ γ π πb rep.1 rep.2) Θ Ω -
          policyValue νS νA P r μ₀ γ π|
      ≤ |diceValueOf (spectralDICELagrangian νS νA P r μ₀ γ π πb rep.1 rep.2) Θ Ω -
            saPolicyValue νS νA K r μ₀ γ π| +
          |saPolicyValue νS νA K r μ₀ γ π - policyValue νS νA P r μ₀ γ π| :=
        abs_sub_le _ _ _
    _ ≤ (Cpi / (1 - γ)) * eps + (γ * Cpi / (1 - γ) ^ 2) * eps := add_le_add hds hrp
    _ = (Cpi / (1 - γ) ^ 2) * eps := hsum

/-! ### Main Theorem (`thm:main_theorem`, Semi-Empirical, Fully Empirical, and Finite Grid) -/

section MainTheorem

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {d : ℕ} {Ωs : Type*}
  [MeasurableSpace Ωs] {Pm : Measure Ωs} [IsProbabilityMeasure Pm] {νS : Measure S}
  [SigmaFinite νS] {νA : Measure A} [SigmaFinite νA]

/-- **Main Theorem (`thm:main_theorem`, semi-empirical uniform-family + Remark 1 closed-ball
form)**: combines an abstract PAC representation-learning bound (`hclaim` at confidence `δ/2`) with
dataset error, representation error, and uniform covering-number statistical error at `δ/2`. -/
theorem spectralDICE_main_theorem {P : S × A → S → ℝ} {r : S × A → ℝ} {μ₀ : S → ℝ} {γ : ℝ}
    {π πb : S → A → ℝ} {repStar : (S × A → FeatureVec d) × (S × A → FeatureVec d)}
    {Cpi Rθ Rω Bφ Bμ : ℝ} (hP : IsTransitionDensity νS P) (hr : IsBoundedReward r)
    (hμ₀ : IsProbDensity νS μ₀) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π)
    (hπb : IsPolicyDensity νA πb)
    (hconc : HasConcentratability (saOccupancy νS νA P μ₀ γ π)
      (saOccupancy νS νA P μ₀ γ πb) Cpi)
    (hRθ : 0 ≤ Rθ) (hRω : 0 ≤ Rω) (hBφ0 : 0 ≤ Bφ) (hBμ0 : 0 ≤ Bμ)
    (F : Finset ((S × A → FeatureVec d) × (S × A → FeatureVec d)))
    (hF : IsRealizableFamily νS νA (saOccupancy νS νA P μ₀ γ πb) F repStar)
    (hF_bdd : ∀ rep ∈ F, (∀ sa, ‖rep.1 sa‖ ≤ Bφ) ∧ (∀ sa, ‖rep.2 sa‖ ≤ Bμ))
    (Θ Ω : (S × A → FeatureVec d) × (S × A → FeatureVec d) → Set (FeatureVec d))
    (hΘ_ne : ∀ rep ∈ F, (Θ rep).Nonempty) (hΩ_ne : ∀ rep ∈ F, (Ω rep).Nonempty)
    (hΘ_sub : ∀ rep ∈ F, Θ rep ⊆ dicePrimalDomain rep.1 γ ∩ Metric.closedBall 0 Rθ)
    (hΩ_sub : ∀ rep ∈ F, Ω rep ⊆ diceDualDomain rep.2 Cpi ∩ Metric.closedBall 0 Rω)
    {N : ℕ} (hN : 0 < N) {D : Fin N → Ωs → (S × A) × (S × A)} (hD_m : ∀ i, Measurable (D i))
    (hD_indep : iIndepFun D Pm)
    (hD_law : ∀ i, Pm.map (D i) = densityMeasure ((νS.prod νA).prod (νS.prod νA))
      (fun p ↦ saOccupancy νS νA P μ₀ γ πb p.1 * saTransitionDensity P π p.1 p.2))
    {repHat : Ωs → (S × A → FeatureVec d) × (S × A → FeatureVec d)}
    (hrepHat_mem : ∀ ωs, repHat ωs ∈ F)
    (hSaddle : ∀ ωs, IsCandidateSaddle νS νA
      (candidateSATransition (saOccupancy νS νA P μ₀ γ πb) (repHat ωs)) r μ₀ γ π
      (saOccupancy νS νA P μ₀ γ πb) (repHat ωs).1 (repHat ωs).2 (Θ (repHat ωs))
      (Ω (repHat ωs)))
    {xi : ℕ → ℕ → ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hclaim : 1 - δ / 2 ≤ Pm.real {ωs | repLearnL1Error νS νA (saOccupancy νS νA P μ₀ γ πb)
      (saTransitionDensity P π)
      (candidateSATransition (saOccupancy νS νA P μ₀ γ πb) (repHat ωs)) ≤ xi F.card N (δ / 2)}) :
    let K := (F.card : ℝ) * ((1 + 2 * Rθ * Real.sqrt N) ^ d *
      (1 + 2 * Rω * Real.sqrt N / (1 - γ)) ^ d)
    1 - δ ≤ Pm.real {ωs | |diceValueOf (semiEmpiricalSpectralDICELagrangian νS νA r μ₀ γ π
      (repHat ωs).1 (repHat ωs).2 N (fun i ↦ D i ωs)) (Θ (repHat ωs)) (Ω (repHat ωs)) -
      policyValue νS νA P r μ₀ γ π| ≤
      (2 * Cpi / (1 - γ)) * Real.sqrt (Real.log (4 * K / δ) / (2 * (N : ℝ))) +
        2 * (((1 - γ + Cpi * (1 + γ)) * Bφ + Bμ) / Real.sqrt N) +
        (Cpi / (1 - γ) ^ 2) * xi F.card N (δ / 2)} := by
  intro K
  have hF_ne : F.Nonempty := ⟨repStar, hF.1⟩
  have hF_m : ∀ rep ∈ F, Measurable rep.1 ∧ Measurable rep.2 := fun rep hrep ↦
    ⟨(hF.2 rep hrep).1, (hF.2 rep hrep).2.1⟩
  obtain ⟨bad, _, hbad_le, hgood⟩ := complexity_statistical_error_uniform_family_bad hP hr hμ₀ hγ₀
    hγ₁ hπ hπb hconc.1 hRθ hRω hBφ0 hBμ0 F hF_ne hF_m hF_bdd Θ Ω hΘ_ne hΩ_ne hΘ_sub hΩ_sub hN
    hD_m hD_indep hD_law (half_pos hδ)
  have hprob : 1 - δ ≤ Pm.real ({ωs | repLearnL1Error νS νA (saOccupancy νS νA P μ₀ γ πb)
      (saTransitionDensity P π)
      (candidateSATransition (saOccupancy νS νA P μ₀ γ πb) (repHat ωs)) ≤ xi F.card N (δ / 2)} ∩
      badᶜ) := by
    simpa only [add_halves] using measureReal_inter_compl_ge hclaim hbad_le
  refine hprob.trans (measureReal_mono fun ωs ⟨hL1, hbad_c⟩ ↦ ?_)
  have hrH := hrepHat_mem ωs
  have hstat := hgood ωs hbad_c (repHat ωs) hrH
  rw [show 2 * K / (δ / 2) = 4 * K / δ by field_simp; ring] at hstat
  have hpop := pop_eval_sub_policyValue_le hP hr hμ₀ hγ₀ hγ₁ hπ hπb hconc.1 hconc
    (hF_m _ hrH) (hF.2 _ hrH).2.2 (hΘ_ne _ hrH) (hΩ_ne _ hrH)
    (fun θ hθ ↦ ((hΘ_sub _ hrH) hθ).1) (fun ω hω ↦ ((hΩ_sub _ hrH) hω).1)
    (hSaddle ωs) hL1
  exact (abs_sub_le _ _ _).trans ((add_le_add hstat hpop).trans_eq (by ring))

/-- **Main Theorem (`thm:main_theorem`, fully empirical `alg:main` form)**: bounds the policy
evaluation error of `spectralDICEEstimator` using `M₀` initial samples and `N` transition
samples over continuous Remark 1 closed balls without sample splitting. -/
theorem spectralDICE_main_theorem_fullEmpirical {P : S × A → S → ℝ} {r : S × A → ℝ} {μ₀ : S → ℝ}
    {γ : ℝ} {π πb : S → A → ℝ} {repStar : (S × A → FeatureVec d) × (S × A → FeatureVec d)}
    {Cpi Rθ Rω Bφ Bμ : ℝ} (hP : IsTransitionDensity νS P) (hr : IsBoundedReward r)
    (hμ₀ : IsProbDensity νS μ₀) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π)
    (hπb : IsPolicyDensity νA πb)
    (hconc : HasConcentratability (saOccupancy νS νA P μ₀ γ π)
      (saOccupancy νS νA P μ₀ γ πb) Cpi)
    (hRθ : 0 ≤ Rθ) (hRω : 0 ≤ Rω) (hBφ0 : 0 ≤ Bφ) (hBμ0 : 0 ≤ Bμ)
    (F : Finset ((S × A → FeatureVec d) × (S × A → FeatureVec d)))
    (hF : IsRealizableFamily νS νA (saOccupancy νS νA P μ₀ γ πb) F repStar)
    (hF_bdd : ∀ rep ∈ F, (∀ sa, ‖rep.1 sa‖ ≤ Bφ) ∧ (∀ sa, ‖rep.2 sa‖ ≤ Bμ))
    (Θ Ω : (S × A → FeatureVec d) × (S × A → FeatureVec d) → Set (FeatureVec d))
    (hΘ_ne : ∀ rep ∈ F, (Θ rep).Nonempty) (hΩ_ne : ∀ rep ∈ F, (Ω rep).Nonempty)
    (hΘ_sub : ∀ rep ∈ F, Θ rep ⊆ dicePrimalDomain rep.1 γ ∩ Metric.closedBall 0 Rθ)
    (hΩ_sub : ∀ rep ∈ F, Ω rep ⊆ diceDualDomain rep.2 Cpi ∩ Metric.closedBall 0 Rω)
    {M₀ N : ℕ} (hM₀ : 0 < M₀) (hN : 0 < N)
    {initSeq : Fin M₀ → Ωs → S × A} (hI_m : ∀ j, Measurable (initSeq j))
    (hI_indep : iIndepFun initSeq Pm)
    (hI_law : ∀ j, Pm.map (initSeq j) = densityMeasure (νS.prod νA)
      (fun sa ↦ μ₀ sa.1 * π sa.1 sa.2))
    {D : Fin N → Ωs → (S × A) × (S × A)} (hD_m : ∀ i, Measurable (D i))
    (hD_indep : iIndepFun D Pm)
    (hD_law : ∀ i, Pm.map (D i) = densityMeasure ((νS.prod νA).prod (νS.prod νA))
      (fun p ↦ saOccupancy νS νA P μ₀ γ πb p.1 * saTransitionDensity P π p.1 p.2))
    {repHat : Ωs → (S × A → FeatureVec d) × (S × A → FeatureVec d)}
    (hrepHat_mem : ∀ ωs, repHat ωs ∈ F)
    (hSaddle : ∀ ωs, IsCandidateSaddle νS νA
      (candidateSATransition (saOccupancy νS νA P μ₀ γ πb) (repHat ωs)) r μ₀ γ π
      (saOccupancy νS νA P μ₀ γ πb) (repHat ωs).1 (repHat ωs).2 (Θ (repHat ωs))
      (Ω (repHat ωs)))
    {eps : ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hclaim : 1 - δ / 2 ≤ Pm.real {ωs | repLearnL1Error νS νA (saOccupancy νS νA P μ₀ γ πb)
      (saTransitionDensity P π)
      (candidateSATransition (saOccupancy νS νA P μ₀ γ πb) (repHat ωs)) ≤ eps}) :
    let K₁ := (F.card : ℝ) * (1 + 2 * Rθ * Real.sqrt N) ^ d
    let K₂ := (F.card : ℝ) * ((1 + 2 * Rθ * Real.sqrt N) ^ d *
      (1 + 2 * Rω * Real.sqrt N / (1 - γ)) ^ d)
    1 - δ ≤ Pm.real {ωs | |spectralDICEEstimator r γ (repHat ωs).1 (repHat ωs).2 M₀
      (fun j ↦ initSeq j ωs) N (fun i ↦ D i ωs) (Θ (repHat ωs)) (Ω (repHat ωs)) -
      policyValue νS νA P r μ₀ γ π| ≤
      Real.sqrt (Real.log (8 * K₁ / δ) / (2 * (M₀ : ℝ))) +
        (2 * Cpi / (1 - γ)) * Real.sqrt (Real.log (8 * K₂ / δ) / (2 * (N : ℝ))) +
        2 * (((1 - γ + Cpi * (1 + γ)) * Bφ + Bμ) / Real.sqrt N) +
        (Cpi / (1 - γ) ^ 2) * eps} := by
  intro K₁ K₂
  have hF_ne : F.Nonempty := ⟨repStar, hF.1⟩
  have hF_m : ∀ rep ∈ F, Measurable rep.1 ∧ Measurable rep.2 := fun rep hrep ↦
    ⟨(hF.2 rep hrep).1, (hF.2 rep hrep).2.1⟩
  obtain ⟨bad, _, hbad_le, hgood⟩ := complexity_statistical_error_uniform_family_fullEmpirical_bad
    hP hr hμ₀ hγ₀ hγ₁ hπ hπb hconc.1 hRθ hRω hBφ0 hBμ0 F hF_ne hF_m hF_bdd Θ Ω hΘ_ne hΩ_ne
    hΘ_sub hΩ_sub hM₀ hN hI_m hI_indep hI_law hD_m hD_indep hD_law (half_pos hδ)
  have hprob : 1 - δ ≤ Pm.real ({ωs | repLearnL1Error νS νA (saOccupancy νS νA P μ₀ γ πb)
      (saTransitionDensity P π)
      (candidateSATransition (saOccupancy νS νA P μ₀ γ πb) (repHat ωs)) ≤ eps} ∩ badᶜ) := by
    simpa only [add_halves] using measureReal_inter_compl_ge hclaim hbad_le
  refine hprob.trans (measureReal_mono fun ωs ⟨hL1, hbad_c⟩ ↦ ?_)
  have hrH := hrepHat_mem ωs
  have hstat := hgood ωs hbad_c (repHat ωs) hrH
  rw [show 4 * K₁ / (δ / 2) = 8 * K₁ / δ by field_simp; ring,
    show 4 * K₂ / (δ / 2) = 8 * K₂ / δ by field_simp; ring] at hstat
  have hpop := pop_eval_sub_policyValue_le hP hr hμ₀ hγ₀ hγ₁ hπ hπb hconc.1 hconc
    (hF_m _ hrH) (hF.2 _ hrH).2.2 (hΘ_ne _ hrH) (hΩ_ne _ hrH)
    (fun θ hθ ↦ ((hΘ_sub _ hrH) hθ).1) (fun ω hω ↦ ((hΩ_sub _ hrH) hω).1)
    (hSaddle ωs) hL1
  exact (abs_sub_le _ _ _).trans ((add_le_add hstat hpop).trans_eq (by ring))

/-- **Main Theorem (`thm:main_theorem`, finite parameter grid `(Θ₀, Ω₀)` form)** conditioned on a
fixed learned candidate `(φHat, μPiHat)` with $L^1$ error $\le \varepsilon$ (e.g., via sample
splitting), yielding dimension-free $\sqrt{\log(|\Theta_0||\Omega_0|/\delta)/N}$ statistical
rate. -/
theorem spectralDICE_main_theorem_finite {P : S × A → S → ℝ} {r : S × A → ℝ} {μ₀ : S → ℝ} {γ : ℝ}
    {π πb : S → A → ℝ} {φHat μPiHat : S × A → FeatureVec d} {Cpi eps : ℝ}
    (hP : IsTransitionDensity νS P) (hr : IsBoundedReward r) (hμ₀ : IsProbDensity νS μ₀)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π) (hπb : IsPolicyDensity νA πb)
    (hconc : HasConcentratability (saOccupancy νS νA P μ₀ γ π)
      (saOccupancy νS νA P μ₀ γ πb) Cpi)
    (hφ_m : Measurable φHat) (hμPi_m : Measurable μPiHat)
    (hrep_prob : ∀ sa, IsProbDensity (νS.prod νA)
      (candidateSATransition (saOccupancy νS νA P μ₀ γ πb) (φHat, μPiHat) sa))
    {Θ₀ Ω₀ : Finset (FeatureVec d)} (hΘ₀_ne : Θ₀.Nonempty) (hΩ₀_ne : Ω₀.Nonempty)
    (hΘ₀_sub : ∀ θ ∈ Θ₀, θ ∈ dicePrimalDomain φHat γ)
    (hΩ₀_sub : ∀ ω ∈ Ω₀, ω ∈ diceDualDomain μPiHat Cpi)
    (hSaddle : IsCandidateSaddle νS νA
      (candidateSATransition (saOccupancy νS νA P μ₀ γ πb) (φHat, μPiHat)) r μ₀ γ π
      (saOccupancy νS νA P μ₀ γ πb) φHat μPiHat (Θ₀ : Set _) (Ω₀ : Set _))
    (hL1 : repLearnL1Error νS νA (saOccupancy νS νA P μ₀ γ πb) (saTransitionDensity P π)
      (candidateSATransition (saOccupancy νS νA P μ₀ γ πb) (φHat, μPiHat)) ≤ eps)
    {M₀ N : ℕ} (hM₀ : 0 < M₀) (hN : 0 < N)
    {initSeq : Fin M₀ → Ωs → S × A} (hI_m : ∀ j, Measurable (initSeq j))
    (hI_indep : iIndepFun initSeq Pm)
    (hI_law : ∀ j, Pm.map (initSeq j) = densityMeasure (νS.prod νA)
      (fun sa ↦ μ₀ sa.1 * π sa.1 sa.2))
    {D : Fin N → Ωs → (S × A) × (S × A)} (hD_m : ∀ i, Measurable (D i))
    (hD_indep : iIndepFun D Pm)
    (hD_law : ∀ i, Pm.map (D i) = densityMeasure ((νS.prod νA).prod (νS.prod νA))
      (fun p ↦ saOccupancy νS νA P μ₀ γ πb p.1 * saTransitionDensity P π p.1 p.2))
    {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ Pm.real {ωs | |spectralDICEEstimator r γ φHat μPiHat M₀ (fun j ↦ initSeq j ωs) N
      (fun i ↦ D i ωs) (Θ₀ : Set _) (Ω₀ : Set _) - policyValue νS νA P r μ₀ γ π| ≤
      Real.sqrt (Real.log (4 * (Θ₀.card : ℝ) / δ) / (2 * (M₀ : ℝ))) +
        (2 * Cpi / (1 - γ)) * Real.sqrt (Real.log (4 * (Θ₀.card : ℝ) * (Ω₀.card : ℝ) / δ) /
          (2 * (N : ℝ))) + (Cpi / (1 - γ) ^ 2) * eps} := by
  have hstat := complexity_statistical_error_finite_fullEmpirical hP hr hμ₀ hγ₀ hγ₁ hπ hπb hφ_m
    hμPi_m hconc.1 hΘ₀_ne hΩ₀_ne hΘ₀_sub hΩ₀_sub hM₀ hN hI_m hI_indep hI_law hD_m hD_indep hD_law
    hδ
  have hpop := pop_eval_sub_policyValue_le hP hr hμ₀ hγ₀ hγ₁ hπ hπb hconc.1 hconc
    ⟨hφ_m, hμPi_m⟩ hrep_prob hΘ₀_ne.to_set hΩ₀_ne.to_set hΘ₀_sub hΩ₀_sub hSaddle hL1
  refine hstat.trans (measureReal_mono fun ωs hωs ↦ ?_)
  exact (abs_sub_le _ _ _).trans ((add_le_add hωs hpop).trans_eq (by ring))

end MainTheorem

/-- Remark 1 uniform statistical error bound for empirical SpectralDICE (`alg:main`) over a
candidate family of size `Fcard` and closed-ball domains of radii `Rθ`, `Rω`. -/
@[expose, nolint defsWithUnderscore] noncomputable def spectralDICEStatError (d Fcard M₀ N : ℕ)
    (γ Cpi Rθ Rω Bφ Bμ δ : ℝ) : ℝ :=
  let K₁ := (Fcard : ℝ) * (1 + 2 * Rθ * Real.sqrt N) ^ d
  let K₂ := (Fcard : ℝ) * ((1 + 2 * Rθ * Real.sqrt N) ^ d *
    (1 + 2 * Rω * Real.sqrt N / (1 - γ)) ^ d)
  Real.sqrt (Real.log (8 * K₁ / δ) / (2 * (M₀ : ℝ))) +
    (2 * Cpi / (1 - γ)) * Real.sqrt (Real.log (8 * K₂ / δ) / (2 * (N : ℝ))) +
    2 * (((1 - γ + Cpi * (1 + γ)) * Bφ + Bμ) / Real.sqrt N)

lemma spectralDICEStatError_def (d Fcard M₀ N : ℕ) (γ Cpi Rθ Rω Bφ Bμ δ : ℝ) :
    spectralDICEStatError d Fcard M₀ N γ Cpi Rθ Rω Bφ Bμ δ =
      let K₁ := (Fcard : ℝ) * (1 + 2 * Rθ * Real.sqrt N) ^ d
      let K₂ := (Fcard : ℝ) * ((1 + 2 * Rθ * Real.sqrt N) ^ d *
        (1 + 2 * Rω * Real.sqrt N / (1 - γ)) ^ d)
      Real.sqrt (Real.log (8 * K₁ / δ) / (2 * (M₀ : ℝ))) +
        (2 * Cpi / (1 - γ)) * Real.sqrt (Real.log (8 * K₂ / δ) / (2 * (N : ℝ))) +
        2 * (((1 - γ + Cpi * (1 + γ)) * Bφ + Bμ) / Real.sqrt N) := by
  rfl

/-! ### OLS and NCE Sample Complexity Corollaries (`sections/A4-analysis.tex`) -/

section Corollaries

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {d : ℕ} {Ωs : Type*}
  [MeasurableSpace Ωs] {Pm : Measure Ωs} [IsProbabilityMeasure Pm]

/-- **Corollary: Sample complexity of OLS-based SpectralDICE** (`sections/A4-analysis.tex`,
probability-measure regression form with explicit density upper bounds $d^{\pi_b} \le B_d$ and
$\hat{P}^\pi \le B_P$). -/
theorem spectralDICE_ols_sample_complexity_regression {νS : Measure S} [IsProbabilityMeasure νS]
    {νA : Measure A} [IsProbabilityMeasure νA] {P : S × A → S → ℝ} {r : S × A → ℝ} {μ₀ : S → ℝ}
    {γ : ℝ} {π πb : S → A → ℝ}
    {repStar : (S × A → FeatureVec d) × (S × A → FeatureVec d)}
    {Cpi Bd BP CP Ccov Rθ Rω Bφ Bμ : ℝ}
    (hP : IsTransitionDensity νS P) (hr : IsBoundedReward r) (hμ₀ : IsProbDensity νS μ₀)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π) (hπb : IsPolicyDensity νA πb)
    (hconc : HasConcentratability (saOccupancy νS νA P μ₀ γ π)
      (saOccupancy νS νA P μ₀ γ πb) Cpi)
    (hdPib_le : ∀ sa, saOccupancy νS νA P μ₀ γ πb sa ≤ Bd)
    (hOLS : HasOLSRegularity (saTransitionDensity P π) (saOccupancy νS νA P μ₀ γ πb) CP Ccov)
    (hRθ : 0 ≤ Rθ) (hRω : 0 ≤ Rω) (hBφ0 : 0 ≤ Bφ) (hBμ0 : 0 ≤ Bμ)
    (F : Finset ((S × A → FeatureVec d) × (S × A → FeatureVec d)))
    (hF : IsRealizableFamily νS νA (saOccupancy νS νA P μ₀ γ πb) F repStar)
    (hPpi_eq : saTransitionDensity P π =
      candidateSATransition (saOccupancy νS νA P μ₀ γ πb) repStar)
    (hPhat_le : ∀ rep ∈ F, ∀ sa sa',
      candidateSATransition (saOccupancy νS νA P μ₀ γ πb) rep sa sa' ≤ BP)
    (hF_bdd : ∀ rep ∈ F, (∀ sa, ‖rep.1 sa‖ ≤ Bφ) ∧ (∀ sa, ‖rep.2 sa‖ ≤ Bμ))
    (Θ Ω : (S × A → FeatureVec d) × (S × A → FeatureVec d) → Set (FeatureVec d))
    (hΘ_ne : ∀ rep ∈ F, (Θ rep).Nonempty) (hΩ_ne : ∀ rep ∈ F, (Ω rep).Nonempty)
    (hΘ_sub : ∀ rep ∈ F, Θ rep ⊆ dicePrimalDomain rep.1 γ ∩ Metric.closedBall 0 Rθ)
    (hΩ_sub : ∀ rep ∈ F, Ω rep ⊆ diceDualDomain rep.2 Cpi ∩ Metric.closedBall 0 Rω)
    {M₀ N : ℕ} (hM₀ : 0 < M₀) (hN : 0 < N)
    {XYseq : Fin N → Ωs → ((S × A) × (S × A)) × ℝ} (hXY_meas : ∀ i, Measurable (XYseq i))
    (hindep : iIndepFun XYseq Pm)
    (hlawX : ∀ i, Pm.map (fun ωs ↦ (XYseq i ωs).1) = (νS.prod νA).prod (νS.prod νA))
    (hdet : ∀ i, ∀ᵐ ωs ∂Pm, (XYseq i ωs).2 = olsRepFunction (saOccupancy νS νA P μ₀ γ πb) repStar
      (XYseq i ωs).1.1 (XYseq i ωs).1.2)
    {repHat : Ωs → (S × A → FeatureVec d) × (S × A → FeatureVec d)}
    (hrepHat_mem : ∀ ωs, repHat ωs ∈ F)
    (herm : ∀ ωs, ∀ rep ∈ F,
      ((N : ℝ)⁻¹ * ∑ i : Fin N, (olsRepFunction (saOccupancy νS νA P μ₀ γ πb) (repHat ωs)
        (XYseq i ωs).1.1 (XYseq i ωs).1.2 - (XYseq i ωs).2) ^ 2) ≤
      ((N : ℝ)⁻¹ * ∑ i : Fin N, (olsRepFunction (saOccupancy νS νA P μ₀ γ πb) rep
        (XYseq i ωs).1.1 (XYseq i ωs).1.2 - (XYseq i ωs).2) ^ 2))
    {initSeq : Fin M₀ → Ωs → S × A} (hI_m : ∀ j, Measurable (initSeq j))
    (hI_indep : iIndepFun initSeq Pm)
    (hI_law : ∀ j, Pm.map (initSeq j) = densityMeasure (νS.prod νA)
      (fun sa ↦ μ₀ sa.1 * π sa.1 sa.2))
    {D : Fin N → Ωs → (S × A) × (S × A)} (hD_m : ∀ i, Measurable (D i))
    (hD_indep : iIndepFun D Pm)
    (hD_law : ∀ i, Pm.map (D i) = densityMeasure ((νS.prod νA).prod (νS.prod νA))
      (fun p ↦ saOccupancy νS νA P μ₀ γ πb p.1 * saTransitionDensity P π p.1 p.2))
    (hSaddle : ∀ ωs, IsCandidateSaddle νS νA
      (candidateSATransition (saOccupancy νS νA P μ₀ γ πb) (repHat ωs)) r μ₀ γ π
      (saOccupancy νS νA P μ₀ γ πb) (repHat ωs).1 (repHat ωs).2 (Θ (repHat ωs))
      (Ω (repHat ωs)))
    {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ Pm.real {ωs | |spectralDICEEstimator r γ (repHat ωs).1 (repHat ωs).2 M₀
      (fun j ↦ initSeq j ωs) N (fun i ↦ D i ωs) (Θ (repHat ωs)) (Ω (repHat ωs)) -
      policyValue νS νA P r μ₀ γ π| ≤
      spectralDICEStatError d F.card M₀ N γ Cpi Rθ Rω Bφ Bμ δ +
        (Cpi / (1 - γ) ^ 2) * (Real.sqrt (Bd * CP *
          (8 * BP ^ 2 * Ccov + (4 / 3) * BP * Real.sqrt Ccov)) *
          Real.sqrt (Real.log (2 * (F.card : ℝ) / δ) / (N : ℝ)))} := by
  have hdPib := isProbDensity_saOccupancy hP hμ₀ hγ₀ hγ₁ hπb
  have hols := ols_learning_error_regression hdPib hdPib_le hF hPpi_eq hOLS hPhat_le hN
    hXY_meas hindep hlawX hdet hrepHat_mem herm (half_pos hδ)
  rw [show (F.card : ℝ) / (δ / 2) = 2 * (F.card : ℝ) / δ by field_simp] at hols
  exact spectralDICE_main_theorem_fullEmpirical hP hr hμ₀ hγ₀ hγ₁ hπ hπb hconc hRθ hRω hBφ0 hBμ0
    F hF hF_bdd Θ Ω hΘ_ne hΩ_ne hΘ_sub hΩ_sub hM₀ hN hI_m hI_indep hI_law hD_m hD_indep hD_law
    hrepHat_mem hSaddle hδ (by simpa only [repLearnL1Error_def] using hols)

/-- **Corollary: Discrete `Measure.count` sample complexity of OLS-based SpectralDICE**. -/
theorem spectralDICE_ols_sample_complexity_count [Fintype S] [Fintype A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A] {P : S × A → S → ℝ}
    {r : S × A → ℝ} {μ₀ : S → ℝ} {γ : ℝ} {π πb : S → A → ℝ}
    {repStar : (S × A → FeatureVec d) × (S × A → FeatureVec d)}
    {Cpi CP Ccov Rθ Rω Bφ Bμ : ℝ}
    (hP : IsTransitionDensity Measure.count P) (hr : IsBoundedReward r)
    (hμ₀ : IsProbDensity Measure.count μ₀) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hπ : IsPolicyDensity Measure.count π) (hπb : IsPolicyDensity Measure.count πb)
    (hconc : HasConcentratability (saOccupancy Measure.count Measure.count P μ₀ γ π)
      (saOccupancy Measure.count Measure.count P μ₀ γ πb) Cpi)
    (hOLS : HasOLSRegularity (saTransitionDensity P π)
      (saOccupancy Measure.count Measure.count P μ₀ γ πb) CP Ccov)
    (hRθ : 0 ≤ Rθ) (hRω : 0 ≤ Rω) (hBφ0 : 0 ≤ Bφ) (hBμ0 : 0 ≤ Bμ)
    (F : Finset ((S × A → FeatureVec d) × (S × A → FeatureVec d)))
    (hF : IsRealizableFamily Measure.count Measure.count
      (saOccupancy Measure.count Measure.count P μ₀ γ πb) F repStar)
    (hPpi_eq : saTransitionDensity P π =
      candidateSATransition (saOccupancy Measure.count Measure.count P μ₀ γ πb) repStar)
    (hF_bdd : ∀ rep ∈ F, (∀ sa, ‖rep.1 sa‖ ≤ Bφ) ∧ (∀ sa, ‖rep.2 sa‖ ≤ Bμ))
    (Θ Ω : (S × A → FeatureVec d) × (S × A → FeatureVec d) → Set (FeatureVec d))
    (hΘ_ne : ∀ rep ∈ F, (Θ rep).Nonempty) (hΩ_ne : ∀ rep ∈ F, (Ω rep).Nonempty)
    (hΘ_sub : ∀ rep ∈ F, Θ rep ⊆ dicePrimalDomain rep.1 γ ∩ Metric.closedBall 0 Rθ)
    (hΩ_sub : ∀ rep ∈ F, Ω rep ⊆ diceDualDomain rep.2 Cpi ∩ Metric.closedBall 0 Rω)
    {M₀ N : ℕ} (hM₀ : 0 < M₀) (hN : 0 < N)
    {XYseq : Fin N → Ωs → ((S × A) × (S × A)) × ℝ} (hXY_meas : ∀ i, Measurable (XYseq i))
    (hindep : iIndepFun XYseq Pm)
    (hlawX : ∀ i, Pm.map (fun ωs ↦ (XYseq i ωs).1) = (((Fintype.card S * Fintype.card A : ℕ) ^ 2 :
      ℝ≥0∞)⁻¹) • ((Measure.count.prod Measure.count).prod (Measure.count.prod Measure.count)))
    (hdet : ∀ i, ∀ᵐ ωs ∂Pm, (XYseq i ωs).2 = olsRepFunction
      (saOccupancy Measure.count Measure.count P μ₀ γ πb) repStar (XYseq i ωs).1.1
      (XYseq i ωs).1.2)
    {repHat : Ωs → (S × A → FeatureVec d) × (S × A → FeatureVec d)}
    (hrepHat_mem : ∀ ωs, repHat ωs ∈ F)
    (herm : ∀ ωs, ∀ rep ∈ F,
      ((N : ℝ)⁻¹ * ∑ i : Fin N, (olsRepFunction
        (saOccupancy Measure.count Measure.count P μ₀ γ πb) (repHat ωs) (XYseq i ωs).1.1
        (XYseq i ωs).1.2 - (XYseq i ωs).2) ^ 2) ≤
      ((N : ℝ)⁻¹ * ∑ i : Fin N, (olsRepFunction
        (saOccupancy Measure.count Measure.count P μ₀ γ πb) rep (XYseq i ωs).1.1
        (XYseq i ωs).1.2 - (XYseq i ωs).2) ^ 2))
    {initSeq : Fin M₀ → Ωs → S × A} (hI_m : ∀ j, Measurable (initSeq j))
    (hI_indep : iIndepFun initSeq Pm)
    (hI_law : ∀ j, Pm.map (initSeq j) = densityMeasure (Measure.count.prod Measure.count)
      (fun sa ↦ μ₀ sa.1 * π sa.1 sa.2))
    {D : Fin N → Ωs → (S × A) × (S × A)} (hD_m : ∀ i, Measurable (D i))
    (hD_indep : iIndepFun D Pm)
    (hD_law : ∀ i, Pm.map (D i) =
      densityMeasure ((Measure.count.prod Measure.count).prod (Measure.count.prod Measure.count))
        (fun p ↦ saOccupancy Measure.count Measure.count P μ₀ γ πb p.1 *
          saTransitionDensity P π p.1 p.2))
    (hSaddle : ∀ ωs, IsCandidateSaddle Measure.count Measure.count
      (candidateSATransition (saOccupancy Measure.count Measure.count P μ₀ γ πb) (repHat ωs))
      r μ₀ γ π (saOccupancy Measure.count Measure.count P μ₀ γ πb) (repHat ωs).1 (repHat ωs).2
      (Θ (repHat ωs)) (Ω (repHat ωs)))
    {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ Pm.real {ωs | |spectralDICEEstimator r γ (repHat ωs).1 (repHat ωs).2 M₀
      (fun j ↦ initSeq j ωs) N (fun i ↦ D i ωs) (Θ (repHat ωs)) (Ω (repHat ωs)) -
      policyValue Measure.count Measure.count P r μ₀ γ π| ≤
      spectralDICEStatError d F.card M₀ N γ Cpi Rθ Rω Bφ Bμ δ +
        (Cpi / (1 - γ) ^ 2) * (Real.sqrt ((Fintype.card S * Fintype.card A : ℝ) ^ 2 * CP *
          (8 * Ccov + (4 / 3) * Real.sqrt Ccov)) *
          Real.sqrt (Real.log (2 * (F.card : ℝ) / δ) / (N : ℝ)))} := by
  have hdPib := isProbDensity_saOccupancy hP hμ₀ hγ₀ hγ₁ hπb
  have hols := ols_learning_error_regression_count hdPib hF hPpi_eq hOLS hN hXY_meas hindep
    hlawX hdet hrepHat_mem herm (half_pos hδ)
  rw [show (F.card : ℝ) / (δ / 2) = 2 * (F.card : ℝ) / δ by field_simp] at hols
  exact spectralDICE_main_theorem_fullEmpirical hP hr hμ₀ hγ₀ hγ₁ hπ hπb hconc hRθ hRω hBφ0 hBμ0
    F hF hF_bdd Θ Ω hΘ_ne hΩ_ne hΘ_sub hΩ_sub hM₀ hN hI_m hI_indep hI_law hD_m hD_indep hD_law
    hrepHat_mem hSaddle hδ (by simpa only [repLearnL1Error_def] using hols)

/-- **Corollary: Contrastive-OLS sample complexity of SpectralDICE** (`eq:OLS_objective` ERM). -/
theorem spectralDICE_ols_sample_complexity_contrastive {νS : Measure S} [SigmaFinite νS]
    {νA : Measure A} [SigmaFinite νA] {P : S × A → S → ℝ} {r : S × A → ℝ} {μ₀ : S → ℝ}
    {γ : ℝ} {π πb : S → A → ℝ}
    {repStar : (S × A → FeatureVec d) × (S × A → FeatureVec d)}
    {Cpi CP Ccov M Rθ Rω Bφ Bμ : ℝ}
    (hP : IsTransitionDensity νS P) (hr : IsBoundedReward r) (hμ₀ : IsProbDensity νS μ₀)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π) (hπb : IsPolicyDensity νA πb)
    (hconc : HasConcentratability (saOccupancy νS νA P μ₀ γ π)
      (saOccupancy νS νA P μ₀ γ πb) Cpi)
    (hdPib_le_one : ∀ sa, saOccupancy νS νA P μ₀ γ πb sa ≤ 1)
    (hOLS : HasOLSRegularity (saTransitionDensity P π) (saOccupancy νS νA P μ₀ γ πb) CP Ccov)
    (hRθ : 0 ≤ Rθ) (hRω : 0 ≤ Rω) (hBφ0 : 0 ≤ Bφ) (hBμ0 : 0 ≤ Bμ)
    (F : Finset ((S × A → FeatureVec d) × (S × A → FeatureVec d)))
    (hF : IsRealizableFamily νS νA (saOccupancy νS νA P μ₀ γ πb) F repStar)
    (hPpi_eq : saTransitionDensity P π =
      candidateSATransition (saOccupancy νS νA P μ₀ γ πb) repStar)
    (hInner_le : ∀ rep ∈ F, ∀ sa sa', ⟪rep.1 sa, rep.2 sa'⟫_ℝ ≤ M)
    (hF_bdd : ∀ rep ∈ F, (∀ sa, ‖rep.1 sa‖ ≤ Bφ) ∧ (∀ sa, ‖rep.2 sa‖ ≤ Bμ))
    (Θ Ω : (S × A → FeatureVec d) × (S × A → FeatureVec d) → Set (FeatureVec d))
    (hΘ_ne : ∀ rep ∈ F, (Θ rep).Nonempty) (hΩ_ne : ∀ rep ∈ F, (Ω rep).Nonempty)
    (hΘ_sub : ∀ rep ∈ F, Θ rep ⊆ dicePrimalDomain rep.1 γ ∩ Metric.closedBall 0 Rθ)
    (hΩ_sub : ∀ rep ∈ F, Ω rep ⊆ diceDualDomain rep.2 Cpi ∩ Metric.closedBall 0 Rω)
    {M₀ N : ℕ} (hM₀ : 0 < M₀) (hN : 0 < N)
    {posPairs negPairs : Fin N → Ωs → (S × A) × (S × A)}
    (hpos_meas : ∀ i, Measurable (posPairs i)) (hneg_meas : ∀ i, Measurable (negPairs i))
    (hpos_indep : iIndepFun posPairs Pm) (hneg_indep : iIndepFun negPairs Pm)
    (hpos_law : ∀ i, Pm.map (posPairs i) = densityMeasure ((νS.prod νA).prod (νS.prod νA))
      (fun p ↦ saOccupancy νS νA P μ₀ γ πb p.1 * saTransitionDensity P π p.1 p.2))
    (hneg_law : ∀ i, Pm.map (negPairs i) =
      (densityMeasure (νS.prod νA) (saOccupancy νS νA P μ₀ γ πb)).prod
        (densityMeasure (νS.prod νA) (saOccupancy νS νA P μ₀ γ πb)))
    {repHat : Ωs → (S × A → FeatureVec d) × (S × A → FeatureVec d)}
    (hrepHat_mem : ∀ ωs, repHat ωs ∈ F)
    (herm : ∀ ωs, ∀ rep ∈ F,
      olsEmpiricalContrastive N (fun i ↦ posPairs i ωs) (fun i ↦ negPairs i ωs) (repHat ωs) ≤
        olsEmpiricalContrastive N (fun i ↦ posPairs i ωs) (fun i ↦ negPairs i ωs) rep)
    {initSeq : Fin M₀ → Ωs → S × A} (hI_m : ∀ j, Measurable (initSeq j))
    (hI_indep : iIndepFun initSeq Pm)
    (hI_law : ∀ j, Pm.map (initSeq j) = densityMeasure (νS.prod νA)
      (fun sa ↦ μ₀ sa.1 * π sa.1 sa.2))
    {D : Fin N → Ωs → (S × A) × (S × A)} (hD_m : ∀ i, Measurable (D i))
    (hD_indep : iIndepFun D Pm)
    (hD_law : ∀ i, Pm.map (D i) = densityMeasure ((νS.prod νA).prod (νS.prod νA))
      (fun p ↦ saOccupancy νS νA P μ₀ γ πb p.1 * saTransitionDensity P π p.1 p.2))
    (hSaddle : ∀ ωs, IsCandidateSaddle νS νA
      (candidateSATransition (saOccupancy νS νA P μ₀ γ πb) (repHat ωs)) r μ₀ γ π
      (saOccupancy νS νA P μ₀ γ πb) (repHat ωs).1 (repHat ωs).2 (Θ (repHat ωs))
      (Ω (repHat ωs)))
    {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ Pm.real {ωs | |spectralDICEEstimator r γ (repHat ωs).1 (repHat ωs).2 M₀
      (fun j ↦ initSeq j ωs) N (fun i ↦ D i ωs) (Θ (repHat ωs)) (Ω (repHat ωs)) -
      policyValue νS νA P r μ₀ γ π| ≤
      spectralDICEStatError d F.card M₀ N γ Cpi Rθ Rω Bφ Bμ δ +
        (Cpi / (1 - γ) ^ 2) * Real.sqrt (CP * (2 * (M ^ 2 + 2 * M) *
          Real.sqrt (Real.log (8 * (F.card : ℝ) / δ) / (2 * (N : ℝ)))))} := by
  have hdPib := isProbDensity_saOccupancy hP hμ₀ hγ₀ hγ₁ hπb
  have hols := ols_contrastive_learning_error hdPib hdPib_le_one hF hPpi_eq hOLS hInner_le hN
    hpos_meas hneg_meas hpos_indep hneg_indep hpos_law hneg_law hrepHat_mem herm (half_pos hδ)
  rw [show 4 * (F.card : ℝ) / (δ / 2) = 8 * (F.card : ℝ) / δ by field_simp; ring] at hols
  exact spectralDICE_main_theorem_fullEmpirical hP hr hμ₀ hγ₀ hγ₁ hπ hπb hconc hRθ hRω hBφ0 hBμ0
    F hF hF_bdd Θ Ω hΘ_ne hΩ_ne hΘ_sub hΩ_sub hM₀ hN hI_m hI_indep hI_law hD_m hD_indep hD_law
    hrepHat_mem hSaddle hδ (by simpa only [repLearnL1Error_def] using hols)

/-- **Corollary: Sample complexity of NCE-based SpectralDICE** (`sections/A4-analysis.tex`). -/
theorem spectralDICE_nce_sample_complexity {νS : Measure S} [SigmaFinite νS] {νA : Measure A}
    [SigmaFinite νA] {P : S × A → S → ℝ} {r : S × A → ℝ} {μ₀ : S → ℝ} {γ : ℝ}
    {π πb : S → A → ℝ} {repStar : (S × A → FeatureVec d) × (S × A → FeatureVec d)}
    {Cpi Cd Rθ Rω Bφ Bμ : ℝ} (hP : IsTransitionDensity νS P) (hr : IsBoundedReward r)
    (hμ₀ : IsProbDensity νS μ₀) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π)
    (hπb : IsPolicyDensity νA πb)
    (hconc : HasConcentratability (saOccupancy νS νA P μ₀ γ π)
      (saOccupancy νS νA P μ₀ γ πb) Cpi)
    (hNCE : HasNCERegularity (saOccupancy νS νA P μ₀ γ πb) Cd)
    (hRθ : 0 ≤ Rθ) (hRω : 0 ≤ Rω) (hBφ0 : 0 ≤ Bφ) (hBμ0 : 0 ≤ Bμ)
    (F : Finset ((S × A → FeatureVec d) × (S × A → FeatureVec d)))
    (hF : IsRealizableFamily νS νA (saOccupancy νS νA P μ₀ γ πb) F repStar)
    (hPpi_eq : saTransitionDensity P π =
      candidateSATransition (saOccupancy νS νA P μ₀ γ πb) repStar)
    (hPhat_le_one : ∀ rep ∈ F, ∀ sa sa',
      candidateSATransition (saOccupancy νS νA P μ₀ γ πb) rep sa sa' ≤ 1)
    (hF_bdd : ∀ rep ∈ F, (∀ sa, ‖rep.1 sa‖ ≤ Bφ) ∧ (∀ sa, ‖rep.2 sa‖ ≤ Bμ))
    (Θ Ω : (S × A → FeatureVec d) × (S × A → FeatureVec d) → Set (FeatureVec d))
    (hΘ_ne : ∀ rep ∈ F, (Θ rep).Nonempty) (hΩ_ne : ∀ rep ∈ F, (Ω rep).Nonempty)
    (hΘ_sub : ∀ rep ∈ F, Θ rep ⊆ dicePrimalDomain rep.1 γ ∩ Metric.closedBall 0 Rθ)
    (hΩ_sub : ∀ rep ∈ F, Ω rep ⊆ diceDualDomain rep.2 Cpi ∩ Metric.closedBall 0 Rω)
    {M₀ N : ℕ} (hM₀ : 0 < M₀) (hN : 0 < N)
    {saSeq saNextSeq : ℕ → Ωs → S × A} {ySeq : ℕ → Ωs → Bool}
    (hXY_meas : ∀ i < N, Measurable (fun ωs ↦ (saSeq i ωs, (saNextSeq i ωs, ySeq i ωs))))
    (hindep : iIndepFun (fun (i : Fin N) ωs ↦ (saSeq i ωs, (saNextSeq i ωs, ySeq i ωs))) Pm)
    (hlaw : ∀ i < N, ∀ h : (S × A) × ((S × A) × Bool) → ℝ, Measurable h → (∀ z, 0 ≤ h z) →
      (∃ B, ∀ z, h z ≤ B) → ∫ ωs, h (saSeq i ωs, (saNextSeq i ωs, ySeq i ωs)) ∂Pm =
        ∫ sa, (∫ p, h (sa, p) * nceJointCondDensity
          (nceSamplingDist (saTransitionDensity P π) (saOccupancy νS νA P μ₀ γ πb))
          (nceInnerScore repStar) sa p ∂((νS.prod νA).prod Measure.count))
          ∂(densityMeasure (νS.prod νA) (saOccupancy νS νA P μ₀ γ πb)))
    {repHat : Ωs → (S × A → FeatureVec d) × (S × A → FeatureVec d)}
    (hrepHat_mem : ∀ ωs, repHat ωs ∈ F)
    (hfHat_pos : ∀ᵐ ωs ∂Pm, ∀ i < N, 0 < nceClassifierProb (nceInnerScore (repHat ωs))
      (saSeq i ωs) (saNextSeq i ωs) (ySeq i ωs))
    (hlog_mle : ∀ᵐ ωs ∂Pm, ∀ rep ∈ F, ∑ i ∈ Finset.range N, Real.log (nceClassifierProb
      (nceInnerScore rep) (saSeq i ωs) (saNextSeq i ωs) (ySeq i ωs)) ≤ ∑ i ∈ Finset.range N,
      Real.log (nceClassifierProb (nceInnerScore (repHat ωs)) (saSeq i ωs) (saNextSeq i ωs)
        (ySeq i ωs)))
    {initSeq : Fin M₀ → Ωs → S × A} (hI_m : ∀ j, Measurable (initSeq j))
    (hI_indep : iIndepFun initSeq Pm)
    (hI_law : ∀ j, Pm.map (initSeq j) = densityMeasure (νS.prod νA)
      (fun sa ↦ μ₀ sa.1 * π sa.1 sa.2))
    {D : Fin N → Ωs → (S × A) × (S × A)} (hD_m : ∀ i, Measurable (D i))
    (hD_indep : iIndepFun D Pm)
    (hD_law : ∀ i, Pm.map (D i) = densityMeasure ((νS.prod νA).prod (νS.prod νA))
      (fun p ↦ saOccupancy νS νA P μ₀ γ πb p.1 * saTransitionDensity P π p.1 p.2))
    (hSaddle : ∀ ωs, IsCandidateSaddle νS νA
      (candidateSATransition (saOccupancy νS νA P μ₀ γ πb) (repHat ωs)) r μ₀ γ π
      (saOccupancy νS νA P μ₀ γ πb) (repHat ωs).1 (repHat ωs).2 (Θ (repHat ωs))
      (Ω (repHat ωs)))
    {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ Pm.real {ωs | |spectralDICEEstimator r γ (repHat ωs).1 (repHat ωs).2 M₀
      (fun j ↦ initSeq j ωs) N (fun i ↦ D i ωs) (Θ (repHat ωs)) (Ω (repHat ωs)) -
      policyValue νS νA P r μ₀ γ π| ≤
      spectralDICEStatError d F.card M₀ N γ Cpi Rθ Rω Bφ Bμ δ +
        (Cpi / (1 - γ) ^ 2) * (2 * Real.sqrt 2 * (1 + Cd) *
          Real.sqrt (Real.log (2 * (F.card : ℝ) / δ) / (N : ℝ)))} := by
  have hdPib := isProbDensity_saOccupancy hP hμ₀ hγ₀ hγ₁ hπb
  have hnce := nce_learning_error hdPib hF hPpi_eq hNCE hPhat_le_one hN hXY_meas hindep hlaw
    hrepHat_mem hfHat_pos hlog_mle (half_pos hδ)
  rw [show (F.card : ℝ) / (δ / 2) = 2 * (F.card : ℝ) / δ by field_simp] at hnce
  exact spectralDICE_main_theorem_fullEmpirical hP hr hμ₀ hγ₀ hγ₁ hπ hπb hconc hRθ hRω hBφ0 hBμ0
    F hF hF_bdd Θ Ω hΘ_ne hΩ_ne hΘ_sub hΩ_sub hM₀ hN hI_m hI_indep hI_law hD_m hD_indep hD_law
    hrepHat_mem hSaddle hδ (by simpa only [repLearnL1Error_def] using hnce)

/-- **Corollary: Discrete `Measure.count` sample complexity of NCE-based SpectralDICE**. -/
theorem spectralDICE_nce_sample_complexity_count [Countable S] [Countable A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A] {P : S × A → S → ℝ}
    {r : S × A → ℝ} {μ₀ : S → ℝ} {γ : ℝ} {π πb : S → A → ℝ}
    {repStar : (S × A → FeatureVec d) × (S × A → FeatureVec d)}
    {Cpi Cd Rθ Rω Bφ Bμ : ℝ} (hP : IsTransitionDensity Measure.count P)
    (hr : IsBoundedReward r) (hμ₀ : IsProbDensity Measure.count μ₀) (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (hπ : IsPolicyDensity Measure.count π) (hπb : IsPolicyDensity Measure.count πb)
    (hconc : HasConcentratability (saOccupancy Measure.count Measure.count P μ₀ γ π)
      (saOccupancy Measure.count Measure.count P μ₀ γ πb) Cpi)
    (hNCE : HasNCERegularity (saOccupancy Measure.count Measure.count P μ₀ γ πb) Cd)
    (hRθ : 0 ≤ Rθ) (hRω : 0 ≤ Rω) (hBφ0 : 0 ≤ Bφ) (hBμ0 : 0 ≤ Bμ)
    (F : Finset ((S × A → FeatureVec d) × (S × A → FeatureVec d)))
    (hF : IsRealizableFamily Measure.count Measure.count
      (saOccupancy Measure.count Measure.count P μ₀ γ πb) F repStar)
    (hPpi_eq : saTransitionDensity P π =
      candidateSATransition (saOccupancy Measure.count Measure.count P μ₀ γ πb) repStar)
    (hF_bdd : ∀ rep ∈ F, (∀ sa, ‖rep.1 sa‖ ≤ Bφ) ∧ (∀ sa, ‖rep.2 sa‖ ≤ Bμ))
    (Θ Ω : (S × A → FeatureVec d) × (S × A → FeatureVec d) → Set (FeatureVec d))
    (hΘ_ne : ∀ rep ∈ F, (Θ rep).Nonempty) (hΩ_ne : ∀ rep ∈ F, (Ω rep).Nonempty)
    (hΘ_sub : ∀ rep ∈ F, Θ rep ⊆ dicePrimalDomain rep.1 γ ∩ Metric.closedBall 0 Rθ)
    (hΩ_sub : ∀ rep ∈ F, Ω rep ⊆ diceDualDomain rep.2 Cpi ∩ Metric.closedBall 0 Rω)
    {M₀ N : ℕ} (hM₀ : 0 < M₀) (hN : 0 < N)
    {saSeq saNextSeq : ℕ → Ωs → S × A} {ySeq : ℕ → Ωs → Bool}
    (hXY_meas : ∀ i < N, Measurable (fun ωs ↦ (saSeq i ωs, (saNextSeq i ωs, ySeq i ωs))))
    (hindep : iIndepFun (fun (i : Fin N) ωs ↦ (saSeq i ωs, (saNextSeq i ωs, ySeq i ωs))) Pm)
    (hlaw : ∀ i < N, ∀ h : (S × A) × ((S × A) × Bool) → ℝ, Measurable h → (∀ z, 0 ≤ h z) →
      (∃ B, ∀ z, h z ≤ B) → ∫ ωs, h (saSeq i ωs, (saNextSeq i ωs, ySeq i ωs)) ∂Pm =
        ∫ sa, (∫ p, h (sa, p) * nceJointCondDensity
          (nceSamplingDist (saTransitionDensity P π)
            (saOccupancy Measure.count Measure.count P μ₀ γ πb))
          (nceInnerScore repStar) sa p
          ∂((Measure.count.prod Measure.count).prod Measure.count))
          ∂(densityMeasure (Measure.count.prod Measure.count)
            (saOccupancy Measure.count Measure.count P μ₀ γ πb)))
    {repHat : Ωs → (S × A → FeatureVec d) × (S × A → FeatureVec d)}
    (hrepHat_mem : ∀ ωs, repHat ωs ∈ F)
    (hfHat_pos : ∀ᵐ ωs ∂Pm, ∀ i < N, 0 < nceClassifierProb (nceInnerScore (repHat ωs))
      (saSeq i ωs) (saNextSeq i ωs) (ySeq i ωs))
    (hlog_mle : ∀ᵐ ωs ∂Pm, ∀ rep ∈ F, ∑ i ∈ Finset.range N, Real.log (nceClassifierProb
      (nceInnerScore rep) (saSeq i ωs) (saNextSeq i ωs) (ySeq i ωs)) ≤ ∑ i ∈ Finset.range N,
      Real.log (nceClassifierProb (nceInnerScore (repHat ωs)) (saSeq i ωs) (saNextSeq i ωs)
        (ySeq i ωs)))
    {initSeq : Fin M₀ → Ωs → S × A} (hI_m : ∀ j, Measurable (initSeq j))
    (hI_indep : iIndepFun initSeq Pm)
    (hI_law : ∀ j, Pm.map (initSeq j) = densityMeasure (Measure.count.prod Measure.count)
      (fun sa ↦ μ₀ sa.1 * π sa.1 sa.2))
    {D : Fin N → Ωs → (S × A) × (S × A)} (hD_m : ∀ i, Measurable (D i))
    (hD_indep : iIndepFun D Pm)
    (hD_law : ∀ i, Pm.map (D i) =
      densityMeasure ((Measure.count.prod Measure.count).prod (Measure.count.prod Measure.count))
        (fun p ↦ saOccupancy Measure.count Measure.count P μ₀ γ πb p.1 *
          saTransitionDensity P π p.1 p.2))
    (hSaddle : ∀ ωs, IsCandidateSaddle Measure.count Measure.count
      (candidateSATransition (saOccupancy Measure.count Measure.count P μ₀ γ πb) (repHat ωs))
      r μ₀ γ π (saOccupancy Measure.count Measure.count P μ₀ γ πb) (repHat ωs).1 (repHat ωs).2
      (Θ (repHat ωs)) (Ω (repHat ωs)))
    {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ Pm.real {ωs | |spectralDICEEstimator r γ (repHat ωs).1 (repHat ωs).2 M₀
      (fun j ↦ initSeq j ωs) N (fun i ↦ D i ωs) (Θ (repHat ωs)) (Ω (repHat ωs)) -
      policyValue Measure.count Measure.count P r μ₀ γ π| ≤
      spectralDICEStatError d F.card M₀ N γ Cpi Rθ Rω Bφ Bμ δ +
        (Cpi / (1 - γ) ^ 2) * (2 * Real.sqrt 2 * (1 + Cd) *
          Real.sqrt (Real.log (2 * (F.card : ℝ) / δ) / (N : ℝ)))} := by
  have hdPib := isProbDensity_saOccupancy hP hμ₀ hγ₀ hγ₁ hπb
  have hnce := nce_learning_error_count hdPib hF hPpi_eq hNCE hN hXY_meas hindep hlaw
    hrepHat_mem hfHat_pos hlog_mle (half_pos hδ)
  rw [show (F.card : ℝ) / (δ / 2) = 2 * (F.card : ℝ) / δ by field_simp] at hnce
  exact spectralDICE_main_theorem_fullEmpirical hP hr hμ₀ hγ₀ hγ₁ hπ hπb hconc hRθ hRω hBφ0 hBμ0
    F hF hF_bdd Θ Ω hΘ_ne hΩ_ne hΘ_sub hΩ_sub hM₀ hN hI_m hI_indep hI_law hD_m hD_indep hD_law
    hrepHat_mem hSaddle hδ (by simpa only [repLearnL1Error_def] using hnce)

end Corollaries

/-! ### Geometric-Horizon Trajectory Sampling (`Remark: Sampling the dataset`) -/

section TrajectorySampling

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- Step-`t` marginal of the Markov trajectory `saTrajectoryLaw μ₀ hP hπb` has density
`stateStepDensityENNReal ... t sa.1 * ENNReal.ofReal (πb sa.1 sa.2)` against `νS.prod νA`. -/
theorem saTrajectoryLaw_map_eval_eq_withDensity {νS : Measure S} [SigmaFinite νS]
    {νA : Measure A} [SigmaFinite νA] {P : S × A → S → ℝ} {μ₀ : S → ℝ} {πb : S → A → ℝ}
    (hP : IsTransitionDensity νS P) (hμ₀ : IsProbDensity νS μ₀)
    (hπb : IsPolicyDensity νA πb) :
    ∀ t : ℕ, (saTrajectoryLaw μ₀ hP hπb).map (fun τ ↦ τ t) =
      (νS.prod νA).withDensity (fun sa ↦
        stateStepDensityENNReal νS νA P μ₀ πb t sa.1 * ENNReal.ofReal (πb sa.1 sa.2))
  | 0 => by
      rw [saTrajectoryLaw_map_eval_zero, densityMeasure_def]
      refine withDensity_congr_ae (ae_of_all _ fun sa ↦ ?_)
      simp only [stateStepDensityENNReal_zero, ENNReal.ofReal_mul (hμ₀.nonneg sa.1)]
  | t + 1 => by
      have ih := saTrajectoryLaw_map_eval_eq_withDensity hP hμ₀ hπb t
      rw [saTrajectoryLaw_map_eval_succ, ih]
      let dt : S × A → ℝ≥0∞ := fun sa ↦
        stateStepDensityENNReal νS νA P μ₀ πb t sa.1 * ENNReal.ofReal (πb sa.1 sa.2)
      have hdt_m : Measurable dt :=
        ((measurable_stateStepDensityENNReal (νS := νS) (νA := νA) hP.1 hμ₀.1 hπb.1 t).comp
          measurable_fst).mul hπb.1.ennreal_ofReal
      have hker : IsMarkovKernel (saTransitionKernel νS νA P πb) :=
        isMarkovKernel_saTransitionKernel hP hπb
      have hkm : Measurable (Function.uncurry fun sa sa' ↦
          ENNReal.ofReal (saTransitionDensity P πb sa sa')) :=
        (measurable_uncurry_saTransitionDensity hP.1 hπb.1).ennreal_ofReal
      ext E hE
      rw [Measure.bind_apply hE (Kernel.aemeasurable _),
        lintegral_withDensity_eq_lintegral_mul _ hdt_m (Kernel.measurable_coe _ hE),
        withDensity_apply _ hE]
      simp_rw [Pi.mul_apply, saTransitionKernel_def, Kernel.withDensity_apply _ hkm,
        Kernel.const_apply, withDensity_apply _ hE]
      have hm_prod : Measurable (fun p : (S × A) × (S × A) ↦ E.indicator (fun sa' ↦
          dt p.1 * ENNReal.ofReal (saTransitionDensity P πb p.1 sa')) p.2) :=
        ((hdt_m.comp measurable_fst).mul hkm).indicator (measurable_snd hE)
      have hswap : ∫⁻ sa, dt sa * ∫⁻ sa' in E, ENNReal.ofReal (saTransitionDensity P πb sa sa')
          ∂(νS.prod νA) ∂(νS.prod νA) =
          ∫⁻ sa' in E, ∫⁻ sa, dt sa * ENNReal.ofReal (saTransitionDensity P πb sa sa')
          ∂(νS.prod νA) ∂(νS.prod νA) := by
        calc ∫⁻ sa, dt sa * ∫⁻ sa' in E, ENNReal.ofReal (saTransitionDensity P πb sa sa')
                ∂(νS.prod νA) ∂(νS.prod νA)
            = ∫⁻ sa, ∫⁻ sa', E.indicator (fun sa' ↦
                dt sa * ENNReal.ofReal (saTransitionDensity P πb sa sa')) sa'
                ∂(νS.prod νA) ∂(νS.prod νA) := lintegral_congr fun sa ↦ by
                  have hms : Measurable (E.indicator fun sa' ↦
                      ENNReal.ofReal (saTransitionDensity P πb sa sa')) :=
                    ((measurable_uncurry_saTransitionDensity hP.1 hπb.1).comp
                      (measurable_const.prodMk measurable_id)).ennreal_ofReal.indicator hE
                  rw [← lintegral_indicator hE, ← lintegral_const_mul (dt sa) hms]
                  refine lintegral_congr fun sa' ↦ ?_
                  by_cases h : sa' ∈ E <;> simp [h]
          _ = ∫⁻ sa', ∫⁻ sa, E.indicator (fun sa' ↦
                dt sa * ENNReal.ofReal (saTransitionDensity P πb sa sa')) sa'
                ∂(νS.prod νA) ∂(νS.prod νA) := lintegral_lintegral_swap hm_prod.aemeasurable
          _ = ∫⁻ sa' in E, ∫⁻ sa, dt sa * ENNReal.ofReal (saTransitionDensity P πb sa sa')
                ∂(νS.prod νA) ∂(νS.prod νA) := by
                  rw [← lintegral_indicator hE]
                  refine lintegral_congr fun sa' ↦ ?_
                  by_cases h : sa' ∈ E <;> simp [h]
      rw [hswap]
      refine setLIntegral_congr_fun hE fun sa' _ ↦ ?_
      have hinner : ∀ sa : S × A, dt sa * ENNReal.ofReal (saTransitionDensity P πb sa sa') =
          (stateStepDensityENNReal νS νA P μ₀ πb t sa.1 *
            ENNReal.ofReal (πb sa.1 sa.2 * P sa sa'.1)) * ENNReal.ofReal (πb sa'.1 sa'.2) :=
        fun sa ↦ by
          simp only [dt, saTransitionDensity_apply]
          rw [ENNReal.ofReal_mul ((hP.2 sa).nonneg sa'.1),
            ENNReal.ofReal_mul ((hπb.2 sa.1).nonneg sa.2)]
          ring
      simp_rw [hinner]
      have hm_l : Measurable (fun sa : S × A ↦
          stateStepDensityENNReal νS νA P μ₀ πb t sa.1 *
            ENNReal.ofReal (πb sa.1 sa.2 * P sa sa'.1)) :=
        ((measurable_stateStepDensityENNReal (νS := νS) (νA := νA) hP.1 hμ₀.1 hπb.1 t).comp
          measurable_fst).mul ((hπb.1.mul (hP.1.comp (measurable_id.prodMk
            measurable_const))).ennreal_ofReal)
      rw [lintegral_mul_const _ hm_l, stateStepDensityENNReal_succ]

/-- **Discounted trajectory sampling equivalence (`Remark: Sampling the dataset`)**:
sampling a trajectory $\tau \sim \text{saTrajectoryLaw}(\mu_0, P, \pi_b)$ and choosing step $t$
with geometric probability $(1 - \gamma)\gamma^t$ reproduces the discounted occupancy measure
$d_P^{\pi_b}$ and every bounded measurable expectation against $d_P^{\pi_b}$. -/
theorem discounted_trajectory_sampling_eq_saOccupancy {νS : Measure S} [SigmaFinite νS]
    {νA : Measure A} [SigmaFinite νA] {P : S × A → S → ℝ} {μ₀ : S → ℝ} {γ : ℝ}
    {πb : S → A → ℝ} (hP : IsTransitionDensity νS P) (hμ₀ : IsProbDensity νS μ₀)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπb : IsPolicyDensity νA πb) :
    densityMeasure (νS.prod νA) (saOccupancy νS νA P μ₀ γ πb) =
      Measure.sum (fun t : ℕ ↦ ENNReal.ofReal ((1 - γ) * γ ^ t) •
        (saTrajectoryLaw μ₀ hP hπb).map (fun τ ↦ τ t)) ∧
    ∀ {f : S × A → ℝ}, Measurable f → ∀ {B : ℝ}, (∀ sa, |f sa| ≤ B) →
      ∫ sa, saOccupancy νS νA P μ₀ γ πb sa * f sa ∂(νS.prod νA) =
        ∑' t : ℕ, (1 - γ) * γ ^ t * ∫ τ, f (τ t) ∂(saTrajectoryLaw μ₀ hP hπb) := by
  have h1γ : 0 ≤ 1 - γ := (sub_pos.mpr hγ₁).le
  let ν := νS.prod νA
  let τLaw := saTrajectoryLaw μ₀ hP hπb
  have hmeas_eq : densityMeasure ν (saOccupancy νS νA P μ₀ γ πb) =
      Measure.sum (fun t : ℕ ↦ ENNReal.ofReal ((1 - γ) * γ ^ t) • τLaw.map (fun τ ↦ τ t)) := by
    ext E hE
    rw [Measure.sum_apply _ hE, densityMeasure_def, withDensity_apply _ hE]
    have hfin_ae : ∀ᵐ sa ∂ν, stateOccupancyENNReal νS νA P μ₀ γ πb sa.1 < ⊤ :=
      Measure.quasiMeasurePreserving_fst.ae (ae_stateOccupancyENNReal_lt_top hP hμ₀ hγ₀ hγ₁ hπb)
    have hae_eq : (fun sa : S × A ↦ ENNReal.ofReal (saOccupancy νS νA P μ₀ γ πb sa)) =ᵐ[ν]
        fun sa ↦ stateOccupancyENNReal νS νA P μ₀ γ πb sa.1 * ENNReal.ofReal (πb sa.1 sa.2) := by
      filter_upwards [hfin_ae] with sa hsa
      rw [saOccupancy_apply, stateOccupancy_def]
      dsimp only
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hsa.ne]
    rw [setLIntegral_congr_fun hE (fun _ _ ↦ rfl)]
    calc ∫⁻ sa in E, ENNReal.ofReal (saOccupancy νS νA P μ₀ γ πb sa) ∂ν
        = ∫⁻ sa in E, stateOccupancyENNReal νS νA P μ₀ γ πb sa.1 * ENNReal.ofReal (πb sa.1 sa.2)
            ∂ν := lintegral_congr_ae (ae_restrict_of_ae hae_eq)
      _ = ∫⁻ sa in E, ∑' t : ℕ, ENNReal.ofReal ((1 - γ) * γ ^ t) *
            (stateStepDensityENNReal νS νA P μ₀ πb t sa.1 * ENNReal.ofReal (πb sa.1 sa.2)) ∂ν := by
          refine setLIntegral_congr_fun hE fun sa _ ↦ ?_
          rw [stateOccupancyENNReal_def, ← ENNReal.tsum_mul_right]
          exact tsum_congr fun t ↦ mul_assoc _ _ _
      _ = ∑' t : ℕ, ENNReal.ofReal ((1 - γ) * γ ^ t) *
            (τLaw.map (fun τ ↦ τ t)) E := by
          have hm : ∀ t : ℕ, Measurable (fun sa : S × A ↦ ENNReal.ofReal ((1 - γ) * γ ^ t) *
              (stateStepDensityENNReal νS νA P μ₀ πb t sa.1 *
                ENNReal.ofReal (πb sa.1 sa.2))) := fun t ↦
            (((measurable_stateStepDensityENNReal (νS := νS) (νA := νA) hP.1 hμ₀.1 hπb.1 t).comp
              measurable_fst).mul hπb.1.ennreal_ofReal).const_mul _
          rw [lintegral_tsum (fun t ↦ (hm t).aemeasurable)]
          refine tsum_congr fun t ↦ ?_
          rw [saTrajectoryLaw_map_eval_eq_withDensity hP hμ₀ hπb t, withDensity_apply _ hE,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ∑' t : ℕ, (ENNReal.ofReal ((1 - γ) * γ ^ t) • τLaw.map (fun τ ↦ τ t)) E := by
          simp [smul_eq_mul]
  refine ⟨hmeas_eq, fun {f} hf_m {B} hf_b ↦ ?_⟩
  have hdPib := isProbDensity_saOccupancy hP hμ₀ hγ₀ hγ₁ hπb
  have _ : IsProbabilityMeasure (densityMeasure ν (saOccupancy νS νA P μ₀ γ πb)) :=
    hdPib.isProbabilityMeasure
  have hint_sum : Integrable f
      (Measure.sum fun t : ℕ ↦ ENNReal.ofReal ((1 - γ) * γ ^ t) • τLaw.map (fun τ ↦ τ t)) := by
    rw [← hmeas_eq]
    exact Integrable.of_bound hf_m.aestronglyMeasurable B
      (Eventually.of_forall fun sa ↦ by simpa [Real.norm_eq_abs] using hf_b sa)
  rw [← integral_densityMeasure hdPib.measurable hdPib.nonneg f, hmeas_eq,
    integral_sum_measure hint_sum]
  refine tsum_congr fun t ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (mul_nonneg h1γ (pow_nonneg hγ₀ t)),
    smul_eq_mul, integral_map (measurable_pi_apply t).aemeasurable hf_m.aestronglyMeasurable]

/-- **Discounted transition-pair trajectory sampling equivalence**: sampling `(τ t, τ (t + 1))`
from `saTrajectoryLaw μ₀ hP hπb` with geometric weight $(1 - \gamma)\gamma^t$ reproduces the joint
transition measure $d_P^{\pi_b}(s, a) P^{\pi_b}(s', a' \mid s, a)$
(`Remark: Sampling the dataset`). -/
theorem discounted_trajectory_sampling_pair_eq {νS : Measure S} [SigmaFinite νS]
    {νA : Measure A} [SigmaFinite νA] {P : S × A → S → ℝ} {μ₀ : S → ℝ} {γ : ℝ}
    {πb : S → A → ℝ} (hP : IsTransitionDensity νS P) (hμ₀ : IsProbDensity νS μ₀)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπb : IsPolicyDensity νA πb) :
    let ν := νS.prod νA
    let τLaw := saTrajectoryLaw μ₀ hP hπb
    densityMeasure (ν.prod ν) (fun p ↦ saOccupancy νS νA P μ₀ γ πb p.1 *
        saTransitionDensity P πb p.1 p.2) =
      Measure.sum (fun t : ℕ ↦ ENNReal.ofReal ((1 - γ) * γ ^ t) •
        τLaw.map (fun τ ↦ (τ t, τ (t + 1)))) ∧
    ∀ {g : (S × A) × (S × A) → ℝ}, Measurable g → ∀ {B : ℝ}, (∀ p, |g p| ≤ B) →
      ∫ p, (saOccupancy νS νA P μ₀ γ πb p.1 * saTransitionDensity P πb p.1 p.2) * g p
          ∂(ν.prod ν) =
        ∑' t : ℕ, (1 - γ) * γ ^ t * ∫ τ, g (τ t, τ (t + 1)) ∂τLaw := by
  intro ν τLaw
  have h1γ : 0 ≤ 1 - γ := (sub_pos.mpr hγ₁).le
  have hker : IsMarkovKernel (saTransitionKernel νS νA P πb) :=
    isMarkovKernel_saTransitionKernel hP hπb
  have hkm : Measurable (Function.uncurry fun sa sa' ↦
      ENNReal.ofReal (saTransitionDensity P πb sa sa')) :=
    (measurable_uncurry_saTransitionDensity hP.1 hπb.1).ennreal_ofReal
  have hdPib := isProbDensity_saOccupancy hP hμ₀ hγ₀ hγ₁ hπb
  have hj_meas : Measurable (fun p : (S × A) × (S × A) ↦
      saOccupancy νS νA P μ₀ γ πb p.1 * saTransitionDensity P πb p.1 p.2) :=
    (hdPib.measurable.comp measurable_fst).mul (measurable_uncurry_saTransitionDensity hP.1 hπb.1)
  have hj_nn : ∀ p : (S × A) × (S × A),
      0 ≤ saOccupancy νS νA P μ₀ γ πb p.1 * saTransitionDensity P πb p.1 p.2 := fun p ↦
    mul_nonneg (hdPib.nonneg p.1) ((saTransitionDensity_isProbDensity hP hπb p.1).nonneg p.2)
  have hj_lint : ∫⁻ p, ENNReal.ofReal (saOccupancy νS νA P μ₀ γ πb p.1 *
      saTransitionDensity P πb p.1 p.2) ∂(ν.prod ν) = 1 := by
    rw [lintegral_prod _ hj_meas.ennreal_ofReal.aemeasurable]
    simp_rw [fun sa ↦ show ∫⁻ sa', ENNReal.ofReal (saOccupancy νS νA P μ₀ γ πb sa *
        saTransitionDensity P πb sa sa') ∂ν = ENNReal.ofReal (saOccupancy νS νA P μ₀ γ πb sa)
        from by
      simp_rw [ENNReal.ofReal_mul (hdPib.nonneg sa)]
      rw [lintegral_const_mul _
          (saTransitionDensity_isProbDensity hP hπb sa).measurable.ennreal_ofReal,
        (saTransitionDensity_isProbDensity hP hπb sa).lintegral_ofReal_eq_one, mul_one]]
    exact hdPib.lintegral_ofReal_eq_one
  have hj_prob : IsProbDensity (ν.prod ν) (fun p ↦
      saOccupancy νS νA P μ₀ γ πb p.1 * saTransitionDensity P πb p.1 p.2) :=
    ⟨hj_meas, hj_nn, ENNReal.ofReal_eq_one.mp <| (ofReal_integral_eq_lintegral_ofReal
      ⟨hj_meas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hj_nn)).mpr
        (hj_lint ▸ ENNReal.one_lt_top)⟩ (ae_of_all _ hj_nn)).trans hj_lint⟩
  have h_pair_step (t : ℕ) (E : Set ((S × A) × (S × A))) (hE : MeasurableSet E) :
      (τLaw.map (fun τ ↦ (τ t, τ (t + 1)))) E =
        ∫⁻ p in E, (stateStepDensityENNReal νS νA P μ₀ πb t p.1.1 *
          ENNReal.ofReal (πb p.1.1 p.1.2)) *
          ENNReal.ofReal (saTransitionDensity P πb p.1 p.2) ∂(ν.prod ν) := by
    have := hker
    have _ : IsProbabilityMeasure τLaw := by
      dsimp only [τLaw]; rw [saTrajectoryLaw_def]
      have _ := (hμ₀.compPolicy hπb).isProbabilityMeasure
      infer_instance
    have _ : IsProbabilityMeasure (τLaw.map (fun τ ↦ τ t)) := ⟨by
      rw [Measure.map_apply (measurable_pi_apply t) MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩
    rw [saTrajectoryLaw_map_pair_succ μ₀ hμ₀ hP hπb t, Measure.compProd_apply hE,
      saTrajectoryLaw_map_eval_eq_withDensity hP hμ₀ hπb t]
    let dt : S × A → ℝ≥0∞ := fun sa ↦
      stateStepDensityENNReal νS νA P μ₀ πb t sa.1 * ENNReal.ofReal (πb sa.1 sa.2)
    have hdt_m : Measurable dt :=
      ((measurable_stateStepDensityENNReal (νS := νS) (νA := νA) hP.1 hμ₀.1 hπb.1 t).comp
        measurable_fst).mul hπb.1.ennreal_ofReal
    have hm_ind : Measurable (fun p : (S × A) × (S × A) ↦
        E.indicator (fun p ↦ dt p.1 * ENNReal.ofReal (saTransitionDensity P πb p.1 p.2)) p) :=
      ((hdt_m.comp measurable_fst).mul hkm).indicator hE
    rw [lintegral_withDensity_eq_lintegral_mul _ hdt_m (Kernel.measurable_kernel_prodMk_left hE)]
    simp_rw [Pi.mul_apply, saTransitionKernel_def, Kernel.withDensity_apply _ hkm,
      Kernel.const_apply, withDensity_apply _ (measurable_prodMk_left hE)]
    rw [← lintegral_indicator hE, lintegral_prod _ hm_ind.aemeasurable]
    refine lintegral_congr fun sa ↦ ?_
    have hms : Measurable (fun sa' ↦ (Prod.mk sa ⁻¹' E).indicator
        (fun sa' ↦ ENNReal.ofReal (saTransitionDensity P πb sa sa')) sa') :=
      ((measurable_uncurry_saTransitionDensity hP.1 hπb.1).comp
        (measurable_const.prodMk measurable_id)).ennreal_ofReal.indicator
        (measurable_prodMk_left hE)
    rw [← lintegral_indicator (measurable_prodMk_left hE), ← lintegral_const_mul (dt sa) hms]
    refine lintegral_congr fun sa' ↦ ?_
    by_cases h : (sa, sa') ∈ E <;> simp [h]
  have hmeas_eq : densityMeasure (ν.prod ν) (fun p ↦ saOccupancy νS νA P μ₀ γ πb p.1 *
      saTransitionDensity P πb p.1 p.2) =
      Measure.sum (fun t : ℕ ↦ ENNReal.ofReal ((1 - γ) * γ ^ t) •
        τLaw.map (fun τ ↦ (τ t, τ (t + 1)))) := by
    ext E hE
    rw [Measure.sum_apply _ hE, densityMeasure_def, withDensity_apply _ hE]
    have hfin_ae : ∀ᵐ p ∂(ν.prod ν), stateOccupancyENNReal νS νA P μ₀ γ πb p.1.1 < ⊤ :=
      Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae
        (ae_stateOccupancyENNReal_lt_top hP hμ₀ hγ₀ hγ₁ hπb))
    have hae_eq : (fun p : (S × A) × (S × A) ↦ ENNReal.ofReal
        (saOccupancy νS νA P μ₀ γ πb p.1 * saTransitionDensity P πb p.1 p.2)) =ᵐ[ν.prod ν]
        fun p ↦ (stateOccupancyENNReal νS νA P μ₀ γ πb p.1.1 *
          ENNReal.ofReal (πb p.1.1 p.1.2)) *
          ENNReal.ofReal (saTransitionDensity P πb p.1 p.2) := by
      filter_upwards [hfin_ae] with p hp
      rw [ENNReal.ofReal_mul (hdPib.nonneg p.1), saOccupancy_apply, stateOccupancy_def]
      dsimp only
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hp.ne]
    have hm : ∀ t : ℕ, Measurable (fun p : (S × A) × (S × A) ↦ ENNReal.ofReal ((1 - γ) * γ ^ t) *
        ((stateStepDensityENNReal νS νA P μ₀ πb t p.1.1 * ENNReal.ofReal (πb p.1.1 p.1.2)) *
          ENNReal.ofReal (saTransitionDensity P πb p.1 p.2))) := fun t ↦
      ((((measurable_stateStepDensityENNReal (νS := νS) (νA := νA) hP.1 hμ₀.1 hπb.1 t).comp
        (measurable_fst.comp measurable_fst)).mul
        (hπb.1.comp measurable_fst).ennreal_ofReal).mul hkm).const_mul _
    calc ∫⁻ p in E, ENNReal.ofReal (saOccupancy νS νA P μ₀ γ πb p.1 *
            saTransitionDensity P πb p.1 p.2) ∂(ν.prod ν)
        = ∫⁻ p in E, (stateOccupancyENNReal νS νA P μ₀ γ πb p.1.1 *
            ENNReal.ofReal (πb p.1.1 p.1.2)) *
            ENNReal.ofReal (saTransitionDensity P πb p.1 p.2) ∂(ν.prod ν) :=
          lintegral_congr_ae (ae_restrict_of_ae hae_eq)
      _ = ∫⁻ p in E, ∑' t : ℕ, ENNReal.ofReal ((1 - γ) * γ ^ t) *
            ((stateStepDensityENNReal νS νA P μ₀ πb t p.1.1 * ENNReal.ofReal (πb p.1.1 p.1.2)) *
              ENNReal.ofReal (saTransitionDensity P πb p.1 p.2)) ∂(ν.prod ν) := by
          refine setLIntegral_congr_fun hE fun p _ ↦ ?_
          rw [stateOccupancyENNReal_def, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
          exact tsum_congr fun t ↦ by ring
      _ = ∑' t : ℕ, ENNReal.ofReal ((1 - γ) * γ ^ t) * (τLaw.map (fun τ ↦ (τ t, τ (t + 1)))) E := by
          rw [lintegral_tsum (fun t ↦ (hm t).aemeasurable)]
          refine tsum_congr fun t ↦ ?_
          rw [h_pair_step t E hE, lintegral_const_mul _ ?_]
          exact (((measurable_stateStepDensityENNReal (νS := νS) (νA := νA) hP.1 hμ₀.1 hπb.1
            t).comp (measurable_fst.comp measurable_fst)).mul
            (hπb.1.comp measurable_fst).ennreal_ofReal).mul hkm
      _ = ∑' t : ℕ, (ENNReal.ofReal ((1 - γ) * γ ^ t) •
            τLaw.map (fun τ ↦ (τ t, τ (t + 1)))) E := by simp [smul_eq_mul]
  refine ⟨hmeas_eq, fun {g} hg_m {B} hg_b ↦ ?_⟩
  have _ : IsProbabilityMeasure (densityMeasure (ν.prod ν) (fun p ↦
      saOccupancy νS νA P μ₀ γ πb p.1 * saTransitionDensity P πb p.1 p.2)) :=
    hj_prob.isProbabilityMeasure
  have hint_sum : Integrable g (Measure.sum fun t : ℕ ↦
      ENNReal.ofReal ((1 - γ) * γ ^ t) • τLaw.map (fun τ ↦ (τ t, τ (t + 1)))) := by
    rw [← hmeas_eq]
    exact Integrable.of_bound hg_m.aestronglyMeasurable B
      (Eventually.of_forall fun p ↦ by simpa [Real.norm_eq_abs] using hg_b p)
  rw [← integral_densityMeasure hj_prob.measurable hj_prob.nonneg g, hmeas_eq,
    integral_sum_measure hint_sum]
  refine tsum_congr fun t ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (mul_nonneg h1γ (pow_nonneg hγ₀ t)),
    smul_eq_mul, integral_map
      ((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))).aemeasurable
      hg_m.aestronglyMeasurable]

end TrajectorySampling

end Papers.arxiv_2410_17538
