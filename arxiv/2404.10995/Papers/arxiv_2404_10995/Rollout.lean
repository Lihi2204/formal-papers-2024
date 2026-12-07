module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Michal Yemini, Hoi-To Wai,
"Clipped SGD Algorithms for Performative Prediction: Tight Bounds for Clipping Bias and Remedies",
arXiv:2404.10995 (v2), https://arxiv.org/abs/2404.10995. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.DifferentialPrivacy.RenyiMoments
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2404_10995.Defs

import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Independence.InfinitePi

/-!
# Clipped Performative SGD Algorithms, Filtered Rollouts, and Disintegration

Formalizes the update operators and fixed-point debiasing identities for Projected Clipped SGD
(`PCSGD`, `algo:pcsgd` and `algo:pcsgd-dp`) and `DiceSGD` (`algo:dicesgd`, `eq:update`,
`eq:fixedpt`), filtered stochastic rollout specifications (`IsPCSGDRun`, `IsDiceSGDRun`),
conditional-expectation disintegration from rectangle laws, conditional Gaussian privacy-noise
moment lemmas, and canonical product-space rollout realizations for pushforward performative
distributions.

## Main declarations

- **Algorithmic update steps and debiasing identities (`algo:pcsgd`, `algo:pcsgd-dp`,
  `algo:dicesgd`, `eq:update`, `eq:fixedpt`)**:
  `pcsgdStep`, `norm_pcsgdStep_sub_le`, `diceGradEst`, `diceParamStep`, `diceErrorStep`,
  `diceVirtualIter`, `diceVirtualIter_succ_eq`,
  `isStationaryPerformativeStable_of_diceFixedPoint`, `norm_diceFixedPointError_le`.
- **Filtered stochastic rollout specifications**:
  `IsPCSGDRun`, `IsPCSGDRun.mem_set`, `IsDiceSGDRun`.
- **Conditional-expectation disintegration and Gaussian privacy-noise moments**:
  `condExp_comp_eq_integral_of_condLaw`, `integral_comp_eq_integral_of_condLaw`,
  `condExp_inner_noise_ae_eq_zero`, `condExp_norm_sq_noise_ae_eq`,
  `memLp_two_multivariateGaussianNoise`.
-/

@[expose] public section

namespace Papers.arxiv_2404_10995

open Filter InformationTheory MeasureTheory Performative ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

/-! ### PCSGD and DiceSGD dynamics, virtual iterates, and fixed-point debiasing -/

section Algorithms

/-- Single projected clipped SGD update step (`algo:pcsgd`, `algo:pcsgd-dp`):
`Optimization.metricProj X (θ - γ • (clipVec c g_val + ζ))`. -/
noncomputable def pcsgdStep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (X : Set E) (c γ : ℝ) (θ g_val ζ : E) : E :=
  Optimization.metricProj X (θ - γ • (clipVec c g_val + ζ))

/-- Definitional unfolding of `pcsgdStep`. -/
theorem pcsgdStep_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (X : Set E) (c γ : ℝ) (θ g_val ζ : E) :
    pcsgdStep X c γ θ g_val ζ = Optimization.metricProj X (θ - γ • (clipVec c g_val + ζ)) :=
  rfl

/-- With step size `γ = 0`, `pcsgdStep` reduces to `Optimization.metricProj X θ`. -/
@[simp, grind =]
theorem pcsgdStep_zero_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (X : Set E) (c : ℝ) (θ g_val ζ : E) :
    pcsgdStep X c 0 θ g_val ζ = Optimization.metricProj X θ := by
  simp [pcsgdStep_def]

/-- Unconstrained specialization (`X = Set.univ`) of `pcsgdStep`. -/
@[simp, grind =]
theorem pcsgdStep_univ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (c γ : ℝ) (θ g_val ζ : E) :
    pcsgdStep Set.univ c γ θ g_val ζ = θ - γ • (clipVec c g_val + ζ) := by
  rw [pcsgdStep_def, Optimization.metricProj_eq_self (mem_univ _)]

/-- Noiseless specialization (`ζ = 0`) of `pcsgdStep` (`algo:pcsgd`). -/
@[simp]
theorem pcsgdStep_zero_noise {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (X : Set E) (c γ : ℝ) (θ g_val : E) :
    pcsgdStep X c γ θ g_val 0 = Optimization.metricProj X (θ - γ • clipVec c g_val) := by
  simp [pcsgdStep_def]

/-- Non-expansiveness of `pcsgdStep` against any feasible point `θ_bar ∈ X`. -/
theorem norm_pcsgdStep_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {X : Set E} {c γ : ℝ} {θ g_val ζ θ_bar : E} (hθ_bar : θ_bar ∈ X) :
    ‖pcsgdStep X c γ θ g_val ζ - θ_bar‖ ≤ ‖(θ - γ • (clipVec c g_val + ζ)) - θ_bar‖ := by
  rw [pcsgdStep_def]
  conv_lhs => rw [← Optimization.metricProj_eq_self hθ_bar]
  simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
    (Optimization.lipschitzWith_one_metricProj X).dist_le_mul _ θ_bar

/-- Doubly-clipped gradient estimator in `DiceSGD` (`algo:dicesgd` line 4):
`clipVec C₁ g_val + clipVec C₂ e_val`. -/
noncomputable def diceGradEst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C₁ C₂ : ℝ) (g_val e_val : E) : E :=
  clipVec C₁ g_val + clipVec C₂ e_val

/-- Definitional unfolding of `diceGradEst`. -/
theorem diceGradEst_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C₁ C₂ : ℝ) (g_val e_val : E) :
    diceGradEst C₁ C₂ g_val e_val = clipVec C₁ g_val + clipVec C₂ e_val :=
  rfl

/-- Parameter update in `DiceSGD` (`algo:dicesgd` line 5a):
`θ - γ • (diceGradEst C₁ C₂ g_val e_val + ζ)`. -/
noncomputable def diceParamStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C₁ C₂ γ : ℝ) (θ g_val e_val ζ : E) : E :=
  θ - γ • (diceGradEst C₁ C₂ g_val e_val + ζ)

/-- Definitional unfolding of `diceParamStep`. -/
theorem diceParamStep_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C₁ C₂ γ : ℝ) (θ g_val e_val ζ : E) :
    diceParamStep C₁ C₂ γ θ g_val e_val ζ = θ - γ • (diceGradEst C₁ C₂ g_val e_val + ζ) :=
  rfl

/-- Error-feedback update in `DiceSGD` (`algo:dicesgd` line 5b):
`e_val + g_val - diceGradEst C₁ C₂ g_val e_val`. -/
noncomputable def diceErrorStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C₁ C₂ : ℝ) (g_val e_val : E) : E :=
  e_val + g_val - diceGradEst C₁ C₂ g_val e_val

/-- Definitional unfolding of `diceErrorStep`. -/
theorem diceErrorStep_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C₁ C₂ : ℝ) (g_val e_val : E) :
    diceErrorStep C₁ C₂ g_val e_val = e_val + g_val - diceGradEst C₁ C₂ g_val e_val :=
  rfl

/-- Virtual error-compensated iterate `θ_bar_t := θ t - γ t • e t` in `DiceSGD` (`eq:update`). -/
def diceVirtualIter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℕ → ℝ) (θ e : ℕ → E) (t : ℕ) : E :=
  θ t - γ t • e t

/-- Definitional unfolding of `diceVirtualIter`. -/
theorem diceVirtualIter_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℕ → ℝ) (θ e : ℕ → E) (t : ℕ) :
    diceVirtualIter γ θ e t = θ t - γ t • e t :=
  rfl

/-- Pointwise evaluation of `diceVirtualIter`. -/
@[simp, grind =]
theorem diceVirtualIter_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℕ → ℝ) (θ e : ℕ → E) (t : ℕ) :
    diceVirtualIter γ θ e t = θ t - γ t • e t :=
  rfl

/-- **Exact virtual-iterate algebraic identity (`eq:update`, line 1447)**: the doubly-clipped
gradient estimate `v_{t+1}` cancels out of `θ_{t+1} - γ_{t+1} • e_{t+1}`. -/
theorem diceVirtualIter_succ_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C₁ C₂ γ₀ γ₁ : ℝ) (θ₀ g_val e₀ ζ : E) :
    diceParamStep C₁ C₂ γ₁ θ₀ g_val e₀ ζ - γ₁ • diceErrorStep C₁ C₂ g_val e₀ =
      (θ₀ - γ₀ • e₀) + (γ₀ - γ₁) • e₀ - γ₁ • (ζ + g_val) := by
  rw [diceParamStep_def, diceErrorStep_def]
  module

/-- **Exact DiceSGD fixed-point debiasing characterization (`eq:fixedpt`, lines 632–647)**: any
fixed point `(e_bar, θ_bar)` satisfying
`-clipVec C₂ e_bar = ∫ z, clipVec C₁ (g θ_bar z) ∂(D θ_bar)` and
`expectedGrad D g θ_bar θ_bar - clipVec C₂ e_bar = ∫ z, clipVec C₁ (g θ_bar z) ∂(D θ_bar)`
satisfies `expectedGrad D g θ_bar θ_bar = 0` (`IsStationaryPerformativeStable Set.univ D g θ_bar`).
-/
theorem isStationaryPerformativeStable_of_diceFixedPoint {E Z : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace Z] {D : E → Measure Z} {g : E → Z → E} {C₁ C₂ : ℝ}
    {e_bar θ_bar : E}
    (h1 : -clipVec C₂ e_bar = ∫ z, clipVec C₁ (g θ_bar z) ∂(D θ_bar))
    (h2 : expectedGrad D g θ_bar θ_bar - clipVec C₂ e_bar =
      ∫ z, clipVec C₁ (g θ_bar z) ∂(D θ_bar)) :
    IsStationaryPerformativeStable Set.univ D g θ_bar := by
  rw [isStationaryPerformativeStable_iff_expectedGrad]
  refine ⟨mem_univ _, ?_⟩
  rw [← h1] at h2
  exact sub_eq_neg_self.mp h2

/-- Feasibility of the DiceSGD fixed-point error vector (`eq:fixedpt`, lines 638–645):
for `0 ≤ C₁ ≤ C₂`, `e_bar := -∫ z, clipVec C₁ (g θ_bar z) ∂(D θ_bar)` satisfies `‖e_bar‖ ≤ C₁`
and `clipVec C₂ e_bar = e_bar`. -/
theorem norm_diceFixedPointError_le {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Z] (D : E → Measure Z) (g : E → Z → E) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hC₁₂ : C₁ ≤ C₂) (θ_bar : E) [IsProbabilityMeasure (D θ_bar)] :
    let e_bar : E := -∫ z, clipVec C₁ (g θ_bar z) ∂(D θ_bar)
    ‖e_bar‖ ≤ C₁ ∧ clipVec C₂ e_bar = e_bar := by
  intro e_bar
  have he_le : ‖e_bar‖ ≤ C₁ := by
    dsimp only [e_bar]
    rw [norm_neg]
    by_cases hint : Integrable (fun z ↦ clipVec C₁ (g θ_bar z)) (D θ_bar)
    · calc
        ‖∫ z, clipVec C₁ (g θ_bar z) ∂(D θ_bar)‖ ≤
            ∫ z, ‖clipVec C₁ (g θ_bar z)‖ ∂(D θ_bar) :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ _z, C₁ ∂(D θ_bar) :=
          integral_mono hint.norm (integrable_const _) fun _ ↦ norm_clipVec_le hC₁
        _ = C₁ := by rw [integral_const, probReal_univ, one_smul]
    · rw [integral_undef hint, norm_zero]
      exact hC₁
  exact ⟨he_le, clipVec_eq_self_of_norm_le (hC₁.trans hC₁₂) (he_le.trans hC₁₂)⟩

end Algorithms

/-! ### Stochastic rollout specifications and conditional-expectation disintegration -/

section StochasticProcesses

/-- Greedy-deployment rollout specification for **Projected Clipped SGD (`PCSGD`)**
(`algo:pcsgd`, `algo:pcsgd-dp`) on `EuclideanSpace ℝ (Fin d)` relative to a filtration `ℱ` on
probability space `(Ω, mΩ, P)`. -/
def IsPCSGDRun {d : ℕ} {Z Ω : Type*} [MeasurableSpace Z] {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (X : Set (EuclideanSpace ℝ (Fin d)))
    (D : EuclideanSpace ℝ (Fin d) → Measure Z) (g : EuclideanSpace ℝ (Fin d) → Z →
      EuclideanSpace ℝ (Fin d))
    (c σ_DP : ℝ) (γ : ℕ → ℝ) (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (z : ℕ → Ω → Z)
    (ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  (0 ≤ c ∧ 0 ≤ σ_DP) ∧
  Measurable D ∧
  (∀ θ_val ∈ X, IsProbabilityMeasure (D θ_val)) ∧
  (∀ ω, θ 0 ω ∈ X) ∧
  (∀ t, StronglyMeasurable[ℱ t] (θ t)) ∧
  (∀ t, MemLp (θ t) 2 P) ∧
  (∀ t, Measurable (z (t + 1))) ∧
  (∀ t, Measurable (ζ (t + 1))) ∧
  (∀ t ω, θ (t + 1) ω = pcsgdStep X c (γ (t + 1)) (θ t ω) (g (θ t ω) (z (t + 1) ω))
    (ζ (t + 1) ω)) ∧
  (∀ t B, MeasurableSet[ℱ t] B → ∀ A, MeasurableSet A →
    P (B ∩ z (t + 1) ⁻¹' A) = ∫⁻ ω in B, D (θ t ω) A ∂P) ∧
  (∀ t, Indep (ℱ t ⊔ MeasurableSpace.comap (z (t + 1)) inferInstance)
    (MeasurableSpace.comap (ζ (t + 1)) inferInstance) P) ∧
  (∀ t, HasLaw (ζ (t + 1))
    (multivariateGaussian 0 ((σ_DP ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) P)

/-- Every iterate `θ t ω` of an `IsPCSGDRun` lies in `X` when `X` is closed and convex. -/
theorem IsPCSGDRun.mem_set {d : ℕ} {Z Ω : Type*} [MeasurableSpace Z] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {X : Set (EuclideanSpace ℝ (Fin d))}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)} {c σ_DP : ℝ} {γ : ℕ → ℝ}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {z : ℕ → Ω → Z}
    {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hrun : IsPCSGDRun ℱ P X D g c σ_DP γ θ z ζ) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (t : ℕ) (ω : Ω) :
    θ t ω ∈ X := by
  induction t with
  | zero => exact hrun.2.2.2.1 ω
  | succ t _ =>
    rw [hrun.2.2.2.2.2.2.2.2.1 t ω, pcsgdStep_def]
    exact Optimization.metricProj_mem ⟨θ 0 ω, hrun.2.2.2.1 ω⟩ hX_closed hX_conv _

/-- Greedy-deployment rollout specification for **`DiceSGD`** (`algo:dicesgd`) on
`EuclideanSpace ℝ (Fin d)` relative to a filtration `ℱ` on probability space `(Ω, mΩ, P)`. -/
def IsDiceSGDRun {d : ℕ} {Z Ω : Type*} [MeasurableSpace Z] {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
    (D : EuclideanSpace ℝ (Fin d) → Measure Z) (g : EuclideanSpace ℝ (Fin d) → Z →
      EuclideanSpace ℝ (Fin d))
    (C₁ C₂ σ_DP : ℝ) (γ : ℕ → ℝ) (θ e : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (z : ℕ → Ω → Z)
    (ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  (0 ≤ C₁ ∧ C₁ ≤ C₂ ∧ 0 ≤ σ_DP) ∧
  Measurable D ∧
  (∀ θ_val, IsProbabilityMeasure (D θ_val)) ∧
  (∀ t, StronglyMeasurable[ℱ t] (θ t)) ∧
  (∀ t, StronglyMeasurable[ℱ t] (e t)) ∧
  (∀ t, MemLp (θ t) 2 P) ∧
  (∀ t, MemLp (e t) 2 P) ∧
  (∀ t, Measurable (z (t + 1))) ∧
  (∀ t, Measurable (ζ (t + 1))) ∧
  (∀ t ω, θ (t + 1) ω =
    diceParamStep C₁ C₂ (γ (t + 1)) (θ t ω) (g (θ t ω) (z (t + 1) ω)) (e t ω) (ζ (t + 1) ω)) ∧
  (∀ t ω, e (t + 1) ω = diceErrorStep C₁ C₂ (g (θ t ω) (z (t + 1) ω)) (e t ω)) ∧
  (∀ t B, MeasurableSet[ℱ t] B → ∀ A, MeasurableSet A →
    P (B ∩ z (t + 1) ⁻¹' A) = ∫⁻ ω in B, D (θ t ω) A ∂P) ∧
  (∀ t, Indep (ℱ t ⊔ MeasurableSpace.comap (z (t + 1)) inferInstance)
    (MeasurableSpace.comap (ζ (t + 1)) inferInstance) P) ∧
  (∀ t, HasLaw (ζ (t + 1))
    (multivariateGaussian 0 ((σ_DP ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) P)

private structure SubMS (α : Type*) (m : MeasurableSpace α) where
  val : α

private instance instMeasurableSpaceSubMS {α : Type*} {m : MeasurableSpace α} :
    MeasurableSpace (SubMS α m) :=
  m.comap SubMS.val

/-- **Conditional-expectation disintegration from conditional law on rectangles**: if `X` is
`m`-measurable (`m ≤ mΩ`), `Y` is measurable, `κ : S → Measure Z` is a measurable family of
probability measures such that `P (B ∩ Y ⁻¹' A) = ∫⁻ ω in B, κ (X ω) A ∂P` for all
`m`-measurable `B` and measurable `A`, and `φ : S × Z → F` is strongly measurable with
`ω ↦ φ (X ω, Y ω)` integrable, then
`P[fun ω ↦ φ (X ω, Y ω) | m] =ᵐ[P] fun ω ↦ ∫ y, φ (X ω, y) ∂(κ (X ω))`. -/
theorem condExp_comp_eq_integral_of_condLaw {Ω S Z F : Type*} {m mΩ : MeasurableSpace Ω}
    [MeasurableSpace S] [MeasurableSpace Z] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {P : Measure[mΩ] Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ) {X : Ω → S}
    {Y : Ω → Z} (hX : Measurable[m] X) (hY : Measurable Y)
    {κ : S → Measure Z} (hκ_meas : Measurable κ) (hκ_prob : ∀ s, IsProbabilityMeasure (κ s))
    (hrect : ∀ B, MeasurableSet[m] B → ∀ A, MeasurableSet A →
      P (B ∩ Y ⁻¹' A) = ∫⁻ ω in B, κ (X ω) A ∂P)
    {φ : S × Z → F} (hφ : StronglyMeasurable φ)
    (hφ_int : Integrable (fun ω ↦ φ (X ω, Y ω)) P) :
    P[fun ω ↦ φ (X ω, Y ω) | m] =ᵐ[P] fun ω ↦ ∫ y, φ (X ω, y) ∂(κ (X ω)) := by
  let π : Ω → SubMS Ω m := SubMS.mk
  have hπ_m : Measurable[m] π := by
    rintro s ⟨t, ht, rfl⟩
    exact ht
  have hπ : Measurable π := hπ_m.mono hm le_rfl
  let X' : SubMS Ω m → S := fun q ↦ X q.val
  have hX' : Measurable X' := fun s hs ↦ ⟨X ⁻¹' s, hX hs, rfl⟩
  let μ_m : Measure (SubMS Ω m) := P.map π
  have _ : IsProbabilityMeasure μ_m :=
    (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).mpr inferInstance
  let K : Kernel (SubMS Ω m) Z :=
    { toFun := fun q ↦ κ (X' q)
      measurable' := hκ_meas.comp hX' }
  have _ : IsMarkovKernel K := ⟨fun q ↦ hκ_prob (X' q)⟩
  have hpair_meas : Measurable (fun ω ↦ (π ω, Y ω)) := hπ.prodMk hY
  let ν₁ : Measure (SubMS Ω m × Z) := P.map (fun ω ↦ (π ω, Y ω))
  let ν₂ : Measure (SubMS Ω m × Z) := μ_m ⊗ₘ K
  have _ : IsProbabilityMeasure ν₁ :=
    (Measure.isProbabilityMeasure_map_iff hpair_meas.aemeasurable).mpr inferInstance
  have hν_eq : ν₁ = ν₂ := by
    refine Measure.ext_prod fun {B' C} hB' hC ↦ ?_
    have hB_m : MeasurableSet[m] (π ⁻¹' B') := hπ_m hB'
    have h1 : ν₁ (B' ×ˢ C) = P (π ⁻¹' B' ∩ Y ⁻¹' C) :=
      Measure.map_apply hpair_meas (hB'.prod hC)
    have h2 : ν₂ (B' ×ˢ C) = ∫⁻ q in B', K q C ∂μ_m :=
      Measure.compProd_apply_prod hB' hC
    have hKq_meas : Measurable (fun q : SubMS Ω m ↦ K q C) :=
      (Measure.measurable_coe hC).comp K.measurable
    have h3 : ∫⁻ q in B', K q C ∂μ_m = ∫⁻ ω in π ⁻¹' B', κ (X ω) C ∂P := by
      have hmap_ind : ∫⁻ q, B'.indicator (fun q ↦ K q C) q ∂μ_m =
          ∫⁻ ω, B'.indicator (fun q ↦ K q C) (π ω) ∂P :=
        lintegral_map (hKq_meas.indicator hB') hπ
      rw [← lintegral_indicator hB', hmap_ind, ← lintegral_indicator (hm _ hB_m)]
      rfl
    rw [h1, h2, h3, hrect (π ⁻¹' B') hB_m C hC]
  let ψ : SubMS Ω m × Z → F := fun p ↦ φ (X' p.1, p.2)
  have hψ_sm : StronglyMeasurable ψ :=
    hφ.comp_measurable ((hX'.comp measurable_fst).prodMk measurable_snd)
  have hψ_int₁ : Integrable ψ ν₁ :=
    (integrable_map_measure hψ_sm.aestronglyMeasurable hpair_meas.aemeasurable).mpr hφ_int
  have hψ_int₂ : Integrable ψ ν₂ := hν_eq ▸ hψ_int₁
  let g_sub : SubMS Ω m → F := fun q ↦ ∫ y, ψ (q, y) ∂(K q)
  have hg_sm : StronglyMeasurable g_sub :=
    StronglyMeasurable.integral_kernel_prod_right' hψ_sm
  have hg_int_μ : Integrable g_sub μ_m := hψ_int₂.integral_compProd
  have houter_sm : StronglyMeasurable[m] (fun ω ↦ ∫ y, φ (X ω, y) ∂(κ (X ω))) :=
    hg_sm.comp_measurable hπ_m
  have houter_int : Integrable (fun ω ↦ ∫ y, φ (X ω, y) ∂(κ (X ω))) P :=
    (integrable_map_measure hg_sm.aestronglyMeasurable hπ.aemeasurable).mp hg_int_μ
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hφ_int
    (fun _ _ _ ↦ houter_int.integrableOn) (fun s hs _ ↦ ?_) houter_sm.aestronglyMeasurable
  let s' : Set (SubMS Ω m) := {q | q.val ∈ s}
  have hs' : MeasurableSet s' := ⟨s, hs, rfl⟩
  have hleft : ∫ ω in s, (∫ y, φ (X ω, y) ∂(κ (X ω))) ∂P = ∫ q in s', g_sub q ∂μ_m :=
    (setIntegral_map hs' hg_sm.aestronglyMeasurable hπ.aemeasurable).symm
  have hcp : ∫ p in s' ×ˢ univ, ψ p ∂ν₂ = ∫ q in s', g_sub q ∂μ_m := by
    simpa only [Measure.restrict_univ, g_sub] using
      Measure.setIntegral_compProd hs' MeasurableSet.univ hψ_int₂.integrableOn
  have hright : ∫ p in s' ×ˢ univ, ψ p ∂ν₁ = ∫ ω in s, φ (X ω, Y ω) ∂P := by
    have hmap := setIntegral_map (hs'.prod MeasurableSet.univ)
      (hψ_sm.aestronglyMeasurable (μ := ν₁)) hpair_meas.aemeasurable
    have hpre : (fun ω ↦ (π ω, Y ω)) ⁻¹' (s' ×ˢ univ) = s := by
      ext ω
      simp [s', π]
    rw [hpre] at hmap
    exact hmap
  rw [hleft, ← hcp, ← hν_eq, hright]

/-- Unconditional expectation tower identity from conditional law on rectangles. -/
theorem integral_comp_eq_integral_of_condLaw {Ω S Z F : Type*} {m mΩ : MeasurableSpace Ω}
    [MeasurableSpace S] [MeasurableSpace Z] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {P : Measure[mΩ] Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ) {X : Ω → S}
    {Y : Ω → Z} (hX : Measurable[m] X) (hY : Measurable Y)
    {κ : S → Measure Z} (hκ_meas : Measurable κ) (hκ_prob : ∀ s, IsProbabilityMeasure (κ s))
    (hrect : ∀ B, MeasurableSet[m] B → ∀ A, MeasurableSet A →
      P (B ∩ Y ⁻¹' A) = ∫⁻ ω in B, κ (X ω) A ∂P)
    {φ : S × Z → F} (hφ : StronglyMeasurable φ)
    (hφ_int : Integrable (fun ω ↦ φ (X ω, Y ω)) P) :
    ∫ ω, φ (X ω, Y ω) ∂P = ∫ ω, (∫ y, φ (X ω, y) ∂(κ (X ω))) ∂P := by
  have hce := condExp_comp_eq_integral_of_condLaw hm hX hY hκ_meas hκ_prob hrect hφ hφ_int
  calc
    ∫ ω, φ (X ω, Y ω) ∂P = ∫ ω, P[fun ω' ↦ φ (X ω', Y ω') | m] ω ∂P :=
      (integral_condExp hm).symm
    _ = ∫ ω, (∫ y, φ (X ω, y) ∂(κ (X ω))) ∂P := integral_congr_ae hce

/-- Every centered isotropic Euclidean Gaussian random vector belongs to `MemLp · 2 P`. -/
theorem memLp_two_multivariateGaussianNoise {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ζ : Ω → EuclideanSpace ℝ (Fin d)} (hζ_meas : Measurable ζ) {σ_DP : ℝ}
    (hζ_law : HasLaw ζ
      (multivariateGaussian 0 ((σ_DP ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) P) :
    MemLp ζ 2 P := by
  have hid : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2
      (multivariateGaussian 0 ((σ_DP ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) :=
    IsGaussian.memLp_two_id
  rw [← hζ_law.map_eq] at hid
  exact (memLp_map_measure_iff hid.aestronglyMeasurable hζ_meas.aemeasurable).mp hid

/-- Conditional expectation of the inner product `⟪U ω, ζ ω⟫_ℝ` vanishes a.e. when `ζ` is
centered isotropic Gaussian independent of `m₁` (`m ≤ m₁ ≤ mΩ`) and `U` is `m₁`-measurable. -/
theorem condExp_inner_noise_ae_eq_zero {d : ℕ} {Ω : Type*} {m m₁ mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P] (hm : m ≤ m₁) (hm₁ : m₁ ≤ mΩ)
    {U ζ : Ω → EuclideanSpace ℝ (Fin d)} (hU : StronglyMeasurable[m₁] U)
    (hU_int : Integrable U P)
    (hindep : Indep m₁ (MeasurableSpace.comap ζ inferInstance) P) {σ_DP : ℝ}
    (hζ_law : HasLaw ζ
      (multivariateGaussian 0 ((σ_DP ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) P) :
    P[fun ω ↦ ⟪U ω, ζ ω⟫_ℝ | m] =ᵐ[P] 0 := by
  have hUZ : IndepFun U ζ P :=
    indep_of_indep_of_le_left hindep (Measurable.comap_le hU.measurable)
  have hζ_int : Integrable ζ P := hζ_law.integrable IsGaussian.integrable_id
  have hint_inner : Integrable (fun ω ↦ ⟪U ω, ζ ω⟫_ℝ) P :=
    hUZ.integrable_bilin hU_int hζ_int (innerSL ℝ)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (hm.trans hm₁) hint_inner
    (fun _ _ _ ↦ integrableOn_zero) (fun s hs _ ↦ ?_)
    stronglyMeasurable_const.aestronglyMeasurable).symm
  have hs₁ : MeasurableSet[m₁] s := hm s hs
  have hs₀ : MeasurableSet[mΩ] s := hm₁ s hs₁
  have hind_sm : StronglyMeasurable[m₁] (s.indicator U) := hU.indicator hs₁
  have hind_int : Integrable (s.indicator U) P := hU_int.indicator hs₀
  have hind_indep : IndepFun (s.indicator U) ζ P :=
    indep_of_indep_of_le_left hindep (Measurable.comap_le hind_sm.measurable)
  have hbil := hind_indep.integral_bilin hind_int hζ_int (innerSL ℝ)
  have hζ_mean : ∫ ω, ζ ω ∂P = 0 := by
    rw [hζ_law.integral_eq, integral_id_multivariateGaussian]
  rw [hζ_mean, map_zero] at hbil
  have hset : ∫ ω in s, ⟪U ω, ζ ω⟫_ℝ ∂P = ∫ ω, ((innerSL ℝ) (s.indicator U ω)) (ζ ω) ∂P := by
    rw [← integral_indicator hs₀]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    by_cases hω : ω ∈ s <;> simp [hω, innerSL_apply_apply]
  rw [integral_zero, eq_comm]
  exact hset.trans hbil

/-- Conditional expectation of `‖ζ ω‖ ^ 2` given `m` (`m ≤ m₁ ≤ mΩ`) equals `d * σ_DP ^ 2` a.e.
when `ζ` is centered isotropic Gaussian independent of `m₁`. -/
theorem condExp_norm_sq_noise_ae_eq {d : ℕ} {Ω : Type*} {m m₁ mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P] (hm : m ≤ m₁) (hm₁ : m₁ ≤ mΩ)
    {ζ : Ω → EuclideanSpace ℝ (Fin d)} (hζ_meas : Measurable ζ)
    (hindep : Indep m₁ (MeasurableSpace.comap ζ inferInstance) P) {σ_DP : ℝ}
    (hζ_law : HasLaw ζ
      (multivariateGaussian 0 ((σ_DP ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) P) :
    P[fun ω ↦ ‖ζ ω‖ ^ 2 | m] =ᵐ[P] fun _ ↦ (d : ℝ) * σ_DP ^ 2 := by
  let v : ℝ≥0 := ⟨σ_DP ^ 2, sq_nonneg _⟩
  have hζ_law' : HasLaw ζ (multivariateGaussian 0 ((v : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))) P :=
    hζ_law
  have hsq_meas : Measurable (fun ω ↦ ‖ζ ω‖ ^ 2) := hζ_meas.norm.pow_const 2
  have hind_m : Indep (MeasurableSpace.comap (fun ω ↦ ‖ζ ω‖ ^ 2) inferInstance) m P := by
    have h1 : Indep m (MeasurableSpace.comap ζ inferInstance) P :=
      indep_of_indep_of_le_left hindep hm
    have hle : MeasurableSpace.comap (fun ω ↦ ‖ζ ω‖ ^ 2) inferInstance ≤
        MeasurableSpace.comap ζ inferInstance := by
      rintro s ⟨t, ht, rfl⟩
      exact ⟨(fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) ⁻¹' t,
        (measurable_norm.pow_const 2) ht, rfl⟩
    exact (indep_of_indep_of_le_right h1 hle).symm
  have hsm : StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ ‖ζ ω‖ ^ 2) inferInstance]
      (fun ω ↦ ‖ζ ω‖ ^ 2) :=
    (Measurable.of_comap_le le_rfl).stronglyMeasurable
  have hce := condExp_indep_eq (μ := P) (f := fun ω ↦ ‖ζ ω‖ ^ 2)
    hsq_meas.comap_le (hm.trans hm₁) hsm hind_m
  have hmean : ∫ ω, ‖ζ ω‖ ^ 2 ∂P = (d : ℝ) * σ_DP ^ 2 := by
    have heq := hζ_law'.integral_comp (f := fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)
      (by fun_prop)
    have hnorm := integral_norm_sq_multivariateGaussian_zero_smul_one (ι := Fin d) v
    simp only [Function.comp_def] at heq
    rw [Fintype.card_fin] at hnorm
    exact heq.trans hnorm
  exact hce.trans (ae_of_all _ fun _ ↦ hmean)

end StochasticProcesses

end Papers.arxiv_2404_10995
