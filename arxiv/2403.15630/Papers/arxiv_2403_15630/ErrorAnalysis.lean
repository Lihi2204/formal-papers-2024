module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Al-Jarrah, Bamdad Hosseini,
   Amirhossein Taghvaei, "Data-Driven Approximation of Stationary Nonlinear Filters with Optimal
   Transport Maps", arXiv:2403.15630, https://arxiv.org/abs/2403.15630. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_15630.ConditionalOT
public import Papers.arxiv_2403_15630.FilteringSetup

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Conditional Optimal Transport Characterization and Error Analysis for Nonlinear Filtering

Formalization of Steps 2–3 (`OTDDF.tex:61-83`, `\eqref{eq:target-source}`,
`\eqref{eq:F-T-identity}`) and Section 3.3 (`error_analysis.tex`, `\eqref{eq:pitP-bound}`) of
Al-Jarrah, Hosseini, and Taghvaei
(`arXiv:2403.15630`). All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Target and independent source measures** (`\eqref{eq:target-source}`):
  `hmmObsTrajLaw`, `truncatedJointTarget` ($\nu = \mathrm{Law}(X_t, Y_{t,s})$ with
  $X_s \sim \mu$), `truncatedIndepSource` ($\eta = \mu \otimes \mathrm{Law}(Y_{t,s})$), and
  `condDistrib_truncatedJointTarget_eq_filterKernel`.
- **Conditional Brenier pushforward identity and shift-invariance** (`\eqref{eq:F-T-identity}`,
  Steps 2–3): `truncatedPosterior_eq_pushforward_brenier_restarted`,
  `truncatedPosterior_eq_pushforward_brenier`, `truncatedJointTarget_shift_invariant`,
  `truncatedIndepSource_shift_invariant`, and `conditional_brenier_shift_invariant`.
- **Algorithm assumptions**: `AlgorithmAssumptions` bundling A.3a
  ($\mu = \pi_0$), A.3b ($\exists M > 0,\,\forall t,\, d(\pi_t, \mu) < M$), and A.3c
  ($0 < \alpha$ and $\alpha$-strong $c$-concavity of $\hat{f}_{w,0}^\mu$ in $x$).
- **Filter approximation error bounds** (`\label{prop:mean-field}`, `\eqref{eq:pitP-bound}`):
  `error_bound_deterministic` (fixed learned pair $(\hat{f}_{w,0}^\mu, \hat{T}_{w,0}^\mu)$) and
  `error_bound_random_training` (measurable training-dependent pair over
  $P_{\mathrm{train}} \otimes P$).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2403_15630

/-! ### 1. Target Joint Distribution and Independent Source Coupling (`\eqref{eq:target-source}`) -/

section TargetAndSource

variable {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]

/-- Joint HMM trajectory law on $\mathbb{N} \to E \times F$ induced by initial state law $\pi_0$,
dummy initial observation $y_0$, transition kernels $a_t$, and observation likelihood densities
$h_t(y \mid x)$ with respect to a $\sigma$-finite reference measure $\mu_{\mathrm{ref}}$. -/
def hmmObsTrajLaw (π₀ : ProbabilityMeasure E) (y₀ : F)
    (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)]
    {h : ℕ → F → E → ℝ} (hh_meas : ∀ t, Measurable (Function.uncurry (h t)))
    (hh_nonneg : ∀ t y x, 0 ≤ h t y x)
    {μ_ref : Measure F} [SigmaFinite μ_ref]
    (hh_int : ∀ t x, ∫ y, h t y x ∂μ_ref = 1) : Measure (ℕ → E × F) :=
  let b : ℕ → Kernel E F := fun k ↦ obsDensityKernel (h k) μ_ref
  let _ := fun k ↦ isMarkovKernel_obsDensityKernel (hh_meas k) (hh_nonneg k) (hh_int k)
  hmmTrajLaw π₀ y₀ a b

/-- Definitional unfolding of `hmmObsTrajLaw`. -/
lemma hmmObsTrajLaw_def (π₀ : ProbabilityMeasure E) (y₀ : F)
    (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)]
    {h : ℕ → F → E → ℝ} (hh_meas : ∀ t, Measurable (Function.uncurry (h t)))
    (hh_nonneg : ∀ t y x, 0 ≤ h t y x)
    {μ_ref : Measure F} [SigmaFinite μ_ref]
    (hh_int : ∀ t x, ∫ y, h t y x ∂μ_ref = 1) :
    let b : ℕ → Kernel E F := fun k ↦ obsDensityKernel (h k) μ_ref
    let _ := fun k ↦ isMarkovKernel_obsDensityKernel (hh_meas k) (hh_nonneg k) (hh_int k)
    hmmObsTrajLaw π₀ y₀ a hh_meas hh_nonneg hh_int = hmmTrajLaw π₀ y₀ a b :=
  rfl

/-- `hmmObsTrajLaw` is a probability measure on $\mathbb{N} \to E \times F$. -/
instance isProbabilityMeasure_hmmObsTrajLaw (π₀ : ProbabilityMeasure E) (y₀ : F)
    (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)]
    {h : ℕ → F → E → ℝ} (hh_meas : ∀ t, Measurable (Function.uncurry (h t)))
    (hh_nonneg : ∀ t y x, 0 ≤ h t y x)
    {μ_ref : Measure F} [SigmaFinite μ_ref]
    (hh_int : ∀ t x, ∫ y, h t y x ∂μ_ref = 1) :
    IsProbabilityMeasure (hmmObsTrajLaw π₀ y₀ a hh_meas hh_nonneg hh_int) := by
  rw [hmmObsTrajLaw_def]
  infer_instance

/-- Target joint distribution $\nu = \mathrm{Law}(X_t, Y_{t,s})$ with $X_s \sim \mu$ under the
restarted HMM trajectory law (`\eqref{eq:target-source}`). -/
def truncatedJointTarget (μ : ProbabilityMeasure E) (y₀ : F)
    (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)]
    {h : ℕ → F → E → ℝ} (hh_meas : ∀ t, Measurable (Function.uncurry (h t)))
    (hh_nonneg : ∀ t y x, 0 ≤ h t y x)
    {μ_ref : Measure F} [SigmaFinite μ_ref]
    (hh_int : ∀ t x, ∫ y, h t y x ∂μ_ref = 1)
    (t s : ℕ) : Measure (E × (Fin (t - s) → F)) :=
  (hmmObsTrajLaw μ y₀ (fun k ↦ a (s + k))
      (fun k ↦ hh_meas (s + k)) (fun k ↦ hh_nonneg (s + k)) (fun k ↦ hh_int (s + k))).map
    (fun ω ↦ (stateProcess ω (t - s), obsHistory (t - s) 0 (obsProcess ω)))

/-- Definitional unfolding of `truncatedJointTarget`. -/
lemma truncatedJointTarget_def (μ : ProbabilityMeasure E) (y₀ : F)
    (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)]
    {h : ℕ → F → E → ℝ} (hh_meas : ∀ t, Measurable (Function.uncurry (h t)))
    (hh_nonneg : ∀ t y x, 0 ≤ h t y x)
    {μ_ref : Measure F} [SigmaFinite μ_ref]
    (hh_int : ∀ t x, ∫ y, h t y x ∂μ_ref = 1)
    (t s : ℕ) :
    truncatedJointTarget μ y₀ a hh_meas hh_nonneg hh_int t s =
      (hmmObsTrajLaw μ y₀ (fun k ↦ a (s + k))
          (fun k ↦ hh_meas (s + k)) (fun k ↦ hh_nonneg (s + k)) (fun k ↦ hh_int (s + k))).map
        (fun ω ↦ (stateProcess ω (t - s), obsHistory (t - s) 0 (obsProcess ω))) :=
  rfl

/-- `truncatedJointTarget` is a probability measure on $E \times F^{t - s}$. -/
instance isProbabilityMeasure_truncatedJointTarget (μ : ProbabilityMeasure E) (y₀ : F)
    (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)]
    {h : ℕ → F → E → ℝ} (hh_meas : ∀ t, Measurable (Function.uncurry (h t)))
    (hh_nonneg : ∀ t y x, 0 ≤ h t y x)
    {μ_ref : Measure F} [SigmaFinite μ_ref]
    (hh_int : ∀ t x, ∫ y, h t y x ∂μ_ref = 1)
    (t s : ℕ) :
    IsProbabilityMeasure (truncatedJointTarget μ y₀ a hh_meas hh_nonneg hh_int t s) := by
  rw [truncatedJointTarget_def]
  infer_instance

/-- First marginal of `truncatedJointTarget` is the restarted state law $\mathrm{Law}(X_t)$ with
$X_s \sim \mu$. -/
lemma truncatedJointTarget_fst (μ : ProbabilityMeasure E) (y₀ : F)
    (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)]
    {h : ℕ → F → E → ℝ} (hh_meas : ∀ t, Measurable (Function.uncurry (h t)))
    (hh_nonneg : ∀ t y x, 0 ≤ h t y x)
    {μ_ref : Measure F} [SigmaFinite μ_ref]
    (hh_int : ∀ t x, ∫ y, h t y x ∂μ_ref = 1)
    (t s : ℕ) :
    (truncatedJointTarget μ y₀ a hh_meas hh_nonneg hh_int t s).map Prod.fst =
      (hmmObsTrajLaw μ y₀ (fun k ↦ a (s + k))
          (fun k ↦ hh_meas (s + k)) (fun k ↦ hh_nonneg (s + k)) (fun k ↦ hh_int (s + k))).map
        (fun ω ↦ stateProcess ω (t - s)) := by
  rw [truncatedJointTarget_def,
    Measure.map_map measurable_fst
      ((measurable_stateProcess (t - s)).prodMk (measurable_obsHistory_process (t - s) 0))]
  rfl

/-- Second marginal of `truncatedJointTarget` is the restarted observation-window law
$\mathrm{Law}(Y_{t,s})$ with $X_s \sim \mu$. -/
lemma truncatedJointTarget_snd (μ : ProbabilityMeasure E) (y₀ : F)
    (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)]
    {h : ℕ → F → E → ℝ} (hh_meas : ∀ t, Measurable (Function.uncurry (h t)))
    (hh_nonneg : ∀ t y x, 0 ≤ h t y x)
    {μ_ref : Measure F} [SigmaFinite μ_ref]
    (hh_int : ∀ t x, ∫ y, h t y x ∂μ_ref = 1)
    (t s : ℕ) :
    (truncatedJointTarget μ y₀ a hh_meas hh_nonneg hh_int t s).map Prod.snd =
      (hmmObsTrajLaw μ y₀ (fun k ↦ a (s + k))
          (fun k ↦ hh_meas (s + k)) (fun k ↦ hh_nonneg (s + k)) (fun k ↦ hh_int (s + k))).map
        (fun ω ↦ obsHistory (t - s) 0 (obsProcess ω)) := by
  rw [truncatedJointTarget_def,
    Measure.map_map measurable_snd
      ((measurable_stateProcess (t - s)).prodMk (measurable_obsHistory_process (t - s) 0))]
  rfl

/-- Independent source coupling $\eta = \mu \otimes \mathrm{Law}(Y_{t,s})$ with $X_s \sim \mu$
(`\eqref{eq:target-source}`). -/
def truncatedIndepSource (μ : ProbabilityMeasure E) (y₀ : F)
    (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)]
    {h : ℕ → F → E → ℝ} (hh_meas : ∀ t, Measurable (Function.uncurry (h t)))
    (hh_nonneg : ∀ t y x, 0 ≤ h t y x)
    {μ_ref : Measure F} [SigmaFinite μ_ref]
    (hh_int : ∀ t x, ∫ y, h t y x ∂μ_ref = 1)
    (t s : ℕ) : Measure (E × (Fin (t - s) → F)) :=
  (μ : Measure E).prod ((truncatedJointTarget μ y₀ a hh_meas hh_nonneg hh_int t s).map Prod.snd)

/-- Definitional unfolding of `truncatedIndepSource`. -/
lemma truncatedIndepSource_def (μ : ProbabilityMeasure E) (y₀ : F)
    (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)]
    {h : ℕ → F → E → ℝ} (hh_meas : ∀ t, Measurable (Function.uncurry (h t)))
    (hh_nonneg : ∀ t y x, 0 ≤ h t y x)
    {μ_ref : Measure F} [SigmaFinite μ_ref]
    (hh_int : ∀ t x, ∫ y, h t y x ∂μ_ref = 1)
    (t s : ℕ) :
    truncatedIndepSource μ y₀ a hh_meas hh_nonneg hh_int t s =
      (μ : Measure E).prod
        ((truncatedJointTarget μ y₀ a hh_meas hh_nonneg hh_int t s).map Prod.snd) :=
  rfl

/-- `truncatedIndepSource` is a probability measure on $E \times F^{t - s}$. -/
instance isProbabilityMeasure_truncatedIndepSource (μ : ProbabilityMeasure E) (y₀ : F)
    (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)]
    {h : ℕ → F → E → ℝ} (hh_meas : ∀ t, Measurable (Function.uncurry (h t)))
    (hh_nonneg : ∀ t y x, 0 ≤ h t y x)
    {μ_ref : Measure F} [SigmaFinite μ_ref]
    (hh_int : ∀ t x, ∫ y, h t y x ∂μ_ref = 1)
    (t s : ℕ) :
    IsProbabilityMeasure (truncatedIndepSource μ y₀ a hh_meas hh_nonneg hh_int t s) := by
  rw [truncatedIndepSource_def]
  infer_instance

/-- Regular conditional distribution $\nu_{X \mid Y}(\cdot \mid y_{t,s})$ of
`truncatedJointTarget` agrees almost everywhere under the observation marginal with the
recursive filter kernel $F_{t,s}(y_{t,s})(\mu)$ (`OTDDF.tex:69`). -/
theorem condDistrib_truncatedJointTarget_eq_filterKernel
    [StandardBorelSpace E] [Nonempty E]
    (μ : ProbabilityMeasure E) (y₀ : F)
    (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)]
    {h : ℕ → F → E → ℝ} (hh_meas : ∀ t, Measurable (Function.uncurry (h t)))
    (hh_nonneg : ∀ t y x, 0 ≤ h t y x)
    {μ_ref : Measure F} [SigmaFinite μ_ref]
    (hh_int : ∀ t x, ∫ y, h t y x ∂μ_ref = 1)
    (t s : ℕ) :
    let ν := truncatedJointTarget μ y₀ a hh_meas hh_nonneg hh_int t s
    let a_s : ℕ → Kernel E E := fun k ↦ a (s + k)
    condDistrib Prod.fst Prod.snd ν =ᵐ[ν.map Prod.snd]
      filterKernel a_s (fun k ↦ hh_meas (s + k)) (fun k ↦ hh_nonneg (s + k)) μ (t - s) := by
  intro ν a_s
  let b_s : ℕ → Kernel E F := fun k ↦ obsDensityKernel (h (s + k)) μ_ref
  let _ := fun k ↦ isMarkovKernel_obsDensityKernel
    (hh_meas (s + k)) (hh_nonneg (s + k)) (hh_int (s + k))
  let P_s := hmmTrajLaw μ y₀ a_s b_s
  have hswap : ν.map Prod.swap =
      (ν.map Prod.snd) ⊗ₘ
        filterKernel a_s (fun k ↦ hh_meas (s + k)) (fun k ↦ hh_nonneg (s + k)) μ (t - s) := by
    have h1 : ν.map Prod.swap =
        P_s.map (fun ω ↦ (obsWindow 0 (t - s) (obsProcess ω), stateProcess ω (t - s))) := by
      dsimp only [ν]
      rw [truncatedJointTarget_def, hmmObsTrajLaw_def,
        Measure.map_map measurable_swap
          ((measurable_stateProcess (t - s)).prodMk (measurable_obsHistory_process (t - s) 0))]
      rfl
    rw [h1, truncatedJointTarget_snd, hmmObsTrajLaw_def]
    exact map_obsWindow_prod_stateProcess_eq_compProd μ y₀ a_s
      (fun k ↦ hh_meas (s + k)) (fun k ↦ hh_nonneg (s + k)) (fun k ↦ hh_int (s + k)) (t - s)
  exact condDistrib_ae_eq_of_measure_eq_compProd_of_measurable measurable_snd measurable_fst hswap

end TargetAndSource

/-! ### 2. Conditional OT Pushforward Identity and Shift-Invariance (`\eqref{eq:F-T-identity}`) -/

section ConditionalOTPushforward

private lemma kernel_traj_congr {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {κ₁ κ₂ : (n : ℕ) → Kernel ((i : ↥(Finset.Iic n)) → X ↑i) (X (n + 1))}
    [h₁ : ∀ n, IsMarkovKernel (κ₁ n)] [h₂ : ∀ n, IsMarkovKernel (κ₂ n)]
    (h : κ₁ = κ₂) (a : ℕ) :
    @Kernel.traj X _ κ₁ h₁ a = @Kernel.traj X _ κ₂ h₂ a := by
  subst h
  cases Subsingleton.elim h₁ h₂
  rfl

private lemma hmmHistoryKernel_congr_succ {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {a₁ a₂ : ℕ → Kernel E E} {b₁ b₂ : ℕ → Kernel E F} (k : ℕ)
    (ha : a₁ (k + 1) = a₂ (k + 1)) (hb : b₁ (k + 1) = b₂ (k + 1)) :
    hmmHistoryKernel a₁ b₁ k = hmmHistoryKernel a₂ b₂ k :=
  congrArg₂
    (fun (κ₁ : Kernel E E) (κ₂ : Kernel E F) ↦
      ((κ₁.comap Prod.fst measurable_fst) ⊗ₖ (κ₂.comap Prod.snd measurable_snd)).comap
        (fun ω : Finset.Iic k → E × F ↦ ω ⟨k, Finset.mem_Iic.mpr le_rfl⟩)
        (measurable_pi_apply _))
    ha hb

private lemma hmmTrajLaw_eq_trajMeasure {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (π₀ : ProbabilityMeasure E) (y₀ : F)
    (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)]
    (b : ℕ → Kernel E F) [∀ t, IsMarkovKernel (b t)] :
    hmmTrajLaw π₀ y₀ a b =
      Kernel.trajMeasure ((π₀ : Measure E).prod (Measure.dirac y₀)) (hmmHistoryKernel a b) :=
  rfl

private lemma filterStepProb_congr_succ {E F : Type*} [MeasurableSpace E]
    {a₁ a₂ : ℕ → Kernel E E} [∀ t, IsMarkovKernel (a₁ t)] [∀ t, IsMarkovKernel (a₂ t)]
    {h₁ h₂ : ℕ → F → E → ℝ} (k : ℕ)
    (ha : a₁ (k + 1) = a₂ (k + 1)) (hb : h₁ (k + 1) = h₂ (k + 1)) :
    filterStepProb a₁ h₁ (k + 1) = filterStepProb a₂ h₂ (k + 1) := by
  ext y π s hs
  have hprop : propagateOp (a₁ (k + 1)) π = propagateOp (a₂ (k + 1)) π := by
    apply ProbabilityMeasure.toMeasure_injective
    ext s' hs'
    rw [propagateOp_apply _ _ hs', propagateOp_apply _ _ hs', ha]
  exact congrArg₂
    (fun (G : F → E → ℝ) (ρ : ProbabilityMeasure E) ↦
      ((conditionProbOp G y ρ : ProbabilityMeasure E) : Measure E) s)
    hb hprop

private lemma truncatedPosteriorFlow_eq {E F : Type*} [MeasurableSpace E]
    (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)]
    (h : ℕ → F → E → ℝ) (μ : ProbabilityMeasure E) (t s : ℕ) (ys : ℕ → F) :
    truncatedPosteriorFlow a h μ t s ys = filterOp a h t s ys μ :=
  rfl

private lemma exactPosteriorFlow_eq {E F : Type*} [MeasurableSpace E]
    (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)]
    (h : ℕ → F → E → ℝ) (π₀ : ProbabilityMeasure E) (ys : ℕ → F) (t : ℕ) :
    exactPosteriorFlow a h π₀ ys t = filterOp a h t 0 ys π₀ :=
  rfl

private lemma randomDualBLDist_eq {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    [MeasurableSpace E] (P : Measure Ω) (μ ν : Ω → ProbabilityMeasure E) :
    randomDualBLDist P μ ν = randomBoundedLipschitzDist P μ ν :=
  rfl

private lemma hmmObsTrajLaw_shifted_eq_of_timeInvariant {E F : Type*}
    [MeasurableSpace E] [MeasurableSpace F]
    (μ : ProbabilityMeasure E) (y₀ : F)
    (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)]
    (ha : ∀ t ≥ 1, a t = a 1)
    {h : ℕ → F → E → ℝ} (hh_meas : ∀ t, Measurable (Function.uncurry (h t)))
    (hh_nonneg : ∀ t y x, 0 ≤ h t y x)
    (hh : ∀ t ≥ 1, h t = h 1)
    {μ_ref : Measure F} [SigmaFinite μ_ref]
    (hh_int : ∀ t x, ∫ y, h t y x ∂μ_ref = 1)
    (s : ℕ) :
    hmmObsTrajLaw μ y₀ (fun k ↦ a (s + k))
        (fun k ↦ hh_meas (s + k)) (fun k ↦ hh_nonneg (s + k)) (fun k ↦ hh_int (s + k)) =
      hmmObsTrajLaw μ y₀ a hh_meas hh_nonneg hh_int := by
  let a_s : ℕ → Kernel E E := fun k ↦ a (s + k)
  let b_s : ℕ → Kernel E F := fun k ↦ obsDensityKernel (h (s + k)) μ_ref
  let _ := fun k ↦ isMarkovKernel_obsDensityKernel
    (hh_meas (s + k)) (hh_nonneg (s + k)) (hh_int (s + k))
  let b : ℕ → Kernel E F := fun k ↦ obsDensityKernel (h k) μ_ref
  let _ := fun k ↦ isMarkovKernel_obsDensityKernel (hh_meas k) (hh_nonneg k) (hh_int k)
  have hker : hmmHistoryKernel a_s b_s = hmmHistoryKernel a b := by
    funext k
    have ha_k : a_s (k + 1) = a (k + 1) :=
      (ha (s + (k + 1)) (by omega)).trans (ha (k + 1) (by omega)).symm
    have hh_k : h (s + (k + 1)) = h (k + 1) :=
      (hh (s + (k + 1)) (by omega)).trans (hh (k + 1) (by omega)).symm
    have hb_k : b_s (k + 1) = b (k + 1) := by
      simp [b_s, b, hh_k]
    exact hmmHistoryKernel_congr_succ k ha_k hb_k
  have htraj := kernel_traj_congr (X := fun _ ↦ E × F) hker 0
  rw [hmmObsTrajLaw_def, hmmObsTrajLaw_def, hmmTrajLaw_eq_trajMeasure, hmmTrajLaw_eq_trajMeasure,
    Kernel.trajMeasure, Kernel.trajMeasure]
  exact congrArg (fun (κ : Kernel (Finset.Iic 0 → E × F) (ℕ → E × F)) ↦ κ ∘ₘ _) htraj

/-- **Step 3 (`OTDDF.tex:79-83`)**: under `IsStationaryHMM`, the target joint distribution
$\nu = \mathrm{Law}(X_t, Y_{t,s})$ with $X_s \sim \mu$ equals the time-zero window target
distribution for window width $w = t - s$. -/
theorem truncatedJointTarget_shift_invariant {n m : ℕ}
    (π₀ μ : ProbabilityMeasure (StateSpace n)) (y₀ : ObsSpace m)
    (a : ℕ → Kernel (StateSpace n) (StateSpace n)) [∀ t, IsMarkovKernel (a t)]
    {h : ℕ → ObsSpace m → StateSpace n → ℝ}
    (hh_meas : ∀ t, Measurable (Function.uncurry (h t)))
    (hh_nonneg : ∀ t y x, 0 ≤ h t y x)
    {μ_ref : Measure (ObsSpace m)} [SigmaFinite μ_ref]
    (hh_int : ∀ t x, ∫ y, h t y x ∂μ_ref = 1)
    (hstat : IsStationaryHMM a h π₀) (t s : ℕ) :
    truncatedJointTarget μ y₀ a hh_meas hh_nonneg hh_int t s =
      truncatedJointTarget μ y₀ a hh_meas hh_nonneg hh_int (t - s) 0 := by
  have hlaw_s := hmmObsTrajLaw_shifted_eq_of_timeInvariant μ y₀ a hstat.transition_timeInvariant
    hh_meas hh_nonneg hstat.observation_timeInvariant hh_int s
  have hlaw_0 := hmmObsTrajLaw_shifted_eq_of_timeInvariant μ y₀ a hstat.transition_timeInvariant
    hh_meas hh_nonneg hstat.observation_timeInvariant hh_int 0
  rw [truncatedJointTarget_def, truncatedJointTarget_def, hlaw_s, hlaw_0]
  rfl

/-- **Step 3 (`OTDDF.tex:79-83`)**: under `IsStationaryHMM`, the independent source coupling
$\eta = \mu \otimes \mathrm{Law}(Y_{t,s})$ equals the time-zero window source coupling for
window width $w = t - s$. -/
theorem truncatedIndepSource_shift_invariant {n m : ℕ}
    (π₀ μ : ProbabilityMeasure (StateSpace n)) (y₀ : ObsSpace m)
    (a : ℕ → Kernel (StateSpace n) (StateSpace n)) [∀ t, IsMarkovKernel (a t)]
    {h : ℕ → ObsSpace m → StateSpace n → ℝ}
    (hh_meas : ∀ t, Measurable (Function.uncurry (h t)))
    (hh_nonneg : ∀ t y x, 0 ≤ h t y x)
    {μ_ref : Measure (ObsSpace m)} [SigmaFinite μ_ref]
    (hh_int : ∀ t x, ∫ y, h t y x ∂μ_ref = 1)
    (hstat : IsStationaryHMM a h π₀) (t s : ℕ) :
    truncatedIndepSource μ y₀ a hh_meas hh_nonneg hh_int t s =
      truncatedIndepSource μ y₀ a hh_meas hh_nonneg hh_int (t - s) 0 := by
  rw [truncatedIndepSource_def, truncatedIndepSource_def,
    truncatedJointTarget_shift_invariant π₀ μ y₀ a hh_meas hh_nonneg hh_int hstat t s]
  rfl

private lemma truncatedJointTarget_snd_stationary {n m : ℕ}
    (π₀ : ProbabilityMeasure (StateSpace n)) (y₀ : ObsSpace m)
    (a : ℕ → Kernel (StateSpace n) (StateSpace n)) [∀ t, IsMarkovKernel (a t)]
    {h : ℕ → ObsSpace m → StateSpace n → ℝ}
    (hh_meas : ∀ t, Measurable (Function.uncurry (h t)))
    (hh_nonneg : ∀ t y x, 0 ≤ h t y x)
    {μ_ref : Measure (ObsSpace m)} [SigmaFinite μ_ref]
    (hh_int : ∀ t x, ∫ y, h t y x ∂μ_ref = 1)
    (hstat : IsStationaryHMM a h π₀) (t s : ℕ) :
    (truncatedJointTarget π₀ y₀ a hh_meas hh_nonneg hh_int t s).map Prod.snd =
      (hmmObsTrajLaw π₀ y₀ a hh_meas hh_nonneg hh_int).map
        (fun ω ↦ obsWindow s (t - s) (obsProcess ω)) := by
  let _ := fun k ↦ isMarkovKernel_obsDensityKernel (hh_meas k) (hh_nonneg k) (hh_int k)
  have hlaw_s := hmmObsTrajLaw_shifted_eq_of_timeInvariant π₀ y₀ a hstat.transition_timeInvariant
    hh_meas hh_nonneg hstat.observation_timeInvariant hh_int s
  have hb_ti : ∀ k ≥ 1, obsDensityKernel (h k) μ_ref = obsDensityKernel (h 1) μ_ref := by
    intro k hk
    rw [hstat.observation_timeInvariant k hk]
  rw [truncatedJointTarget_snd, hlaw_s, hmmObsTrajLaw_def]
  exact (hstat.map_obsWindow_shift_eq y₀ hb_ti s (t - s)).symm

private lemma memLp_fst_truncatedJointTarget_stationary {n m : ℕ}
    (π₀ : ProbabilityMeasure (StateSpace n)) (y₀ : ObsSpace m)
    (a : ℕ → Kernel (StateSpace n) (StateSpace n)) [∀ t, IsMarkovKernel (a t)]
    {h : ℕ → ObsSpace m → StateSpace n → ℝ}
    (hh_meas : ∀ t, Measurable (Function.uncurry (h t)))
    (hh_nonneg : ∀ t y x, 0 ≤ h t y x)
    {μ_ref : Measure (ObsSpace m)} [SigmaFinite μ_ref]
    (hh_int : ∀ t x, ∫ y, h t y x ∂μ_ref = 1)
    (hstat : IsStationaryHMM a h π₀) (t s : ℕ) :
    MemLp Prod.fst 2 (truncatedJointTarget π₀ y₀ a hh_meas hh_nonneg hh_int t s) := by
  let _ := fun k ↦ isMarkovKernel_obsDensityKernel (hh_meas k) (hh_nonneg k) (hh_int k)
  have hlaw_s := hmmObsTrajLaw_shifted_eq_of_timeInvariant π₀ y₀ a hstat.transition_timeInvariant
    hh_meas hh_nonneg hstat.observation_timeInvariant hh_int s
  have hfst :
      (truncatedJointTarget π₀ y₀ a hh_meas hh_nonneg hh_int t s).map Prod.fst =
        (π₀ : Measure (StateSpace n)) := by
    rw [truncatedJointTarget_fst, hlaw_s, hmmObsTrajLaw_def]
    exact hstat.map_stateProcess_eq y₀ _ (t - s)
  have hmem : MemLp (id : StateSpace n → StateSpace n) 2
      ((truncatedJointTarget π₀ y₀ a hh_meas hh_nonneg hh_int t s).map Prod.fst) := by
    rw [hfst]
    exact hstat.memLp_two
  have he := eLpNorm_map_measure (p := 2) hmem.aestronglyMeasurable measurable_fst.aemeasurable
  have hlt : eLpNorm Prod.fst 2
      (truncatedJointTarget π₀ y₀ a hh_meas hh_nonneg hh_int t s) < ⊤ := by
    change eLpNorm (id ∘ Prod.fst) 2
      (truncatedJointTarget π₀ y₀ a hh_meas hh_nonneg hh_int t s) < ⊤
    rw [← he]
    exact hmem.eLpNorm_lt_top
  exact hlt

private lemma windowFilterOp_shifted_eq_of_timeInvariant {E F : Type*} [MeasurableSpace E]
    (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)]
    (h : ℕ → F → E → ℝ)
    (ha : ∀ t ≥ 1, a t = a 1) (hh : ∀ t ≥ 1, h t = h 1)
    (s w : ℕ) (ys : Fin w → F) (μ : ProbabilityMeasure E) :
    windowFilterOp (fun k ↦ a (s + k)) (fun k ↦ h (s + k)) w ys μ =
      windowFilterOp a h w ys μ := by
  induction w with
  | zero => rfl
  | succ k ih =>
      have ha_k : a (s + (k + 1)) = a (k + 1) :=
        (ha (s + (k + 1)) (by omega)).trans (ha (k + 1) (by omega)).symm
      have hh_k : h (s + (k + 1)) = h (k + 1) :=
        (hh (s + (k + 1)) (by omega)).trans (hh (k + 1) (by omega)).symm
      have hstep : filterStepProb (fun j ↦ a (s + j)) (fun j ↦ h (s + j)) (k + 1) =
          filterStepProb a h (k + 1) :=
        filterStepProb_congr_succ k ha_k hh_k
      simp only [windowFilterOp_succ, ih, hstep]

/-- **Step 2 (`\eqref{eq:F-T-identity}`, restarted law)**: for $s \le t$ and any prior $\mu$
with finite second moment and $\mu \ll \mathrm{Leb}$, the conditional Brenier map
$\overline{T}_{t,s}^\mu$ represents the restarted truncated posterior
$F_{t,s}(Y_{t,s})(\mu)$ as $\overline{T}_{t,s}^\mu(\cdot, Y_{t,s})_\# \mu$ almost everywhere
under the restarted HMM trajectory law. -/
theorem truncatedPosterior_eq_pushforward_brenier_restarted {n m : ℕ}
    (μ : ProbabilityMeasure (StateSpace n)) (y₀ : ObsSpace m)
    (a : ℕ → Kernel (StateSpace n) (StateSpace n)) [∀ t, IsMarkovKernel (a t)]
    {h : ℕ → ObsSpace m → StateSpace n → ℝ}
    (hh_meas : ∀ t, Measurable (Function.uncurry (h t)))
    (hh_nonneg : ∀ t y x, 0 ≤ h t y x)
    {μ_ref : Measure (ObsSpace m)} [SigmaFinite μ_ref]
    (hh_int : ∀ t x, ∫ y, h t y x ∂μ_ref = 1)
    {t s : ℕ} (hst : s ≤ t)
    (hν_mem : MemLp Prod.fst 2 (truncatedJointTarget μ y₀ a hh_meas hh_nonneg hh_int t s))
    (hμ_mem : MemLp id 2 (μ : Measure (StateSpace n)))
    (hμ_ac : (μ : Measure (StateSpace n)) ≪ volume) :
    let ν := truncatedJointTarget μ y₀ a hh_meas hh_nonneg hh_int t s
    let η := truncatedIndepSource μ y₀ a hh_meas hh_nonneg hh_int t s
    let P_s := hmmObsTrajLaw μ y₀ (fun k ↦ a (s + k))
      (fun k ↦ hh_meas (s + k)) (fun k ↦ hh_nonneg (s + k)) (fun k ↦ hh_int (s + k))
    ∃ Tbar : StateSpace n × (Fin (t - s) → ObsSpace m) → StateSpace n,
      Measurable Tbar ∧ MemLp Tbar 2 η ∧
      (∀ᵐ ys ∂(ν.map Prod.snd),
        (μ : Measure (StateSpace n)).map (fun x ↦ Tbar (x, ys)) =
          condDistrib Prod.fst Prod.snd ν ys ∧
        TauCeti.IsKantorovichOptimalTransportMap
          (fun z : StateSpace n × StateSpace n ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
          (μ : Measure (StateSpace n)) (condDistrib Prod.fst Prod.snd ν ys)
          (fun x ↦ Tbar (x, ys))) ∧
      (∀ᵐ ω ∂P_s,
        truncatedPosteriorFlow a h μ t s (fun idx ↦ obsProcess ω (idx - s)) =
          μ.map (fun x ↦ Tbar (x, obsWindow 0 (t - s) (obsProcess ω)))) := by
  intro ν η P_s
  obtain ⟨Tbar, hTbar_meas, hTbar_mem, hae_brenier⟩ :=
    exists_conditional_brenier_map (ρ := volume) hν_mem μ hμ_mem hμ_ac
  refine ⟨Tbar, hTbar_meas, hTbar_mem, hae_brenier, ?_⟩
  have hcd := condDistrib_truncatedJointTarget_eq_filterKernel
    μ y₀ a hh_meas hh_nonneg hh_int t s
  have hae_ys : ∀ᵐ ys ∂(P_s.map (fun ω ↦ obsHistory (t - s) 0 (obsProcess ω))),
      (μ : Measure (StateSpace n)).map (fun x ↦ Tbar (x, ys)) =
        filterKernel (fun k ↦ a (s + k))
          (fun k ↦ hh_meas (s + k)) (fun k ↦ hh_nonneg (s + k)) μ (t - s) ys := by
    rw [← truncatedJointTarget_snd]
    filter_upwards [hae_brenier, hcd] with ys hy_b hy_cd
    exact hy_b.1.trans hy_cd
  have hae_ω := ae_of_ae_map (measurable_obsHistory_process (t - s) 0).aemeasurable hae_ys
  filter_upwards [hae_ω] with ω hω
  change (μ : Measure (StateSpace n)).map
      (fun x ↦ Tbar (x, obsWindow 0 (t - s) (obsProcess ω))) =
    filterKernel (fun k ↦ a (s + k))
      (fun k ↦ hh_meas (s + k)) (fun k ↦ hh_nonneg (s + k)) μ (t - s)
      (obsHistory (t - s) 0 (obsProcess ω)) at hω
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, hω, filterKernel_obsHistory_eq_filterOp]
  congr 1
  exact (filterOp_shifted_eq hst a h (obsProcess ω) μ).symm

/-- **Step 2 (`\eqref{eq:F-T-identity}`, stationary law)**: under `IsStationaryHMM` with
$\mu = \pi_0$ and $s \le t$, the conditional Brenier map $\overline{T}_{t,s}^\mu$ represents
the truncated posterior $F_{t,s}(Y_{t,s})(\mu)$ as
$\overline{T}_{t,s}^\mu(\cdot, Y_{t,s})_\# \mu$ for $P$-almost every trajectory $\omega$. -/
theorem truncatedPosterior_eq_pushforward_brenier {n m : ℕ}
    (π₀ μ : ProbabilityMeasure (StateSpace n)) (y₀ : ObsSpace m)
    (a : ℕ → Kernel (StateSpace n) (StateSpace n)) [∀ t, IsMarkovKernel (a t)]
    {h : ℕ → ObsSpace m → StateSpace n → ℝ}
    (hh_meas : ∀ t, Measurable (Function.uncurry (h t)))
    (hh_nonneg : ∀ t y x, 0 ≤ h t y x)
    {μ_ref : Measure (ObsSpace m)} [SigmaFinite μ_ref]
    (hh_int : ∀ t x, ∫ y, h t y x ∂μ_ref = 1)
    (hstat : IsStationaryHMM a h π₀) (hμ : μ = π₀)
    {t s : ℕ} (hst : s ≤ t) :
    let ν := truncatedJointTarget μ y₀ a hh_meas hh_nonneg hh_int t s
    let η := truncatedIndepSource μ y₀ a hh_meas hh_nonneg hh_int t s
    let P := hmmObsTrajLaw π₀ y₀ a hh_meas hh_nonneg hh_int
    ∃ Tbar : StateSpace n × (Fin (t - s) → ObsSpace m) → StateSpace n,
      Measurable Tbar ∧ MemLp Tbar 2 η ∧
      (∀ᵐ ys ∂(ν.map Prod.snd),
        (μ : Measure (StateSpace n)).map (fun x ↦ Tbar (x, ys)) =
          condDistrib Prod.fst Prod.snd ν ys ∧
        TauCeti.IsKantorovichOptimalTransportMap
          (fun z : StateSpace n × StateSpace n ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
          (μ : Measure (StateSpace n)) (condDistrib Prod.fst Prod.snd ν ys)
          (fun x ↦ Tbar (x, ys))) ∧
      (∀ᵐ ω ∂P,
        truncatedPosteriorFlow a h μ t s (obsProcess ω) =
          μ.map (fun x ↦ Tbar (x, obsWindow s (t - s) (obsProcess ω)))) := by
  subst hμ
  intro ν η P
  have hν_mem := memLp_fst_truncatedJointTarget_stationary
    μ y₀ a hh_meas hh_nonneg hh_int hstat t s
  obtain ⟨Tbar, hTbar_meas, hTbar_mem, hae_brenier⟩ :=
    exists_conditional_brenier_map (ρ := volume) hν_mem μ hstat.memLp_two hstat.absolutelyContinuous
  refine ⟨Tbar, hTbar_meas, hTbar_mem, hae_brenier, ?_⟩
  have hcd := condDistrib_truncatedJointTarget_eq_filterKernel
    μ y₀ a hh_meas hh_nonneg hh_int t s
  have hae_ys : ∀ᵐ ys ∂(P.map (fun ω ↦ obsWindow s (t - s) (obsProcess ω))),
      (μ : Measure (StateSpace n)).map (fun x ↦ Tbar (x, ys)) =
        filterKernel (fun k ↦ a (s + k))
          (fun k ↦ hh_meas (s + k)) (fun k ↦ hh_nonneg (s + k)) μ (t - s) ys := by
    rw [← truncatedJointTarget_snd_stationary μ y₀ a hh_meas hh_nonneg hh_int hstat t s]
    filter_upwards [hae_brenier, hcd] with ys hy_b hy_cd
    exact hy_b.1.trans hy_cd
  have hae_ω := ae_of_ae_map (measurable_obsWindow s (t - s)).aemeasurable hae_ys
  filter_upwards [hae_ω] with ω hω
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, hω, filterKernel_apply,
    windowFilterOp_shifted_eq_of_timeInvariant a h hstat.transition_timeInvariant
      hstat.observation_timeInvariant s (t - s), truncatedPosteriorFlow_eq]
  congr 1
  have hfl := filterOp_eq_windowFilterOp_of_timeInvariant a h hstat.transition_timeInvariant
    hstat.observation_timeInvariant s (t - s) (obsProcess ω) μ
  rw [Nat.add_sub_of_le hst] at hfl
  exact hfl

/-- **Step 3 (`OTDDF.tex:79-83`)**: under `IsStationaryHMM` with $\mu = \pi_0$ and $w \le t$,
a conditional Brenier map $\overline{T}_{w,0}^\mu$ for the time-zero window problem $(w, 0)$
represents the shifted truncated posterior $\pi_{t, t-w}^\mu = F_{t, t-w}(Y_{t, t-w})(\mu)$ as
$\overline{T}_{w,0}^\mu(\cdot, Y_{t, t-w})_\# \mu$ for $P$-almost every trajectory $\omega$. -/
theorem conditional_brenier_shift_invariant {n m : ℕ}
    (π₀ μ : ProbabilityMeasure (StateSpace n)) (y₀ : ObsSpace m)
    (a : ℕ → Kernel (StateSpace n) (StateSpace n)) [∀ t, IsMarkovKernel (a t)]
    {h : ℕ → ObsSpace m → StateSpace n → ℝ}
    (hh_meas : ∀ t, Measurable (Function.uncurry (h t)))
    (hh_nonneg : ∀ t y x, 0 ≤ h t y x)
    {μ_ref : Measure (ObsSpace m)} [SigmaFinite μ_ref]
    (hh_int : ∀ t x, ∫ y, h t y x ∂μ_ref = 1)
    (hstat : IsStationaryHMM a h π₀) (hμ : μ = π₀) (w : ℕ) :
    let ν_w := truncatedJointTarget μ y₀ a hh_meas hh_nonneg hh_int w 0
    let η_w := truncatedIndepSource μ y₀ a hh_meas hh_nonneg hh_int w 0
    let P := hmmObsTrajLaw π₀ y₀ a hh_meas hh_nonneg hh_int
    ∃ Tbar_w : StateSpace n × (Fin w → ObsSpace m) → StateSpace n,
      Measurable Tbar_w ∧ MemLp Tbar_w 2 η_w ∧
      (∀ᵐ ys ∂(ν_w.map Prod.snd),
        (μ : Measure (StateSpace n)).map (fun x ↦ Tbar_w (x, ys)) =
          condDistrib Prod.fst Prod.snd ν_w ys ∧
        TauCeti.IsKantorovichOptimalTransportMap
          (fun z : StateSpace n × StateSpace n ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
          (μ : Measure (StateSpace n)) (condDistrib Prod.fst Prod.snd ν_w ys)
          (fun x ↦ Tbar_w (x, ys))) ∧
      (∀ {t : ℕ}, w ≤ t → ∀ᵐ ω ∂P,
        truncatedPosteriorFlow a h μ t (t - w) (obsProcess ω) =
          μ.map (fun x ↦ Tbar_w (x, obsWindow (t - w) w (obsProcess ω)))) := by
  subst hμ
  intro ν_w η_w P
  let _ := fun k ↦ isMarkovKernel_obsDensityKernel (hh_meas k) (hh_nonneg k) (hh_int k)
  have hν_mem := memLp_fst_truncatedJointTarget_stationary
    μ y₀ a hh_meas hh_nonneg hh_int hstat w 0
  obtain ⟨Tbar_w, hTbar_meas, hTbar_mem, hae_brenier⟩ :=
    exists_conditional_brenier_map (ρ := volume) hν_mem μ hstat.memLp_two hstat.absolutelyContinuous
  refine ⟨Tbar_w, hTbar_meas, hTbar_mem, hae_brenier, fun {t} hwt ↦ ?_⟩
  have hcd := condDistrib_truncatedJointTarget_eq_filterKernel
    μ y₀ a hh_meas hh_nonneg hh_int w 0
  have hobs_law :
      P.map (fun ω ↦ obsWindow (t - w) w (obsProcess ω)) = ν_w.map Prod.snd := by
    have h0 := truncatedJointTarget_snd_stationary μ y₀ a hh_meas hh_nonneg hh_int hstat w 0
    have hb_ti : ∀ k ≥ 1, obsDensityKernel (h k) μ_ref = obsDensityKernel (h 1) μ_ref := by
      intro k hk
      rw [hstat.observation_timeInvariant k hk]
    rw [h0, hmmObsTrajLaw_def]
    exact hstat.map_obsWindow_shift_eq y₀ hb_ti (t - w) w
  have hae_ys : ∀ᵐ ys ∂(P.map (fun ω ↦ obsWindow (t - w) w (obsProcess ω))),
      (μ : Measure (StateSpace n)).map (fun x ↦ Tbar_w (x, ys)) =
        filterKernel (fun k ↦ a (0 + k))
          (fun k ↦ hh_meas (0 + k)) (fun k ↦ hh_nonneg (0 + k)) μ w ys := by
    rw [hobs_law]
    filter_upwards [hae_brenier, hcd] with ys hy_b hy_cd
    exact hy_b.1.trans hy_cd
  have hae_ω := ae_of_ae_map (measurable_obsWindow (t - w) w).aemeasurable hae_ys
  filter_upwards [hae_ω] with ω hω
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, hω, filterKernel_apply,
    windowFilterOp_shifted_eq_of_timeInvariant a h hstat.transition_timeInvariant
      hstat.observation_timeInvariant 0 w, truncatedPosteriorFlow_eq]
  congr 1
  have hfl := filterOp_eq_windowFilterOp_of_timeInvariant a h hstat.transition_timeInvariant
    hstat.observation_timeInvariant (t - w) w (obsProcess ω) μ
  rw [Nat.sub_add_cancel hwt] at hfl
  exact hfl

end ConditionalOTPushforward

/-! ### 3. Algorithm Assumptions -/

section AlgorithmAssumptionsSection

/-- **Assumption 3**: algorithmic conditions for the data-driven
optimal transport filter approximation with window size `w`:
- **A.3a**: $\mu = \pi_0$ equals the stationary distribution of $X_t$;
- **A.3b**: there exists $M > 0$ such that $d(\pi_t, \mu) < M$ for all $t \ge 0$;
- **A.3c**: $0 < \alpha$ and
  $x \mapsto \frac{1}{2}\|x\|^2 - \hat{f}_{w,0}^\mu(x, y)$ is $\alpha$-strongly convex in $x$
  for all $y$. -/
structure AlgorithmAssumptions {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure (ℕ → E × F))
    (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)]
    (h : ℕ → F → E → ℝ)
    (π₀ μ : ProbabilityMeasure E)
    {w : ℕ} (α : ℝ) (fHat : E × (Fin w → F) → ℝ) : Prop where
  /-- **A.3a**: $\mu$ equals the stationary distribution $\pi_0$ of $X_t$. -/
  prior_eq_stationary : μ = π₀
  /-- **A.3b**: uniform bound $\exists M > 0,\,\forall t,\, d(\pi_t, \mu) < M$. -/
  exists_uniform_bound : ∃ M > 0, ∀ t : ℕ,
    randomDualBLDist P (fun ω ↦ exactPosteriorFlow a h π₀ (obsProcess ω) t) (fun _ ↦ μ) < M
  /-- **A.3c**: positivity of strong-convexity modulus $\alpha > 0$. -/
  alpha_pos : 0 < α
  /-- **A.3c**: $\alpha$-strong convexity of
  $x \mapsto \frac{1}{2}\|x\|^2 - \hat{f}_{w,0}^\mu(x, y)$ for every observation window $y$. -/
  stronglyConvexInX : IsAlphaStronglyConvexInX α fHat

end AlgorithmAssumptionsSection

/-! ### 4. Filter Approximation Error Bounds (`\label{prop:mean-field}`, `\eqref{eq:pitP-bound}`) -/

section MeanFieldErrorBound

private lemma measurable_condDistrib_toProbabilityMeasure {E F : Type*}
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] [MeasurableSpace F]
    (ν : Measure (E × F)) [IsFiniteMeasure ν] :
    Measurable (fun y : F ↦ (condDistrib Prod.fst Prod.snd ν y).toProbabilityMeasure) := by
  refine Measurable.subtype_mk ?_
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have h_eq : (fun y : F ↦
      (((condDistrib Prod.fst Prod.snd ν y).toProbabilityMeasure : ProbabilityMeasure E) :
        Measure E) s) = fun y : F ↦ condDistrib Prod.fst Prod.snd ν y s := by
    funext y
    rw [Measure.coe_toProbabilityMeasure]
  change Measurable fun y : F ↦
    (((condDistrib Prod.fst Prod.snd ν y).toProbabilityMeasure : ProbabilityMeasure E) :
      Measure E) s
  rw [h_eq]
  exact Kernel.measurable_coe (condDistrib Prod.fst Prod.snd ν) hs

private lemma randomDualBLDist_comp_eq_map {Ω Y X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X]
    (P : Measure Ω) {W : Ω → Y} (hW : Measurable W)
    {Φ₁ Φ₂ : Y → ProbabilityMeasure X} (hΦ₁ : Measurable Φ₁) (hΦ₂ : Measurable Φ₂) :
    randomDualBLDist P (fun ω ↦ Φ₁ (W ω)) (fun ω ↦ Φ₂ (W ω)) =
      randomBoundedLipschitzDist (P.map W) Φ₁ Φ₂ := by
  rw [randomDualBLDist_eq, randomBoundedLipschitzDist_def, randomBoundedLipschitzDist_def]
  refine congrArg sSup (congrArg Set.range (funext fun g ↦ congrArg Real.sqrt ?_))
  have hφ : Measurable (fun y : Y ↦
      |∫ x, g.1 x ∂(Φ₁ y : Measure X) - ∫ x, g.1 x ∂(Φ₂ y : Measure X)| ^ 2) :=
    (continuous_abs.measurable.comp
      ((measurable_integral_of_mem_lipschitzUnitSet g.2).comp hΦ₁ |>.sub
        ((measurable_integral_of_mem_lipschitzUnitSet g.2).comp hΦ₂))).pow_const 2
  exact (integral_map hW.aemeasurable hφ.aestronglyMeasurable).symm

private lemma randomDualBLDist_congr_right {Ω X : Type*}
    [MeasurableSpace Ω] [PseudoMetricSpace X] [MeasurableSpace X]
    (P : Measure Ω) (μ₁ : Ω → ProbabilityMeasure X) {μ₂ μ₂' : Ω → ProbabilityMeasure X}
    (hae : μ₂ =ᵐ[P] μ₂') :
    randomDualBLDist P μ₁ μ₂ = randomDualBLDist P μ₁ μ₂' := by
  rw [randomDualBLDist_eq, randomDualBLDist_eq, randomBoundedLipschitzDist_def,
    randomBoundedLipschitzDist_def]
  refine congrArg sSup (congrArg Set.range (funext fun g ↦ congrArg Real.sqrt ?_))
  refine integral_congr_ae ?_
  filter_upwards [hae] with ω hω
  simp [hω]

private lemma randomDualBLDist_prod_snd {Ω₁ Ω₂ X : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X]
    (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁] (P₂ : Measure Ω₂) [IsFiniteMeasure P₂]
    {ν₁ ν₂ : Ω₂ → ProbabilityMeasure X} (hν₁ : AEMeasurable ν₁ P₂) (hν₂ : AEMeasurable ν₂ P₂) :
    randomDualBLDist (P₁.prod P₂) (fun q : Ω₁ × Ω₂ ↦ ν₁ q.2) (fun q : Ω₁ × Ω₂ ↦ ν₂ q.2) =
      randomBoundedLipschitzDist P₂ ν₁ ν₂ := by
  rw [randomDualBLDist_eq, randomBoundedLipschitzDist_def, randomBoundedLipschitzDist_def]
  refine congrArg sSup (congrArg Set.range (funext fun g ↦ congrArg Real.sqrt ?_))
  let φ : Ω₂ → ℝ := fun ω₂ ↦
    |∫ x, g.1 x ∂(ν₁ ω₂ : Measure X) - ∫ x, g.1 x ∂(ν₂ ω₂ : Measure X)| ^ 2
  have hφ_int : Integrable φ P₂ := integrable_sq_abs_integral_sub hν₁ hν₂ g.2
  have hmap_snd : (P₁.prod P₂).map Prod.snd = P₂ := Measure.snd_prod
  have hφ_prod : Integrable (fun q : Ω₁ × Ω₂ ↦ φ q.2) (P₁.prod P₂) :=
    (hmap_snd.symm ▸ hφ_int).comp_measurable measurable_snd
  have hprod : ∫ q : Ω₁ × Ω₂, φ q.2 ∂(P₁.prod P₂) = ∫ ω₂, φ ω₂ ∂P₂ := by
    rw [integral_prod (fun q : Ω₁ × Ω₂ ↦ φ q.2) hφ_prod]
    simp [integral_const, probReal_univ]
  exact hprod

private lemma measurable_exactPosteriorFlow_obsProcess {E F : Type*}
    [MeasurableSpace E] [MeasurableSpace F]
    (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)]
    {h : ℕ → F → E → ℝ} (hh_meas : ∀ t, Measurable (Function.uncurry (h t)))
    (hh_nonneg : ∀ t y x, 0 ≤ h t y x)
    (ha : ∀ t ≥ 1, a t = a 1) (hh : ∀ t ≥ 1, h t = h 1)
    (π₀ : ProbabilityMeasure E) (t : ℕ) :
    Measurable (fun ω : ℕ → E × F ↦ exactPosteriorFlow a h π₀ (obsProcess ω) t) := by
  have heq : (fun ω : ℕ → E × F ↦ exactPosteriorFlow a h π₀ (obsProcess ω) t) =
      fun ω ↦ windowFilterOp a h t (obsWindow 0 t (obsProcess ω)) π₀ := by
    funext ω
    rw [exactPosteriorFlow_eq]
    simpa using filterOp_eq_windowFilterOp_of_timeInvariant a h ha hh 0 t (obsProcess ω) π₀
  rw [heq]
  have hm : Measurable (fun ys : Fin t → F ↦ windowFilterOp a h t ys π₀) :=
    Measurable.subtype_mk (measurable_windowFilterOp a hh_meas hh_nonneg π₀ t)
  exact hm.comp (measurable_obsWindow 0 t)

private lemma measurable_truncatedPosteriorFlow_obsProcess {E F : Type*}
    [MeasurableSpace E] [MeasurableSpace F]
    (a : ℕ → Kernel E E) [∀ t, IsMarkovKernel (a t)]
    {h : ℕ → F → E → ℝ} (hh_meas : ∀ t, Measurable (Function.uncurry (h t)))
    (hh_nonneg : ∀ t y x, 0 ≤ h t y x)
    (ha : ∀ t ≥ 1, a t = a 1) (hh : ∀ t ≥ 1, h t = h 1)
    (μ : ProbabilityMeasure E) {w t : ℕ} (hwt : w ≤ t) :
    Measurable (fun ω : ℕ → E × F ↦ truncatedPosteriorFlow a h μ t (t - w) (obsProcess ω)) := by
  have heq : (fun ω : ℕ → E × F ↦ truncatedPosteriorFlow a h μ t (t - w) (obsProcess ω)) =
      fun ω ↦ windowFilterOp a h w (obsWindow (t - w) w (obsProcess ω)) μ := by
    funext ω
    have h1 := filterOp_eq_windowFilterOp_of_timeInvariant a h ha hh (t - w) w (obsProcess ω) μ
    rwa [Nat.sub_add_cancel hwt] at h1
  rw [heq]
  have hm : Measurable (fun ys : Fin w → F ↦ windowFilterOp a h w ys μ) :=
    Measurable.subtype_mk (measurable_windowFilterOp a hh_meas hh_nonneg μ w)
  exact hm.comp (measurable_obsWindow (t - w) w)

private lemma first_term_error_bound_of_params {n m : ℕ}
    (π₀ μ : ProbabilityMeasure (StateSpace n)) (y₀ : ObsSpace m)
    (a : ℕ → Kernel (StateSpace n) (StateSpace n)) [∀ t, IsMarkovKernel (a t)]
    {h : ℕ → ObsSpace m → StateSpace n → ℝ}
    (hh_meas : ∀ t, Measurable (Function.uncurry (h t)))
    (hh_nonneg : ∀ t y x, 0 ≤ h t y x)
    {μ_ref : Measure (ObsSpace m)} [SigmaFinite μ_ref]
    (hh_int : ∀ t x, ∫ y, h t y x ∂μ_ref = 1)
    (hstat : IsStationaryHMM a h π₀) (hμ : μ = π₀)
    {w : ℕ} {α : ℝ} (hα : 0 < α)
    {fHat : StateSpace n × (Fin w → ObsSpace m) → ℝ}
    {THat : StateSpace n × (Fin w → ObsSpace m) → StateSpace n}
    (hf_strong : IsAlphaStronglyConvexInX α fHat)
    (hf_meas : Measurable fHat)
    (hfη : Integrable fHat (truncatedIndepSource μ y₀ a hh_meas hh_nonneg hh_int w 0))
    (hfν : Integrable fHat (truncatedJointTarget μ y₀ a hh_meas hh_nonneg hh_int w 0))
    (hb : ∃ b_low : StateSpace n × (Fin w → ObsSpace m) → ℝ,
      Integrable b_low (truncatedIndepSource μ y₀ a hh_meas hh_nonneg hh_int w 0) ∧
      ∀ z x y, b_low (x, y) ≤ (1 / 2 : ℝ) * ‖z - x‖ ^ 2 - fHat (z, y))
    (hTHat : AdmissibleTransportMap
      (truncatedIndepSource μ y₀ a hh_meas hh_nonneg hh_int w 0) fHat THat)
    {t : ℕ} (hwt : w ≤ t) :
    let P := hmmObsTrajLaw π₀ y₀ a hh_meas hh_nonneg hh_int
    let ν_w := truncatedJointTarget μ y₀ a hh_meas hh_nonneg hh_int w 0
    let η_w := truncatedIndepSource μ y₀ a hh_meas hh_nonneg hh_int w 0
    randomDualBLDist P
        (fun ω ↦ μ.map (fun x ↦ THat (x, obsWindow (t - w) w (obsProcess ω))))
        (fun ω ↦ truncatedPosteriorFlow a h μ t (t - w) (obsProcess ω)) ≤
      Real.sqrt ((4 / α) * optGap η_w ν_w fHat THat) := by
  intro P ν_w η_w
  let _ := fun k ↦ isMarkovKernel_obsDensityKernel (hh_meas k) (hh_nonneg k) (hh_int k)
  have hμ_mem : MemLp id 2 (μ : Measure (StateSpace n)) := hμ ▸ hstat.memLp_two
  have hμ_ac : (μ : Measure (StateSpace n)) ≪ volume := hμ ▸ hstat.absolutelyContinuous
  have hν_mem : MemLp Prod.fst 2 ν_w := by
    subst hμ
    exact memLp_fst_truncatedJointTarget_stationary μ y₀ a hh_meas hh_nonneg hh_int hstat w 0
  have hobs_law :
      P.map (fun ω ↦ obsWindow (t - w) w (obsProcess ω)) = ν_w.map Prod.snd := by
    have h0 := truncatedJointTarget_snd_stationary π₀ y₀ a hh_meas hh_nonneg hh_int hstat w 0
    have hb_ti : ∀ k ≥ 1, obsDensityKernel (h k) μ_ref = obsDensityKernel (h 1) μ_ref := by
      intro k hk
      rw [hstat.observation_timeInvariant k hk]
    have hμ_snd : ν_w.map Prod.snd =
        (truncatedJointTarget π₀ y₀ a hh_meas hh_nonneg hh_int w 0).map Prod.snd := by
      subst hμ; rfl
    rw [hμ_snd, h0]
    dsimp only [P]
    rw [hmmObsTrajLaw_def]
    exact hstat.map_obsWindow_shift_eq y₀ hb_ti (t - w) w
  obtain ⟨Tbar_w, _, _, hae_brenier, hae_push⟩ :=
    conditional_brenier_shift_invariant π₀ μ y₀ a hh_meas hh_nonneg hh_int hstat hμ w
  have hae_ω : (fun ω ↦ truncatedPosteriorFlow a h μ t (t - w) (obsProcess ω)) =ᵐ[P]
      fun ω ↦ (condDistrib Prod.fst Prod.snd ν_w
        (obsWindow (t - w) w (obsProcess ω))).toProbabilityMeasure := by
    have hae_ys : ∀ᵐ ys ∂(P.map (fun ω ↦ obsWindow (t - w) w (obsProcess ω))),
        (μ : Measure (StateSpace n)).map (fun x ↦ Tbar_w (x, ys)) =
          condDistrib Prod.fst Prod.snd ν_w ys := by
      rw [hobs_law]
      filter_upwards [hae_brenier] with ys hy
      exact hy.1
    have hae_map := ae_of_ae_map (measurable_obsWindow (t - w) w).aemeasurable hae_ys
    filter_upwards [hae_push hwt, hae_map] with ω hω1 hω2
    apply ProbabilityMeasure.toMeasure_injective
    rw [hω1, ProbabilityMeasure.toMeasure_map, hω2, Measure.coe_toProbabilityMeasure]
  rw [randomDualBLDist_congr_right P _ hae_ω]
  let Φ₁ : (Fin w → ObsSpace m) → ProbabilityMeasure (StateSpace n) :=
    fun ys ↦ μ.map (fun x ↦ THat (x, ys))
  let Φ₂ : (Fin w → ObsSpace m) → ProbabilityMeasure (StateSpace n) :=
    fun ys ↦ (condDistrib Prod.fst Prod.snd ν_w ys).toProbabilityMeasure
  have hΦ₁ : Measurable Φ₁ := measurable_probabilityMeasure_map μ (hTHat.1.comp measurable_swap)
  have hΦ₂ : Measurable Φ₂ := measurable_condDistrib_toProbabilityMeasure ν_w
  rw [randomDualBLDist_comp_eq_map P (measurable_obsWindow (t - w) w) hΦ₁ hΦ₂, hobs_law]
  exact optGap_error_bound (ρ := volume) hν_mem μ hμ_mem hμ_ac hα hf_strong hf_meas hfη hfν hb hTHat

/-- **Proposition 1 (`\label{prop:mean-field}`, deterministic training output)**:
under stationarity (`IsStationaryHMM`), uniform geometric filter stability
(`IsUniformlyGeometricallyStable`), and `AlgorithmAssumptions`, for any window size `w ≥ 1` and
all `t > w`, the dual bounded-Lipschitz error between the learned pushforward filter
$\hat{T}_{w,0}^\mu(\cdot, Y_{t,t-w})_\# \mu$ and the exact posterior $\pi_t$ satisfies
$$d(\hat{T}_{w,0}^\mu(\cdot, Y_{t,t-w})_\# \mu, \pi_t) \le
  C \lambda^w M + \sqrt{\frac{4}{\alpha}\varepsilon(\hat{f}_{w,0}^\mu, \hat{T}_{w,0}^\mu)}.$$ -/
theorem error_bound_deterministic {n m : ℕ}
    (π₀ μ : ProbabilityMeasure (StateSpace n)) (y₀ : ObsSpace m)
    (a : ℕ → Kernel (StateSpace n) (StateSpace n)) [∀ t, IsMarkovKernel (a t)]
    {h : ℕ → ObsSpace m → StateSpace n → ℝ}
    (hh_meas : ∀ t, Measurable (Function.uncurry (h t)))
    (hh_nonneg : ∀ t y x, 0 ≤ h t y x)
    {μ_ref : Measure (ObsSpace m)} [SigmaFinite μ_ref]
    (hh_int : ∀ t x, ∫ y, h t y x ∂μ_ref = 1)
    (hstat : IsStationaryHMM a h π₀)
    (hstab : IsUniformlyGeometricallyStable
      (hmmObsTrajLaw π₀ y₀ a hh_meas hh_nonneg hh_int) obsProcess a h)
    {w : ℕ} (hw : 1 ≤ w) {α : ℝ}
    {fHat : StateSpace n × (Fin w → ObsSpace m) → ℝ}
    {THat : StateSpace n × (Fin w → ObsSpace m) → StateSpace n}
    (halg : AlgorithmAssumptions
      (hmmObsTrajLaw π₀ y₀ a hh_meas hh_nonneg hh_int) a h π₀ μ α fHat)
    (hf_meas : Measurable fHat)
    (hfη : Integrable fHat (truncatedIndepSource μ y₀ a hh_meas hh_nonneg hh_int w 0))
    (hfν : Integrable fHat (truncatedJointTarget μ y₀ a hh_meas hh_nonneg hh_int w 0))
    (hb : ∃ b_low : StateSpace n × (Fin w → ObsSpace m) → ℝ,
      Integrable b_low (truncatedIndepSource μ y₀ a hh_meas hh_nonneg hh_int w 0) ∧
      ∀ z x y, b_low (x, y) ≤ (1 / 2 : ℝ) * ‖z - x‖ ^ 2 - fHat (z, y))
    (hTHat : AdmissibleTransportMap
      (truncatedIndepSource μ y₀ a hh_meas hh_nonneg hh_int w 0) fHat THat) :
    let P := hmmObsTrajLaw π₀ y₀ a hh_meas hh_nonneg hh_int
    let ν_w := truncatedJointTarget μ y₀ a hh_meas hh_nonneg hh_int w 0
    let η_w := truncatedIndepSource μ y₀ a hh_meas hh_nonneg hh_int w 0
    ∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0, ∃ M > 0, ∀ {t : ℕ}, w < t →
      randomDualBLDist P
          (fun ω ↦ μ.map (fun x ↦ THat (x, obsWindow (t - w) w (obsProcess ω))))
          (fun ω ↦ exactPosteriorFlow a h π₀ (obsProcess ω) t) ≤
        C * lam ^ w * M + Real.sqrt ((4 / α) * optGap η_w ν_w fHat THat) := by
  intro P ν_w η_w
  rcases hstab with ⟨lam, hlam, C, hC, hbound⟩
  rcases halg.exists_uniform_bound with ⟨M, hM, hunif_lt⟩
  refine ⟨lam, hlam, C, hC, M, hM, fun {t} ht ↦ ?_⟩
  let μ₁ : (ℕ → StateSpace n × ObsSpace m) → ProbabilityMeasure (StateSpace n) :=
    fun ω ↦ μ.map (fun x ↦ THat (x, obsWindow (t - w) w (obsProcess ω)))
  let μ₂ : (ℕ → StateSpace n × ObsSpace m) → ProbabilityMeasure (StateSpace n) :=
    fun ω ↦ truncatedPosteriorFlow a h μ t (t - w) (obsProcess ω)
  let μ₃ : (ℕ → StateSpace n × ObsSpace m) → ProbabilityMeasure (StateSpace n) :=
    fun ω ↦ exactPosteriorFlow a h π₀ (obsProcess ω) t
  have hμ₁ : AEMeasurable μ₁ P :=
    ((measurable_probabilityMeasure_map μ (S := fun ys x ↦ THat (x, ys))
      (hTHat.1.comp measurable_swap)).comp (measurable_obsWindow (t - w) w)).aemeasurable
  have hμ₂ : AEMeasurable μ₂ P :=
    (measurable_truncatedPosteriorFlow_obsProcess a hh_meas hh_nonneg
      hstat.transition_timeInvariant hstat.observation_timeInvariant μ (le_of_lt ht)).aemeasurable
  have hμ₃ : AEMeasurable μ₃ P :=
    (measurable_exactPosteriorFlow_obsProcess a hh_meas hh_nonneg
      hstat.transition_timeInvariant hstat.observation_timeInvariant π₀ t).aemeasurable
  have htri := randomBoundedLipschitzDist_triangle hμ₁ hμ₂ hμ₃
  have hterm1 := first_term_error_bound_of_params π₀ μ y₀ a hh_meas hh_nonneg hh_int hstat
    halg.prior_eq_stationary halg.alpha_pos halg.stronglyConvexInX hf_meas hfη hfν hb hTHat
    (le_of_lt ht)
  have hunif_le : ∀ s : ℕ,
      randomDualBLDist P (fun _ ↦ μ) (fun ω ↦ exactPosteriorFlow a h π₀ (obsProcess ω) s) ≤ M :=
    fun s ↦ (randomBoundedLipschitzDist_comm P _ _).trans_le (le_of_lt (hunif_lt s))
  have hterm2 := truncation_bound_window hlam.1.le hC hbound π₀ μ hunif_le hw (le_of_lt ht)
  linarith

/-- **Proposition 1 (`\label{prop:mean-field}`, `\eqref{eq:pitP-bound}`, random training output)**:
when the learned pair $(\hat{f}_{w,0}^\mu, \hat{T}_{w,0}^\mu)$ depends measurably on training
randomness $\omega_{\mathrm{train}} \sim P_{\mathrm{train}}$ independent of the test trajectory
$\omega_{\mathrm{test}} \sim P$, the random dual bounded-Lipschitz error over
$P_{\mathrm{train}} \otimes P$ satisfies
$$d(\hat{T}_{w,0}^\mu(\cdot, Y_{t,t-w})_\# \mu, \pi_t) \le
  C \lambda^w M + \sqrt{\frac{4}{\alpha}\,
    \mathbb{E}\epsilon(\hat{f}_{w,0}^\mu, \hat{T}_{w,0}^\mu)}.$$ -/
theorem error_bound_random_training {n m : ℕ}
    {Ω_train : Type*} [MeasurableSpace Ω_train]
    (P_train : Measure Ω_train) [IsProbabilityMeasure P_train]
    (π₀ μ : ProbabilityMeasure (StateSpace n)) (y₀ : ObsSpace m)
    (a : ℕ → Kernel (StateSpace n) (StateSpace n)) [∀ t, IsMarkovKernel (a t)]
    {h : ℕ → ObsSpace m → StateSpace n → ℝ}
    (hh_meas : ∀ t, Measurable (Function.uncurry (h t)))
    (hh_nonneg : ∀ t y x, 0 ≤ h t y x)
    {μ_ref : Measure (ObsSpace m)} [SigmaFinite μ_ref]
    (hh_int : ∀ t x, ∫ y, h t y x ∂μ_ref = 1)
    (hstat : IsStationaryHMM a h π₀)
    (hstab : IsUniformlyGeometricallyStable
      (hmmObsTrajLaw π₀ y₀ a hh_meas hh_nonneg hh_int) obsProcess a h)
    {w : ℕ} (hw : 1 ≤ w) {α : ℝ}
    {fHat : Ω_train → StateSpace n × (Fin w → ObsSpace m) → ℝ}
    {THat : Ω_train → StateSpace n × (Fin w → ObsSpace m) → StateSpace n}
    (hTHat_meas : Measurable (Function.uncurry THat))
    (hae_alg : ∀ᵐ ω_train ∂P_train,
      AlgorithmAssumptions
        (hmmObsTrajLaw π₀ y₀ a hh_meas hh_nonneg hh_int) a h π₀ μ α (fHat ω_train) ∧
      Measurable (fHat ω_train) ∧
      Integrable (fHat ω_train) (truncatedIndepSource μ y₀ a hh_meas hh_nonneg hh_int w 0) ∧
      Integrable (fHat ω_train) (truncatedJointTarget μ y₀ a hh_meas hh_nonneg hh_int w 0) ∧
      (∃ b_low : StateSpace n × (Fin w → ObsSpace m) → ℝ,
        Integrable b_low (truncatedIndepSource μ y₀ a hh_meas hh_nonneg hh_int w 0) ∧
        ∀ z x y, b_low (x, y) ≤ (1 / 2 : ℝ) * ‖z - x‖ ^ 2 - fHat ω_train (z, y)) ∧
      AdmissibleTransportMap
        (truncatedIndepSource μ y₀ a hh_meas hh_nonneg hh_int w 0) (fHat ω_train) (THat ω_train))
    (hopt_int : Integrable (fun ω_train ↦
      optGap (truncatedIndepSource μ y₀ a hh_meas hh_nonneg hh_int w 0)
        (truncatedJointTarget μ y₀ a hh_meas hh_nonneg hh_int w 0)
        (fHat ω_train) (THat ω_train)) P_train) :
    let P := hmmObsTrajLaw π₀ y₀ a hh_meas hh_nonneg hh_int
    let ν_w := truncatedJointTarget μ y₀ a hh_meas hh_nonneg hh_int w 0
    let η_w := truncatedIndepSource μ y₀ a hh_meas hh_nonneg hh_int w 0
    ∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0, ∃ M > 0, ∀ {t : ℕ}, w < t →
      randomDualBLDist (P_train.prod P)
          (fun q ↦ μ.map (fun x ↦ THat q.1 (x, obsWindow (t - w) w (obsProcess q.2))))
          (fun q ↦ exactPosteriorFlow a h π₀ (obsProcess q.2) t) ≤
        C * lam ^ w * M +
          Real.sqrt ((4 / α) *
            ∫ ω_train, optGap η_w ν_w (fHat ω_train) (THat ω_train) ∂P_train) := by
  intro P ν_w η_w
  obtain ⟨ω₀, hω₀⟩ := hae_alg.exists
  rcases hstab with ⟨lam, hlam, C, hC, hbound⟩
  rcases hω₀.1.exists_uniform_bound with ⟨M, hM, hunif_lt⟩
  have hμ : μ = π₀ := hω₀.1.prior_eq_stationary
  have hα : 0 < α := hω₀.1.alpha_pos
  have hμ_mem : MemLp id 2 (μ : Measure (StateSpace n)) := hμ ▸ hstat.memLp_two
  have hμ_ac : (μ : Measure (StateSpace n)) ≪ volume := hμ ▸ hstat.absolutelyContinuous
  have hν_mem : MemLp Prod.fst 2 ν_w := by
    subst hμ
    exact memLp_fst_truncatedJointTarget_stationary μ y₀ a hh_meas hh_nonneg hh_int hstat w 0
  refine ⟨lam, hlam, C, hC, M, hM, fun {t} ht ↦ ?_⟩
  let μ₁_prod : Ω_train → (ℕ → StateSpace n × ObsSpace m) → ProbabilityMeasure (StateSpace n) :=
    fun ω_train ω_test ↦ μ.map (fun x ↦ THat ω_train (x, obsWindow (t - w) w (obsProcess ω_test)))
  let μ₂_prod : Ω_train → (ℕ → StateSpace n × ObsSpace m) → ProbabilityMeasure (StateSpace n) :=
    fun _ ω_test ↦ truncatedPosteriorFlow a h μ t (t - w) (obsProcess ω_test)
  let μ₃_prod : Ω_train → (ℕ → StateSpace n × ObsSpace m) → ProbabilityMeasure (StateSpace n) :=
    fun _ ω_test ↦ exactPosteriorFlow a h π₀ (obsProcess ω_test) t
  have hS_meas : Measurable
      (Function.uncurry fun (q : Ω_train × (ℕ → StateSpace n × ObsSpace m)) (x : StateSpace n) ↦
        THat q.1 (x, obsWindow (t - w) w (obsProcess q.2))) :=
    hTHat_meas.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.prodMk ((measurable_obsWindow (t - w) w).comp
        (measurable_snd.comp measurable_fst))))
  have hμ₁_meas : AEMeasurable (Function.uncurry μ₁_prod) (P_train.prod P) :=
    (measurable_probabilityMeasure_map μ hS_meas).aemeasurable
  have hμ₂_P : Measurable
      (fun ω_test ↦ truncatedPosteriorFlow a h μ t (t - w) (obsProcess ω_test)) :=
    measurable_truncatedPosteriorFlow_obsProcess a hh_meas hh_nonneg
      hstat.transition_timeInvariant hstat.observation_timeInvariant μ (le_of_lt ht)
  have hμ₃_P : Measurable
      (fun ω_test ↦ exactPosteriorFlow a h π₀ (obsProcess ω_test) t) :=
    measurable_exactPosteriorFlow_obsProcess a hh_meas hh_nonneg
      hstat.transition_timeInvariant hstat.observation_timeInvariant π₀ t
  have hμ₂_meas : AEMeasurable (Function.uncurry μ₂_prod) (P_train.prod P) :=
    (hμ₂_P.comp measurable_snd).aemeasurable
  have hμ₃_meas : AEMeasurable (Function.uncurry μ₃_prod) (P_train.prod P) :=
    (hμ₃_P.comp measurable_snd).aemeasurable
  have htri := randomBoundedLipschitzDist_triangle hμ₁_meas hμ₂_meas hμ₃_meas
  let ε : Ω_train → ℝ := fun ω_train ↦ (4 / α) * optGap η_w ν_w (fHat ω_train) (THat ω_train)
  have hε_int : Integrable ε P_train := hopt_int.const_mul (4 / α)
  have hε_bound : ∀ᵐ ω_train ∂P_train,
      randomBoundedLipschitzDist P (μ₁_prod ω_train) (μ₂_prod ω_train) ^ 2 ≤ ε ω_train := by
    filter_upwards [hae_alg] with ω_train hω
    rcases hω with ⟨halg_ω, hf_meas, hfη, hfν, hb, hTHat⟩
    have h1 := first_term_error_bound_of_params π₀ μ y₀ a hh_meas hh_nonneg hh_int hstat
      halg_ω.prior_eq_stationary halg_ω.alpha_pos halg_ω.stronglyConvexInX
      hf_meas hfη hfν hb hTHat (le_of_lt ht)
    obtain ⟨_, _, _, _, hsq_le⟩ := optGap_l2_error_bound (ρ := volume)
      hν_mem μ hμ_mem hμ_ac halg_ω.alpha_pos halg_ω.stronglyConvexInX hf_meas hfη hfν hb hTHat
    have hε_nn : 0 ≤ ε ω_train :=
      le_trans (integral_nonneg fun _ ↦ sq_nonneg _) hsq_le
    calc randomBoundedLipschitzDist P (μ₁_prod ω_train) (μ₂_prod ω_train) ^ 2
        ≤ Real.sqrt (ε ω_train) ^ 2 :=
          pow_le_pow_left₀ (randomBoundedLipschitzDist_nonneg P _ _) h1 2
      _ = ε ω_train := Real.sq_sqrt hε_nn
  have hterm1 : randomDualBLDist (P_train.prod P)
      (Function.uncurry μ₁_prod) (Function.uncurry μ₂_prod) ≤
        Real.sqrt ((4 / α) * ∫ ω_train, optGap η_w ν_w (fHat ω_train) (THat ω_train) ∂P_train) := by
    have hprod := randomBoundedLipschitzDist_prod_le hμ₁_meas hμ₂_meas hε_int hε_bound
    have hint_eq : ∫ ω_train, ε ω_train ∂P_train =
        (4 / α) * ∫ ω_train, optGap η_w ν_w (fHat ω_train) (THat ω_train) ∂P_train :=
      integral_const_mul (4 / α) _
    rwa [hint_eq] at hprod
  have hunif_le : ∀ s : ℕ,
      randomDualBLDist P (fun _ ↦ μ) (fun ω ↦ exactPosteriorFlow a h π₀ (obsProcess ω) s) ≤ M :=
    fun s ↦ (randomBoundedLipschitzDist_comm P _ _).trans_le (le_of_lt (hunif_lt s))
  have htrunc_le : randomDualBLDist P
      (fun ω_test ↦ truncatedPosteriorFlow a h μ t (t - w) (obsProcess ω_test))
      (fun ω_test ↦ exactPosteriorFlow a h π₀ (obsProcess ω_test) t) ≤ C * lam ^ w * M :=
    truncation_bound_window hlam.1.le hC hbound π₀ μ hunif_le hw (le_of_lt ht)
  have hterm2 : randomDualBLDist (P_train.prod P)
      (Function.uncurry μ₂_prod) (Function.uncurry μ₃_prod) ≤ C * lam ^ w * M :=
    (randomDualBLDist_prod_snd P_train P hμ₂_P.aemeasurable hμ₃_P.aemeasurable).trans_le htrunc_le
  exact htri.trans ((add_comm _ _).le.trans (add_le_add hterm2 hterm1))

end MeanFieldErrorBound

end Papers.arxiv_2403_15630
