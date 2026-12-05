

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning Qi, Kaidi Huang, Zhiyuan Fan, Bolun
   Xu, "Long-Term Energy Management for Microgrid with Hybrid Hydrogen-Battery Energy Storage: A
   Prediction-Free Coordinated Optimization Framework", arXiv:2407.21698v2,
   https://arxiv.org/abs/2407.21698v2, DOI: https://doi.org/10.1016/j.apenergy.2024.124485.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.Regression
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Data-Driven Gaussian Kernel Regression SoC Reference Tracking

Formalizes the online kernel-regression state-of-charge (SoC) reference tracking mechanism from
Section 4.4(1) (`\eqref{refupdate}`, `\eqref{observesequence}`–`\eqref{referweight}`) of
Qi–Huang–Fan–Xu (`arXiv:2407.21698`), bridged directly to `ProbabilityTheory.nadarayaWatsonDenom`,
`ProbabilityTheory.nadarayaWatsonWeight`, and `ProbabilityTheory.nadarayaWatsonEstimator` from
`PaperLib.Statistics.Nonparametric.Regression`.

## Main declarations

- `Papers.arxiv_2407_21698.UncertaintySlot`, `Papers.arxiv_2407_21698.uncertaintyPrefixVec`:
  observed and historical uncertainty trajectories $(\xi_\tau^G, \xi_\tau^L, \xi_\tau^R)$ over
  $\tau \le t$ embedded in `EuclideanSpace ℝ (Fin (t + 1) × Fin 3)`.
- `Papers.arxiv_2407_21698.baseGaussianKernel`, `Papers.arxiv_2407_21698.temporalBandwidth`,
  `Papers.arxiv_2407_21698.temporalGaussianKernel`,
  `Papers.arxiv_2407_21698.temporalGaussianKernel_eq_base`: Gaussian kernel
  $K_t(x, y) = \exp(-\|x - y\|_2^2 / ((t + 1)\sigma^2))$ bridged to the Nadaraya–Watson kernel
  evaluation `baseGaussianKernel (dist x y / temporalBandwidth t σ)`.
- `Papers.arxiv_2407_21698.kernelScenarioWeight`, `Papers.arxiv_2407_21698.onlineSocReference`,
  `Papers.arxiv_2407_21698.onlineSocRefTraj`: normalized dynamic scenario weights $\omega_{s,t}$
  and kernel-weighted hydrogen SoC reference $E_{[t]}^{\mathrm{H,R}}$.
- `Papers.arxiv_2407_21698.temporalNadarayaDenom_pos`,
  `Papers.arxiv_2407_21698.kernelScenarioWeight_eq_ratio`,
  `Papers.arxiv_2407_21698.kernelScenarioWeight_pos`,
  `Papers.arxiv_2407_21698.sum_kernelScenarioWeight_eq_one`,
  `Papers.arxiv_2407_21698.onlineSocReference_mem_Icc`: positivity, convexity weights, and SoC-bound
  preservation via `ProbabilityTheory.le_nadarayaWatsonEstimator` and
  `ProbabilityTheory.nadarayaWatsonEstimator_le`.
- `Papers.arxiv_2407_21698.tendsto_kernelScenarioWeight_eq_one`,
  `Papers.arxiv_2407_21698.tendsto_onlineSocReference_exact`: exact small-bandwidth localization
  limit as $\sigma \to 0^+$.
- `Papers.arxiv_2407_21698.refTrackingBenchmark_valid`: concrete 2-scenario, 2-step Euclidean
  witness.

## Source correspondence

From `LDES.tex` (Section 4, subsection 4.4(1)):

- Eqs. (15a)–(15b): `Papers.arxiv_2407_21698.uncertaintyPrefixVec`
- Eq. (15c): `Papers.arxiv_2407_21698.temporalGaussianKernel`,
  `Papers.arxiv_2407_21698.kernelScenarioWeight`,
  `Papers.arxiv_2407_21698.kernelScenarioWeight_eq_ratio`
- Eq. (15d): `Papers.arxiv_2407_21698.onlineSocReference`,
  `Papers.arxiv_2407_21698.onlineSocRefTraj`, `Papers.arxiv_2407_21698.onlineSocReference_mem_Icc`
-/

@[expose] public section

open Filter ProbabilityTheory Real
open scoped BigOperators Topology

namespace Papers.arxiv_2407_21698

/-! ### Uncertainty prefix vectors and temporal Gaussian kernel -/

/-- Single-period microgrid uncertainty realization $(\xi^G, \xi^L, \xi^R)$ representing feeder,
load, and available renewable power. -/
abbrev UncertaintySlot := ℝ × ℝ × ℝ

/-- Flattens a sequence `ξ : ℕ → UncertaintySlot` over steps `0, ..., t` into the Euclidean
space `EuclideanSpace ℝ (Fin (t + 1) × Fin 3)`. -/
noncomputable def uncertaintyPrefixVec (ξ : ℕ → UncertaintySlot) (t : ℕ) :
    EuclideanSpace ℝ (Fin (t + 1) × Fin 3) :=
  (WithLp.equiv 2 (Fin (t + 1) × Fin 3 → ℝ)).symm fun idx ↦
    match idx.2 with
    | 0 => (ξ idx.1).1
    | 1 => (ξ idx.1).2.1
    | 2 => (ξ idx.1).2.2

theorem uncertaintyPrefixVec_apply (ξ : ℕ → UncertaintySlot) (t : ℕ)
    (τ : Fin (t + 1)) (c : Fin 3) :
    uncertaintyPrefixVec ξ t (τ, c) =
      match c with
      | 0 => (ξ τ).1
      | 1 => (ξ τ).2.1
      | 2 => (ξ τ).2.2 :=
  rfl

/-- Squared Euclidean distance between two uncertainty prefix vectors equals the cumulative sum of
squared slotwise differences. -/
theorem dist_sq_uncertaintyPrefixVec (ξ₁ ξ₂ : ℕ → UncertaintySlot) (t : ℕ) :
    dist (uncertaintyPrefixVec ξ₁ t) (uncertaintyPrefixVec ξ₂ t) ^ 2 =
      ∑ τ : Fin (t + 1),
        (((ξ₁ τ).1 - (ξ₂ τ).1) ^ 2 + ((ξ₁ τ).2.1 - (ξ₂ τ).2.1) ^ 2 +
          ((ξ₁ τ).2.2 - (ξ₂ τ).2.2) ^ 2) := by
  rw [EuclideanSpace.dist_sq_eq]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs, uncertaintyPrefixVec_apply]

/-- Base Gaussian kernel `u ↦ exp (-(u ^ 2))`. -/
noncomputable def baseGaussianKernel (u : ℝ) : ℝ := Real.exp (-(u ^ 2))

theorem baseGaussianKernel_def (u : ℝ) : baseGaussianKernel u = Real.exp (-(u ^ 2)) := rfl

@[simp, grind =]
theorem baseGaussianKernel_zero : baseGaussianKernel 0 = 1 := by simp [baseGaussianKernel]

/-- Strict positivity of `baseGaussianKernel u` for all `u : ℝ`. -/
theorem baseGaussianKernel_pos (u : ℝ) : 0 < baseGaussianKernel u := Real.exp_pos _

/-- Nonnegativity of `baseGaussianKernel u` for all `u : ℝ`. -/
theorem baseGaussianKernel_nonneg (u : ℝ) : 0 ≤ baseGaussianKernel u :=
  (baseGaussianKernel_pos u).le

/-- Temporal-scaled bandwidth `h_t(σ) = √(t + 1) * σ` matching the denominator `(t + 1) * σ^2`
(where `t : ℕ` is `0`-based, corresponding to `t + 1` observed slots). -/
noncomputable def temporalBandwidth (t : ℕ) (σ : ℝ) : ℝ := Real.sqrt ((t : ℝ) + 1) * σ

theorem temporalBandwidth_def (t : ℕ) (σ : ℝ) :
    temporalBandwidth t σ = Real.sqrt ((t : ℝ) + 1) * σ :=
  rfl

/-- Temporal Gaussian kernel $K_t(x, y) = \exp(-\|x - y\|_2^2 / ((t + 1)\sigma^2))$ on any
pseudometric space. -/
noncomputable def temporalGaussianKernel {α : Type*} [PseudoMetricSpace α] (t : ℕ) (σ : ℝ)
    (x y : α) : ℝ :=
  Real.exp (-(dist x y ^ 2 / (((t : ℝ) + 1) * σ ^ 2)))

theorem temporalGaussianKernel_def {α : Type*} [PseudoMetricSpace α] (t : ℕ) (σ : ℝ)
    (x y : α) :
    temporalGaussianKernel t σ x y =
      Real.exp (-(dist x y ^ 2 / (((t : ℝ) + 1) * σ ^ 2))) :=
  rfl

/-- Exact bridge between `temporalGaussianKernel` and `baseGaussianKernel` at bandwidth
`temporalBandwidth t σ` whenever `σ ≠ 0`. -/
theorem temporalGaussianKernel_eq_base {α : Type*} [PseudoMetricSpace α] (t : ℕ) {σ : ℝ}
    (hσ : σ ≠ 0) (x y : α) :
    temporalGaussianKernel t σ x y =
      baseGaussianKernel (dist x y / temporalBandwidth t σ) := by
  rw [temporalGaussianKernel_def, baseGaussianKernel_def, temporalBandwidth_def]
  congr 2
  have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hsq : Real.sqrt ((t : ℝ) + 1) ^ 2 = (t : ℝ) + 1 := Real.sq_sqrt ht1.le
  field_simp [hσ, ht1.ne']
  rw [hsq]

/-! ### Dynamic scenario weights and SoC reference (`\eqref{weight}`, `\eqref{referweight}`) -/

section KernelWeights

variable {α : Type*} [PseudoMetricSpace α]

/-- Dynamic scenario weights $\omega_{s, t}$ defined via `ProbabilityTheory.nadarayaWatsonWeight`
with `baseGaussianKernel` and `temporalBandwidth t σ`. -/
noncomputable def kernelScenarioWeight (N t : ℕ) (σ : ℝ) (ξHist : Fin N → α) (ξObs : α)
    (s : Fin N) : ℝ :=
  nadarayaWatsonWeight baseGaussianKernel (temporalBandwidth t σ) ξHist ξObs s

theorem kernelScenarioWeight_def (N t : ℕ) (σ : ℝ) (ξHist : Fin N → α) (ξObs : α) :
    kernelScenarioWeight N t σ ξHist ξObs =
      nadarayaWatsonWeight baseGaussianKernel (temporalBandwidth t σ) ξHist ξObs :=
  rfl

/-- Kernel-regression SoC reference $E_{[t]}^{\mathrm{H,R}}$ defined via
`ProbabilityTheory.nadarayaWatsonEstimator`. -/
noncomputable def onlineSocReference (N t : ℕ) (σ : ℝ) (ξHist : Fin N → α) (ξObs : α)
    (eHist : Fin N → ℝ) : ℝ :=
  nadarayaWatsonEstimator baseGaussianKernel (temporalBandwidth t σ) ξHist eHist ξObs

theorem onlineSocReference_def (N t : ℕ) (σ : ℝ) (ξHist : Fin N → α) (ξObs : α)
    (eHist : Fin N → ℝ) :
    onlineSocReference N t σ ξHist ξObs eHist =
      nadarayaWatsonEstimator baseGaussianKernel (temporalBandwidth t σ) ξHist eHist ξObs :=
  rfl

/-- Online SoC reference trajectory over steps `τ ≤ t` using historical optimal SoC trajectories
`eHist s τ`. -/
noncomputable def onlineSocRefTraj (N t : ℕ) (σ : ℝ) (ξHist : Fin N → α) (ξObs : α)
    (eHist : Fin N → ℕ → ℝ) (τ : ℕ) : ℝ :=
  onlineSocReference N t σ ξHist ξObs (fun s ↦ eHist s τ)

theorem onlineSocRefTraj_def (N t : ℕ) (σ : ℝ) (ξHist : Fin N → α) (ξObs : α)
    (eHist : Fin N → ℕ → ℝ) (τ : ℕ) :
    onlineSocRefTraj N t σ ξHist ξObs eHist τ =
      onlineSocReference N t σ ξHist ξObs (fun s ↦ eHist s τ) :=
  rfl

/-- For `N ≥ 1`, the Nadaraya–Watson Gaussian denominator is strictly positive for all bandwidths
`σ : ℝ`. -/
theorem temporalNadarayaDenom_pos {N : ℕ} (hN : 0 < N) (t : ℕ) (σ : ℝ)
    (ξHist : Fin N → α) (ξObs : α) :
    0 < nadarayaWatsonDenom baseGaussianKernel (temporalBandwidth t σ) ξHist ξObs := by
  rw [nadarayaWatsonDenom_apply]
  exact Finset.sum_pos (fun s _ ↦ baseGaussianKernel_pos _) ⟨⟨0, hN⟩, Finset.mem_univ _⟩

/-- Explicit ratio formula for `kernelScenarioWeight` when `0 < N` and `σ ≠ 0`. -/
theorem kernelScenarioWeight_eq_ratio {N : ℕ} (hN : 0 < N) (t : ℕ) {σ : ℝ} (hσ : σ ≠ 0)
    (ξHist : Fin N → α) (ξObs : α) (s : Fin N) :
    kernelScenarioWeight N t σ ξHist ξObs s =
      temporalGaussianKernel t σ ξObs (ξHist s) /
        ∑ s' : Fin N, temporalGaussianKernel t σ ξObs (ξHist s') := by
  rw [kernelScenarioWeight_def, nadarayaWatsonWeight_of_ne_zero
    (temporalNadarayaDenom_pos hN t σ ξHist ξObs).ne', nadarayaWatsonDenom_apply]
  simp_rw [← temporalGaussianKernel_eq_base t hσ]

/-- Strict positivity of every scenario weight `ω_{s,t}` for `0 < N`. -/
theorem kernelScenarioWeight_pos {N : ℕ} (hN : 0 < N) (t : ℕ) (σ : ℝ)
    (ξHist : Fin N → α) (ξObs : α) (s : Fin N) :
    0 < kernelScenarioWeight N t σ ξHist ξObs s := by
  rw [kernelScenarioWeight_def, nadarayaWatsonWeight_of_ne_zero
    (temporalNadarayaDenom_pos hN t σ ξHist ξObs).ne']
  exact div_pos (baseGaussianKernel_pos _) (temporalNadarayaDenom_pos hN t σ ξHist ξObs)

/-- Nonnegativity of `kernelScenarioWeight`. -/
theorem kernelScenarioWeight_nonneg (N t : ℕ) (σ : ℝ) (ξHist : Fin N → α) (ξObs : α)
    (s : Fin N) :
    0 ≤ kernelScenarioWeight N t σ ξHist ξObs s :=
  nadarayaWatsonWeight_nonneg baseGaussianKernel_nonneg (temporalBandwidth t σ) ξHist ξObs s

/-- Dynamic scenario weights sum to `1` whenever `0 < N`. -/
theorem sum_kernelScenarioWeight_eq_one {N : ℕ} (hN : 0 < N) (t : ℕ) (σ : ℝ)
    (ξHist : Fin N → α) (ξObs : α) :
    ∑ s : Fin N, kernelScenarioWeight N t σ ξHist ξObs s = 1 :=
  sum_nadarayaWatsonWeight_eq_one (temporalNadarayaDenom_pos hN t σ ξHist ξObs).ne'

/-- Convex-combination expansion for `onlineSocReference`. -/
theorem onlineSocReference_eq_sum (N t : ℕ) (σ : ℝ) (ξHist : Fin N → α) (ξObs : α)
    (eHist : Fin N → ℝ) :
    onlineSocReference N t σ ξHist ξObs eHist =
      ∑ s : Fin N, kernelScenarioWeight N t σ ξHist ξObs s * eHist s := by
  rw [onlineSocReference_def, nadarayaWatsonEstimator_apply, linearSmoother_apply,
    kernelScenarioWeight_def]

/-- **SoC-bound preservation**: if `0 < N` and every historical optimal trajectory `eHist s` lies
in `[eMin, eMax]`, then the kernel-regression SoC reference also lies in `[eMin, eMax]`. -/
theorem onlineSocReference_mem_Icc {N : ℕ} (hN : 0 < N) (t : ℕ) (σ : ℝ)
    (ξHist : Fin N → α) (ξObs : α) {eHist : Fin N → ℝ} {eMin eMax : ℝ}
    (hbounds : ∀ s : Fin N, eHist s ∈ Set.Icc eMin eMax) :
    onlineSocReference N t σ ξHist ξObs eHist ∈ Set.Icc eMin eMax := by
  have hne := (temporalNadarayaDenom_pos hN t σ ξHist ξObs).ne'
  exact ⟨le_nadarayaWatsonEstimator hne baseGaussianKernel_nonneg fun s ↦ (hbounds s).1,
    nadarayaWatsonEstimator_le hne baseGaussianKernel_nonneg fun s ↦ (hbounds s).2⟩

end KernelWeights

/-! ### Small-bandwidth exact-match localization (`σ → 0⁺`) -/

section SmallBandwidthLimit

private lemma tendsto_finset_sum_zero {ι α : Type*} {l : Filter α} (S : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ S, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun x ↦ ∑ i ∈ S, f i x) l (𝓝 0) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    have hsum : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x := by
      ext x; rw [Finset.sum_insert hi]
    rw [hsum]
    simpa using (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- When `dist ξObs (ξHist s₀) = 0` and `dist ξObs (ξHist s) > 0` for all `s ≠ s₀`, the weight on
`s₀` converges to `1` as `σ → 0⁺`. -/
theorem tendsto_kernelScenarioWeight_eq_one {α : Type*} [PseudoMetricSpace α]
    {N : ℕ} (t : ℕ) {ξHist : Fin N → α} {ξObs : α} {s₀ : Fin N}
    (hmatch : dist ξObs (ξHist s₀) = 0)
    (hsep : ∀ s ≠ s₀, 0 < dist ξObs (ξHist s)) :
    Tendsto (fun σ : ℝ ↦ kernelScenarioWeight N t σ ξHist ξObs s₀) (𝓝[>] 0) (𝓝 1) := by
  have hN : 0 < N := Fin.pos s₀
  have hzero : ∀ s ≠ s₀,
      Tendsto (fun σ : ℝ ↦ temporalGaussianKernel t σ ξObs (ξHist s)) (𝓝[>] 0) (𝓝 0) := by
    intro s hs
    have hd : 0 < dist ξObs (ξHist s) ^ 2 := sq_pos_of_pos (hsep s hs)
    have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have hsq : Tendsto (fun σ : ℝ ↦ ((t : ℝ) + 1) * σ ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous (fun σ : ℝ ↦ ((t : ℝ) + 1) * σ ^ 2) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
        exact mul_pos ht1 (sq_pos_of_pos hσ)
    have hinv_pos : Tendsto (fun σ : ℝ ↦ dist ξObs (ξHist s) ^ 2 / (((t : ℝ) + 1) * σ ^ 2))
        (𝓝[>] 0) atTop := by
      have hmul := Tendsto.const_mul_atTop hd (tendsto_inv_nhdsGT_zero.comp hsq)
      simpa [div_eq_mul_inv] using hmul
    have hinv : Tendsto (fun σ : ℝ ↦ -(dist ξObs (ξHist s) ^ 2 / (((t : ℝ) + 1) * σ ^ 2)))
        (𝓝[>] 0) atBot :=
      tendsto_neg_atBot_iff.mpr hinv_pos
    rw [show (fun σ : ℝ ↦ temporalGaussianKernel t σ ξObs (ξHist s)) =
      Real.exp ∘ fun σ : ℝ ↦ -(dist ξObs (ξHist s) ^ 2 / (((t : ℝ) + 1) * σ ^ 2)) from rfl]
    exact Real.tendsto_exp_atBot.comp hinv
  have hden : Tendsto (fun σ : ℝ ↦ ∑ s : Fin N, temporalGaussianKernel t σ ξObs (ξHist s))
      (𝓝[>] 0) (𝓝 1) := by
    have hsplit : (fun σ : ℝ ↦ ∑ s : Fin N, temporalGaussianKernel t σ ξObs (ξHist s)) =
        fun σ : ℝ ↦ 1 +
          ∑ s ∈ Finset.univ.erase s₀, temporalGaussianKernel t σ ξObs (ξHist s) := by
      ext σ
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₀)]
      simp [temporalGaussianKernel_def, hmatch]
    rw [hsplit]
    have hsum_zero := tendsto_finset_sum_zero (Finset.univ.erase s₀) fun s hs ↦
      hzero s (Finset.ne_of_mem_erase hs)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hsum_zero
  have hcongr : (fun σ : ℝ ↦ kernelScenarioWeight N t σ ξHist ξObs s₀) =ᶠ[𝓝[>] 0]
      fun σ : ℝ ↦ (∑ s : Fin N, temporalGaussianKernel t σ ξObs (ξHist s))⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    rw [kernelScenarioWeight_eq_ratio hN t hσ.ne', temporalGaussianKernel_def, hmatch]
    simp [one_div]
  refine Tendsto.congr' hcongr.symm ?_
  simpa using hden.inv₀ one_ne_zero

/-- As `σ → 0⁺`, `onlineSocReference` converges to `eHist s₀` when `dist ξObs (ξHist s₀) = 0`
and `0 < dist ξObs (ξHist s)` for all `s ≠ s₀`. -/
theorem tendsto_onlineSocReference_exact {α : Type*} [PseudoMetricSpace α]
    {N : ℕ} (t : ℕ) {ξHist : Fin N → α} {ξObs : α} {s₀ : Fin N}
    (hmatch : dist ξObs (ξHist s₀) = 0) (hsep : ∀ s ≠ s₀, 0 < dist ξObs (ξHist s))
    (eHist : Fin N → ℝ) :
    Tendsto (fun σ : ℝ ↦ onlineSocReference N t σ ξHist ξObs eHist) (𝓝[>] 0) (𝓝 (eHist s₀)) := by
  have hN : 0 < N := Fin.pos s₀
  have hs₀ := tendsto_kernelScenarioWeight_eq_one t hmatch hsep
  have hother : ∀ s ≠ s₀,
      Tendsto (fun σ : ℝ ↦ kernelScenarioWeight N t σ ξHist ξObs s) (𝓝[>] 0) (𝓝 0) := by
    intro s hs
    have hle : ∀ᶠ σ in 𝓝[>] (0 : ℝ),
        0 ≤ kernelScenarioWeight N t σ ξHist ξObs s ∧
          kernelScenarioWeight N t σ ξHist ξObs s ≤
            1 - kernelScenarioWeight N t σ ξHist ξObs s₀ := by
      refine Eventually.of_forall fun σ ↦ ?_
      refine ⟨kernelScenarioWeight_nonneg N t σ ξHist ξObs s, ?_⟩
      have hsum := sum_kernelScenarioWeight_eq_one hN t σ ξHist ξObs
      have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin N))
        (fun j ↦ kernelScenarioWeight N t σ ξHist ξObs j) (Finset.mem_univ s₀)
      have hs_mem : s ∈ Finset.univ.erase s₀ := Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩
      have hsingle := Finset.single_le_sum
        (fun j _ ↦ kernelScenarioWeight_nonneg N t σ ξHist ξObs j) hs_mem
      linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hs₀)
      (hle.mono fun _ h ↦ h.1) (hle.mono fun _ h ↦ h.2)
  have hsum_eq : (fun σ : ℝ ↦ onlineSocReference N t σ ξHist ξObs eHist) =
      fun σ : ℝ ↦ kernelScenarioWeight N t σ ξHist ξObs s₀ * eHist s₀ +
        ∑ s ∈ Finset.univ.erase s₀, kernelScenarioWeight N t σ ξHist ξObs s * eHist s := by
    ext σ
    rw [onlineSocReference_eq_sum]
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ s₀)).symm
  rw [hsum_eq]
  have ht1 : Tendsto (fun σ : ℝ ↦ kernelScenarioWeight N t σ ξHist ξObs s₀ * eHist s₀)
      (𝓝[>] 0) (𝓝 (1 * eHist s₀)) := hs₀.mul tendsto_const_nhds
  have ht2 : Tendsto (fun σ : ℝ ↦ ∑ s ∈ Finset.univ.erase s₀,
      kernelScenarioWeight N t σ ξHist ξObs s * eHist s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_finset_sum_zero (Finset.univ.erase s₀) fun s hs ↦ by
      simpa using (hother s (Finset.ne_of_mem_erase hs)).mul tendsto_const_nhds
  simpa using ht1.add ht2

end SmallBandwidthLimit

/-! ### Concrete 2-scenario Euclidean witness -/

/-- Concrete 2-scenario, 2-step Euclidean verification of dynamic weights, unit sum, and SoC bound
preservation on `EuclideanSpace ℝ (Fin 2 × Fin 3)`. -/
theorem refTrackingBenchmark_valid :
    let ξ₀ : ℕ → UncertaintySlot := fun t ↦ if t = 0 then (0, 50, 80) else (0, 60, 70)
    let ξ₁ : ℕ → UncertaintySlot := fun t ↦ if t = 0 then (0, 90, 40) else (0, 80, 30)
    let ξObs : ℕ → UncertaintySlot := fun t ↦ if t = 0 then (0, 55, 75) else (0, 62, 68)
    let xHist : Fin 2 → EuclideanSpace ℝ (Fin 2 × Fin 3) :=
      ![uncertaintyPrefixVec ξ₀ 1, uncertaintyPrefixVec ξ₁ 1]
    let xObs := uncertaintyPrefixVec ξObs 1
    let eHist : Fin 2 → ℝ := ![6000, 12000]
    (∀ s : Fin 2, 0 < kernelScenarioWeight 2 1 0.1 xHist xObs s) ∧
      ∑ s : Fin 2, kernelScenarioWeight 2 1 0.1 xHist xObs s = 1 ∧
      onlineSocReference 2 1 0.1 xHist xObs eHist ∈ Set.Icc (2000 : ℝ) 20000 := by
  let ξ₀ : ℕ → UncertaintySlot := fun t ↦ if t = 0 then (0, 50, 80) else (0, 60, 70)
  let ξ₁ : ℕ → UncertaintySlot := fun t ↦ if t = 0 then (0, 90, 40) else (0, 80, 30)
  let ξObs : ℕ → UncertaintySlot := fun t ↦ if t = 0 then (0, 55, 75) else (0, 62, 68)
  let xHist : Fin 2 → EuclideanSpace ℝ (Fin 2 × Fin 3) :=
    ![uncertaintyPrefixVec ξ₀ 1, uncertaintyPrefixVec ξ₁ 1]
  let xObs := uncertaintyPrefixVec ξObs 1
  let eHist : Fin 2 → ℝ := ![6000, 12000]
  refine ⟨fun s ↦ kernelScenarioWeight_pos (by norm_num) 1 0.1 xHist xObs s,
    sum_kernelScenarioWeight_eq_one (by norm_num) 1 0.1 xHist xObs,
    onlineSocReference_mem_Icc (by norm_num) 1 0.1 xHist xObs fun s ↦ ?_⟩
  fin_cases s <;> simp <;> norm_num

end Papers.arxiv_2407_21698
