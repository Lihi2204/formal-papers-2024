module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evangelia Dragazi, Shuaiqiang Liu, Antonis
   Papapantoleon, "Improved model-free bounds for multi-asset options using option-implied
   information and deep learning", arXiv:2404.02343 (v1), https://arxiv.org/abs/2404.02343.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.BarronRidge
public import PaperLib.Optimization.NonlinearProgramming.ExteriorPenalty
public import Papers.arxiv_2404_02343.Market
public import TauCeti.Geometry.Neuromanifold.MLP.Basic

import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Neural-Network Penalization Scheme and Universal-Approximation Convergence

Formalizes neural-network hypothesis spaces, exterior-penalized superhedging objectives,
unconditional one-dimensional ReLU universal-approximation convergence, and joint width and
penalty-parameter convergence for model-free multi-asset option bounds under standard Lean axioms.

## Main declarations

* `approxSuperhedgingStrategies`, `approxSuperhedgingPrice`, `penalizedStrategyCost`, and
  `penalizedSuperhedgingPrice` (with `EReal` counterparts); `clampedMlpBCF`,
  `boundedMlpHypothesisClass`, `experimentReLuMlpSpec`, and `reluHypothesisClass`.
* `tendsto_approxSuperhedgingPrice_of_dense`, `tendsto_approxSuperhedgingPrice_reluHypothesisClass`,
  `integral_penalty_eq_zero_iff_mem_superhedgingStrategies`,
  `penalizedStrategyCost_scale_eq_penalizedObj`, `tendsto_compactReLuPenalizedPrice_atTop_penalty`,
  `tendsto_compactReLuApproxPrice_atTop`, and `exists_schedule_tendsto_compactReLuPenalizedPrice`.

## Source correspondence and errata

Formalizes Section 4 (`\label{sec:numerical-scheme}`, `\Phi^m(f)`, `\Phi^m_{\theta,\gamma}(f)`,
`\Phi^m_{\theta,\gamma}(f) \to \Phi(f)`) and Table 1 (`\cref{tab:hyper}`) in Section 5 of
`main.tex` (`arXiv:2404.02343v1`). Source discrepancies: None.
-/

public section
open Filter MeasureTheory PaperLib
open scoped BoundedContinuousFunction ENNReal NNReal Topology
noncomputable section
namespace Papers.arxiv_2404_02343

section FunctionalDefs
variable {d : ℕ} {ι : Type*} [Fintype ι] (ν : Fin d → Measure ℝ) (θ : Measure (Fin d → ℝ))
  (β : ℝ → ℝ) (H : Set (ℝ →ᵇ ℝ)) (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (p : ι → ℝ) (f : (Fin d → ℝ) →ᵇ ℝ)

/-- Semi-static superhedging strategies `(ψ, b)` for `f` with single-asset legs in `H`. -/
@[expose] def approxSuperhedgingStrategies : Set ((Fin d → (ℝ →ᵇ ℝ)) × (ι → ℝ)) :=
  {sb | sb ∈ superhedgingStrategies φ f ∧ ∀ j, sb.1 j ∈ H}
/-- Membership characterization for `approxSuperhedgingStrategies`. -/
@[simp, grind =] theorem mem_approxSuperhedgingStrategies_iff (sb : (Fin d → (ℝ →ᵇ ℝ)) × (ι → ℝ)) :
    sb ∈ approxSuperhedgingStrategies H φ f ↔
      sb ∈ superhedgingStrategies φ f ∧ ∀ j, sb.1 j ∈ H := by rfl
/-- Extended-real restricted superhedging price over hypothesis class `H`. -/
def erealApproxSuperhedgingPrice : EReal :=
  sInf ((fun sb ↦ (strategyCost ν p sb.1 sb.2 : EReal)) '' approxSuperhedgingStrategies H φ f)
/-- Real-valued restricted superhedging price over hypothesis class `H`. -/
def approxSuperhedgingPrice : ℝ :=
  sInf ((fun sb ↦ strategyCost ν p sb.1 sb.2) '' approxSuperhedgingStrategies H φ f)
/-- Definitional equation for `approxSuperhedgingPrice`. -/
theorem approxSuperhedgingPrice_def : approxSuperhedgingPrice ν H φ p f =
    sInf ((fun sb ↦ strategyCost ν p sb.1 sb.2) '' approxSuperhedgingStrategies H φ f) := by rfl
/-- Penalized objective cost of `(ψ, b)` under penalty `β` and reference measure `θ`. -/
def penalizedStrategyCost (ψ : Fin d → (ℝ →ᵇ ℝ)) (b : ι → ℝ) : ℝ :=
  strategyCost ν p ψ b + ∫ x, β (f x - strategyPayoff φ ψ b x) ∂θ
/-- Definitional equation for `penalizedStrategyCost`. -/
theorem penalizedStrategyCost_def (ψ : Fin d → (ℝ →ᵇ ℝ)) (b : ι → ℝ) :
    penalizedStrategyCost ν θ β φ p f ψ b =
      strategyCost ν p ψ b + ∫ x, β (f x - strategyPayoff φ ψ b x) ∂θ := by rfl
/-- Extended-real penalized superhedging price over hypothesis class `H`. -/
def erealPenalizedSuperhedgingPrice : EReal := sInf ((fun sb : (Fin d → (ℝ →ᵇ ℝ)) × (ι → ℝ) ↦
  (penalizedStrategyCost ν θ β φ p f sb.1 sb.2 : EReal)) '' {sb | ∀ j, sb.1 j ∈ H})
/-- Real-valued penalized superhedging price over hypothesis class `H`. -/
def penalizedSuperhedgingPrice : ℝ := sInf ((fun sb : (Fin d → (ℝ →ᵇ ℝ)) × (ι → ℝ) ↦
  penalizedStrategyCost ν θ β φ p f sb.1 sb.2) '' {sb | ∀ j, sb.1 j ∈ H})
/-- Definitional equation for `penalizedSuperhedgingPrice`. -/
theorem penalizedSuperhedgingPrice_def : penalizedSuperhedgingPrice ν θ β H φ p f =
    sInf ((fun sb : (Fin d → (ℝ →ᵇ ℝ)) × (ι → ℝ) ↦
      penalizedStrategyCost ν θ β φ p f sb.1 sb.2) '' {sb | ∀ j, sb.1 j ∈ H}) := by rfl
end FunctionalDefs
/-- Continuity of the prefix evaluation map of a real MLP with continuous hidden activations. -/
theorem continuous_mlpEvalPrefix {L : ℕ} (spec : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (hcont : ∀ j, Continuous (spec.activation j)) (params : spec.Parameters) (i : Fin (L + 1)) :
    Continuous (fun x : Fin (spec.width 0) → ℝ ↦ spec.evalPrefix params x i) := by
  induction i using Fin.induction with
  | zero => simp only [TauCeti.Neuromanifold.MLPSpec.evalPrefix_zero]; exact continuous_id
  | succ i ih =>
    simp only [TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ]; refine continuous_pi fun j ↦ ?_
    have hact : Continuous (spec.layerActivation i) := by
      by_cases hi : i.val + 1 < L
      · rw [spec.layerActivation_of_lt i hi]; exact hcont ⟨i.val, by omega⟩
      · rw [spec.layerActivation_of_val_add_one_eq i (by omega)]; exact continuous_id
    refine hact.comp (Continuous.add ?_ continuous_const)
    simp_rw [Matrix.mulVec_eq_sum, Finset.sum_apply, Pi.smul_apply, Matrix.transpose_apply,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]; fun_prop
private def clampToBCF (b : ℝ) (hb : 0 ≤ b) (u : ℝ → ℝ) (hu : Continuous u) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun t ↦ max (-b) (min b (u t)),
    continuous_const.max (continuous_const.min hu)⟩ (2 * b) fun s t ↦ by
      rw [Real.dist_eq]; change |max (-b) (min b (u s)) - max (-b) (min b (u t))| ≤ 2 * b
      exact abs_le.mpr
        ⟨by linarith [le_max_left (-b) (min b (u s)),
              max_le (by linarith : -b ≤ b) (min_le_left b (u t))],
         by linarith [max_le (by linarith : -b ≤ b) (min_le_left b (u s)),
              le_max_left (-b) (min b (u t))]⟩
/-- Clamped 1D scalar realization of an MLP `spec` with unit input and output widths in `ℝ →ᵇ ℝ`. -/
def clampedMlpBCF {L : ℕ} (spec : TauCeti.Neuromanifold.MLPSpec ℝ L) (h0 : spec.width 0 = 1)
    (hL : spec.width (Fin.last L) = 1) (hcont : ∀ j, Continuous (spec.activation j))
    (b : ℝ) (hb : 0 ≤ b) (params : spec.Parameters) : ℝ →ᵇ ℝ :=
  clampToBCF b hb
    (fun t ↦ spec.realize params (fun k ↦ Function.const (Fin 1) t (Fin.cast h0 k)) ⟨0, by omega⟩)
    (by
      simp_rw [TauCeti.Neuromanifold.MLPSpec.realize_def]
      exact (continuous_apply ⟨0, by omega⟩).comp ((continuous_mlpEvalPrefix spec hcont params
        (Fin.last L)).comp (continuous_pi fun _ ↦ continuous_id)))
/-- Pointwise evaluation of `clampedMlpBCF`. -/
@[simp, grind =] theorem clampedMlpBCF_apply {L : ℕ} (spec : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (h0 : spec.width 0 = 1) (hL : spec.width (Fin.last L) = 1)
    (hcont : ∀ j, Continuous (spec.activation j)) (b : ℝ) (hb : 0 ≤ b) (params : spec.Parameters)
    (t : ℝ) : clampedMlpBCF spec h0 hL hcont b hb params t = max (-b)
      (min b (spec.realize params (fun k ↦ Function.const (Fin 1) t (Fin.cast h0 k))
        ⟨0, by omega⟩)) := by rfl
/-- Hypothesis class of bounded continuous functions from clamping 1D MLP realizations at `≤ B`. -/
def boundedMlpHypothesisClass {L : ℕ} (spec : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (h0 : spec.width 0 = 1) (hL : spec.width (Fin.last L) = 1)
    (hcont : ∀ j, Continuous (spec.activation j)) (B : ℝ) : Set (ℝ →ᵇ ℝ) :=
  {g | ∃ (b : ℝ) (hb : 0 ≤ b), b ≤ B ∧ g ∈ Set.range (clampedMlpBCF spec h0 hL hcont b hb)}
/-- The 4-hidden-layer ReLU MLP architecture of width 64 used in the numerical experiments. -/
def experimentReLuMlpSpec : TauCeti.Neuromanifold.MLPSpec ℝ 5 :=
  { width := ![1, 64, 64, 64, 64, 1], activation := fun _ t ↦ max t 0 }
/-- Every hidden activation of `experimentReLuMlpSpec` is continuous. -/
theorem continuous_experimentReLuMlpSpec_activation :
    ∀ j : Fin (5 - 1), Continuous (experimentReLuMlpSpec.activation j) :=
  fun _ ↦ continuous_id.max continuous_const
/-- Every hidden layer of `experimentReLuMlpSpec` has width 64. -/
theorem experimentReLuMlpSpec_hidden_width :
    ∀ j : Fin 4, experimentReLuMlpSpec.width j.succ.castSucc = 64 := fun j ↦ by fin_cases j <;> rfl
/-- Bounded continuous functions on `ℝ` realized everywhere by a 1-hidden-layer 1D ReLU network
`Real.reluNet1D` of width at most `m`. -/
@[expose] def reluHypothesisClass (m : ℕ) : Set (ℝ →ᵇ ℝ) :=
  {g | ∃ k ≤ m, ∃ (c w b : Fin k → ℝ) (bias : ℝ), ∀ t, g t = Real.reluNet1D c w b bias t}
/-- Membership characterization for `reluHypothesisClass`. -/
@[simp, grind =] theorem mem_reluHypothesisClass_iff (m : ℕ) (g : ℝ →ᵇ ℝ) :
    g ∈ reluHypothesisClass m ↔
      ∃ k ≤ m, ∃ (c w b : Fin k → ℝ) (bias : ℝ), ∀ t, g t = Real.reluNet1D c w b bias t := by rfl
/-- Monotonicity of `reluHypothesisClass` with respect to the width bound `m`. -/
theorem reluHypothesisClass_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    reluHypothesisClass m₁ ⊆ reluHypothesisClass m₂ := fun _ ⟨k, hk, hnet⟩ ↦ ⟨k, hk.trans h, hnet⟩
section Comparison
variable {d : ℕ} {ι : Type*} [Fintype ι]
/-- Unrestricted superhedging price is bounded above by the restricted superhedging price. -/
theorem superhedgingPrice_le_approxSuperhedgingPrice (hd : 0 < d) {ν : Fin d → Measure ℝ}
    [∀ j, IsProbabilityMeasure (ν j)] (H : Set (ℝ →ᵇ ℝ)) {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ}
    (hNA : ¬ ExistsUniformStrongArbitrage ν φ p) (f : (Fin d → ℝ) →ᵇ ℝ)
    (hne : (approxSuperhedgingStrategies H φ f).Nonempty) :
    superhedgingPrice ν φ p f ≤ approxSuperhedgingPrice ν H φ p f := by
  rw [superhedgingPrice_def, approxSuperhedgingPrice_def]
  exact csInf_le_csInf (bddBelow_strategyCost_image hd hNA f) (hne.image _)
    (Set.image_mono fun _ h ↦ h.1)
/-- Enlarging `H₁ ⊆ H₂` lowers (or keeps equal) the restricted superhedging price. -/
theorem approxSuperhedgingPrice_anti_of_subset {ν : Fin d → Measure ℝ} {H₁ H₂ : Set (ℝ →ᵇ ℝ)}
    (hH : H₁ ⊆ H₂) {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ} {f : (Fin d → ℝ) →ᵇ ℝ}
    (hne : (approxSuperhedgingStrategies H₁ φ f).Nonempty) (hbdd : BddBelow
      ((fun sb ↦ strategyCost ν p sb.1 sb.2) '' approxSuperhedgingStrategies H₂ φ f)) :
    approxSuperhedgingPrice ν H₂ φ p f ≤ approxSuperhedgingPrice ν H₁ φ p f := by
  rw [approxSuperhedgingPrice_def, approxSuperhedgingPrice_def]
  exact csInf_le_csInf hbdd (hne.image _) (Set.image_mono fun _ ⟨hs, hm⟩ ↦ ⟨hs, fun j ↦ hH (hm j)⟩)
/-- Under absence of uniform strong arbitrage, enlarging `H₁ ⊆ H₂` lowers the restricted price. -/
theorem approxSuperhedgingPrice_anti_of_subset_of_noArbitrage (hd : 0 < d)
    {ν : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)] {H₁ H₂ : Set (ℝ →ᵇ ℝ)}
    (hH : H₁ ⊆ H₂) {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ}
    (hNA : ¬ ExistsUniformStrongArbitrage ν φ p) {f : (Fin d → ℝ) →ᵇ ℝ}
    (hne : (approxSuperhedgingStrategies H₁ φ f).Nonempty) :
    approxSuperhedgingPrice ν H₂ φ p f ≤ approxSuperhedgingPrice ν H₁ φ p f :=
  approxSuperhedgingPrice_anti_of_subset hH hne
    ((bddBelow_strategyCost_image hd hNA f).mono (Set.image_mono fun _ h ↦ h.1))
/-- When `β` vanishes on `(-∞, 0]`, the penalized price bounds the restricted price below. -/
theorem penalizedSuperhedgingPrice_le_approxSuperhedgingPrice (ν : Fin d → Measure ℝ)
    (θ : Measure (Fin d → ℝ)) (β : ℝ → ℝ) (hβ : ∀ r ≤ 0, β r = 0) (H : Set (ℝ →ᵇ ℝ))
    (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (p : ι → ℝ) (f : (Fin d → ℝ) →ᵇ ℝ)
    (hne : (approxSuperhedgingStrategies H φ f).Nonempty) (hbdd : BddBelow
      ((fun sb : (Fin d → (ℝ →ᵇ ℝ)) × (ι → ℝ) ↦ penalizedStrategyCost ν θ β φ p f sb.1 sb.2) ''
        {sb | ∀ j, sb.1 j ∈ H})) :
    penalizedSuperhedgingPrice ν θ β H φ p f ≤ approxSuperhedgingPrice ν H φ p f := by
  rw [penalizedSuperhedgingPrice_def, approxSuperhedgingPrice_def]
  refine csInf_le_csInf hbdd (hne.image _) ?_; rintro _ ⟨⟨ψ, b⟩, ⟨hsb, hH⟩, rfl⟩
  refine ⟨⟨ψ, b⟩, hH, ?_⟩; dsimp only; rw [penalizedStrategyCost_def]
  simp_rw [show ∀ x, β (f x - strategyPayoff φ ψ b x) = 0 from
    fun x ↦ hβ _ (sub_nonpos.mpr (hsb x))]; simp
private lemma integrable_comp_bcf (θ : Measure (Fin d → ℝ)) [IsFiniteMeasure θ] {β : ℝ → ℝ}
    (hβ : Continuous β) (g : (Fin d → ℝ) →ᵇ ℝ) : Integrable (fun x ↦ β (g x)) θ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hβ.continuousOn : ContinuousOn β (Set.Icc (-‖g‖) ‖g‖))
  exact Integrable.of_bound (hβ.comp g.continuous).aestronglyMeasurable C
    (Eventually.of_forall fun x ↦ hC (g x) ⟨g.neg_norm_le_apply x, g.apply_le_norm x⟩)
/-- Monotonicity of `penalizedSuperhedgingPrice` in `β` given integrability of penalty terms. -/
theorem penalizedSuperhedgingPrice_mono_penalty_of_integrable (ν : Fin d → Measure ℝ)
    (θ : Measure (Fin d → ℝ)) {β₁ β₂ : ℝ → ℝ} (hβ : ∀ r, β₁ r ≤ β₂ r) (H : Set (ℝ →ᵇ ℝ))
    (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (p : ι → ℝ) (f : (Fin d → ℝ) →ᵇ ℝ) (hH : H.Nonempty)
    (hInt₁ : ∀ ψ b, (∀ j, ψ j ∈ H) → Integrable (fun x ↦ β₁ (f x - strategyPayoff φ ψ b x)) θ)
    (hInt₂ : ∀ ψ b, (∀ j, ψ j ∈ H) → Integrable (fun x ↦ β₂ (f x - strategyPayoff φ ψ b x)) θ)
    (hbdd : BddBelow ((fun sb : (Fin d → (ℝ →ᵇ ℝ)) × (ι → ℝ) ↦
      penalizedStrategyCost ν θ β₁ φ p f sb.1 sb.2) '' {sb | ∀ j, sb.1 j ∈ H})) :
    penalizedSuperhedgingPrice ν θ β₁ H φ p f ≤ penalizedSuperhedgingPrice ν θ β₂ H φ p f := by
  rw [penalizedSuperhedgingPrice_def, penalizedSuperhedgingPrice_def]; obtain ⟨h₀, hh₀⟩ := hH
  refine le_csInf ⟨_, ⟨(fun _ ↦ h₀, 0), fun _ ↦ hh₀, rfl⟩⟩ ?_; rintro _ ⟨⟨ψ, b⟩, hmem, rfl⟩
  refine (csInf_le hbdd ⟨⟨ψ, b⟩, hmem, rfl⟩).trans ?_; dsimp only
  rw [penalizedStrategyCost_def, penalizedStrategyCost_def]
  exact add_le_add_right (integral_mono (hInt₁ ψ b hmem) (hInt₂ ψ b hmem) (fun _ ↦ hβ _)) _
/-- Monotonicity of `penalizedSuperhedgingPrice` for continuous `β₁ ≤ β₂` under finite `θ`. -/
theorem penalizedSuperhedgingPrice_mono_penalty (ν : Fin d → Measure ℝ) (θ : Measure (Fin d → ℝ))
    [IsFiniteMeasure θ] {β₁ β₂ : ℝ → ℝ} (hβ₁ : Continuous β₁) (hβ₂ : Continuous β₂)
    (hβ : ∀ r, β₁ r ≤ β₂ r) (H : Set (ℝ →ᵇ ℝ)) (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (p : ι → ℝ)
    (f : (Fin d → ℝ) →ᵇ ℝ) (hH : H.Nonempty) (hbdd : BddBelow
      ((fun sb : (Fin d → (ℝ →ᵇ ℝ)) × (ι → ℝ) ↦ penalizedStrategyCost ν θ β₁ φ p f sb.1 sb.2) ''
        {sb | ∀ j, sb.1 j ∈ H})) :
    penalizedSuperhedgingPrice ν θ β₁ H φ p f ≤ penalizedSuperhedgingPrice ν θ β₂ H φ p f :=
  penalizedSuperhedgingPrice_mono_penalty_of_integrable ν θ hβ H φ p f hH
    (fun ψ b _ ↦ by simpa [sub_apply] using integrable_comp_bcf θ hβ₁ (f - strategyPayoff φ ψ b))
    (fun ψ b _ ↦ by simpa [sub_apply] using integrable_comp_bcf θ hβ₂ (f - strategyPayoff φ ψ b))
    hbdd
private lemma tendsto_sInf_strategyCost (hd : 0 < d) {ν : Fin d → Measure ℝ}
    [∀ j, IsProbabilityMeasure (ν j)] {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ}
    (hNA : ¬ ExistsUniformStrongArbitrage ν φ p) (f : (Fin d → ℝ) →ᵇ ℝ)
    (P : ℕ → ((Fin d → (ℝ →ᵇ ℝ)) × (ι → ℝ)) → Prop)
    (hdom : ∀ {η : ℝ}, 0 < η → ∀ (ψ : Fin d → (ℝ →ᵇ ℝ)) (b : ι → ℝ),
      ∃ N₀ : ℕ, ∀ m ≥ N₀, ∃ u : Fin d → (ℝ →ᵇ ℝ), P m (u, b) ∧
        (∀ j t, ψ j t ≤ u j t) ∧ ∀ j, ∫ t, u j t ∂(ν j) < (∫ t, ψ j t ∂(ν j)) + η) :
    Tendsto (fun m ↦ sInf ((fun sb ↦ strategyCost ν p sb.1 sb.2) ''
      {sb ∈ superhedgingStrategies φ f | P m sb})) atTop (𝓝 (superhedgingPrice ν φ p f)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨_, ⟨⟨ψ, b⟩, hsb, rfl⟩, hlt_cost⟩ := Real.lt_sInf_add_pos
    ((superhedgingStrategies_nonempty hd φ f).image (fun sb ↦ strategyCost ν p sb.1 sb.2))
    (half_pos hε)
  rw [← superhedgingPrice_def] at hlt_cost; have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  obtain ⟨N₀, hN₀⟩ := hdom (show 0 < ε / (2 * d) by positivity) ψ b
  refine ⟨N₀, fun m hm ↦ ?_⟩; obtain ⟨u, hP, hu_le, hu_int⟩ := hN₀ m hm
  have hsuper : (u, b) ∈ superhedgingStrategies φ f := fun x ↦ by
    have hx := hsb x; simp only [strategyPayoff_apply] at hx ⊢
    linarith [Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hu_le j (x j)]
  have hcost : strategyCost ν p u b < superhedgingPrice ν φ p f + ε := by
    dsimp only at hlt_cost; simp only [strategyCost_def] at hlt_cost ⊢
    have hsum_lt := Finset.sum_lt_sum_of_nonempty ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun j _ ↦ hu_int j
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, show (d : ℝ) * (ε / (2 * d)) = ε / 2 by field_simp] at hsum_lt; linarith
  have hsub : {sb ∈ superhedgingStrategies φ f | P m sb} ⊆ superhedgingStrategies φ f :=
    fun _ h ↦ h.1
  have hbdd := bddBelow_strategyCost_image hd hNA f
  have hlow : superhedgingPrice ν φ p f ≤ sInf ((fun sb ↦ strategyCost ν p sb.1 sb.2) ''
      {sb ∈ superhedgingStrategies φ f | P m sb}) := by
    rw [superhedgingPrice_def]
    exact csInf_le_csInf hbdd ⟨_, (u, b), ⟨hsuper, hP⟩, rfl⟩ (Set.image_mono hsub)
  have hhigh : sInf ((fun sb ↦ strategyCost ν p sb.1 sb.2) ''
      {sb ∈ superhedgingStrategies φ f | P m sb}) ≤ strategyCost ν p u b :=
    csInf_le (hbdd.mono (Set.image_mono hsub)) ⟨(u, b), ⟨hsuper, hP⟩, rfl⟩
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith
/-- Abstract universal-approximation convergence for monotone constant-shift-invariant hypothesis
classes whose union is uniformly dense in `C_b(ℝ)`. -/
theorem tendsto_approxSuperhedgingPrice_of_dense (hd : 0 < d)
    {ν : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)] (H : ℕ → Set (ℝ →ᵇ ℝ))
    (hmono : ∀ m, H m ⊆ H (m + 1)) (hconst : ∀ m (g : ℝ →ᵇ ℝ) (c : ℝ),
      g ∈ H m → g + BoundedContinuousFunction.const ℝ c ∈ H m)
    (hdense : Dense (⋃ m, H m)) {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ}
    (hNA : ¬ ExistsUniformStrongArbitrage ν φ p) (f : (Fin d → ℝ) →ᵇ ℝ) :
    Tendsto (fun m ↦ approxSuperhedgingPrice ν (H m) φ p f) atTop
      (𝓝 (superhedgingPrice ν φ p f)) := by
  simp_rw [approxSuperhedgingPrice_def]
  refine tendsto_sInf_strategyCost hd hNA f (fun m sb ↦ ∀ j, sb.1 j ∈ H m) fun {η} hη ψ _ ↦ ?_
  choose g hg_ball hg_mem using fun j ↦ Metric.dense_iff.mp hdense (ψ j) (η / 3) (by positivity)
  choose mj hmj using fun j ↦ Set.mem_iUnion.mp (hg_mem j)
  have hH := monotone_nat_of_le_succ hmono
  refine ⟨Finset.univ.sup mj, fun m hm ↦ ⟨fun j ↦ g j + BoundedContinuousFunction.const ℝ (η / 3),
    fun j ↦ hconst m _ _ (hH ((Finset.le_sup (Finset.mem_univ j)).trans hm) (hmj j)),
    fun j t ↦ ?_, fun j ↦ ?_⟩⟩
  · simp only [FunLike.coe_add, Pi.add_apply, BoundedContinuousFunction.const_apply]
    linarith [(abs_lt.mp ((BoundedContinuousFunction.dist_coe_le_dist t).trans_lt
      (Metric.mem_ball.mp (hg_ball j)))).1]
  · simp only [FunLike.coe_add, Pi.add_apply, BoundedContinuousFunction.const_apply]
    rw [integral_add ((g j).integrable (ν j)) (integrable_const (η / 3)), integral_const,
      probReal_univ, smul_eq_mul, one_mul]
    have h1 : ∫ t, g j t ∂(ν j) ≤ ∫ t, (ψ j t + η / 3) ∂(ν j) :=
      integral_mono ((g j).integrable (ν j)) (((ψ j).integrable (ν j)).add
        (integrable_const (η / 3))) fun t ↦ by
          change g j t ≤ ψ j t + η / 3
          linarith [(abs_lt.mp ((BoundedContinuousFunction.dist_coe_le_dist t).trans_lt
            (Metric.mem_ball.mp (hg_ball j)))).2]
    rw [integral_add ((ψ j).integrable (ν j)) (integrable_const (η / 3)), integral_const,
      probReal_univ, smul_eq_mul, one_mul] at h1; linarith
end Comparison
private lemma hat_eq_relu {h : ℝ} (hh : 0 < h) (c t : ℝ) :
    max 0 (1 - |t - c| / h) = h⁻¹ * Real.relu (t - (c - h)) - 2 * h⁻¹ * Real.relu (t - c) +
      h⁻¹ * Real.relu (t - (c + h)) := by
  have hh0 : h ≠ 0 := hh.ne'
  suffices h * max 0 (1 - |t - c| / h) =
      Real.relu (t - (c - h)) - 2 * Real.relu (t - c) + Real.relu (t - (c + h)) by
    calc max 0 (1 - |t - c| / h) = h⁻¹ * (h * max 0 (1 - |t - c| / h)) := by field_simp
      _ = _ := by rw [this]; ring
  rw [mul_max_of_nonneg _ _ hh.le, mul_zero, show h * (1 - |t - c| / h) = h - |t - c| by field_simp]
  simp only [Real.relu_def, abs_eq_max_neg, max_def]; split_ifs <;> linarith
private lemma exists_reluNet1D_polygonal (a : ℝ) {h : ℝ} (hh : 0 < h) (N : ℕ) (y : ℕ → ℝ)
    (bias : ℝ) : ∃ c w b : Fin ((N + 1) * 3) → ℝ, ∀ t : ℝ,
      Real.reluNet1D c w b bias t = bias - TauCeti.polygonalInterpolation a h N y t := by
  let xj : Fin (N + 1) → ℝ := fun j ↦ a + (j : ℝ) * h
  let cj : Fin (N + 1) → Fin 3 → ℝ := fun j ↦ ![-y j * h⁻¹, 2 * y j * h⁻¹, -y j * h⁻¹]
  let wj : Fin (N + 1) → Fin 3 → ℝ := fun _ ↦ ![(1 : ℝ), 1, 1]
  let bj : Fin (N + 1) → Fin 3 → ℝ := fun j ↦ ![-(xj j - h), -xj j, -(xj j + h)]
  let biasj : Fin (N + 1) → ℝ := fun j ↦ if j = 0 then bias else 0
  refine ⟨fun k ↦ cj (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2,
    fun k ↦ wj (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2,
    fun k ↦ bj (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2, fun t ↦ ?_⟩
  rw [Real.reluNet1D_eq_reluRidgeNet, show bias = ∑ j : Fin (N + 1), biasj j by simp [biasj],
    ← Real.reluRidgeNet_sum cj wj bj biasj t, TauCeti.polygonalInterpolation_def,
    ← Fin.sum_univ_eq_sum_range (fun k ↦ max 0 (1 - |t - (a + (k : ℝ) * h)| / h) • y k) (N + 1),
    ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Real.reluRidgeNet_def, Fin.sum_univ_three, cj, wj, bj, xj, RCLike.inner_apply,
    conj_trivial, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, smul_eq_mul]
  rw [hat_eq_relu hh (a + (j : ℝ) * h) t]; simp only [← sub_eq_add_neg]; ring
private lemma exists_dominating_reluNet1D (g : ℝ →ᵇ ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {η : ℝ} (hη : 0 < η) : ∃ (k : ℕ) (c w b : Fin k → ℝ) (bias M : ℝ),
      0 ≤ M ∧ (∀ t : ℝ, |Real.reluNet1D c w b bias t| ≤ M) ∧
      (∀ t : ℝ, g t ≤ Real.reluNet1D c w b bias t) ∧
      ∫ t, Real.reluNet1D c w b bias t ∂μ < (∫ t, g t ∂μ) + η := by
  set δ : ℝ := η / 4; have hδ : 0 < δ := by positivity
  have htight : Tendsto (fun r : ℝ ↦ μ.real (Metric.closedBall (0 : ℝ) r)ᶜ) atTop (𝓝 0) := by
    have h2 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
      (tendsto_measure_compl_closedBall_of_isTightMeasureSet
        (isTightMeasureSet_singleton (μ := μ)) (0 : ℝ))
    simpa [Measure.real_def, iSup_singleton, Function.comp_def] using h2
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp htight (η / (4 * (2 * ‖g‖ + δ + 1)))
    (by have := norm_nonneg g; positivity)
  set R : ℝ := max R₀ 0; set a : ℝ := -R - 1; set b' : ℝ := R + 1
  have hR_meas : μ.real (Metric.closedBall (0 : ℝ) R)ᶜ < η / (4 * (2 * ‖g‖ + δ + 1)) := by
    simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hR₀ R (le_max_left _ _)
  have hab : a < b' := by dsimp [a, b']; linarith [le_max_right R₀ 0]
  obtain ⟨η₀, hη₀, huc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := a - 1) (b := b' + 1)).uniformContinuousOn_of_continuous
      g.continuous.continuousOn) δ hδ
  set η₁ : ℝ := min η₀ 1; have hη₁ : 0 < η₁ := lt_min hη₀ zero_lt_one
  set N : ℕ := Nat.ceil ((b' - a) / η₁) + 1; have hN : 0 < N := Nat.succ_pos _
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; set h : ℝ := (b' - a) / (N : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) hN_pos
  have hh_lt : h < η₁ := (div_lt_iff₀' hN_pos).mpr <| (div_lt_iff₀ hη₁).mp <|
    (Nat.le_ceil _).trans_lt (by dsimp [N]; push_cast; linarith)
  have hNh : a + (N : ℝ) * h = b' := by dsimp [h]; linarith [mul_div_cancel₀ (b' - a) hN_pos.ne']
  let wF : ℕ → ℝ → ℝ := fun k t ↦ max 0 (1 - |t - (a + (k : ℝ) * h)| / h)
  have hwF_bd : ∀ k t, 0 ≤ wF k t ∧ wF k t ≤ 1 := fun k t ↦
    ⟨le_max_left _ _, max_le zero_le_one (sub_le_self 1 (div_nonneg (abs_nonneg _) hh_pos.le))⟩
  have hwF_zero : ∀ {k : ℕ} {t : ℝ}, h ≤ |t - (a + (k : ℝ) * h)| → wF k t = 0 :=
    fun hle ↦ max_eq_left (sub_nonpos.mpr ((one_le_div hh_pos).mpr hle))
  let S : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range (N + 1), wF k t
  have hS_Icc : ∀ t ∈ Set.Icc a b', S t = 1 := fun t ht ↦ by
    have ⟨k, hk_lt, htk⟩ : ∃ k < N, t ∈ Set.Icc (a + (k : ℝ) * h) (a + ((k : ℝ) + 1) * h) := by
      by_cases htop : t = b'
      · have hcast : ((N - 1 : ℕ) : ℝ) + 1 = N := by exact_mod_cast Nat.sub_add_cancel hN
        refine ⟨N - 1, Nat.sub_lt hN zero_lt_one, ?_⟩; rw [htop, hcast, hNh,
          show a + ((N - 1 : ℕ) : ℝ) * h = b' - h by rw [← hNh, ← hcast]; ring]
        exact ⟨by linarith, le_rfl⟩
      · set q : ℝ := (t - a) / h; have hq0 : 0 ≤ q := div_nonneg (sub_nonneg.mpr ht.1) hh_pos.le
        exact ⟨Nat.floor q, (Nat.floor_lt hq0).mpr ((div_lt_iff₀ hh_pos).mpr
            (by linarith [lt_of_le_of_ne ht.2 htop])),
          by linarith [(le_div_iff₀ hh_pos).mp (Nat.floor_le hq0)],
          by linarith [(div_lt_iff₀ hh_pos).mp (Nat.lt_floor_add_one q)]⟩
    simpa [TauCeti.polygonalInterpolation_def, S, wF] using
      TauCeti.polygonalInterpolation_eq_of_mem_Icc (fun _ ↦ (1 : ℝ)) hh_pos hk_lt htk
  have hS_le : ∀ t, S t ≤ 1 := fun t ↦ by
    rcases lt_or_ge t a with hta | hat
    · rw [show S t = wF 0 t from Finset.sum_eq_single 0 (fun k _ hk0 ↦ hwF_zero <| by
        have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hk0
        rw [abs_sub_comm]; exact (le_abs_self _).trans' (by nlinarith)) (by simp)]
      exact (hwF_bd 0 t).2
    · rcases lt_or_ge b' t with hbt | htb
      · rw [show S t = wF N t from Finset.sum_eq_single N (fun k hk hkN ↦ hwF_zero <| by
          have : (k : ℝ) + 1 ≤ N := by
            exact_mod_cast Nat.succ_le_of_lt
              (lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkN)
          exact (le_abs_self _).trans' (by nlinarith)) (by simp)]
        exact (hwF_bd N t).2
      · exact (hS_Icc t ⟨hat, htb⟩).le
  obtain ⟨c_net, w_net, b_net, heval₀⟩ :=
    exists_reluNet1D_polygonal a hh_pos N (fun k ↦ ‖g‖ - g (a + (k : ℝ) * h)) (‖g‖ + δ)
  have hU_eq : ∀ t, Real.reluNet1D c_net w_net b_net (‖g‖ + δ) t =
      (1 - S t) * ‖g‖ + (∑ k ∈ Finset.range (N + 1), wF k t * g (a + (k : ℝ) * h)) + δ := fun t ↦ by
    rw [heval₀ t, TauCeti.polygonalInterpolation_def]
    simp only [S, wF, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
  have hwF_uc : ∀ k ∈ Finset.range (N + 1), ∀ t, wF k t * (g t - δ) ≤ wF k t * g (a + (k : ℝ) * h) ∧
      wF k t * g (a + (k : ℝ) * h) ≤ wF k t * (g t + δ) := fun k hk t ↦ by
    rcases eq_or_lt_of_le (hwF_bd k t).1 with hw0 | hw_pos
    · simp [← hw0]
    · have hw1 : 0 < 1 - |t - (a + (k : ℝ) * h)| / h := by
        rcases max_choice 0 (1 - |t - (a + (k : ℝ) * h)| / h) with h0 | h1 <;> linarith
      have hdist_h : |t - (a + (k : ℝ) * h)| < h := (div_lt_one hh_pos).mp (by linarith)
      have hkN : (k : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hx_lo : a ≤ a + (k : ℝ) * h := le_add_of_nonneg_right (by positivity)
      have hx_hi : a + (k : ℝ) * h ≤ b' := by nlinarith
      obtain ⟨hL, hR⟩ := abs_lt.mp (hdist_h.trans (hh_lt.trans_le (min_le_right _ _)))
      have hgd : |g t - g (a + (k : ℝ) * h)| < δ := by
        simpa [Real.dist_eq] using huc t ⟨by linarith, by linarith⟩ _ ⟨by linarith, by linarith⟩
          ((Real.dist_eq _ _).trans_lt (hdist_h.trans (hh_lt.trans_le (min_le_left _ _))))
      exact ⟨mul_le_mul_of_nonneg_left (by linarith [(abs_lt.mp hgd).2]) hw_pos.le,
        mul_le_mul_of_nonneg_left (by linarith [(abs_lt.mp hgd).1]) hw_pos.le⟩
  have hbd_all : ∀ t, |Real.reluNet1D c_net w_net b_net (‖g‖ + δ) t| ≤ ‖g‖ + δ := fun t ↦ by
    rw [hU_eq t]; have h1S : 0 ≤ 1 - S t := sub_nonneg.mpr (hS_le t)
    have hsum_abs : |∑ k ∈ Finset.range (N + 1), wF k t * g (a + (k : ℝ) * h)| ≤ S t * ‖g‖ :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun k _ ↦ by
        rw [abs_mul, abs_of_nonneg (hwF_bd k t).1]
        exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨g.neg_norm_le_apply _, g.apply_le_norm _⟩)
          (hwF_bd k t).1).trans_eq (Finset.sum_mul _ _ _).symm
    exact abs_le.mpr ⟨by nlinarith [neg_le_of_abs_le hsum_abs, norm_nonneg g],
      by nlinarith [le_of_abs_le hsum_abs, norm_nonneg g]⟩
  refine ⟨(N + 1) * 3, c_net, w_net, b_net, ‖g‖ + δ, ‖g‖ + δ, by positivity, hbd_all,
    fun t ↦ ?_, ?_⟩
  · rw [hU_eq t]; have hsum := Finset.sum_le_sum fun k hk ↦ (hwF_uc k hk t).1
    rw [← Finset.sum_mul] at hsum; have h1S : 0 ≤ 1 - S t := sub_nonneg.mpr (hS_le t)
    nlinarith [mul_le_mul_of_nonneg_left (g.apply_le_norm t) h1S]
  · let M_out : ℝ := 2 * ‖g‖ + δ + 1; let ballR : Set ℝ := Metric.closedBall (0 : ℝ) R
    have hM_pos : 0 < M_out := by dsimp [M_out]; have := norm_nonneg g; positivity
    have hnet_int : Integrable (Real.reluNet1D c_net w_net b_net (‖g‖ + δ)) μ := Integrable.of_bound
      (Real.continuous_reluNet1D c_net w_net b_net (‖g‖ + δ)).aestronglyMeasurable (‖g‖ + δ)
      (Eventually.of_forall fun t ↦ (Real.norm_eq_abs _).trans_le (hbd_all t))
    let diff : ℝ → ℝ := fun t ↦ Real.reluNet1D c_net w_net b_net (‖g‖ + δ) t - g t
    have hdiff_int : Integrable diff μ := hnet_int.sub (g.integrable μ)
    have hs_le : ∫ t in ballR, diff t ∂μ ≤ 2 * δ := by
      refine (setIntegral_mono_on hdiff_int.integrableOn (integrableOn_const (C := 2 * δ))
        measurableSet_closedBall fun t ht ↦ ?_).trans ?_
      · rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at ht
        have ht_Icc : t ∈ Set.Icc a b' := ⟨by dsimp [a]; linarith, by dsimp [b']; linarith⟩
        have hsum := Finset.sum_le_sum fun k hk ↦ (hwF_uc k hk t).2
        rw [← Finset.sum_mul] at hsum; change _ ≤ S t * (g t + δ) at hsum
        rw [hS_Icc t ht_Icc, one_mul] at hsum; dsimp [diff]; rw [hU_eq t, hS_Icc t ht_Icc]; linarith
      · rw [setIntegral_const, smul_eq_mul]; exact mul_le_of_le_one_left (by positivity)
          ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
    have hsc_le : ∫ t in ballRᶜ, diff t ∂μ ≤ μ.real ballRᶜ * M_out :=
      (setIntegral_mono_on hdiff_int.integrableOn (integrableOn_const (C := M_out))
        measurableSet_closedBall.compl fun t _ ↦ by
          dsimp [diff, M_out]; linarith [le_of_abs_le (hbd_all t), g.neg_norm_le_apply t]).trans_eq
        (by rw [setIntegral_const, smul_eq_mul])
    have hsplit : ∫ t, diff t ∂μ = (∫ t in ballR, diff t ∂μ) + ∫ t in ballRᶜ, diff t ∂μ :=
      (integral_add_compl (s := ballR) measurableSet_closedBall hdiff_int).symm
    rw [integral_sub hnet_int (g.integrable μ)] at hsplit
    have hmul := mul_lt_mul_of_pos_right hR_meas hM_pos
    have hsimp : η / (4 * M_out) * M_out = η / 4 := by field_simp [hM_pos.ne']
    dsimp [M_out, δ] at hs_le hsc_le hmul hsimp; linarith
/-- Shallow 1D ReLU network `Real.reluNet1D` of width `m` clamped to `[-(m : ℝ), m]` in `ℝ →ᵇ ℝ`. -/
def clampedReLuNetBCF (m : ℕ) (c w b : Fin m → ℝ) (bias : ℝ) : ℝ →ᵇ ℝ :=
  clampToBCF (m : ℝ) (Nat.cast_nonneg m) (Real.reluNet1D c w b bias)
    (Real.continuous_reluNet1D c w b bias)
/-- Pointwise evaluation of `clampedReLuNetBCF`. -/
@[simp, grind =] theorem clampedReLuNetBCF_apply (m : ℕ) (c w b : Fin m → ℝ) (bias : ℝ) (t : ℝ) :
    clampedReLuNetBCF m c w b bias t =
      max (-(m : ℝ)) (min (m : ℝ) (Real.reluNet1D c w b bias t)) := by rfl
/-- Parameter tuple `(((c_j, w_j, b_j), bias_j)_{j < d}, b)` for level-`m` ReLU strategies. -/
abbrev ReLuStrategyParams (d m : ℕ) (ι : Type*) : Type _ :=
  (Fin d → (Fin 3 → Fin m → ℝ) × ℝ) × (ι → ℝ)
/-- Realizes `z : ReLuStrategyParams d m ι` as a semi-static strategy with clamped ReLU legs. -/
def realizeReLuStrategy {d m : ℕ} {ι : Type*} (z : ReLuStrategyParams d m ι) :
    (Fin d → (ℝ →ᵇ ℝ)) × (ι → ℝ) :=
  (fun j ↦ clampedReLuNetBCF m ((z.1 j).1 0) ((z.1 j).1 1) ((z.1 j).1 2) (z.1 j).2, z.2)
/-- Compact `[-m, m]` sup-norm cube in the ReLU strategy parameter space. -/
def reluParamCube (d m : ℕ) (ι : Type*) [Fintype ι] : Set (ReLuStrategyParams d m ι) :=
  Metric.closedBall 0 (m : ℝ)
section PenaltyAndCompactReLU
variable {d : ℕ} {ι : Type*} [Fintype ι]
/-- Under a finite open-positive reference measure `θ` and continuous nonnegative penalty `β₁`
vanishing precisely on `(-∞, 0]`, the expected shortfall penalty vanishes iff superhedging holds. -/
theorem integral_penalty_eq_zero_iff_mem_superhedgingStrategies (θ : Measure (Fin d → ℝ))
    [IsFiniteMeasure θ] [θ.IsOpenPosMeasure] {β₁ : ℝ → ℝ} (hβ_cont : Continuous β₁)
    (hβ_nonneg : ∀ r, 0 ≤ β₁ r) (hβ_zero : ∀ r, β₁ r = 0 ↔ r ≤ 0)
    (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (f : (Fin d → ℝ) →ᵇ ℝ) (ψ : Fin d → (ℝ →ᵇ ℝ)) (b : ι → ℝ) :
    ∫ x, β₁ (f x - strategyPayoff φ ψ b x) ∂θ = 0 ↔ (ψ, b) ∈ superhedgingStrategies φ f := by
  let g : (Fin d → ℝ) → ℝ := fun x ↦ β₁ (f x - strategyPayoff φ ψ b x)
  have hg_cont : Continuous g := hβ_cont.comp (f.continuous.sub (strategyPayoff φ ψ b).continuous)
  have hg_int : Integrable g θ := by
    simpa only [g, sub_apply] using integrable_comp_bcf θ hβ_cont (f - strategyPayoff φ ψ b)
  rw [show (∫ x, β₁ (f x - strategyPayoff φ ψ b x) ∂θ) = ∫ x, g x ∂θ from rfl,
    integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ hβ_nonneg _) hg_int,
    mem_superhedgingStrategies_iff]
  refine ⟨fun hae x ↦ ?_,
    fun hle ↦ Eventually.of_forall fun x ↦ (hβ_zero _).mpr (sub_nonpos.mpr (hle x))⟩
  by_contra hlt; push Not at hlt; exact (isOpen_compl_singleton.preimage hg_cont).measure_ne_zero θ
    ⟨x, fun h0 ↦ by linarith [(hβ_zero _).mp h0]⟩ (ae_iff.mp hae)
/-- Bridge between `penalizedStrategyCost` with `γ * β₁` and `Optimization.penalizedObj`. -/
theorem penalizedStrategyCost_scale_eq_penalizedObj (ν : Fin d → Measure ℝ)
    (θ : Measure (Fin d → ℝ)) (β₁ : ℝ → ℝ) (γ : ℝ) (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (p : ι → ℝ)
    (f : (Fin d → ℝ) →ᵇ ℝ) (ψ : Fin d → (ℝ →ᵇ ℝ)) (b : ι → ℝ) :
    penalizedStrategyCost ν θ (fun r ↦ γ * β₁ r) φ p f ψ b = Optimization.penalizedObj
      (fun sb : (Fin d → (ℝ →ᵇ ℝ)) × (ι → ℝ) ↦ strategyCost ν p sb.1 sb.2)
      (fun sb ↦ ∫ x, β₁ (f x - strategyPayoff φ sb.1 sb.2 x) ∂θ) γ (ψ, b) := by
  rw [penalizedStrategyCost_def, Optimization.penalizedObj_def, integral_const_mul]
/-- Restricted superhedging value over the compact level-`m` ReLU parameter cube. -/
def compactReLuApproxPrice (ν : Fin d → Measure ℝ) (m : ℕ) (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (p : ι → ℝ)
    (f : (Fin d → ℝ) →ᵇ ℝ) : ℝ :=
  sInf ((fun z ↦ strategyCost ν p (realizeReLuStrategy z).1 (realizeReLuStrategy z).2) ''
    {z ∈ reluParamCube d m ι | realizeReLuStrategy z ∈ superhedgingStrategies φ f})
/-- Definitional equation for `compactReLuApproxPrice`. -/
theorem compactReLuApproxPrice_def (ν : Fin d → Measure ℝ) (m : ℕ) (φ : ι → (Fin d → ℝ) →ᵇ ℝ)
    (p : ι → ℝ) (f : (Fin d → ℝ) →ᵇ ℝ) : compactReLuApproxPrice ν m φ p f =
      sInf ((fun z ↦ strategyCost ν p (realizeReLuStrategy z).1 (realizeReLuStrategy z).2) ''
        {z ∈ reluParamCube d m ι | realizeReLuStrategy z ∈ superhedgingStrategies φ f}) := by rfl
/-- Exterior-penalized superhedging value over `reluParamCube d m ι` with `γ * Real.relu`. -/
def compactReLuPenalizedPrice (ν : Fin d → Measure ℝ) (θ : Measure (Fin d → ℝ)) (γ : ℝ) (m : ℕ)
    (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (p : ι → ℝ) (f : (Fin d → ℝ) →ᵇ ℝ) : ℝ :=
  sInf ((fun z ↦ penalizedStrategyCost ν θ (fun r ↦ γ * Real.relu r) φ p f
    (realizeReLuStrategy z).1 (realizeReLuStrategy z).2) '' reluParamCube d m ι)
/-- Definitional equation for `compactReLuPenalizedPrice`. -/
theorem compactReLuPenalizedPrice_def (ν : Fin d → Measure ℝ) (θ : Measure (Fin d → ℝ)) (γ : ℝ)
    (m : ℕ) (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (p : ι → ℝ) (f : (Fin d → ℝ) →ᵇ ℝ) :
    compactReLuPenalizedPrice ν θ γ m φ p f =
      sInf ((fun z ↦ penalizedStrategyCost ν θ (fun r ↦ γ * Real.relu r) φ p f
        (realizeReLuStrategy z).1 (realizeReLuStrategy z).2) '' reluParamCube d m ι) := by rfl
private def padFin {k : ℕ} (m : ℕ) (v : Fin k → ℝ) : Fin m → ℝ :=
  fun r ↦ if hr : r.val < k then v ⟨r.val, hr⟩ else 0
private lemma reluNet1D_padFin {k m : ℕ} (hk : k ≤ m) (c w b : Fin k → ℝ) (bias t : ℝ) :
    Real.reluNet1D (padFin m c) (padFin m w) (padFin m b) bias t =
      Real.reluNet1D c w b bias t := by
  simp only [Real.reluNet1D_def]; congr 1
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hk))), Finset.sum_map]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp [padFin]; simp only [i.isLt, ↓reduceIte]
  · intro r _ hr; simp [padFin, show ¬ r.val < k from fun hlt ↦
      hr (Finset.mem_map.mpr ⟨⟨r.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)]
private lemma norm_padFin_le {k m : ℕ} (v : Fin k → ℝ) : ‖padFin m v‖ ≤ ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun r ↦ if hr : r.val < k
    then by simpa [padFin, hr] using norm_le_pi_norm v ⟨r.val, hr⟩
    else by simp [padFin, hr, norm_nonneg v]
private lemma exists_compact_relu_witness (ν : Fin d → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    {η : ℝ} (hη : 0 < η) (ψ : Fin d → (ℝ →ᵇ ℝ)) (b : ι → ℝ) :
    ∃ N₀ : ℕ, ∀ m ≥ N₀, ∃ z ∈ reluParamCube d m ι, z.2 = b ∧
      (∀ j, (realizeReLuStrategy z).1 j ∈ reluHypothesisClass m) ∧
      (∀ j t, ψ j t ≤ (realizeReLuStrategy z).1 j t) ∧
      ∀ j, ∫ t, (realizeReLuStrategy z).1 j t ∂(ν j) < (∫ t, ψ j t ∂(ν j)) + η := by
  choose k c w b_net bias M _ hbd hdom hint using fun j ↦ exists_dominating_reluNet1D (ψ j) (ν j) hη
  let W : ∀ j, Fin 3 → Fin (k j) → ℝ := fun j r ↦ match r with | 0 => c j | 1 => w j | _ => b_net j
  let B : ℝ := ‖b‖ + ‖M‖ + ‖bias‖ + ‖fun j ↦ ‖W j‖‖
  refine ⟨max (Nat.ceil B) (Finset.univ.sup k), fun m hm ↦ ?_⟩
  have hBm : B ≤ (m : ℝ) := (Nat.le_ceil B).trans (Nat.cast_le.mpr ((le_max_left _ _).trans hm))
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hnn : 0 ≤ ‖b‖ ∧ 0 ≤ ‖M‖ ∧ 0 ≤ ‖bias‖ ∧ 0 ≤ ‖fun j ↦ ‖W j‖‖ :=
    ⟨norm_nonneg _, norm_nonneg _, norm_nonneg _, norm_nonneg _⟩
  let z : ReLuStrategyParams d m ι := (fun j ↦ (fun r ↦ padFin m (W j r), bias j), b)
  have hkj : ∀ j, k j ≤ m :=
    fun j ↦ (Finset.le_sup (Finset.mem_univ j)).trans ((le_max_right _ _).trans hm)
  have hψ_eq : ∀ j t, (realizeReLuStrategy z).1 j t =
      Real.reluNet1D (c j) (w j) (b_net j) (bias j) t := fun j t ↦ by
    simp only [z, W, realizeReLuStrategy, clampedReLuNetBCF_apply, reluNet1D_padFin (hkj j)]
    have hMj : M j ≤ (m : ℝ) := (le_abs_self _).trans <| (Real.norm_eq_abs _).symm.trans_le <|
      (norm_le_pi_norm M j).trans (by dsimp [B] at hBm; linarith)
    rw [min_eq_right (abs_le.mp ((hbd j t).trans hMj)).2,
      max_eq_right (abs_le.mp ((hbd j t).trans hMj)).1]
  have hz_mem : z ∈ reluParamCube d m ι := by
    rw [reluParamCube, mem_closedBall_zero_iff, norm_prod_le_iff]
    refine ⟨(pi_norm_le_iff_of_nonneg hm0).mpr fun j ↦ norm_prod_le_iff.mpr
        ⟨(pi_norm_le_iff_of_nonneg hm0).mpr fun r ↦ (norm_padFin_le _).trans <|
          (norm_le_pi_norm (W j) r).trans <| (le_abs_self _).trans <|
            (Real.norm_eq_abs _).symm.trans_le <|
              (norm_le_pi_norm (fun j' ↦ ‖W j'‖) j).trans (by dsimp [B] at hBm; linarith),
         (norm_le_pi_norm bias j).trans (by dsimp [B] at hBm; linarith)⟩,
      by dsimp [z, B] at hBm ⊢; linarith⟩
  exact ⟨z, hz_mem, rfl, fun j ↦ ⟨k j, hkj j, c j, w j, b_net j, bias j, hψ_eq j⟩,
    fun j t ↦ (hψ_eq j t).symm ▸ hdom j t, fun j ↦ by simp_rw [hψ_eq j]; exact hint j⟩
/-- Unconditional universal-approximation convergence for 1-hidden-layer 1D ReLU networks:
`approxSuperhedgingPrice ν (reluHypothesisClass m) φ p f → superhedgingPrice ν φ p f`. -/
theorem tendsto_approxSuperhedgingPrice_reluHypothesisClass (hd : 0 < d)
    {ν : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)] {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ}
    (hNA : ¬ ExistsUniformStrongArbitrage ν φ p) (f : (Fin d → ℝ) →ᵇ ℝ) :
    Tendsto (fun m ↦ approxSuperhedgingPrice ν (reluHypothesisClass m) φ p f) atTop
      (𝓝 (superhedgingPrice ν φ p f)) := by
  simp_rw [approxSuperhedgingPrice_def]
  refine tendsto_sInf_strategyCost hd hNA f (fun m sb ↦ ∀ j, sb.1 j ∈ reluHypothesisClass m)
    fun {η} hη ψ b ↦ ?_
  obtain ⟨N₀, hN₀⟩ := exists_compact_relu_witness ν hη ψ b; refine ⟨N₀, fun m hm ↦ ?_⟩
  obtain ⟨z, _, _, hrelu, hle, hint⟩ := hN₀ m hm; exact ⟨_, hrelu, hle, hint⟩
/-- Width and box-radius growth convergence: `compactReLuApproxPrice ν m φ p f` converges to
`superhedgingPrice ν φ p f` as `m → ∞`. -/
theorem tendsto_compactReLuApproxPrice_atTop (hd : 0 < d)
    {ν : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)] {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ}
    (hNA : ¬ ExistsUniformStrongArbitrage ν φ p) (f : (Fin d → ℝ) →ᵇ ℝ) :
    Tendsto (fun m ↦ compactReLuApproxPrice ν m φ p f) atTop (𝓝 (superhedgingPrice ν φ p f)) := by
  have heq : ∀ m, compactReLuApproxPrice ν m φ p f = sInf ((fun sb ↦ strategyCost ν p sb.1 sb.2) ''
      {sb ∈ superhedgingStrategies φ f | sb ∈ realizeReLuStrategy '' reluParamCube d m ι}) := by
    intro m; rw [compactReLuApproxPrice_def, ← Set.image_image]; congr 1; ext sb; aesop
  simp_rw [heq]; refine tendsto_sInf_strategyCost hd hNA f
    (fun m sb ↦ sb ∈ realizeReLuStrategy '' reluParamCube d m ι) fun {η} hη ψ b ↦ ?_
  obtain ⟨N₀, hN₀⟩ := exists_compact_relu_witness ν hη ψ b; refine ⟨N₀, fun m hm ↦ ?_⟩
  obtain ⟨z, hz_mem, hzb, _, hle, hint⟩ := hN₀ m hm
  exact ⟨(realizeReLuStrategy z).1, ⟨z, hz_mem, Prod.ext rfl hzb⟩, hle, hint⟩
private def objParam {m : ℕ} (ν : Fin d → Measure ℝ) (p : ι → ℝ) (z : ReLuStrategyParams d m ι) :
    ℝ := strategyCost ν p (realizeReLuStrategy z).1 (realizeReLuStrategy z).2
private def penParam {m : ℕ} (θ : Measure (Fin d → ℝ)) (φ : ι → (Fin d → ℝ) →ᵇ ℝ)
    (f : (Fin d → ℝ) →ᵇ ℝ) (z : ReLuStrategyParams d m ι) : ℝ :=
  ∫ x, Real.relu (f x - strategyPayoff φ (realizeReLuStrategy z).1 (realizeReLuStrategy z).2 x) ∂θ
private lemma abs_clampedReLuNetBCF_le (m : ℕ) (c w b : Fin m → ℝ) (bias t : ℝ) :
    |clampedReLuNetBCF m c w b bias t| ≤ m := by
  rw [clampedReLuNetBCF_apply]; have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
private lemma continuous_objParam {m : ℕ} (ν : Fin d → Measure ℝ)
    [∀ j, IsProbabilityMeasure (ν j)] (p : ι → ℝ) : Continuous (objParam (m := m) ν p) := by
  change Continuous fun z : ReLuStrategyParams d m ι ↦
    strategyCost ν p (realizeReLuStrategy z).1 (realizeReLuStrategy z).2
  simp only [strategyCost_def, realizeReLuStrategy]
  have hterm : ∀ j : Fin d, Continuous (fun z : ReLuStrategyParams d m ι ↦
      ∫ t, clampedReLuNetBCF m ((z.1 j).1 0) ((z.1 j).1 1) ((z.1 j).1 2) (z.1 j).2 t ∂(ν j)) :=
    fun j ↦ MeasureTheory.continuous_of_dominated
      (fun z ↦ (clampedReLuNetBCF m ((z.1 j).1 0) ((z.1 j).1 1) ((z.1 j).1 2)
        (z.1 j).2).continuous.aestronglyMeasurable)
      (fun _ ↦ Eventually.of_forall fun t ↦
        (Real.norm_eq_abs _).trans_le (abs_clampedReLuNetBCF_le m _ _ _ _ t))
      (integrable_const (m : ℝ)) (Eventually.of_forall fun t ↦ by
        simp only [clampedReLuNetBCF_apply, Real.reluNet1D_def]; fun_prop)
  fun_prop
private lemma continuousOn_penParam {m : ℕ} (θ : Measure (Fin d → ℝ)) [IsFiniteMeasure θ]
    (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (f : (Fin d → ℝ) →ᵇ ℝ) :
    ContinuousOn (penParam (m := m) θ φ f) (reluParamCube d m ι) := by
  let B : ℝ := ‖f‖ + (d : ℝ) * (m : ℝ) + ∑ i : ι, (m : ℝ) * ‖φ i‖
  refine MeasureTheory.continuousOn_of_dominated
    (fun z _ ↦ (Real.continuous_relu.comp (f.continuous.sub (strategyPayoff φ
      (realizeReLuStrategy z).1 (realizeReLuStrategy z).2).continuous)).aestronglyMeasurable)
    (fun z hz ↦ Eventually.of_forall fun x ↦ ?_) (integrable_const B)
    (Eventually.of_forall fun x ↦ Continuous.continuousOn <| by
      simp only [strategyPayoff_apply, realizeReLuStrategy, clampedReLuNetBCF_apply,
        Real.reluNet1D_def]; fun_prop)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.relu_nonneg _)]
  refine (Real.relu_le_abs _).trans ?_; rw [strategyPayoff_apply]
  have hsum1 : |∑ j : Fin d, (realizeReLuStrategy z).1 j (x j)| ≤ (d : ℝ) * (m : ℝ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun _ _ ↦ abs_clampedReLuNetBCF_le m _ _ _ _ _).trans_eq <| by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum2 : |∑ i : ι, (realizeReLuStrategy z).2 i * φ i x| ≤ ∑ i : ι, (m : ℝ) * ‖φ i‖ :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦ by
      rw [abs_mul]
      exact mul_le_mul ((Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm z.2 i).trans
        ((norm_snd_le z).trans (mem_closedBall_zero_iff.mp hz))))
        (abs_le.mpr ⟨(φ i).neg_norm_le_apply x, (φ i).apply_le_norm x⟩)
        (abs_nonneg _) (Nat.cast_nonneg m)
  have h1 := abs_sub (f x) ((∑ j : Fin d, (realizeReLuStrategy z).1 j (x j)) +
    ∑ i : ι, (realizeReLuStrategy z).2 i * φ i x)
  have h2 := abs_add_le (∑ j : Fin d, (realizeReLuStrategy z).1 j (x j))
    (∑ i : ι, (realizeReLuStrategy z).2 i * φ i x)
  dsimp [B]; linarith [abs_le.mpr ⟨f.neg_norm_le_apply x, f.apply_le_norm x⟩]
private lemma sInf_image_eq_of_isMinOn {X : Type*} {A : Set X} {g : X → ℝ} {z : X} (hz : z ∈ A)
    (hmin : IsMinOn g A z) : sInf (g '' A) = g z := by
  have hlb : g z ∈ lowerBounds (g '' A) := by rintro _ ⟨w, hw, rfl⟩; exact hmin hw
  exact le_antisymm (csInf_le ⟨g z, hlb⟩ ⟨z, hz, rfl⟩) (le_csInf ⟨g z, z, hz, rfl⟩ hlb)
private lemma relu_eq_zero_iff (r : ℝ) : Real.relu r = 0 ↔ r ≤ 0 := by
  rw [Real.relu_def]
  exact ⟨fun h ↦ by contrapose! h; exact (lt_max_of_lt_right h).ne', max_eq_left⟩
private lemma feasible_reluParamCube_nonempty {m : ℕ} (hd : 0 < d) (θ : Measure (Fin d → ℝ))
    [IsFiniteMeasure θ] [θ.IsOpenPosMeasure] (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (f : (Fin d → ℝ) →ᵇ ℝ)
    (hm : Nat.ceil ‖f‖ ≤ m) :
    (Optimization.penaltyFeasibleSet (reluParamCube d m ι) (penParam θ φ f)).Nonempty := by
  classical
  have hfm : ‖f‖ ≤ (m : ℝ) := (Nat.le_ceil ‖f‖).trans (Nat.cast_le.mpr hm)
  have hf0 : 0 ≤ ‖f‖ := norm_nonneg f; have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  let z₀ : ReLuStrategyParams d m ι := (fun j ↦ if j = ⟨0, hd⟩ then (0, ‖f‖) else 0, 0)
  have hz₀_mem : z₀ ∈ reluParamCube d m ι := by
    rw [reluParamCube, mem_closedBall_zero_iff, norm_prod_le_iff]
    refine ⟨(pi_norm_le_iff_of_nonneg hm0).mpr fun j ↦ ?_, by simp [z₀, hm0]⟩; dsimp [z₀]; split_ifs
    · exact norm_prod_le_iff.mpr ⟨by rw [norm_zero]; exact hm0,
        by simpa [Real.norm_eq_abs, abs_of_nonneg hf0] using hfm⟩
    · rw [norm_zero]; exact hm0
  have hsuper : realizeReLuStrategy z₀ ∈ superhedgingStrategies φ f := fun x ↦ by
    change f x ≤ strategyPayoff φ (realizeReLuStrategy z₀).1 0 x
    simp only [strategyPayoff_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    have hval : ∀ j, (realizeReLuStrategy z₀).1 j (x j) = if j = ⟨0, hd⟩ then ‖f‖ else 0 := by
      intro j; dsimp [realizeReLuStrategy, z₀]; split_ifs <;>
        simp [clampedReLuNetBCF_apply, Real.reluNet1D_def, hfm, hm0,
          show -(m : ℝ) ≤ ‖f‖ by linarith]
    simp_rw [hval]; simp [f.apply_le_norm x]
  exact ⟨z₀, hz₀_mem, (integral_penalty_eq_zero_iff_mem_superhedgingStrategies θ
    Real.continuous_relu Real.relu_nonneg relu_eq_zero_iff φ f _ _).mpr hsuper⟩
/-- Fixed-width exterior-penalty convergence: for `m ≥ ⌈‖f‖⌉₊`, open-positive `θ`, and strictly
increasing `γ k → ∞`, `compactReLuPenalizedPrice` converges to `compactReLuApproxPrice`. -/
theorem tendsto_compactReLuPenalizedPrice_atTop_penalty {m : ℕ} (hd : 0 < d)
    (ν : Fin d → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)] (θ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure θ] [θ.IsOpenPosMeasure] (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (p : ι → ℝ)
    (f : (Fin d → ℝ) →ᵇ ℝ) (hm : Nat.ceil ‖f‖ ≤ m) {γ : ℕ → ℝ} (hγ_mono : StrictMono γ)
    (hγ_pos : ∀ k, 0 < γ k) (hγ_top : Tendsto γ atTop atTop) :
    Tendsto (fun k ↦ compactReLuPenalizedPrice ν θ (γ k) m φ p f) atTop
      (𝓝 (compactReLuApproxPrice ν m φ p f)) := by
  have hS_comp : IsCompact (reluParamCube d m ι) := isCompact_closedBall 0 (m : ℝ)
  obtain ⟨z_bar, hzbar_mem, hzbar_min⟩ :=
    Optimization.exists_isMinOn_penaltyFeasibleSet_of_isCompact hS_comp
      (feasible_reluParamCube_nonempty hd θ φ f hm) (continuous_objParam ν p).continuousOn
      (continuousOn_penParam θ φ f)
  have hfeq : Optimization.penaltyFeasibleSet (reluParamCube d m ι) (penParam θ φ f) =
      {z ∈ reluParamCube d m ι | realizeReLuStrategy z ∈ superhedgingStrategies φ f} := by
    ext z; simp only [Optimization.mem_penaltyFeasibleSet_iff, Set.mem_ofPred_eq, penParam,
      integral_penalty_eq_zero_iff_mem_superhedgingStrategies θ Real.continuous_relu
        Real.relu_nonneg relu_eq_zero_iff φ f]
  have happrox_eq : compactReLuApproxPrice ν m φ p f = objParam ν p z_bar := by
    rw [compactReLuApproxPrice_def, ← hfeq]; exact sInf_image_eq_of_isMinOn hzbar_mem hzbar_min
  choose z hz_mem hz_min using fun k : ℕ ↦ Optimization.exists_isMinOn_penalizedObj_of_isCompact
    (γ k) hS_comp ⟨0, Metric.mem_closedBall_self (Nat.cast_nonneg m)⟩
    (continuous_objParam ν p).continuousOn (continuousOn_penParam θ φ f)
  have hpen_eq : ∀ k, compactReLuPenalizedPrice ν θ (γ k) m φ p f =
      Optimization.penalizedObj (objParam ν p) (penParam θ φ f) (γ k) (z k) := fun k ↦ by
    rw [compactReLuPenalizedPrice_def]
    simp_rw [penalizedStrategyCost_scale_eq_penalizedObj ν θ Real.relu (γ k) φ p f]
    exact sInf_image_eq_of_isMinOn (hz_mem k) (hz_min k)
  simp_rw [hpen_eq, happrox_eq]
  exact (Optimization.tendsto_obj_and_penalizedObj_of_strictMono_tendsto_atTop hS_comp
    hS_comp.isClosed (continuous_objParam ν p).continuousOn (continuousOn_penParam θ φ f)
    (fun _ _ ↦ integral_nonneg fun _ ↦ Real.relu_nonneg _) hz_mem hγ_mono hγ_pos hγ_top hz_min
    hzbar_mem hzbar_min).2
/-- Joint diagonal convergence as `m, γ_m → ∞`: under absence of uniform strong arbitrage and
open-positive `θ`, there exists a strictly increasing positive schedule `γ → ∞` along which
`compactReLuPenalizedPrice ν θ (γ m) m φ p f` converges to `superhedgingPrice ν φ p f`. -/
theorem exists_schedule_tendsto_compactReLuPenalizedPrice (hd : 0 < d)
    {ν : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)] (θ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure θ] [θ.IsOpenPosMeasure] {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p : ι → ℝ}
    (hNA : ¬ ExistsUniformStrongArbitrage ν φ p) (f : (Fin d → ℝ) →ᵇ ℝ) :
    ∃ γ : ℕ → ℝ, StrictMono γ ∧ (∀ m, 0 < γ m) ∧ Tendsto γ atTop atTop ∧
      Tendsto (fun m ↦ compactReLuPenalizedPrice ν θ (γ m) m φ p f) atTop
        (𝓝 (superhedgingPrice ν φ p f)) := by
  have hsched : StrictMono (fun k : ℕ ↦ ((k : ℝ) + 1)) :=
    fun _ _ h ↦ by linarith [Nat.cast_lt (α := ℝ).mpr h]
  have htop : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hthresh : ∀ m : ℕ, ∃ K : ℕ, Nat.ceil ‖f‖ ≤ m → ∀ k ≥ K,
      dist (compactReLuPenalizedPrice ν θ ((k : ℝ) + 1) m φ p f)
        (compactReLuApproxPrice ν m φ p f) < 1 / (m + 1 : ℝ) := fun m ↦
    if hm : Nat.ceil ‖f‖ ≤ m then
      let ⟨K, hK⟩ := Metric.tendsto_atTop.mp (tendsto_compactReLuPenalizedPrice_atTop_penalty hd ν θ
        φ p f hm hsched (fun _ ↦ by positivity) htop) (1 / (m + 1 : ℝ)) (by positivity)
      ⟨K, fun _ ↦ hK⟩
    else ⟨0, fun h ↦ absurd h hm⟩
  choose K hK using hthresh
  let idx : ℕ → ℕ := fun n ↦ Nat.rec (K 0) (fun m prev ↦ max (prev + 1) (K (m + 1))) n
  have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun _ ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hidx_ge_K : ∀ n, K n ≤ idx n := fun n ↦ by cases n <;> [exact le_rfl; exact le_max_right _ _]
  let γ : ℕ → ℝ := fun m ↦ Nat.cast (idx m) + 1
  refine ⟨γ, fun _ _ hab ↦ by dsimp [γ]; linarith [Nat.cast_lt (α := ℝ).mpr (hidx_mono hab)],
    fun m ↦ by dsimp [γ]; linarith [Nat.cast_nonneg (α := ℝ) (idx m)],
    htop.comp hidx_mono.tendsto_atTop, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp (tendsto_compactReLuApproxPrice_atTop hd hNA f)
    (ε / 2) (half_pos hε)
  refine ⟨max (max M₁ (Nat.ceil (2 / ε))) (Nat.ceil ‖f‖), fun m hm ↦ ?_⟩
  have hm1 : M₁ ≤ m := ((le_max_left _ _).trans (le_max_left _ _)).trans hm
  have hm2 : Nat.ceil (2 / ε) ≤ m := ((le_max_right _ _).trans (le_max_left _ _)).trans hm
  have hinv_lt : 1 / (m + 1 : ℝ) < ε / 2 := (div_lt_iff₀ (by positivity)).mpr <| by
    linarith [(div_le_iff₀' hε).mp ((Nat.le_ceil (2 / ε)).trans (Nat.cast_le.mpr hm2))]
  exact (dist_triangle _ (compactReLuApproxPrice ν m φ p f) _).trans_lt
    (by linarith [hK m ((le_max_right _ _).trans hm) (idx m) (hidx_ge_K m), hM₁ m hm1])
end PenaltyAndCompactReLU
end Papers.arxiv_2404_02343
end
