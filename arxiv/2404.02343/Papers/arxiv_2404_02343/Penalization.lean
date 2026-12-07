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

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.Analysis.Approximation.BarronRidge
public import PaperLib.Optimization.NonlinearProgramming.ExteriorPenalty
public import Papers.arxiv_2404_02343.Market
public import TauCeti.Geometry.Neuromanifold.MLP.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Neural-Network Penalization Scheme and Universal-Approximation Convergence

Formalizes neural-network hypothesis spaces, exterior-penalized superhedging objectives,
unconditional one-dimensional ReLU universal-approximation convergence, compactly parameterized
exterior-penalty convergence (including Table 1's 4-hidden-layer width-64 ReLU MLP), joint
`(m, γ) → (+∞, +∞)` product-filter convergence under quadratic penalization with `L²(θ)`-dominated
consistent measures, and a divergence counterexample for fixed-`γ` linear ReLU penalization under
standard Lean axioms.

## Main declarations

* `approxSuperhedgingStrategies`, `approxSuperhedgingPrice`, `penalizedStrategyCost`, and
  `penalizedSuperhedgingPrice` (with `EReal` counterparts); `clampedMlpBCF`,
  `boundedMlpHypothesisClass`, `experimentReLuMlpSpec`, `reluHypothesisClass`,
  `compactParamApproxPrice`, `compactParamPenalizedPrice`, `ExperimentMlpStrategyParams`, and
  `realizeExperimentMlpStrategy`.
* `tendsto_approxSuperhedgingPrice_of_dense`, `tendsto_approxSuperhedgingPrice_reluHypothesisClass`,
  `integral_penalty_eq_zero_iff_mem_superhedgingStrategies`,
  `penalizedStrategyCost_scale_eq_penalizedObj`, `tendsto_compactReLuPenalizedPrice_atTop_penalty`,
  `tendsto_compactReLuApproxPrice_atTop`, `exists_schedule_tendsto_compactReLuPenalizedPrice`,
  `tendsto_compactParamPenalizedPrice_atTop_penalty`, and
  `tendsto_compactExperimentMlpPenalizedPrice_atTop_penalty`.
* `tendsto_penalizedSuperhedgingPrice_prod_atTop`, `bddBelow_penalizedStrategyCost_sq`,
  `tendsto_penalizedSuperhedgingPrice_sq_prod_atTop`,
  `compactReLuPenalizedPrice_unbounded_below_linear_fixed_gamma`, and
  `tendsto_compactReLuPenalizedPrice_atBot_of_fixed_gamma`.

## Source correspondence

Formalizes Section 4 (lines 817–852, `\Phi^m(f)`, `\Phi^m_{\theta,\gamma}(f)`,
`\Phi^m_{\theta,\gamma}(f) \to \Phi(f)`) and Table 1 (lines 864–882) in Section 5 of
`main.tex` (`arXiv:2404.02343v1`).

## Formalization Notes

For fixed `γ > 0`, the linear ReLU penalized problem over `reluParamCube` diverges to `-∞` as
`m → ∞` (see `tendsto_compactReLuPenalizedPrice_atBot_of_fixed_gamma`), so unconstrained product
convergence `(m, γ) → (+∞, +∞)` requires either a coupled schedule `(m, γ_m)`, compact parameter
balls at fixed width (`tendsto_compactParamPenalizedPrice_atTop_penalty`), or a superlinear
penalty such as `γ * (max r 0)^2` with `L²(θ)`-approximated dual measures
(`tendsto_penalizedSuperhedgingPrice_sq_prod_atTop`).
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

section CompactParamPenalization

variable {d : ℕ} {ι P : Type*} [Fintype ι]

/-- Restricted superhedging value over a parameterized subset `S : Set P` via `realize`. -/
def compactParamApproxPrice (ν : Fin d → Measure ℝ) (S : Set P)
    (realize : P → (Fin d → (ℝ →ᵇ ℝ)) × (ι → ℝ)) (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (p : ι → ℝ)
    (f : (Fin d → ℝ) →ᵇ ℝ) : ℝ :=
  sInf ((fun z ↦ strategyCost ν p (realize z).1 (realize z).2) ''
    {z ∈ S | realize z ∈ superhedgingStrategies φ f})

/-- Definitional equation for `compactParamApproxPrice`. -/
theorem compactParamApproxPrice_def (ν : Fin d → Measure ℝ) (S : Set P)
    (realize : P → (Fin d → (ℝ →ᵇ ℝ)) × (ι → ℝ)) (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (p : ι → ℝ)
    (f : (Fin d → ℝ) →ᵇ ℝ) : compactParamApproxPrice ν S realize φ p f =
      sInf ((fun z ↦ strategyCost ν p (realize z).1 (realize z).2) ''
        {z ∈ S | realize z ∈ superhedgingStrategies φ f}) := by rfl

/-- Exterior-penalized superhedging value over a parameterized subset `S : Set P` with penalty
`γ * β₁`. -/
def compactParamPenalizedPrice (ν : Fin d → Measure ℝ) (θ : Measure (Fin d → ℝ)) (β₁ : ℝ → ℝ)
    (γ : ℝ) (S : Set P) (realize : P → (Fin d → (ℝ →ᵇ ℝ)) × (ι → ℝ))
    (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (p : ι → ℝ) (f : (Fin d → ℝ) →ᵇ ℝ) : ℝ :=
  sInf ((fun z ↦ penalizedStrategyCost ν θ (fun r ↦ γ * β₁ r) φ p f
    (realize z).1 (realize z).2) '' S)

/-- Definitional equation for `compactParamPenalizedPrice`. -/
theorem compactParamPenalizedPrice_def (ν : Fin d → Measure ℝ) (θ : Measure (Fin d → ℝ))
    (β₁ : ℝ → ℝ) (γ : ℝ) (S : Set P) (realize : P → (Fin d → (ℝ →ᵇ ℝ)) × (ι → ℝ))
    (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (p : ι → ℝ) (f : (Fin d → ℝ) →ᵇ ℝ) :
    compactParamPenalizedPrice ν θ β₁ γ S realize φ p f =
      sInf ((fun z ↦ penalizedStrategyCost ν θ (fun r ↦ γ * β₁ r) φ p f
        (realize z).1 (realize z).2) '' S) := by rfl

private lemma continuousOn_sum_finset {X κ : Type*} [TopologicalSpace X] {S : Set X}
    (s : Finset κ) {g : κ → X → ℝ} (hg : ∀ i ∈ s, ContinuousOn (g i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, g i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

private lemma continuousOn_compactParamObj [TopologicalSpace P] [FirstCountableTopology P]
    (ν : Fin d → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)] {S : Set P}
    {realize : P → (Fin d → (ℝ →ᵇ ℝ)) × (ι → ℝ)} (p : ι → ℝ)
    (hcont₁ : ∀ j t, ContinuousOn (fun z ↦ (realize z).1 j t) S)
    (hcont₂ : ∀ i, ContinuousOn (fun z ↦ (realize z).2 i) S)
    (hbd : ∃ M : ℝ, ∀ z ∈ S, ∀ j t, |(realize z).1 j t| ≤ M) :
    ContinuousOn (fun z ↦ strategyCost ν p (realize z).1 (realize z).2) S := by
  obtain ⟨M, hM⟩ := hbd
  simp_rw [strategyCost_def]
  have hterm : ∀ j : Fin d, ContinuousOn (fun z ↦ ∫ t, (realize z).1 j t ∂(ν j)) S := fun j ↦
    MeasureTheory.continuousOn_of_dominated
      (fun z _ ↦ ((realize z).1 j).continuous.aestronglyMeasurable)
      (fun z hz ↦ Eventually.of_forall fun t ↦ (Real.norm_eq_abs _).trans_le (hM z hz j t))
      (integrable_const M) (Eventually.of_forall fun t ↦ hcont₁ j t)
  exact (continuousOn_sum_finset Finset.univ fun j _ ↦ hterm j).add
    (continuousOn_sum_finset Finset.univ fun i _ ↦ (hcont₂ i).mul continuousOn_const)

private lemma continuousOn_compactParamPen [TopologicalSpace P] [FirstCountableTopology P]
    (θ : Measure (Fin d → ℝ)) [IsFiniteMeasure θ] {β₁ : ℝ → ℝ} (hβ_cont : Continuous β₁)
    {S : Set P} (hS : IsCompact S) (hSne : S.Nonempty)
    {realize : P → (Fin d → (ℝ →ᵇ ℝ)) × (ι → ℝ)}
    (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (f : (Fin d → ℝ) →ᵇ ℝ)
    (hcont₁ : ∀ j t, ContinuousOn (fun z ↦ (realize z).1 j t) S)
    (hcont₂ : ∀ i, ContinuousOn (fun z ↦ (realize z).2 i) S)
    (hbd : ∃ M : ℝ, ∀ z ∈ S, ∀ j t, |(realize z).1 j t| ≤ M) :
    ContinuousOn
      (fun z ↦ ∫ x, β₁ (f x - strategyPayoff φ (realize z).1 (realize z).2 x) ∂θ) S := by
  obtain ⟨M, hM⟩ := hbd
  have hM2 : ∀ i : ι, ∃ B : ℝ, ∀ z ∈ S, |(realize z).2 i| ≤ B := fun i ↦ by
    obtain ⟨z_max, _, hmax⟩ := hS.exists_isMaxOn hSne (hcont₂ i).abs
    exact ⟨|(realize z_max).2 i|, fun z hz ↦ hmax hz⟩
  choose M2 hM2 using hM2
  let R₀ : ℝ := ‖f‖ + (d : ℝ) * max M 0 + ∑ i : ι, M2 i * ‖φ i‖
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hβ_cont.continuousOn : ContinuousOn β₁ (Set.Icc (-R₀) R₀))
  refine MeasureTheory.continuousOn_of_dominated
    (fun z _ ↦ (hβ_cont.comp (f.continuous.sub
      (strategyPayoff φ (realize z).1 (realize z).2).continuous)).aestronglyMeasurable)
    (fun z hz ↦ Eventually.of_forall fun x ↦ ?_) (integrable_const C)
    (Eventually.of_forall fun x ↦ ?_)
  · have h1 : |∑ j : Fin d, (realize z).1 j (x j)| ≤ (d : ℝ) * max M 0 :=
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun j _ ↦ (hM z hz j (x j)).trans (le_max_left M 0)).trans_eq <| by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 : |∑ i : ι, (realize z).2 i * φ i x| ≤ ∑ i : ι, M2 i * ‖φ i‖ :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (hM2 i z hz) (abs_le.mpr ⟨(φ i).neg_norm_le_apply x,
          (φ i).apply_le_norm x⟩) (abs_nonneg _) ((abs_nonneg _).trans (hM2 i z hz))
    have h3 := abs_sub (f x) (strategyPayoff φ (realize z).1 (realize z).2 x)
    have h4 := abs_add_le (∑ j : Fin d, (realize z).1 j (x j)) (∑ i : ι, (realize z).2 i * φ i x)
    rw [strategyPayoff_apply] at h3
    have hf := abs_le.mpr ⟨f.neg_norm_le_apply x, f.apply_le_norm x⟩
    have habs : |f x - strategyPayoff φ (realize z).1 (realize z).2 x| ≤ R₀ := by
      dsimp [R₀]; rw [strategyPayoff_apply]; linarith
    exact hC _ (abs_le.mp habs)
  · simp_rw [strategyPayoff_apply]
    exact hβ_cont.comp_continuousOn (continuousOn_const.sub <|
      (continuousOn_sum_finset Finset.univ fun j _ ↦ hcont₁ j (x j)).add
        (continuousOn_sum_finset Finset.univ fun i _ ↦ (hcont₂ i).mul continuousOn_const))

/-- General exterior-penalty convergence on a compact parameter set `S : Set P` with continuous
pointwise realization and uniform boundedness on `S`. -/
theorem tendsto_compactParamPenalizedPrice_atTop_penalty [TopologicalSpace P] [T2Space P]
    [FirstCountableTopology P] (ν : Fin d → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (θ : Measure (Fin d → ℝ)) [IsFiniteMeasure θ] [θ.IsOpenPosMeasure] {β₁ : ℝ → ℝ}
    (hβ_cont : Continuous β₁) (hβ_nonneg : ∀ r, 0 ≤ β₁ r) (hβ_zero : ∀ r, β₁ r = 0 ↔ r ≤ 0)
    {S : Set P} (hS : IsCompact S) (realize : P → (Fin d → (ℝ →ᵇ ℝ)) × (ι → ℝ))
    (hreal_cont₁ : ∀ j t, ContinuousOn (fun z ↦ (realize z).1 j t) S)
    (hreal_cont₂ : ∀ i, ContinuousOn (fun z ↦ (realize z).2 i) S)
    (hreal_bd : ∃ M : ℝ, ∀ z ∈ S, ∀ j t, |(realize z).1 j t| ≤ M)
    (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (p : ι → ℝ) (f : (Fin d → ℝ) →ᵇ ℝ)
    (hfeas : ∃ z₀ ∈ S, realize z₀ ∈ superhedgingStrategies φ f) {γ : ℕ → ℝ}
    (hγ_mono : StrictMono γ) (hγ_pos : ∀ k, 0 < γ k) (hγ_top : Tendsto γ atTop atTop) :
    Tendsto (fun k ↦ compactParamPenalizedPrice ν θ β₁ (γ k) S realize φ p f) atTop
      (𝓝 (compactParamApproxPrice ν S realize φ p f)) := by
  obtain ⟨z₀, hz₀_mem, hz₀_feas⟩ := hfeas
  have hSne : S.Nonempty := ⟨z₀, hz₀_mem⟩
  let obj : P → ℝ := fun z ↦ strategyCost ν p (realize z).1 (realize z).2
  let pen : P → ℝ := fun z ↦ ∫ x, β₁ (f x - strategyPayoff φ (realize z).1 (realize z).2 x) ∂θ
  have hobj_cont : ContinuousOn obj S :=
    continuousOn_compactParamObj ν p hreal_cont₁ hreal_cont₂ hreal_bd
  have hpen_cont : ContinuousOn pen S :=
    continuousOn_compactParamPen θ hβ_cont hS hSne φ f hreal_cont₁ hreal_cont₂ hreal_bd
  have hFne : (Optimization.penaltyFeasibleSet S pen).Nonempty :=
    ⟨z₀, hz₀_mem, (integral_penalty_eq_zero_iff_mem_superhedgingStrategies θ hβ_cont hβ_nonneg
      hβ_zero φ f _ _).mpr hz₀_feas⟩
  obtain ⟨z_bar, hzbar_mem, hzbar_min⟩ :=
    Optimization.exists_isMinOn_penaltyFeasibleSet_of_isCompact hS hFne hobj_cont hpen_cont
  have hfeq : Optimization.penaltyFeasibleSet S pen =
      {z ∈ S | realize z ∈ superhedgingStrategies φ f} := by
    ext z
    simp only [Optimization.mem_penaltyFeasibleSet_iff, Set.mem_ofPred_eq, pen,
      integral_penalty_eq_zero_iff_mem_superhedgingStrategies θ hβ_cont hβ_nonneg hβ_zero φ f]
  have happrox_eq : compactParamApproxPrice ν S realize φ p f = obj z_bar := by
    rw [compactParamApproxPrice_def, ← hfeq]; exact sInf_image_eq_of_isMinOn hzbar_mem hzbar_min
  choose z hz_mem hz_min using fun k : ℕ ↦
    Optimization.exists_isMinOn_penalizedObj_of_isCompact (γ k) hS hSne hobj_cont hpen_cont
  have hpen_eq : ∀ k, compactParamPenalizedPrice ν θ β₁ (γ k) S realize φ p f =
      Optimization.penalizedObj obj pen (γ k) (z k) := fun k ↦ by
    rw [compactParamPenalizedPrice_def]
    simp_rw [penalizedStrategyCost_scale_eq_penalizedObj ν θ β₁ (γ k) φ p f]
    exact sInf_image_eq_of_isMinOn (hz_mem k) (hz_min k)
  simp_rw [hpen_eq, happrox_eq]
  exact (Optimization.tendsto_obj_and_penalizedObj_of_strictMono_tendsto_atTop hS hS.isClosed
    hobj_cont hpen_cont (fun _ _ ↦ integral_nonneg fun _ ↦ hβ_nonneg _) hz_mem hγ_mono hγ_pos
    hγ_top hz_min hzbar_mem hzbar_min).2

section ExperimentMlp

open scoped Matrix.Norms.Elementwise

/-- Parameter tuple for Table 1's 4-hidden-layer width-64 ReLU MLP strategies across `d` assets
together with static multi-asset option weights `b : ι → ℝ`. -/
abbrev ExperimentMlpStrategyParams (d : ℕ) (ι : Type*) : Type _ :=
  (Fin d → experimentReLuMlpSpec.Parameters) × (ι → ℝ)

/-- Realizes `z : ExperimentMlpStrategyParams d ι` as a semi-static strategy with clamped
`experimentReLuMlpSpec` legs bounded in `[-B, B]`. -/
def realizeExperimentMlpStrategy {d : ℕ} {ι : Type*} (B : ℝ) (hB : 0 ≤ B)
    (z : ExperimentMlpStrategyParams d ι) : (Fin d → (ℝ →ᵇ ℝ)) × (ι → ℝ) :=
  (fun j ↦ clampedMlpBCF experimentReLuMlpSpec rfl rfl continuous_experimentReLuMlpSpec_activation
    B hB (z.1 j), z.2)

private lemma realizeExperimentMlpStrategy_apply {d : ℕ} {ι : Type*} (B : ℝ) (hB : 0 ≤ B)
    (z : ExperimentMlpStrategyParams d ι) (j : Fin d) (t : ℝ) :
    (realizeExperimentMlpStrategy B hB z).1 j t = max (-B) (min B
      (experimentReLuMlpSpec.realize (z.1 j) (fun _ ↦ t) ⟨0, by decide⟩)) := by
  rfl

private lemma continuous_sum_finset {X κ : Type*} [TopologicalSpace X] (s : Finset κ)
    {g : κ → X → ℝ} (hg : ∀ i ∈ s, Continuous (g i)) : Continuous (fun x ↦ ∑ i ∈ s, g i x) :=
  continuousOn_univ.mp (continuousOn_sum_finset s fun i hi ↦ (hg i hi).continuousOn)

private lemma continuous_mlpEvalPrefix_params {L : ℕ} (spec : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (hcont : ∀ j, Continuous (spec.activation j)) (x : Fin (spec.width 0) → ℝ)
    (i : Fin (L + 1)) : Continuous (fun params : spec.Parameters ↦ spec.evalPrefix params x i) := by
  induction i using Fin.induction with
  | zero => simp only [TauCeti.Neuromanifold.MLPSpec.evalPrefix_zero]; exact continuous_const
  | succ i ih =>
    simp only [TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ]
    refine continuous_pi fun j ↦ ?_
    have hact : Continuous (spec.layerActivation i) := by
      by_cases hi : i.val + 1 < L
      · rw [spec.layerActivation_of_lt i hi]; exact hcont ⟨i.val, by omega⟩
      · rw [spec.layerActivation_of_val_add_one_eq i (by omega)]; exact continuous_id
    have hpi : Continuous (fun p : spec.Parameters ↦ p i) := continuous_apply i
    refine hact.comp (Continuous.add ?_ ((continuous_apply j).comp (continuous_snd.comp hpi)))
    simp_rw [Matrix.mulVec_eq_sum, Finset.sum_apply, Pi.smul_apply, Matrix.transpose_apply,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    refine continuous_sum_finset Finset.univ fun k _ ↦
      Continuous.mul ?_ ((continuous_apply k).comp ih)
    have hmat : Continuous (fun A : Matrix (Fin (spec.width i.succ))
        (Fin (spec.width i.castSucc)) ℝ ↦ A j k) :=
      continuous_iff_continuousAt.mpr fun A ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
        ⟨ε, hε, fun {B} hB ↦ by
          rw [Real.dist_eq]
          exact (Matrix.norm_apply_le_norm (B - A)).trans_lt (by simpa [dist_eq_norm] using hB)⟩
    exact hmat.comp (continuous_fst.comp hpi)

private lemma isometry_experimentMlp_to_pi :
    Isometry (Equiv.refl _ : ExperimentMlpStrategyParams d ι →
      (Fin d → (i : Fin 5) → (Fin (experimentReLuMlpSpec.width i.succ) →
        Fin (experimentReLuMlpSpec.width i.castSucc) → ℝ) ×
        (Fin (experimentReLuMlpSpec.width i.succ) → ℝ)) × (ι → ℝ)) := by
  refine isometry_iff_dist_eq.mpr fun z₁ z₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Prod.norm_def, Prod.norm_def]; congr 1

private lemma isCompact_closedBall_experimentMlp (R : ℝ) :
    IsCompact (Metric.closedBall (0 : ExperimentMlpStrategyParams d ι) R) := by
  let P0 := (Fin d → (i : Fin 5) → (Fin (experimentReLuMlpSpec.width i.succ) →
      Fin (experimentReLuMlpSpec.width i.castSucc) → ℝ) ×
      (Fin (experimentReLuMlpSpec.width i.succ) → ℝ)) × (ι → ℝ)
  let e : ExperimentMlpStrategyParams d ι ≃ P0 := Equiv.refl _
  have he_iso : Isometry (e : ExperimentMlpStrategyParams d ι → P0) :=
    isometry_experimentMlp_to_pi
  have hpre : Metric.closedBall (0 : ExperimentMlpStrategyParams d ι) R =
      e ⁻¹' Metric.closedBall (0 : P0) R := by
    ext z; simp only [Set.mem_preimage, Metric.mem_closedBall]; rw [← he_iso.dist_eq]; rfl
  rw [hpre]; exact he_iso.isClosedEmbedding.isCompact_preimage (isCompact_closedBall (0 : P0) R)

/-- Instantiation of `tendsto_compactParamPenalizedPrice_atTop_penalty` to Table 1's 4-hidden-layer
width-64 ReLU MLP (`experimentReLuMlpSpec`) on the compact parameter ball
`Metric.closedBall 0 R`. -/
theorem tendsto_compactExperimentMlpPenalizedPrice_atTop_penalty (hd : 0 < d)
    (ν : Fin d → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)] (θ : Measure (Fin d → ℝ))
    [IsFiniteMeasure θ] [θ.IsOpenPosMeasure] {β₁ : ℝ → ℝ} (hβ_cont : Continuous β₁)
    (hβ_nonneg : ∀ r, 0 ≤ β₁ r) (hβ_zero : ∀ r, β₁ r = 0 ↔ r ≤ 0)
    (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (p : ι → ℝ) (f : (Fin d → ℝ) →ᵇ ℝ)
    {R : ℝ} (hR : ‖f‖ ≤ R) {B : ℕ} (hB : Nat.ceil ‖f‖ ≤ B) {γ : ℕ → ℝ}
    (hγ_mono : StrictMono γ) (hγ_pos : ∀ k, 0 < γ k) (hγ_top : Tendsto γ atTop atTop) :
    Tendsto (fun k ↦ compactParamPenalizedPrice ν θ β₁ (γ k)
      (Metric.closedBall (0 : ExperimentMlpStrategyParams d ι) R)
      (realizeExperimentMlpStrategy (B : ℝ) (Nat.cast_nonneg B)) φ p f) atTop
      (𝓝 (compactParamApproxPrice ν
        (Metric.closedBall (0 : ExperimentMlpStrategyParams d ι) R)
        (realizeExperimentMlpStrategy (B : ℝ) (Nat.cast_nonneg B)) φ p f)) := by
  classical
  have : FirstCountableTopology (ExperimentMlpStrategyParams d ι) :=
    (isometry_experimentMlp_to_pi (d := d)
      (ι := ι)).isClosedEmbedding.isEmbedding.firstCountableTopology
  let S : Set (ExperimentMlpStrategyParams d ι) := Metric.closedBall 0 R
  let realize := realizeExperimentMlpStrategy (d := d) (ι := ι) (B : ℝ) (Nat.cast_nonneg B)
  have hcont₁ : ∀ j t, ContinuousOn (fun z ↦ (realize z).1 j t) S := fun j t ↦ by
    refine Continuous.continuousOn ?_
    simp_rw [realize, realizeExperimentMlpStrategy_apply, TauCeti.Neuromanifold.MLPSpec.realize_def]
    have hcomp1 : Continuous (fun z : ExperimentMlpStrategyParams d ι ↦ z.1 j) :=
      (continuous_apply j).comp continuous_fst
    have hcomp2 : Continuous (fun z : ExperimentMlpStrategyParams d ι ↦
        experimentReLuMlpSpec.evalPrefix (z.1 j) (fun _ ↦ t) (Fin.last 5) ⟨0, by decide⟩) :=
      (continuous_apply (⟨0, by decide⟩ : Fin (experimentReLuMlpSpec.width (Fin.last 5)))).comp <|
        (continuous_mlpEvalPrefix_params experimentReLuMlpSpec
          continuous_experimentReLuMlpSpec_activation (fun _ ↦ t) (Fin.last 5)).comp hcomp1
    exact continuous_const.max (continuous_const.min hcomp2)
  have hcont₂ : ∀ i, ContinuousOn (fun z : ExperimentMlpStrategyParams d ι ↦ (realize z).2 i) S :=
    fun i ↦ ((continuous_apply i).comp continuous_snd).continuousOn
  have hbd : ∃ M : ℝ, ∀ z ∈ S, ∀ j t, |(realize z).1 j t| ≤ M := ⟨(B : ℝ), fun z _ j t ↦ by
    simp only [realize, realizeExperimentMlpStrategy_apply]
    have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩⟩
  let z₀ : ExperimentMlpStrategyParams d ι :=
    (fun j i ↦ if j = ⟨0, hd⟩ ∧ i = Fin.last 4 then (0, fun _ ↦ ‖f‖) else 0, 0)
  have hz₀_mem : z₀ ∈ S := by
    have hR0 : 0 ≤ R := (norm_nonneg f).trans hR
    rw [Metric.mem_closedBall, dist_zero_right, norm_prod_le_iff]
    refine ⟨(pi_norm_le_iff_of_nonneg hR0).mpr fun j ↦ (pi_norm_le_iff_of_nonneg hR0).mpr
      fun i ↦ ?_, by simpa [z₀] using hR0⟩
    dsimp [z₀]; split_ifs
    · exact norm_prod_le_iff.mpr ⟨by simpa [norm_zero] using hR0,
        (pi_norm_le_iff_of_nonneg hR0).mpr fun _ ↦
          by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg f)] using hR⟩
    · simpa [norm_zero] using hR0
  have hfeas : realize z₀ ∈ superhedgingStrategies φ f := by
    have hfm : ‖f‖ ≤ (B : ℝ) := (Nat.le_ceil ‖f‖).trans (Nat.cast_le.mpr hB)
    have hfn : 0 ≤ ‖f‖ := norm_nonneg f
    have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
    have heval : ∀ j t, (realize z₀).1 j t = if j = ⟨0, hd⟩ then ‖f‖ else 0 := fun j t ↦ by
      simp only [realize, realizeExperimentMlpStrategy_apply,
        TauCeti.Neuromanifold.MLPSpec.realize_succ]
      have hw0 : (z₀.1 j (Fin.last 4)).1 = 0 := by dsimp [z₀]; split_ifs <;> rfl
      have hb0 : (z₀.1 j (Fin.last 4)).2 ⟨0, by decide⟩ = if j = ⟨0, hd⟩ then ‖f‖ else 0 := by
        by_cases hj : j = ⟨0, hd⟩ <;> simp [z₀, hj]
      simp only [Pi.add_apply, hw0, Matrix.zero_mulVec, Pi.zero_apply, zero_add, hb0]
      split_ifs <;> simp [hfm, hB0, show -(B : ℝ) ≤ ‖f‖ by linarith]
    intro x; change f x ≤ strategyPayoff φ (realize z₀).1 0 x
    simp only [strategyPayoff_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    simp_rw [heval]; simp [f.apply_le_norm x]
  exact tendsto_compactParamPenalizedPrice_atTop_penalty ν θ hβ_cont hβ_nonneg hβ_zero
    (isCompact_closedBall_experimentMlp R) realize hcont₁ hcont₂ hbd φ p f ⟨z₀, hz₀_mem, hfeas⟩
    hγ_mono hγ_pos hγ_top

end ExperimentMlp

end CompactParamPenalization

section JointProductConvergence

variable {d : ℕ} {ι : Type*} [Fintype ι]

private lemma approxSuperhedgingStrategies_nonempty_of_dense (hd : 0 < d)
    (H : ℕ → Set (ℝ →ᵇ ℝ)) (hmono : ∀ m, H m ⊆ H (m + 1))
    (hconst : ∀ m (g : ℝ →ᵇ ℝ) (c : ℝ), g ∈ H m → g + BoundedContinuousFunction.const ℝ c ∈ H m)
    (hdense : Dense (⋃ m, H m)) (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (f : (Fin d → ℝ) →ᵇ ℝ) :
    ∃ M₀ : ℕ, ∀ m ≥ M₀, (approxSuperhedgingStrategies (H m) φ f).Nonempty := by
  obtain ⟨g₀, hg₀⟩ : (⋃ m, H m).Nonempty := by
    by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne
    have hcl := hdense.closure_eq; rw [hne, closure_empty] at hcl; exact Set.empty_ne_univ hcl
  obtain ⟨m₀, hm₀⟩ := Set.mem_iUnion.mp hg₀
  refine ⟨m₀, fun m hm ↦ ⟨(fun _ ↦ g₀ + BoundedContinuousFunction.const ℝ (‖f‖ + ‖g₀‖), 0),
    fun x ↦ ?_, fun _ ↦ hconst m g₀ (‖f‖ + ‖g₀‖) (monotone_nat_of_le_succ hmono hm hm₀)⟩⟩
  simp only [strategyPayoff_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
    FunLike.coe_add, Pi.add_apply, BoundedContinuousFunction.const_apply]
  have hterm : ∀ j : Fin d, ‖f‖ ≤ g₀ (x j) + (‖f‖ + ‖g₀‖) := fun j ↦
    by linarith [g₀.neg_norm_le_apply (x j)]
  exact (f.apply_le_norm x).trans ((hterm ⟨0, hd⟩).trans
    (Finset.single_le_sum (fun j _ ↦ (norm_nonneg f).trans (hterm j)) (Finset.mem_univ _)))

/-- Abstract product-filter convergence `(m, γ) → (+∞, +∞)` for monotone constant-shift-invariant
dense hypothesis classes `H m`, sandwiched between the unrestricted penalized problem and
`approxSuperhedgingPrice ν (H m) φ p₀ f`. -/
theorem tendsto_penalizedSuperhedgingPrice_prod_atTop (hd : 0 < d)
    {ν : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)] (θ : Measure (Fin d → ℝ))
    (β : ℝ → ℝ → ℝ) (hβ_zero : ∀ γ r, r ≤ 0 → β γ r = 0) (H : ℕ → Set (ℝ →ᵇ ℝ))
    (hmono : ∀ m, H m ⊆ H (m + 1))
    (hconst : ∀ m (g : ℝ →ᵇ ℝ) (c : ℝ), g ∈ H m → g + BoundedContinuousFunction.const ℝ c ∈ H m)
    (hdense : Dense (⋃ m, H m)) {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p₀ : ι → ℝ}
    (hNA : ¬ ExistsUniformStrongArbitrage ν φ p₀) (f : (Fin d → ℝ) →ᵇ ℝ)
    (hbdd : ∀ᶠ γ in atTop, BddBelow ((fun sb : (Fin d → (ℝ →ᵇ ℝ)) × (ι → ℝ) ↦
      penalizedStrategyCost ν θ (β γ) φ p₀ f sb.1 sb.2) '' Set.univ))
    (htend_univ : Tendsto (fun γ ↦ penalizedSuperhedgingPrice ν θ (β γ) Set.univ φ p₀ f)
      atTop (𝓝 (superhedgingPrice ν φ p₀ f))) :
    Tendsto (fun q : ℕ × ℝ ↦ penalizedSuperhedgingPrice ν θ (β q.2) (H q.1) φ p₀ f)
      (atTop ×ˢ atTop) (𝓝 (superhedgingPrice ν φ p₀ f)) := by
  obtain ⟨M₀, hM₀⟩ := approxSuperhedgingStrategies_nonempty_of_dense hd H hmono hconst hdense φ f
  have huniv_eq : {sb : (Fin d → (ℝ →ᵇ ℝ)) × (ι → ℝ) | ∀ j, sb.1 j ∈ Set.univ} = Set.univ := by
    simp only [Set.mem_univ, implies_true, Set.ofPred_true]
  have hlow : ∀ᶠ q : ℕ × ℝ in atTop ×ˢ atTop,
      penalizedSuperhedgingPrice ν θ (β q.2) Set.univ φ p₀ f ≤
        penalizedSuperhedgingPrice ν θ (β q.2) (H q.1) φ p₀ f := by
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop M₀),
      tendsto_snd.eventually hbdd] with q hm hbq
    obtain ⟨sb₀, _, hsb₀⟩ := hM₀ q.1 hm
    rw [penalizedSuperhedgingPrice_def, penalizedSuperhedgingPrice_def]
    exact csInf_le_csInf (huniv_eq ▸ hbq) ⟨_, sb₀, hsb₀, rfl⟩
      (Set.image_mono fun _ _ ↦ fun _ ↦ Set.mem_univ _)
  have hhigh : ∀ᶠ q : ℕ × ℝ in atTop ×ˢ atTop,
      penalizedSuperhedgingPrice ν θ (β q.2) (H q.1) φ p₀ f ≤
        approxSuperhedgingPrice ν (H q.1) φ p₀ f := by
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop M₀),
      tendsto_snd.eventually hbdd] with q hm hbq
    exact penalizedSuperhedgingPrice_le_approxSuperhedgingPrice ν θ (β q.2) (hβ_zero q.2)
      (H q.1) φ p₀ f (hM₀ q.1 hm) (hbq.mono (Set.image_mono fun _ _ ↦ Set.mem_univ _))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (htend_univ.comp tendsto_snd)
    ((tendsto_approxSuperhedgingPrice_of_dense hd H hmono hconst hdense hNA f).comp tendsto_fst)
    hlow hhigh

private lemma integral_withDensity_ofReal_nonneg_bcf {α : Type*} [MeasurableSpace α]
    [TopologicalSpace α] [OpensMeasurableSpace α] (θ : Measure α)
    {w : α → ℝ} (hw_nonneg : ∀ x, 0 ≤ w x) (hw_int : Integrable w θ)
    (hfin : IsFiniteMeasure (θ.withDensity (fun x ↦ ENNReal.ofReal (w x))))
    (h : α →ᵇ ℝ) (hh : ∀ x, 0 ≤ h x) :
    ∫ x, h x ∂(θ.withDensity (fun x ↦ ENNReal.ofReal (w x))) = ∫ x, w x * h x ∂θ := by
  let μ := θ.withDensity (fun x ↦ ENNReal.ofReal (w x))
  have hint_prod : Integrable (fun x ↦ w x * h x) θ := by
    simpa [mul_comm] using hw_int.bdd_mul h.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le
        (abs_le.mpr ⟨h.neg_norm_le_apply x, h.apply_le_norm x⟩))
  have hlhs : ENNReal.ofReal (∫ x, h x ∂μ) = ∫⁻ x, ENNReal.ofReal (h x) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal (h.integrable μ) (Eventually.of_forall hh)
  have hrhs : ENNReal.ofReal (∫ x, w x * h x ∂θ) = ∫⁻ x, ENNReal.ofReal (w x * h x) ∂θ :=
    ofReal_integral_eq_lintegral_ofReal hint_prod
      (Eventually.of_forall fun x ↦ mul_nonneg (hw_nonneg x) (hh x))
  have hlin : ∫⁻ x, ENNReal.ofReal (h x) ∂μ = ∫⁻ x, ENNReal.ofReal (w x * h x) ∂θ := by
    rw [lintegral_withDensity_eq_lintegral_mul₀ hw_int.aemeasurable.ennreal_ofReal
      h.continuous.measurable.ennreal_ofReal.aemeasurable]
    exact lintegral_congr fun x ↦ by simp [Pi.mul_apply, ENNReal.ofReal_mul (hw_nonneg x)]
  have h1 := congrArg ENNReal.toReal (hlhs.trans (hlin.trans hrhs.symm))
  rwa [ENNReal.toReal_ofReal (integral_nonneg hh),
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦ mul_nonneg (hw_nonneg x) (hh x))] at h1

private lemma integral_withDensity_ofReal_bcf {α : Type*} [MeasurableSpace α]
    [TopologicalSpace α] [OpensMeasurableSpace α] (θ : Measure α)
    {w : α → ℝ} (hw_nonneg : ∀ x, 0 ≤ w x) (hw_int : Integrable w θ)
    (hfin : IsFiniteMeasure (θ.withDensity (fun x ↦ ENNReal.ofReal (w x)))) (g : α →ᵇ ℝ) :
    ∫ x, g x ∂(θ.withDensity (fun x ↦ ENNReal.ofReal (w x))) = ∫ x, w x * g x ∂θ := by
  let μ := θ.withDensity (fun x ↦ ENNReal.ofReal (w x))
  let c : α →ᵇ ℝ := BoundedContinuousFunction.const α ‖g‖
  have h1 := integral_withDensity_ofReal_nonneg_bcf θ hw_nonneg hw_int hfin (g + c) fun x ↦ by
    change 0 ≤ g x + ‖g‖; linarith [g.neg_norm_le_apply x]
  have h2 := integral_withDensity_ofReal_nonneg_bcf θ hw_nonneg hw_int hfin c fun _ ↦ norm_nonneg g
  have hint_prod : Integrable (fun x ↦ w x * g x) θ := by
    simpa [mul_comm] using hw_int.bdd_mul g.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le
        (abs_le.mpr ⟨g.neg_norm_le_apply x, g.apply_le_norm x⟩))
  have hlhs := integral_add (g.integrable μ) (c.integrable μ)
  have hrhs : ∫ x, w x * (g + c) x ∂θ = (∫ x, w x * g x ∂θ) + ∫ x, w x * c x ∂θ := by
    simp_rw [FunLike.coe_add, Pi.add_apply, mul_add]
    exact integral_add hint_prod (hw_int.mul_const _)
  change ∫ x, (g + c) x ∂μ = _ at hlhs; linarith

private lemma integral_strategyPayoff_eq_strategyCost (ν : Fin d → Measure ℝ)
    {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p₀ : ι → ℝ} {μ : Measure (Fin d → ℝ)}
    (hμ : μ ∈ consistentMeasures ν φ p₀) (ψ : Fin d → (ℝ →ᵇ ℝ)) (b : ι → ℝ) :
    ∫ x, strategyPayoff φ ψ b x ∂μ = strategyCost ν p₀ ψ b := by
  have : IsProbabilityMeasure μ := hμ.1
  let f₁ : (Fin d → ℝ) →ᵇ ℝ :=
    ∑ j : Fin d, (ψ j).compContinuous ⟨Function.eval j, continuous_apply j⟩
  let f₂ : (Fin d → ℝ) →ᵇ ℝ := ∑ i : ι, b i • φ i
  rw [strategyPayoff_def]
  change ∫ x, (f₁ + f₂) x ∂μ = strategyCost ν p₀ ψ b
  rw [show ∫ x, (f₁ + f₂) x ∂μ = (∫ x, f₁ x ∂μ) + ∫ x, f₂ x ∂μ from by
    simpa only [add_apply] using integral_add (f₁.integrable μ) (f₂.integrable μ)]
  have hf₁ : ∫ x, f₁ x ∂μ = ∑ j : Fin d, ∫ y, ψ j y ∂(ν j) := by
    simp_rw [show ∀ x, f₁ x = ∑ j : Fin d,
      ((ψ j).compContinuous ⟨Function.eval j, continuous_apply j⟩) x from fun x ↦ by simp [f₁]]
    rw [integral_finsetSum Finset.univ fun j _ ↦
      ((ψ j).compContinuous ⟨Function.eval j, continuous_apply j⟩).integrable μ]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← hμ.2.1 j]; exact (integral_map (measurable_pi_apply j).aemeasurable
        (ψ j).continuous.aestronglyMeasurable).symm
  have hf₂ : ∫ x, f₂ x ∂μ = ∑ i : ι, b i * p₀ i := by
    simp_rw [show ∀ x, f₂ x = ∑ i : ι, (b i • φ i) x from fun x ↦ by simp [f₂]]
    rw [integral_finsetSum Finset.univ fun i _ ↦ (b i • φ i).integrable μ]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [smul_apply, smul_eq_mul, integral_const_mul, hμ.2.2 i]
  rw [hf₁, hf₂, strategyCost_def]

private lemma integral_le_penalizedStrategyCost_sq (ν : Fin d → Measure ℝ)
    (θ : Measure (Fin d → ℝ)) [IsFiniteMeasure θ] {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p₀ : ι → ℝ}
    (f : (Fin d → ℝ) →ᵇ ℝ) {μ : Measure (Fin d → ℝ)} (hμ : μ ∈ consistentMeasures ν φ p₀)
    {w : (Fin d → ℝ) → ℝ} (hw0 : ∀ x, 0 ≤ w x) (hw2 : MemLp w 2 θ)
    (hμ_eq : μ = θ.withDensity (fun x ↦ ENNReal.ofReal (w x))) {γ : ℝ} (hγ : 0 < γ)
    (ψ : Fin d → (ℝ →ᵇ ℝ)) (b : ι → ℝ) :
    ∫ x, f x ∂μ - (∫ x, w x ^ 2 ∂θ) / (4 * γ) ≤
      penalizedStrategyCost ν θ (fun r ↦ γ * (max r 0) ^ 2) φ p₀ f ψ b := by
  have : IsProbabilityMeasure μ := hμ.1
  have hw1 : Integrable w θ := memLp_one_iff_integrable.mp (hw2.mono_exponent (by norm_num))
  have hfin : IsFiniteMeasure (θ.withDensity (fun x ↦ ENNReal.ofReal (w x))) :=
    hμ_eq ▸ inferInstance
  let pay := strategyPayoff φ ψ b
  have hdiff_int : ∫ x, f x ∂μ - strategyCost ν p₀ ψ b = ∫ x, w x * (f x - pay x) ∂θ := by
    rw [← integral_strategyPayoff_eq_strategyCost ν hμ ψ b,
      ← integral_sub (f.integrable μ) (pay.integrable μ)]
    simpa [pay, hμ_eq] using integral_withDensity_ofReal_bcf θ hw0 hw1 hfin (f - pay)
  have hpt : ∀ x, w x * (f x - pay x) ≤
      w x ^ 2 / (4 * γ) + γ * (max (f x - pay x) 0) ^ 2 := fun x ↦ by
    have h1 : w x * (f x - pay x) ≤ w x * max (f x - pay x) 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ 0) (hw0 x)
    have hsq : 0 ≤ (w x - 2 * γ * max (f x - pay x) 0) ^ 2 := sq_nonneg _
    have hmul : 4 * γ * (w x * max (f x - pay x) 0) ≤
        4 * γ * (w x ^ 2 / (4 * γ) + γ * (max (f x - pay x) 0) ^ 2) := by
      have : 4 * γ * (w x ^ 2 / (4 * γ) + γ * (max (f x - pay x) 0) ^ 2) =
          w x ^ 2 + 4 * γ ^ 2 * (max (f x - pay x) 0) ^ 2 := by field_simp [hγ.ne']
      linarith [show 4 * γ * (w x * max (f x - pay x) 0) ≤
        w x ^ 2 + 4 * γ ^ 2 * (max (f x - pay x) 0) ^ 2 by nlinarith]
    exact h1.trans (le_of_mul_le_mul_left hmul (by positivity))
  have hintL : Integrable (fun x ↦ w x * (f x - pay x)) θ := by
    simpa [mul_comm] using hw1.bdd_mul (f - pay).continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le
        (abs_le.mpr ⟨(f - pay).neg_norm_le_apply x, (f - pay).apply_le_norm x⟩))
  have hintR1 : Integrable (fun x ↦ w x ^ 2 / (4 * γ)) θ := hw2.integrable_sq.div_const (4 * γ)
  have hintR2 : Integrable (fun x ↦ γ * (max (f x - pay x) 0) ^ 2) θ := by
    simpa [sub_apply] using integrable_comp_bcf θ
      (continuous_const.mul ((continuous_id.max continuous_const).pow 2)) (f - pay)
  have hint_le := integral_mono hintL (hintR1.add hintR2) hpt
  change _ ≤ ∫ x, (w x ^ 2 / (4 * γ) + γ * (max (f x - pay x) 0) ^ 2) ∂θ at hint_le
  rw [integral_add hintR1 hintR2, integral_div] at hint_le; rw [penalizedStrategyCost_def]
  change _ ≤ strategyCost ν p₀ ψ b + ∫ x, γ * (max (f x - pay x) 0) ^ 2 ∂θ; linarith

/-- Uniform lower boundedness of the quadratic-penalized strategy cost over any hypothesis set
`S_H : Set (ℝ →ᵇ ℝ)` and any `γ > 0`, given at least one consistent measure with `L²(θ)`
density. -/
theorem bddBelow_penalizedStrategyCost_sq (ν : Fin d → Measure ℝ) (θ : Measure (Fin d → ℝ))
    [IsFiniteMeasure θ] (S_H : Set (ℝ →ᵇ ℝ)) (φ : ι → (Fin d → ℝ) →ᵇ ℝ) (p₀ : ι → ℝ)
    (f : (Fin d → ℝ) →ᵇ ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hmem : ∃ μ ∈ consistentMeasures ν φ p₀, ∃ w : (Fin d → ℝ) → ℝ,
      (∀ x, 0 ≤ w x) ∧ MemLp w 2 θ ∧ μ = θ.withDensity (fun x ↦ ENNReal.ofReal (w x))) :
    BddBelow ((fun sb : (Fin d → (ℝ →ᵇ ℝ)) × (ι → ℝ) ↦
      penalizedStrategyCost ν θ (fun r ↦ γ * (max r 0) ^ 2) φ p₀ f sb.1 sb.2) ''
        {sb | ∀ j, sb.1 j ∈ S_H}) := by
  obtain ⟨μ, hμ, w, hw0, hw2, hμ_eq⟩ := hmem
  refine ⟨∫ x, f x ∂μ - (∫ x, w x ^ 2 ∂θ) / (4 * γ), ?_⟩
  rintro _ ⟨⟨ψ, b⟩, _, rfl⟩
  exact integral_le_penalizedStrategyCost_sq ν θ f hμ hw0 hw2 hμ_eq hγ ψ b

/-- **Eckstein–Kupper (2021) Joint Product-Filter Convergence**: for the quadratic shortfall penalty
`β γ r = γ * (max r 0) ^ 2`, under increasing dense constant-shift-invariant hypothesis classes
`H m`, absence of uniform strong arbitrage, and approximation of `superhedgingPrice ν φ p₀ f` from
below by consistent measures with `L²(θ)` densities, `penalizedSuperhedgingPrice` converges along
`atTop ×ˢ atTop` to `superhedgingPrice ν φ p₀ f`. -/
theorem tendsto_penalizedSuperhedgingPrice_sq_prod_atTop (hd : 0 < d)
    {ν : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)] (θ : Measure (Fin d → ℝ))
    [IsFiniteMeasure θ] (H : ℕ → Set (ℝ →ᵇ ℝ)) (hmono : ∀ m, H m ⊆ H (m + 1))
    (hconst : ∀ m (g : ℝ →ᵇ ℝ) (c : ℝ), g ∈ H m → g + BoundedContinuousFunction.const ℝ c ∈ H m)
    (hdense : Dense (⋃ m, H m)) {φ : ι → (Fin d → ℝ) →ᵇ ℝ} {p₀ : ι → ℝ}
    (hNA : ¬ ExistsUniformStrongArbitrage ν φ p₀) (f : (Fin d → ℝ) →ᵇ ℝ)
    (happrox : ∀ ε > 0, ∃ μ ∈ consistentMeasures ν φ p₀,
      (∃ w : (Fin d → ℝ) → ℝ, (∀ x, 0 ≤ w x) ∧ MemLp w 2 θ ∧
        μ = θ.withDensity (fun x ↦ ENNReal.ofReal (w x))) ∧
      superhedgingPrice ν φ p₀ f - ε < ∫ x, f x ∂μ) :
    Tendsto (fun q : ℕ × ℝ ↦ penalizedSuperhedgingPrice ν θ (fun r ↦ q.2 * (max r 0) ^ 2)
      (H q.1) φ p₀ f) (atTop ×ˢ atTop) (𝓝 (superhedgingPrice ν φ p₀ f)) := by
  obtain ⟨μ₀, hμ₀, ⟨w₀, hw₀0, hw₀2, hμ₀_eq⟩, _⟩ := happrox 1 zero_lt_one
  have hβ_zero : ∀ γ r : ℝ, r ≤ 0 → γ * (max r 0) ^ 2 = 0 := fun γ r hr ↦ by
    simp [max_eq_right hr]
  have hbdd : ∀ᶠ γ in atTop, BddBelow ((fun sb : (Fin d → (ℝ →ᵇ ℝ)) × (ι → ℝ) ↦
      penalizedStrategyCost ν θ (fun r ↦ γ * (max r 0) ^ 2) φ p₀ f sb.1 sb.2) '' Set.univ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
    simpa using bddBelow_penalizedStrategyCost_sq ν θ Set.univ φ p₀ f hγ
      ⟨μ₀, hμ₀, w₀, hw₀0, hw₀2, hμ₀_eq⟩
  have htend_univ : Tendsto (fun γ ↦ penalizedSuperhedgingPrice ν θ
      (fun r ↦ γ * (max r 0) ^ 2) Set.univ φ p₀ f) atTop (𝓝 (superhedgingPrice ν φ p₀ f)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨μ, hμ, ⟨w, hw0, hw2, hμ_eq⟩, hlt⟩ := happrox (ε / 2) (half_pos hε)
    set C : ℝ := ∫ x, w x ^ 2 ∂θ
    have hC0 : 0 ≤ C := integral_nonneg fun _ ↦ sq_nonneg _
    refine ⟨max 1 (C / (2 * ε) + 1), fun γ hγ ↦ ?_⟩
    have hγ0 : 0 < γ := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hγ)
    have hγC : C / (2 * ε) < γ := lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hγ)
    have hdiv : C / (4 * γ) < ε / 2 := (div_lt_iff₀ (by positivity)).mpr
      (by linarith [(div_lt_iff₀ (by positivity)).mp hγC])
    have hbdd_γ := bddBelow_penalizedStrategyCost_sq ν θ Set.univ φ p₀ f hγ0
      ⟨μ, hμ, w, hw0, hw2, hμ_eq⟩
    have hlow : superhedgingPrice ν φ p₀ f - ε <
        penalizedSuperhedgingPrice ν θ (fun r ↦ γ * (max r 0) ^ 2) Set.univ φ p₀ f := by
      have hlb : ∫ x, f x ∂μ - C / (4 * γ) ≤
          penalizedSuperhedgingPrice ν θ (fun r ↦ γ * (max r 0) ^ 2) Set.univ φ p₀ f := by
        rw [penalizedSuperhedgingPrice_def]
        refine le_csInf ⟨_, ⟨(0, 0), fun _ ↦ Set.mem_univ _, rfl⟩⟩ ?_
        rintro _ ⟨⟨ψ, b⟩, _, rfl⟩
        exact integral_le_penalizedStrategyCost_sq ν θ f hμ hw0 hw2 hμ_eq hγ0 ψ b
      linarith
    have hhigh : penalizedSuperhedgingPrice ν θ (fun r ↦ γ * (max r 0) ^ 2) Set.univ φ p₀ f ≤
        superhedgingPrice ν φ p₀ f := by
      obtain ⟨sb, hsb⟩ := superhedgingStrategies_nonempty hd φ f
      have hle := penalizedSuperhedgingPrice_le_approxSuperhedgingPrice ν θ
        (fun r ↦ γ * (max r 0) ^ 2) (hβ_zero γ) Set.univ φ p₀ f ⟨sb, hsb, fun _ ↦ Set.mem_univ _⟩
        hbdd_γ
      have happ_eq : approxSuperhedgingPrice ν Set.univ φ p₀ f = superhedgingPrice ν φ p₀ f := by
        rw [approxSuperhedgingPrice_def, superhedgingPrice_def]; congr 2; ext x; simp
      rwa [happ_eq] at hle
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  exact tendsto_penalizedSuperhedgingPrice_prod_atTop hd θ (fun γ r ↦ γ * (max r 0) ^ 2)
    hβ_zero H hmono hconst hdense hNA f hbdd htend_univ

end JointProductConvergence

section FixedGammaDivergence

private lemma hat_spike_reluNet1D {m : ℕ} (hm : 6 ≤ m) (t : ℝ) :
    let c : Fin m → ℝ := fun i ↦
      if i.val < 2 then -(m : ℝ) / 2
      else if i.val < 4 then (m : ℝ)
      else if i.val < 6 then -(m : ℝ) / 2 else 0
    let w : Fin m → ℝ := fun i ↦ if i.val < 6 then (m : ℝ) else 0
    let b : Fin m → ℝ := fun i ↦ if i.val < 2 then 1 else if i.val < 4 then 0 else -1
    Real.reluNet1D c w b 0 t = -(m : ℝ) * max 0 (1 - (m : ℝ) * |t|) := by
  intro c w b
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [Real.reluNet1D_def, zero_add]
  have hsub : ∑ i : Fin m, c i * Real.relu (w i * t + b i) = ∑ i : Fin 6,
      c (Fin.castLE hm i) * Real.relu (w (Fin.castLE hm i) * t + b (Fin.castLE hm i)) := by
    rw [← Finset.sum_subset (Finset.subset_univ
      ((Finset.univ : Finset (Fin 6)).map (Fin.castLEEmb hm))), Finset.sum_map]
    · rfl
    · intro i _ hi
      have hi6 : ¬ i.val < 6 := fun hlt ↦
        hi (Finset.mem_map.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      have hci : c i = 0 := by
        dsimp [c]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd (lt_trans h (by decide)) hi6,
          ite_eq_right_iff.mpr fun h ↦ absurd (lt_trans h (by decide)) hi6,
          ite_eq_right_iff.mpr fun h ↦ absurd h hi6]
      simp [hci]
  rw [hsub, Fin.sum_univ_six]; dsimp [c, w, b]
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]; have hmt := mul_nonneg hm0 ht
    simp only [Real.relu_def, max_def]; split_ifs <;> nlinarith
  · rw [abs_of_neg (not_le.mp ht)]; have hmt := mul_nonpos_of_nonneg_of_nonpos hm0 (not_le.mp ht).le
    simp only [Real.relu_def, max_def]; split_ifs <;> nlinarith

/-- For `d = 1`, `ν = fun _ ↦ Measure.dirac 0`, `θ = (gaussianReal 0 1).map (fun t _ ↦ t)`,
and `f = 0`, for any fixed `γ > 0`, `compactReLuPenalizedPrice ν θ γ m Empty.elim Empty.elim 0`
is bounded above by `-(m : ℝ) / 2` for all sufficiently large `m`. -/
theorem compactReLuPenalizedPrice_unbounded_below_linear_fixed_gamma {γ : ℝ} (hγ : 0 < γ) :
    ∃ M : ℕ, ∀ m ≥ M,
      compactReLuPenalizedPrice (fun _ : Fin 1 ↦ Measure.dirac 0)
        ((ProbabilityTheory.gaussianReal 0 1).map (fun t (_ : Fin 1) ↦ t)) γ m
        (Empty.elim : Empty → (Fin 1 → ℝ) →ᵇ ℝ) Empty.elim 0 ≤ -(m : ℝ) / 2 := by
  let ν : Fin 1 → Measure ℝ := fun _ ↦ Measure.dirac 0
  let θ : Measure (Fin 1 → ℝ) := (ProbabilityTheory.gaussianReal 0 1).map (fun t (_ : Fin 1) ↦ t)
  have hθ_prob : IsProbabilityMeasure θ :=
    (Measure.isProbabilityMeasure_map_iff
      (Measurable.of_eval fun _ ↦ measurable_id).aemeasurable).mpr inferInstance
  refine ⟨max 6 (Nat.ceil (4 * γ)), fun m hm ↦ ?_⟩
  have hm6 : 6 ≤ m := (le_max_left _ _).trans hm
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 6) hm6
  have h4γ : 4 * γ ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hm))
  let c : Fin m → ℝ := fun i ↦
    if i.val < 2 then -(m : ℝ) / 2
    else if i.val < 4 then (m : ℝ) else if i.val < 6 then -(m : ℝ) / 2 else 0
  let w : Fin m → ℝ := fun i ↦ if i.val < 6 then (m : ℝ) else 0
  let b : Fin m → ℝ := fun i ↦ if i.val < 2 then 1 else if i.val < 4 then 0 else -1
  let W : Fin 3 → Fin m → ℝ := ![c, w, b]
  have hW0 : W 0 = c := rfl; have hW1 : W 1 = w := rfl; have hW2 : W 2 = b := rfl
  let z : ReLuStrategyParams 1 m Empty := (fun _ ↦ (W, 0), 0)
  have hz_mem : z ∈ reluParamCube 1 m Empty := by
    rw [reluParamCube, mem_closedBall_zero_iff]; dsimp [z]
    refine max_le ((pi_norm_le_iff_of_nonneg hm_pos.le).mpr fun _ ↦ max_le
      ((pi_norm_le_iff_of_nonneg hm_pos.le).mpr fun r ↦ ?_) (by simp [hm_pos.le]))
      (by simp [hm_pos.le])
    fin_cases r <;> refine (pi_norm_le_iff_of_nonneg hm_pos.le).mpr fun i ↦ ?_
    · dsimp; rw [hW0]; dsimp [c]; split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
    · dsimp; rw [hW1]; dsimp [w]; split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
    · dsimp; rw [hW2]; dsimp [b]
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast le_trans (by decide : 1 ≤ 6) hm6
      split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hval : ∀ t, (realizeReLuStrategy z).1 0 t = -(m : ℝ) * max 0 (1 - (m : ℝ) * |t|) := by
    intro t; dsimp only [realizeReLuStrategy, z]
    rw [clampedReLuNetBCF_apply, hW0, hW1, hW2, hat_spike_reluNet1D hm6 t]
    have h01 : max 0 (1 - (m : ℝ) * |t|) ≤ 1 :=
      max_le zero_le_one (sub_le_self 1 (mul_nonneg hm_pos.le (abs_nonneg t)))
    have h00 : 0 ≤ max 0 (1 - (m : ℝ) * |t|) := le_max_left _ _
    rw [min_eq_right (by nlinarith), max_eq_right (by nlinarith)]
  have hcost : strategyCost ν Empty.elim (realizeReLuStrategy z).1 (realizeReLuStrategy z).2 =
      -(m : ℝ) := by
    simp only [strategyCost_def, Fin.sum_univ_one, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
      ν, integral_dirac, hval 0, abs_zero, mul_zero, sub_zero, max_eq_right zero_le_one, mul_one]
  have hpen_le : ∫ x, γ * Real.relu ((0 : (Fin 1 → ℝ) →ᵇ ℝ) x -
      strategyPayoff (Empty.elim : Empty → (Fin 1 → ℝ) →ᵇ ℝ) (realizeReLuStrategy z).1
        (realizeReLuStrategy z).2 x) ∂θ ≤ 2 * γ := by
    simp_rw [show ∀ x : Fin 1 → ℝ, (0 : (Fin 1 → ℝ) →ᵇ ℝ) x -
        strategyPayoff (Empty.elim : Empty → (Fin 1 → ℝ) →ᵇ ℝ) (realizeReLuStrategy z).1
          (realizeReLuStrategy z).2 x = (m : ℝ) * max 0 (1 - (m : ℝ) * |x 0|) from
      fun x ↦ by simp [strategyPayoff_apply, hval (x 0)], integral_const_mul]
    rw [show ∫ x : Fin 1 → ℝ, Real.relu ((m : ℝ) * max 0 (1 - (m : ℝ) * |x 0|)) ∂θ =
        ∫ t : ℝ, Real.relu ((m : ℝ) * max 0 (1 - (m : ℝ) * |t|))
          ∂ProbabilityTheory.gaussianReal 0 1 from
      integral_map (Measurable.of_eval fun _ ↦ measurable_id).aemeasurable
        (by fun_prop : Continuous fun x : Fin 1 → ℝ ↦
          Real.relu ((m : ℝ) * max 0 (1 - (m : ℝ) * |x 0|))).aestronglyMeasurable]
    let g_real : ℝ → ℝ := fun t ↦ Real.relu ((m : ℝ) * max 0 (1 - (m : ℝ) * |t|))
    let I : Set ℝ := Set.Icc (-(m : ℝ)⁻¹) (m : ℝ)⁻¹
    have hg_bound : ∀ t, g_real t ≤ Set.indicator I (fun _ ↦ (m : ℝ)) t := fun t ↦ by
      dsimp [g_real, I]; by_cases ht : t ∈ Set.Icc (-(m : ℝ)⁻¹) (m : ℝ)⁻¹
      · rw [Set.indicator_of_mem ht, Real.relu_def,
          max_eq_right (mul_nonneg hm_pos.le (le_max_left _ _))]
        have h01 : max 0 (1 - (m : ℝ) * |t|) ≤ 1 :=
          max_le zero_le_one (sub_le_self 1 (mul_nonneg hm_pos.le (abs_nonneg t)))
        nlinarith
      · rw [Set.indicator_of_notMem ht]; rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
        have h1 : (m : ℝ)⁻¹ < |t| := ht.elim
          (fun ht1 ↦ lt_of_lt_of_le (by linarith) (neg_le_abs t))
          (fun ht2 ↦ lt_of_lt_of_le ht2 (le_abs_self t))
        have hgt := (mul_inv_cancel₀ hm_pos.ne').symm.trans_lt (mul_lt_mul_of_pos_left h1 hm_pos)
        simp [max_eq_left (by linarith : 1 - (m : ℝ) * |t| ≤ 0)]
    have hg_int : Integrable g_real (ProbabilityTheory.gaussianReal 0 1) :=
      Integrable.of_bound (by fun_prop : Continuous g_real).aestronglyMeasurable (m : ℝ) <|
        Eventually.of_forall fun t ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.relu_nonneg _)]
          exact (hg_bound t).trans (by rw [Set.indicator_apply]; split_ifs <;> linarith)
    have hint_le := integral_mono hg_int
      ((integrable_const (m : ℝ)).indicator measurableSet_Icc) hg_bound
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul] at hint_le
    have hmeas_I : (ProbabilityTheory.gaussianReal 0 1).real I ≤ 2 * (m : ℝ)⁻¹ := by
      rw [Measure.real_def, ProbabilityTheory.gaussianReal_apply_eq_integral 0 one_ne_zero I]
      have hset_le : ∫ t in I, ProbabilityTheory.gaussianPDFReal 0 1 t ≤ ∫ _ in I, (1 : ℝ) := by
        refine setIntegral_mono_on (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn
          (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun t _ ↦ ?_
        rw [ProbabilityTheory.gaussianPDFReal_def]
        have hinv : (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ ≤ 1 := inv_le_one_of_one_le₀
          (Real.one_le_sqrt.mpr (by have := Real.pi_gt_three; norm_num at *; linarith))
        have hexp : Real.exp (-(t - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
            (by positivity))
        exact (mul_le_mul hinv hexp (Real.exp_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have hone : ∫ _ in I, (1 : ℝ) = 2 * (m : ℝ)⁻¹ := by
        rw [setIntegral_const, smul_eq_mul, mul_one,
          Real.volume_real_Icc_of_le (by linarith [inv_pos.mpr hm_pos])]; ring
      exact (ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun t _ ↦
        ProbabilityTheory.gaussianPDFReal_nonneg 0 1 t)).trans_le (hset_le.trans_eq hone)
    have hm_inv : (ProbabilityTheory.gaussianReal 0 1).real I * (m : ℝ) ≤ 2 :=
      (mul_le_mul_of_nonneg_right hmeas_I hm_pos.le).trans_eq (by field_simp [hm_pos.ne'])
    nlinarith [hint_le, hm_inv]
  have hbdd_m : BddBelow ((fun z' ↦ penalizedStrategyCost ν θ (fun r ↦ γ * Real.relu r)
      (Empty.elim : Empty → (Fin 1 → ℝ) →ᵇ ℝ) Empty.elim 0
      (realizeReLuStrategy z').1 (realizeReLuStrategy z').2) '' reluParamCube 1 m Empty) := by
    refine ((isCompact_closedBall (0 : ReLuStrategyParams 1 m Empty) (m : ℝ)).image_of_continuousOn
      ?_).bddBelow
    simp_rw [penalizedStrategyCost_scale_eq_penalizedObj ν θ Real.relu γ Empty.elim Empty.elim 0]
    exact (continuous_objParam ν Empty.elim).continuousOn.add
      (continuousOn_const.mul (continuousOn_penParam θ Empty.elim 0))
  have hcsInf : compactReLuPenalizedPrice ν θ γ m Empty.elim Empty.elim 0 ≤
      penalizedStrategyCost ν θ (fun r ↦ γ * Real.relu r) Empty.elim Empty.elim 0
        (realizeReLuStrategy z).1 (realizeReLuStrategy z).2 := csInf_le hbdd_m ⟨z, hz_mem, rfl⟩
  rw [penalizedStrategyCost_def, hcost] at hcsInf; linarith

/-- For any fixed `γ > 0`, `compactReLuPenalizedPrice` with the linear ReLU penalty diverges to
`-∞` as `m → ∞` in the 1-asset Dirac-at-zero market with standard Gaussian reference `θ`. -/
theorem tendsto_compactReLuPenalizedPrice_atBot_of_fixed_gamma {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun m ↦ compactReLuPenalizedPrice (fun _ : Fin 1 ↦ Measure.dirac 0)
      ((ProbabilityTheory.gaussianReal 0 1).map (fun t (_ : Fin 1) ↦ t)) γ m
      (Empty.elim : Empty → (Fin 1 → ℝ) →ᵇ ℝ) Empty.elim 0) atTop atBot := by
  obtain ⟨M, hM⟩ := compactReLuPenalizedPrice_unbounded_below_linear_fixed_gamma hγ
  have hneg : Tendsto (fun m : ℕ ↦ -(m : ℝ) / 2) atTop atBot := by
    have hhalf : Tendsto (fun m : ℕ ↦ (m : ℝ) / 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2)
    simpa [Function.comp_def, neg_div] using tendsto_neg_atTop_atBot.comp hhalf
  refine tendsto_atBot_mono' _ ?_ hneg
  filter_upwards [eventually_ge_atTop M] with m hm; exact hM m hm

end FixedGammaDivergence
end Papers.arxiv_2404_02343
end
