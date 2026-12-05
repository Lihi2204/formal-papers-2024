module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack M. Buckingham, Ivo Couckuyt, Juergen
   Branke, "Bayesian Optimization for Non-Convex Two-Stage Stochastic Optimization Problems",
   arXiv:2408.17387 (v1), https://arxiv.org/abs/2408.17387. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Martingale.Basic
public import Papers.arxiv_2408_17387.PosteriorProcess

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Joint Knowledge Gradient, Residual Uncertainty, and Uniform Convergence to Zero

Formalizes Section 3 and Appendices A.1–A.2 of `arXiv:2408.17387v1`: deterministic and stochastic
joint knowledge gradient (`jointKGDet`, `jointKG`), cross-covariance (`twoStageCrossCov`), the
advantage Markov bound (Claim L1258 / Prop. `thm:app-kbar-constant`), measurable bound attainment
(Lemmas `thm:app-fbar-attains-bound`, `thm:app-mubar-attains-bound`), finite moments of $\sup |f|$
(Lemma `thm:app-supf-finite-moments`), joint KG non-negativity (Prop. `thm:joint-kg-nonnegative` /
`thm:app-jointkg-nonneg`), residual uncertainty (`residualUncertainty`, Def.
`defn:app-residual-uncert`, Lemma `thm:resid-uncert-well-def`, Remarks
`rmk:app-joint-kg-and-resudual-uncertainty` and `rmk:nonneg-sup-mart`), and almost sure uniform
convergence of joint KG to zero (Theorem `thm:app-joint-kg-to-zero`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2408_17387

open MeasureTheory ProbabilityTheory TopologicalSpace Filter
open scoped ENNReal NNReal Real Topology ProbabilityTheory

/-! ### Core Definitions -/

section CoreDefs

variable {X Y U Ω : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace U]

private lemma krigingMeanReparam_eq_add_smul (μ : C(X × Y × U, ℝ))
    (k : C((X × Y × U) × (X × Y × U), ℝ)) (σSq : ℝ) (xCand : X × Y × U) (z : ℝ) :
    krigingMeanReparam μ k σSq xCand z = μ + z • krigingStdWeight k σSq xCand := by
  ext t; simp only [krigingMeanReparam_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    smul_eq_mul]; ring

variable [MeasurableSpace U]

/-- Two-stage cross-covariance $\int_U k((x, g(u'), u'), \tilde{x})\,d\nu(u')$. -/
noncomputable def twoStageCrossCov (ν : Measure U) (k : C((X × Y × U) × (X × Y × U), ℝ))
    (x : X) (g : U → Y) (xCand : X × Y × U) : ℝ :=
  ∫ u', k ((x, g u', u'), xCand) ∂ν

theorem twoStageCrossCov_def (ν : Measure U) (k : C((X × Y × U) × (X × Y × U), ℝ))
    (x : X) (g : U → Y) (xCand : X × Y × U) :
    twoStageCrossCov ν k x g xCand = ∫ u', k ((x, g u', u'), xCand) ∂ν := by rfl

theorem twoStageObj_krigingStdWeight_eq (ν : Measure U)
    (k : C((X × Y × U) × (X × Y × U), ℝ)) (σSq : ℝ) (xCand : X × Y × U) (x : X) (g : U → Y) :
    twoStageObj ν (krigingStdWeight k σSq xCand) x g =
      twoStageCrossCov ν k x g xCand / Real.sqrt (k (xCand, xCand) + σSq) := by
  rw [twoStageObj_def, twoStageCrossCov_def]; simp only [krigingStdWeight_apply]
  exact integral_div _ _

/-- Deterministic joint knowledge gradient evaluated at posterior mean $\mu$, covariance $k$,
noise variance $\sigma^2$, and candidate $\tilde{x}$. -/
noncomputable def jointKGDet (ν : Measure U) (μ : C(X × Y × U, ℝ))
    (k : C((X × Y × U) × (X × Y × U), ℝ)) (σSq : ℝ) (xCand : X × Y × U) : ℝ :=
  (∫ z, twoStageMax ν (krigingMeanReparam μ k σSq xCand z) ∂(gaussianReal 0 1)) - twoStageMax ν μ

theorem jointKGDet_def (ν : Measure U) (μ : C(X × Y × U, ℝ))
    (k : C((X × Y × U) × (X × Y × U), ℝ)) (σSq : ℝ) (xCand : X × Y × U) :
    jointKGDet ν μ k σSq xCand =
      (∫ z, twoStageMax ν (krigingMeanReparam μ k σSq xCand z) ∂(gaussianReal 0 1)) -
        twoStageMax ν μ := by rfl

/-- Stochastic joint knowledge gradient $\alpha_{\mathrm{jKG}}^n(\tilde{x})(\omega)$ defined via
the recursive kriging posterior $(\mu_n, k_n)$. -/
noncomputable def jointKG (ν : Measure U) (μ₀ : C(X × Y × U, ℝ))
    (k₀ : C((X × Y × U) × (X × Y × U), ℝ)) (σ : ℝ) (f : Ω → C(X × Y × U, ℝ))
    (xDesign : ℕ → Ω → X × Y × U) (ε : ℕ → Ω → ℝ) (n : ℕ) (xCand : X × Y × U) (ω : Ω) : ℝ :=
  jointKGDet ν (krigingMean μ₀ k₀ σ f xDesign ε n ω) (krigingCov k₀ σ xDesign n ω) (σ ^ 2) xCand

theorem jointKG_def (ν : Measure U) (μ₀ : C(X × Y × U, ℝ))
    (k₀ : C((X × Y × U) × (X × Y × U), ℝ)) (σ : ℝ) (f : Ω → C(X × Y × U, ℝ))
    (xDesign : ℕ → Ω → X × Y × U) (ε : ℕ → Ω → ℝ) (n : ℕ) (xCand : X × Y × U) (ω : Ω) :
    jointKG ν μ₀ k₀ σ f xDesign ε n xCand ω =
      jointKGDet ν (krigingMean μ₀ k₀ σ f xDesign ε n ω)
        (krigingCov k₀ σ xDesign n ω) (σ ^ 2) xCand := by rfl

/-- Residual uncertainty $H_n(\omega) = P[\max \bar{f} \mid \mathcal{F}_n](\omega) -
\max \overline{\mu_n}(\omega)$. -/
noncomputable def residualUncertainty (ν : Measure U) {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (μ₀ : C(X × Y × U, ℝ))
    (k₀ : C((X × Y × U) × (X × Y × U), ℝ)) (σ : ℝ) (f : Ω → C(X × Y × U, ℝ))
    (xDesign : ℕ → Ω → X × Y × U) (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  P[fun ω' ↦ twoStageMax ν (f ω') | ℱ n] ω - twoStageMax ν (krigingMean μ₀ k₀ σ f xDesign ε n ω)

theorem residualUncertainty_def (ν : Measure U) {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (μ₀ : C(X × Y × U, ℝ))
    (k₀ : C((X × Y × U) × (X × Y × U), ℝ)) (σ : ℝ) (f : Ω → C(X × Y × U, ℝ))
    (xDesign : ℕ → Ω → X × Y × U) (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    residualUncertainty ν ℱ P μ₀ k₀ σ f xDesign ε n ω =
      P[fun ω' ↦ twoStageMax ν (f ω') | ℱ n] ω -
        twoStageMax ν (krigingMean μ₀ k₀ σ f xDesign ε n ω) := by rfl

end CoreDefs

/-! ### Finite Moments of `sup |f|` and Uniform Bounds -/

section MomentsAndBounds

private lemma integrable_id_stdGaussian : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl

private lemma integrable_abs_stdGaussian : Integrable (fun z : ℝ ↦ |z|) (gaussianReal 0 1) := by
  simpa only [Real.norm_eq_abs] using integrable_id_stdGaussian.norm

/-- On a compact nonempty topological space $T$, $\sup_{t \in T} |h(t)| = \|h\|$. -/
theorem iSup_abs_eq_norm_continuousMap {T : Type*} [TopologicalSpace T] [CompactSpace T]
    [Nonempty T] (h : C(T, ℝ)) : (⨆ t : T, |h t|) = ‖h‖ := by
  have hbdd : BddAbove (Set.range fun t : T ↦ |h t|) :=
    ⟨‖h‖, by rintro _ ⟨t, rfl⟩; simpa [Real.norm_eq_abs] using h.norm_coe_le_norm t⟩
  refine le_antisymm (ciSup_le fun t ↦ by simpa [Real.norm_eq_abs] using h.norm_coe_le_norm t) ?_
  rw [ContinuousMap.norm_le _
    (le_trans (abs_nonneg (h (Classical.arbitrary T))) (le_ciSup hbdd (Classical.arbitrary T)))]
  intro t; rw [Real.norm_eq_abs]; exact le_ciSup hbdd t

/-- For a continuous-path Gaussian process $f$ on a compact second-countable locally compact
nonempty space $T$ and any $p \ge 0$, $(\sup_t |f(t)|)^p$ is $P$-integrable. -/
theorem integrable_iSup_abs_rpow_of_isGaussianProcess {T Ω : Type*}
    [TopologicalSpace T] [CompactSpace T] [SecondCountableTopology T] [LocallyCompactSpace T]
    [Nonempty T] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {f : Ω → C(T, ℝ)}
    (hf : IsGaussianProcess (fun t ω ↦ f ω t) P) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun ω ↦ (⨆ t : T, |f ω t|) ^ p) P := by
  simp_rw [iSup_abs_eq_norm_continuousMap]; exact hf.integrable_norm_rpow_continuousMap hp

/-- For a continuous-path Gaussian process $f$ on a compact second-countable locally compact
nonempty space $T$ and any $p \ge 0$, the Lebesgue integral
$\int^- (\sup_t |f(t)|)^p\, dP$ is finite. -/
theorem lintegral_iSup_abs_rpow_lt_top {T Ω : Type*}
    [TopologicalSpace T] [CompactSpace T] [SecondCountableTopology T] [LocallyCompactSpace T]
    [Nonempty T] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {f : Ω → C(T, ℝ)}
    (hf : IsGaussianProcess (fun t ω ↦ f ω t) P) {p : ℝ} (hp : 0 ≤ p) :
    ∫⁻ ω, ENNReal.ofReal ((⨆ t : T, |f ω t|) ^ p) ∂P < ⊤ := by
  rw [show (fun ω ↦ ENNReal.ofReal ((⨆ t : T, |f ω t|) ^ p)) =
      fun ω ↦ ‖(⨆ t : T, |f ω t|) ^ p‖ₑ by
    ext ω; rw [iSup_abs_eq_norm_continuousMap,
      Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]]
  exact (integrable_iSup_abs_rpow_of_isGaussianProcess hf hp).hasFiniteIntegral

theorem twoStageObj_krigingMeanReparam {X Y U : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    (ν : Measure U) [IsFiniteMeasure ν] (μ : C(X × Y × U, ℝ))
    (k : C((X × Y × U) × (X × Y × U), ℝ)) (σSq : ℝ) (xCand : X × Y × U) (z : ℝ)
    (x : X) {g : U → Y} (hg : Measurable g) :
    twoStageObj ν (krigingMeanReparam μ k σSq xCand z) x g =
      twoStageObj ν μ x g +
        (twoStageCrossCov ν k x g xCand / Real.sqrt (k (xCand, xCand) + σSq)) * z := by
  rw [krigingMeanReparam_eq_add_smul, twoStageObj_add ν _ _ x hg, twoStageObj_smul,
    twoStageObj_krigingStdWeight_eq, mul_comm]

variable {X Y U Ω : Type*}
  [MetricSpace X] [CompactSpace X] [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
  [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
  (ν : Measure U) [IsProbabilityMeasure ν]

private lemma abs_twoStageMax_krigingMeanReparam_sub_le (μ : C(X × Y × U, ℝ))
    {k : C((X × Y × U) × (X × Y × U), ℝ)} (hk : IsSymmetricPSD k)
    {σSq : ℝ} (hσ : 0 ≤ σSq) (xCand : X × Y × U) (z : ℝ) :
    |twoStageMax ν (krigingMeanReparam μ k σSq xCand z) - twoStageMax ν μ| ≤
      Real.sqrt ‖k‖ * |z| := by
  calc |twoStageMax ν (krigingMeanReparam μ k σSq xCand z) - twoStageMax ν μ|
      ≤ ‖krigingMeanReparam μ k σSq xCand z - μ‖ := abs_twoStageMax_sub_le ν _ μ
    _ = |z| * ‖krigingStdWeight k σSq xCand‖ := by
        rw [krigingMeanReparam_eq_add_smul, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    _ ≤ |z| * Real.sqrt ‖k‖ := mul_le_mul_of_nonneg_left
        (norm_krigingStdWeight_le hk hσ xCand) (abs_nonneg z)
    _ = Real.sqrt ‖k‖ * |z| := mul_comm _ _

theorem integrable_twoStageMax_krigingMeanReparam (μ : C(X × Y × U, ℝ))
    {k : C((X × Y × U) × (X × Y × U), ℝ)} (hk : IsSymmetricPSD k)
    {σSq : ℝ} (hσ : 0 ≤ σSq) (xCand : X × Y × U) :
    Integrable (fun z : ℝ ↦ twoStageMax ν (krigingMeanReparam μ k σSq xCand z))
      (gaussianReal 0 1) := by
  have hcont : Continuous (fun z : ℝ ↦ twoStageMax ν (krigingMeanReparam μ k σSq xCand z)) := by
    simp_rw [krigingMeanReparam_eq_add_smul]
    exact (continuous_twoStageMax ν).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  refine ((integrable_const |twoStageMax ν μ|).add
    (integrable_abs_stdGaussian.const_mul (Real.sqrt ‖k‖))).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
      linarith [abs_twoStageMax_krigingMeanReparam_sub_le ν μ hk hσ xCand z,
        abs_sub_abs_le_abs_sub (twoStageMax ν (krigingMeanReparam μ k σSq xCand z))
          (twoStageMax ν μ)])

theorem jointKGDet_le_sqrt_norm_mul (μ : C(X × Y × U, ℝ))
    {k : C((X × Y × U) × (X × Y × U), ℝ)} (hk : IsSymmetricPSD k)
    {σSq : ℝ} (hσ : 0 ≤ σSq) (xCand : X × Y × U) :
    jointKGDet ν μ k σSq xCand ≤ Real.sqrt ‖k‖ * ∫ z : ℝ, |z| ∂(gaussianReal 0 1) := by
  have hint := integrable_twoStageMax_krigingMeanReparam ν μ hk hσ xCand
  rw [jointKGDet_def, show twoStageMax ν μ = ∫ _z : ℝ, twoStageMax ν μ ∂(gaussianReal 0 1) by simp,
    ← integral_sub hint (integrable_const _), ← integral_const_mul]
  exact integral_mono (hint.sub (integrable_const _))
    (integrable_abs_stdGaussian.const_mul (Real.sqrt ‖k‖)) fun z ↦
    le_trans (le_abs_self _) (abs_twoStageMax_krigingMeanReparam_sub_le ν μ hk hσ xCand z)

theorem bddAbove_range_jointKGDet (μ : C(X × Y × U, ℝ))
    {k : C((X × Y × U) × (X × Y × U), ℝ)} (hk : IsSymmetricPSD k) {σSq : ℝ} (hσ : 0 ≤ σSq) :
    BddAbove (Set.range fun xCand : X × Y × U ↦ jointKGDet ν μ k σSq xCand) :=
  ⟨Real.sqrt ‖k‖ * ∫ z : ℝ, |z| ∂(gaussianReal 0 1), by
    rintro _ ⟨xCand, rfl⟩; exact jointKGDet_le_sqrt_norm_mul ν μ hk hσ xCand⟩

theorem jointKG_le_sqrt_norm_mul (μ₀ : C(X × Y × U, ℝ))
    {k₀ : C((X × Y × U) × (X × Y × U), ℝ)} (hk₀ : IsSymmetricPSD k₀) (σ : ℝ)
    (f : Ω → C(X × Y × U, ℝ)) (xDesign : ℕ → Ω → X × Y × U) (ε : ℕ → Ω → ℝ)
    (n : ℕ) (xCand : X × Y × U) (ω : Ω) :
    jointKG ν μ₀ k₀ σ f xDesign ε n xCand ω ≤
      Real.sqrt ‖k₀‖ * ∫ z : ℝ, |z| ∂(gaussianReal 0 1) := by
  rw [jointKG_def]
  exact le_trans (jointKGDet_le_sqrt_norm_mul ν _ (isSymmetricPSD_krigingCov hk₀ σ xDesign n ω)
    (sq_nonneg σ) xCand) (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (norm_krigingCov_le_prior hk₀ σ xDesign n ω))
      (integral_nonneg fun _ ↦ abs_nonneg _))

theorem bddAbove_range_jointKG (μ₀ : C(X × Y × U, ℝ))
    {k₀ : C((X × Y × U) × (X × Y × U), ℝ)} (hk₀ : IsSymmetricPSD k₀) (σ : ℝ)
    (f : Ω → C(X × Y × U, ℝ)) (xDesign : ℕ → Ω → X × Y × U) (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    BddAbove (Set.range fun xCand : X × Y × U ↦ jointKG ν μ₀ k₀ σ f xDesign ε n xCand ω) :=
  ⟨Real.sqrt ‖k₀‖ * ∫ z : ℝ, |z| ∂(gaussianReal 0 1), by
    rintro _ ⟨xCand, rfl⟩; exact jointKG_le_sqrt_norm_mul ν μ₀ hk₀ σ f xDesign ε n xCand ω⟩

theorem integrable_twoStageMax_f [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → C(X × Y × U, ℝ)} (hf : IsGaussianProcess (fun t ω ↦ f ω t) P) :
    Integrable (fun ω ↦ twoStageMax ν (f ω)) P :=
  hf.integrable_continuousMap.norm.mono'
    ((continuous_twoStageMax ν).comp_aestronglyMeasurable hf.aestronglyMeasurable_continuousMap)
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact abs_twoStageMax_le_norm ν (f ω))

private lemma integrable_twoStageMax_condExp {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} (hm : m ≤ mΩ) (f : Ω → C(X × Y × U, ℝ)) :
    Integrable (fun ω ↦ twoStageMax ν (P[f | m] ω)) P :=
  integrable_condExp.norm.mono' ((continuous_twoStageMax ν).comp_stronglyMeasurable
    (stronglyMeasurable_condExp.mono hm)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact abs_twoStageMax_le_norm ν _)

end MomentsAndBounds

/-! ### Non-Negativity, Markov Bound, Bound Attainment, and Measurability -/

section BorelTwoStageProps

variable {X Y U Ω : Type*}
  [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [CompactSpace Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
  [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
  (ν : Measure U) [IsProbabilityMeasure ν]

private lemma integrable_and_integral_twoStageObj_opt (μ : C(X × Y × U, ℝ))
    (k : C((X × Y × U) × (X × Y × U), ℝ)) (σSq : ℝ) (xCand : X × Y × U) :
    Integrable (fun z ↦ twoStageObj ν (krigingMeanReparam μ k σSq xCand z)
      (optDesign ν μ) (fun u ↦ optPolicy ν (μ, u))) (gaussianReal 0 1) ∧
    ∫ z, twoStageObj ν (krigingMeanReparam μ k σSq xCand z)
      (optDesign ν μ) (fun u ↦ optPolicy ν (μ, u)) ∂(gaussianReal 0 1) = twoStageMax ν μ := by
  simp_rw [twoStageObj_krigingMeanReparam ν μ k σSq xCand _ _ (measurable_optPolicy_right ν μ),
    twoStageObj_optDesign_optPolicy ν μ]
  refine ⟨(integrable_const _).add (integrable_id_stdGaussian.const_mul _), ?_⟩
  rw [integral_add (integrable_const _) (integrable_id_stdGaussian.const_mul _),
    integral_const_mul, show (∫ z : ℝ, z ∂(gaussianReal 0 1)) = 0 from integral_id_gaussianReal]
  simp

theorem jointKGDet_nonneg (μ : C(X × Y × U, ℝ))
    {k : C((X × Y × U) × (X × Y × U), ℝ)} (hk : IsSymmetricPSD k)
    {σSq : ℝ} (hσ : 0 ≤ σSq) (xCand : X × Y × U) :
    0 ≤ jointKGDet ν μ k σSq xCand := by
  obtain ⟨hint, heq⟩ := integrable_and_integral_twoStageObj_opt ν μ k σSq xCand
  have hle := integral_mono hint (integrable_twoStageMax_krigingMeanReparam ν μ hk hσ xCand)
    fun z ↦ twoStageObj_le_twoStageMax ν _ _ _ (measurable_optPolicy_right ν μ)
  rw [jointKGDet_def, ← heq]; linarith

theorem jointKG_nonneg (μ₀ : C(X × Y × U, ℝ))
    {k₀ : C((X × Y × U) × (X × Y × U), ℝ)} (hk₀ : IsSymmetricPSD k₀) (σ : ℝ)
    (f : Ω → C(X × Y × U, ℝ)) (xDesign : ℕ → Ω → X × Y × U) (ε : ℕ → Ω → ℝ)
    (n : ℕ) (xCand : X × Y × U) (ω : Ω) :
    0 ≤ jointKG ν μ₀ k₀ σ f xDesign ε n xCand ω := by
  rw [jointKG_def]
  exact jointKGDet_nonneg ν _ (isSymmetricPSD_krigingCov hk₀ σ xDesign n ω) (sq_nonneg σ) xCand

theorem measurable_jointKGDet (σSq : ℝ) :
    Measurable (fun q : C(X × Y × U, ℝ) × C((X × Y × U) × (X × Y × U), ℝ) × (X × Y × U) ↦
      jointKGDet ν q.1 q.2.1 σSq q.2.2) := by
  let Q := C(X × Y × U, ℝ) × C((X × Y × U) × (X × Y × U), ℝ) × (X × Y × U)
  have hF : StronglyMeasurable (fun p : Q × ℝ ↦
      twoStageMax ν (krigingMeanReparam p.1.1 p.1.2.1 σSq p.1.2.2 p.2)) :=
    ((continuous_twoStageMax ν).measurable.comp ((measurable_krigingMeanReparam σSq).comp
      ((measurable_fst.comp measurable_fst).prodMk
        (((measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk
          (((measurable_snd.comp (measurable_snd.comp measurable_fst))).prodMk
            measurable_snd))))).stronglyMeasurable
  simp_rw [jointKGDet_def]
  exact (hF.integral_prod_right' (ν := gaussianReal 0 1)).measurable.sub
    ((continuous_twoStageMax ν).measurable.comp measurable_fst)

/-- Deterministic Markov bound for the one-step advantage variable under a standard normal
innovation. -/
theorem mul_gaussianReal_real_advantage_gt_le_jointKGDet (μ : C(X × Y × U, ℝ))
    {k : C((X × Y × U) × (X × Y × U), ℝ)} (hk : IsSymmetricPSD k)
    {σSq : ℝ} (hσ : 0 ≤ σSq) (xCand : X × Y × U) (x' : X) {g' : U → Y} (hg' : Measurable g')
    (δ : ℝ) :
    δ * (gaussianReal 0 1).real {z : ℝ |
      δ < (twoStageObj ν μ x' g' - twoStageMax ν μ) +
        ((twoStageCrossCov ν k x' g' xCand -
          twoStageCrossCov ν k (optDesign ν μ) (fun u ↦ optPolicy ν (μ, u)) xCand) /
          Real.sqrt (k (xCand, xCand) + σSq)) * z} ≤
      jointKGDet ν μ k σSq xCand := by
  obtain ⟨hint_star, hstar_int⟩ := integrable_and_integral_twoStageObj_opt ν μ k σSq xCand
  set S : Set ℝ := {z : ℝ | δ < (twoStageObj ν μ x' g' - twoStageMax ν μ) +
    ((twoStageCrossCov ν k x' g' xCand -
      twoStageCrossCov ν k (optDesign ν μ) (fun u ↦ optPolicy ν (μ, u)) xCand) /
      Real.sqrt (k (xCand, xCand) + σSq)) * z}
  have hS : MeasurableSet S := (isOpen_lt continuous_const
    (continuous_const.add (continuous_const.mul continuous_id))).measurableSet
  have hmono := integral_mono ((integrable_const δ).indicator hS)
    ((integrable_twoStageMax_krigingMeanReparam ν μ hk hσ xCand).sub hint_star) (fun z ↦ by
      dsimp only [Pi.sub_apply]; by_cases hz : z ∈ S
      · rw [Set.indicator_of_mem hz]
        have hadv : (twoStageObj ν μ x' g' - twoStageMax ν μ) +
            ((twoStageCrossCov ν k x' g' xCand -
              twoStageCrossCov ν k (optDesign ν μ) (fun u ↦ optPolicy ν (μ, u)) xCand) /
              Real.sqrt (k (xCand, xCand) + σSq)) * z =
            twoStageObj ν (krigingMeanReparam μ k σSq xCand z) x' g' -
              twoStageObj ν (krigingMeanReparam μ k σSq xCand z) (optDesign ν μ)
                (fun u ↦ optPolicy ν (μ, u)) := by
          rw [twoStageObj_krigingMeanReparam ν μ k σSq xCand z x' hg',
            twoStageObj_krigingMeanReparam ν μ k σSq xCand z _ (measurable_optPolicy_right ν μ),
            twoStageObj_optDesign_optPolicy ν μ]; ring
        have hlt : δ < _ := hz
        linarith [twoStageObj_le_twoStageMax ν (krigingMeanReparam μ k σSq xCand z) x' g' hg']
      · rw [Set.indicator_of_notMem hz]
        exact sub_nonneg.mpr (twoStageObj_le_twoStageMax ν _ _ _ (measurable_optPolicy_right ν μ)))
  dsimp only [Pi.sub_apply] at hmono
  rw [integral_indicator_const δ hS, smul_eq_mul, mul_comm,
    integral_sub (integrable_twoStageMax_krigingMeanReparam ν μ hk hσ xCand) hint_star,
    hstar_int, ← jointKGDet_def] at hmono
  exact hmono

/-- Divided form of `mul_gaussianReal_real_advantage_gt_le_jointKGDet` for $\delta > 0$. -/
theorem gaussianReal_real_advantage_gt_le_jointKGDet_div (μ : C(X × Y × U, ℝ))
    {k : C((X × Y × U) × (X × Y × U), ℝ)} (hk : IsSymmetricPSD k)
    {σSq : ℝ} (hσ : 0 ≤ σSq) (xCand : X × Y × U) (x' : X) {g' : U → Y} (hg' : Measurable g')
    {δ : ℝ} (hδ : 0 < δ) :
    (gaussianReal 0 1).real {z : ℝ |
      δ < (twoStageObj ν μ x' g' - twoStageMax ν μ) +
        ((twoStageCrossCov ν k x' g' xCand -
          twoStageCrossCov ν k (optDesign ν μ) (fun u ↦ optPolicy ν (μ, u)) xCand) /
          Real.sqrt (k (xCand, xCand) + σSq)) * z} ≤
      jointKGDet ν μ k σSq xCand / δ :=
  (le_div_iff₀' hδ).mpr (mul_gaussianReal_real_advantage_gt_le_jointKGDet ν μ hk hσ xCand x' hg' δ)

/-- General measurable attainment of upper and lower bounds for any measurable continuous-path
process $h : \Omega \to C(X \times Y \times U, \mathbb{R})$. -/
theorem twoStageObj_attains_bounds_process {m : MeasurableSpace Ω}
    {h : Ω → C(X × Y × U, ℝ)} (hh : Measurable[m] h) :
    (∀ ω x g, |twoStageObj ν (h ω) x g| ≤ ‖h ω‖) ∧
    ∃ (xMax xMin : Ω → X) (gMax gMin : Ω × U → Y),
      Measurable[m] xMax ∧ Measurable[m] xMin ∧
      @Measurable (Ω × U) Y (m.prod inferInstance) _ gMax ∧
      @Measurable (Ω × U) Y (m.prod inferInstance) _ gMin ∧
      (∀ ω, Measurable (fun u ↦ gMax (ω, u)) ∧ Measurable (fun u ↦ gMin (ω, u))) ∧
      (∀ ω, twoStageObj ν (h ω) (xMax ω) (fun u ↦ gMax (ω, u)) = twoStageMax ν (h ω) ∧
        twoStageObj ν (h ω) (xMin ω) (fun u ↦ gMin (ω, u)) = twoStageMin ν (h ω)) ∧
      (∀ ω x g, Measurable g →
        twoStageObj ν (h ω) (xMin ω) (fun u ↦ gMin (ω, u)) ≤ twoStageObj ν (h ω) x g ∧
        twoStageObj ν (h ω) x g ≤ twoStageObj ν (h ω) (xMax ω) (fun u ↦ gMax (ω, u))) := by
  have hpair : @Measurable (Ω × U) (C(X × Y × U, ℝ) × U) (m.prod inferInstance) _
      (fun p ↦ (h p.1, p.2)) := (hh.comp (@measurable_fst Ω U m _)).prodMk (@measurable_snd Ω U m _)
  refine ⟨fun ω x g ↦ abs_twoStageObj_le_norm ν (h ω) x g, fun ω ↦ optDesign ν (h ω),
    fun ω ↦ optMinDesign ν (h ω), fun p ↦ optPolicy ν (h p.1, p.2),
    fun p ↦ optMinPolicy ν (h p.1, p.2), (measurable_optDesign ν).comp hh,
    (measurable_optMinDesign ν).comp hh, (measurable_optPolicy ν).comp hpair,
    (measurable_optMinPolicy ν).comp hpair,
    fun ω ↦ ⟨measurable_optPolicy_right ν (h ω), measurable_optMinPolicy_right ν (h ω)⟩,
    fun ω ↦ ⟨twoStageObj_optDesign_optPolicy ν (h ω),
      twoStageObj_optMinDesign_optMinPolicy ν (h ω)⟩, fun ω x g hg ↦ by
    rw [twoStageObj_optMinDesign_optMinPolicy, twoStageObj_optDesign_optPolicy]
    exact ⟨twoStageMin_le_twoStageObj ν (h ω) x g hg, twoStageObj_le_twoStageMax ν (h ω) x g hg⟩⟩

/-- Boundedness and measurable bound attainment for $\bar{f}$ via measurable optimal designs and
Borel-measurable control policies. -/
theorem fbar_attains_bounds [mΩ : MeasurableSpace Ω] {f : Ω → C(X × Y × U, ℝ)}
    (hf_meas : Measurable[mΩ] f) :
    (∀ ω x g, |twoStageObj ν (f ω) x g| ≤ ‖f ω‖) ∧
    ∃ (xMax xMin : Ω → X) (gMax gMin : Ω × U → Y),
      Measurable[mΩ] xMax ∧ Measurable[mΩ] xMin ∧
      @Measurable (Ω × U) Y (mΩ.prod inferInstance) _ gMax ∧
      @Measurable (Ω × U) Y (mΩ.prod inferInstance) _ gMin ∧
      (∀ ω, Measurable (fun u ↦ gMax (ω, u)) ∧ Measurable (fun u ↦ gMin (ω, u))) ∧
      (∀ ω, twoStageObj ν (f ω) (xMax ω) (fun u ↦ gMax (ω, u)) = twoStageMax ν (f ω) ∧
        twoStageObj ν (f ω) (xMin ω) (fun u ↦ gMin (ω, u)) = twoStageMin ν (f ω)) ∧
      (∀ ω x g, Measurable g →
        twoStageObj ν (f ω) (xMin ω) (fun u ↦ gMin (ω, u)) ≤ twoStageObj ν (f ω) x g ∧
        twoStageObj ν (f ω) x g ≤ twoStageObj ν (f ω) (xMax ω) (fun u ↦ gMax (ω, u))) :=
  twoStageObj_attains_bounds_process ν hf_meas

/-- Conditional Jensen inequality for `twoStageMax` on any sub-$\sigma$-algebra $m$:
$\max \overline{P[f \mid m]} \le P[\max \bar{f} \mid m]$ almost surely. -/
theorem twoStageMax_condExp_le_condExp_twoStageMax_ae {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} {f : Ω → C(X × Y × U, ℝ)}
    (hf : IsGaussianProcess (fun t ω ↦ f ω t) P) :
    (fun ω ↦ twoStageMax ν (P[f | m] ω)) ≤ᵐ[P] P[fun ω' ↦ twoStageMax ν (f ω') | m] := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense C(X × Y × U, ℝ)
  have : Countable D := hD_count.to_subtype
  have hsingle : ∀ h : D, ∀ᵐ ω ∂P, twoStageObj ν (P[f | m] ω) (optDesign ν h.1)
      (fun u ↦ optPolicy ν (h.1, u)) ≤ P[fun ω' ↦ twoStageMax ν (f ω') | m] ω := fun h ↦ by
    have hgh := measurable_optPolicy_right ν h.1
    have hint : Integrable (fun ω ↦ twoStageObj ν (f ω) (optDesign ν h.1)
        (fun u ↦ optPolicy ν (h.1, u))) P := by
      simpa only [Function.comp_def, twoStageObjCLM_apply] using
        (twoStageObjCLM ν (optDesign ν h.1) _ hgh).integrable_comp hf.integrable_continuousMap
    filter_upwards [condExp_twoStageObj_eq_condExp ν (m := m) hf (optDesign ν h.1) hgh,
      condExp_mono hint (integrable_twoStageMax_f ν hf) (Filter.Eventually.of_forall fun ω ↦
        twoStageObj_le_twoStageMax ν (f ω) _ _ hgh)] with ω h1 h2; rwa [← h1]
  filter_upwards [ae_all_iff.mpr hsingle] with ω hω
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨h, hdist, hD⟩ := Metric.dense_iff.mp hD_dense (P[f | m] ω) (ε / 2) (half_pos hε)
  rw [Metric.mem_ball, dist_eq_norm] at hdist
  have h1 : twoStageMax ν (P[f | m] ω) - twoStageMax ν h ≤ ‖h - P[f | m] ω‖ := by
    rw [norm_sub_rev]; exact le_trans (le_abs_self _) (abs_twoStageMax_sub_le ν _ h)
  linarith [hω ⟨h, hD⟩, twoStageObj_optDesign_optPolicy ν h, le_trans (le_abs_self _)
    (abs_twoStageObj_sub_le ν h (P[f | m] ω) (optDesign ν h) (measurable_optPolicy_right ν h))]

private lemma stronglyMeasurable_twoStageMax_krigingMeanStep {m : MeasurableSpace Ω} (σSq : ℝ)
    {μp : Ω → C(X × Y × U, ℝ)} (hμ : Measurable[m] μp)
    {kp : Ω → C((X × Y × U) × (X × Y × U), ℝ)} (hk : Measurable[m] kp)
    {xp : Ω → X × Y × U} (hxp : Measurable[m] xp) :
    @StronglyMeasurable (Ω × ℝ) ℝ _ (m.prod inferInstance)
      (fun p ↦ twoStageMax ν (krigingMeanStep (μp p.1) (kp p.1) σSq (xp p.1) p.2)) :=
  ((continuous_twoStageMax ν).measurable.comp ((measurable_krigingMeanStep σSq).comp
    ((hμ.comp (@measurable_fst Ω ℝ m _)).prodMk ((hk.comp (@measurable_fst Ω ℝ m _)).prodMk
      ((hxp.comp (@measurable_fst Ω ℝ m _)).prodMk (@measurable_snd Ω ℝ m _)))))).stronglyMeasurable

section SeqMeas

variable {ℱ₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hℱ₀ : ℱ₀ ≤ mΩ)
  {f : Ω → C(X × Y × U, ℝ)} (hf_meas : Measurable[mΩ] f)
  {xDesign : ℕ → Ω → X × Y × U} (hx : ∀ k, Measurable[mΩ] (xDesign k))
  {ε : ℕ → Ω → ℝ} (hε : ∀ k, Measurable[mΩ] (ε k))
  (μ₀ : C(X × Y × U, ℝ)) (k₀ : C((X × Y × U) × (X × Y × U), ℝ)) (σ : ℝ)

/-- For every step $n$, the two-stage posterior mean $\bar{\mu}_n$ is bounded and attains its
bounds via $\mathcal{F}_n$-measurable designs and Borel-measurable control policies. -/
theorem mubar_attains_bounds (n : ℕ)
    (hadapt : ∀ k < n, Measurable[seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε k] (xDesign k)) :
    let ℱ := seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε
    let μn := krigingMean μ₀ k₀ σ f xDesign ε n
    (∀ ω x g, |twoStageObj ν (μn ω) x g| ≤ ‖μn ω‖) ∧
    ∃ (xMax xMin : Ω → X) (gMax gMin : Ω × U → Y),
      Measurable[ℱ n] xMax ∧ Measurable[ℱ n] xMin ∧
      @Measurable (Ω × U) Y ((ℱ n).prod inferInstance) _ gMax ∧
      @Measurable (Ω × U) Y ((ℱ n).prod inferInstance) _ gMin ∧
      (∀ ω, Measurable (fun u ↦ gMax (ω, u)) ∧ Measurable (fun u ↦ gMin (ω, u))) ∧
      (∀ ω, twoStageObj ν (μn ω) (xMax ω) (fun u ↦ gMax (ω, u)) = twoStageMax ν (μn ω) ∧
        twoStageObj ν (μn ω) (xMin ω) (fun u ↦ gMin (ω, u)) = twoStageMin ν (μn ω)) ∧
      (∀ ω x g, Measurable g →
        twoStageObj ν (μn ω) (xMin ω) (fun u ↦ gMin (ω, u)) ≤ twoStageObj ν (μn ω) x g ∧
        twoStageObj ν (μn ω) x g ≤ twoStageObj ν (μn ω) (xMax ω) (fun u ↦ gMax (ω, u))) :=
  twoStageObj_attains_bounds_process ν (measurable_krigingMean hℱ₀ hf_meas hx hε μ₀ k₀ σ n hadapt)

theorem measurable_jointKG (n : ℕ) (xCand : X × Y × U)
    (hadapt : ∀ k < n, Measurable[seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε k] (xDesign k)) :
    Measurable[seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε n]
      (jointKG ν μ₀ k₀ σ f xDesign ε n xCand) := by
  rw [show jointKG ν μ₀ k₀ σ f xDesign ε n xCand = fun ω ↦ jointKGDet ν
      (krigingMean μ₀ k₀ σ f xDesign ε n ω) (krigingCov k₀ σ xDesign n ω) (σ ^ 2) xCand by
    ext ω; exact jointKG_def ..]
  exact (measurable_jointKGDet ν (σ ^ 2)).comp
    ((measurable_krigingMean hℱ₀ hf_meas hx hε μ₀ k₀ σ n hadapt).prodMk
      ((measurable_krigingCov hℱ₀ hf_meas hx hε k₀ σ n hadapt).prodMk measurable_const))

theorem measurable_jointKG_xDesign (n : ℕ)
    (hadapt : ∀ k ≤ n, Measurable[seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε k] (xDesign k)) :
    Measurable[seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε n]
      (fun ω ↦ jointKG ν μ₀ k₀ σ f xDesign ε n (xDesign n ω) ω) := by
  have hlt : ∀ k < n, Measurable[seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε k] (xDesign k) :=
    fun k hk ↦ hadapt k (le_of_lt hk)
  simp_rw [jointKG_def]
  exact (measurable_jointKGDet ν (σ ^ 2)).comp
    ((measurable_krigingMean hℱ₀ hf_meas hx hε μ₀ k₀ σ n hlt).prodMk
      ((measurable_krigingCov hℱ₀ hf_meas hx hε k₀ σ n hlt).prodMk (hadapt n le_rfl)))

theorem stronglyMeasurable_residualUncertainty (P : Measure Ω) (n : ℕ)
    (hadapt : ∀ k < n, Measurable[seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε k] (xDesign k)) :
    StronglyMeasurable[seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε n]
      (residualUncertainty ν (seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε) P
        μ₀ k₀ σ f xDesign ε n) := by
  rw [show residualUncertainty ν (seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε) P
      μ₀ k₀ σ f xDesign ε n = fun ω ↦ P[fun ω' ↦ twoStageMax ν (f ω') |
        seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε n] ω -
        twoStageMax ν (krigingMean μ₀ k₀ σ f xDesign ε n ω) by
    ext ω; exact residualUncertainty_def ..]
  exact stronglyMeasurable_condExp.sub ((continuous_twoStageMax ν).comp_stronglyMeasurable
    (measurable_krigingMean hℱ₀ hf_meas hx hε μ₀ k₀ σ n hadapt).stronglyMeasurable)

end SeqMeas

end BorelTwoStageProps

/-! ### Posterior Lookahead Identities, Residual Uncertainty, and Uniform Convergence -/

section TwoStagePosteriorKG

variable {X Y U Ω : Type*}
  [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [CompactSpace Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
  [MetricSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U]
  {ℱ₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  (hℱ₀ : ℱ₀ ≤ mΩ) {f : Ω → C(X × Y × U, ℝ)} (hf_meas : Measurable[mΩ] f)
  (hf : IsGaussianProcess (fun t ω ↦ f ω t) P)
  {xDesign : ℕ → Ω → X × Y × U} (hx : ∀ k, Measurable[mΩ] (xDesign k))
  {ε : ℕ → Ω → ℝ} (hε : ∀ k, Measurable[mΩ] (ε k)) {σ : ℝ}
  (hε_law : ∀ k, HasLaw (ε k) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
  (h_init : Indep (MeasurableSpace.comap f inferInstance ⊔
    ⨆ k, MeasurableSpace.comap (ε k) inferInstance) ℱ₀ P)
  (h_fε : IndepFun f (fun ω k ↦ ε k ω) P) (h_ε : iIndepFun ε P)
  (ν : Measure U) [IsProbabilityMeasure ν]

include hf hε_law h_init h_fε h_ε

theorem integrable_twoStageMax_krigingMean (n : ℕ)
    (hadapt : ∀ k < n, Measurable[seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε k] (xDesign k)) :
    Integrable (fun ω ↦ twoStageMax ν
      (krigingMean hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε n ω)) P :=
  (integrable_twoStageMax_condExp ν
    ((seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε).le n) f).congr
    ((krigingMean_ae_eq_condExp hℱ₀ hf_meas hf hx hε hε_law h_init h_fε h_ε n hadapt).symm.mono
      fun _ hω ↦ by simp only [hω])

theorem integrable_residualUncertainty (n : ℕ)
    (hadapt : ∀ k < n, Measurable[seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε k] (xDesign k)) :
    Integrable (residualUncertainty ν (seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε) P
      hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε n) P := by
  rw [show residualUncertainty ν (seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε) P
      hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε n = fun ω ↦
      P[fun ω' ↦ twoStageMax ν (f ω') | seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε n] ω -
      twoStageMax ν (krigingMean hf.meanContinuousMap hf.covarianceContinuousMap σ
        f xDesign ε n ω) by ext ω; exact residualUncertainty_def ..]
  exact integrable_condExp.sub
    (integrable_twoStageMax_krigingMean hℱ₀ hf_meas hf hx hε hε_law h_init h_fε h_ε ν n hadapt)

/-- Identification of `jointKG` with the conditional-expectation lookahead expression
$P[\max \overline{P[f \mid \mathcal{F}_n \vee \sigma(f(\tilde{x}) + \varepsilon_n)]} \mid
\mathcal{F}_n] - \max \overline{P[f \mid \mathcal{F}_n]}$. -/
theorem jointKG_ae_eq_condExp (n : ℕ)
    (hadapt : ∀ k < n, Measurable[seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε k] (xDesign k))
    (xCand : X × Y × U) :
    jointKG ν hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε n xCand =ᵐ[P]
      fun ω ↦ P[fun ω' ↦ twoStageMax ν
          (P[f | seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε n ⊔
            MeasurableSpace.comap (hypObs f ε n xCand) inferInstance] ω') |
          seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε n] ω -
        twoStageMax ν (P[f | seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε n] ω) := by
  let ℱ := seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε
  have hF := stronglyMeasurable_twoStageMax_krigingMeanStep ν (σ ^ 2)
    (measurable_krigingMean hℱ₀ hf_meas hx hε hf.meanContinuousMap
      hf.covarianceContinuousMap σ n hadapt)
    (measurable_krigingCov hℱ₀ hf_meas hx hε hf.covarianceContinuousMap σ n hadapt)
    (measurable_const (a := xCand))
  have hhyp : Measurable[mΩ] (hypObs f ε n xCand) := by
    rw [show hypObs f ε n xCand = fun ω ↦ f ω xCand + ε n ω by ext ω; exact hypObs_def ..]
    exact ((ContinuousMap.measurable_eval xCand).comp hf_meas).add (hε n)
  have hae := condExp_hypObs_eq_krigingMeanStep hℱ₀ hf_meas hf hx hε hε_law h_init h_fε h_ε
    n hadapt xCand
  have hint := (integrable_twoStageMax_condExp ν (sup_le (ℱ.le n) hhyp.comap_le) f).congr
    (hae.mono fun _ hω ↦ congrArg (twoStageMax ν) hω)
  have hpsd := isSymmetricPSD_krigingCov (isSymmetricPSD_covarianceContinuousMap hf) σ xDesign n
  filter_upwards [condExp_congr_ae (m := ℱ n) (hae.mono fun _ hω ↦ congrArg (twoStageMax ν) hω),
    condExp_comp_hypObs_eq_integral_stdGaussian hℱ₀ hf_meas hf hx hε hε_law h_init h_fε h_ε
      n hadapt xCand hF hint,
    krigingMean_ae_eq_condExp hℱ₀ hf_meas hf hx hε hε_law h_init h_fε h_ε n hadapt] with ω h1 h2 h3
  rw [jointKG_def, jointKGDet_def, h1, h2, ← h3]; congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ congrArg (twoStageMax ν)
    (krigingMeanStep_reparam _ (hpsd ω) (sq_nonneg σ) xCand z).symm)

/-- The conditional-expectation joint knowledge gradient is almost surely non-negative. -/
theorem condExp_jointKG_nonneg_ae (n : ℕ)
    (hadapt : ∀ k < n, Measurable[seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε k] (xDesign k))
    (xCand : X × Y × U) :
    0 ≤ᵐ[P] fun ω ↦
      P[fun ω' ↦ twoStageMax ν (P[f | seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε n ⊔
            MeasurableSpace.comap (hypObs f ε n xCand) inferInstance] ω') |
        seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε n] ω -
      twoStageMax ν (P[f | seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε n] ω) := by
  filter_upwards [jointKG_ae_eq_condExp hℱ₀ hf_meas hf hx hε hε_law h_init h_fε h_ε
    ν n hadapt xCand] with ω hω
  rw [← hω]; exact jointKG_nonneg ν hf.meanContinuousMap (isSymmetricPSD_covarianceContinuousMap hf)
    σ f xDesign ε n xCand ω

/-- One-step lookahead identity at `xDesign n`:
$\alpha_{\mathrm{jKG}}^n(\tilde{x}_n) = P[\max \overline{\mu_{n+1}} \mid \mathcal{F}_n] -
\max \overline{\mu_n}$ almost surely. -/
theorem jointKG_xDesign_ae_eq_condExp_twoStageMax_sub (n : ℕ)
    (hadapt : ∀ k ≤ n, Measurable[seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε k] (xDesign k)) :
    (fun ω ↦ jointKG ν hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε n
        (xDesign n ω) ω) =ᵐ[P]
      fun ω ↦ P[fun ω' ↦ twoStageMax ν
          (krigingMean hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε (n + 1) ω') |
        seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε n] ω -
        twoStageMax ν
          (krigingMean hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε n ω) := by
  have hlt : ∀ k < n, Measurable[seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε k] (xDesign k) :=
    fun k hk ↦ hadapt k (le_of_lt hk)
  have hF := stronglyMeasurable_twoStageMax_krigingMeanStep ν (σ ^ 2)
    (measurable_krigingMean hℱ₀ hf_meas hx hε hf.meanContinuousMap
      hf.covarianceContinuousMap σ n hlt)
    (measurable_krigingCov hℱ₀ hf_meas hx hε hf.covarianceContinuousMap σ n hlt) (hadapt n le_rfl)
  have hFeq : (fun ω ↦ twoStageMax ν (krigingMeanStep
      (krigingMean hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε n ω)
      (krigingCov hf.covarianceContinuousMap σ xDesign n ω) (σ ^ 2) (xDesign n ω)
      (seqObs f xDesign ε n ω))) = fun ω ↦ twoStageMax ν
      (krigingMean hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε (n + 1) ω) := by
    ext ω; rw [seqObs_def, krigingMean_succ]
  have hint := hFeq.symm ▸ integrable_twoStageMax_krigingMean hℱ₀ hf_meas hf hx hε hε_law h_init
    h_fε h_ε ν (n + 1) (fun k hk ↦ hadapt k (Nat.lt_succ_iff.mp hk))
  have hgauss := condExp_comp_seqObs_eq_integral_stdGaussian hℱ₀ hf_meas hf hx hε hε_law h_init
    h_fε h_ε n hadapt hF hint
  rw [hFeq] at hgauss
  have hpsd := isSymmetricPSD_krigingCov (isSymmetricPSD_covarianceContinuousMap hf) σ xDesign n
  filter_upwards [hgauss] with ω hω
  rw [jointKG_def, jointKGDet_def, hω]; congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ congrArg (twoStageMax ν)
    (krigingMeanStep_reparam _ (hpsd ω) (sq_nonneg σ) (xDesign n ω) z).symm)

/-- The residual uncertainty $H_n$ is almost surely non-negative (and integrable via
`integrable_residualUncertainty`). -/
theorem residualUncertainty_nonneg_ae (n : ℕ)
    (hadapt : ∀ k < n, Measurable[seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε k] (xDesign k)) :
    0 ≤ᵐ[P] residualUncertainty ν (seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε) P
      hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε n := by
  filter_upwards [twoStageMax_condExp_le_condExp_twoStageMax_ae
      (m := seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε n) ν hf,
    krigingMean_ae_eq_condExp hℱ₀ hf_meas hf hx hε hε_law h_init h_fε h_ε n hadapt] with ω h1 h2
  rw [residualUncertainty_def, h2]; exact sub_nonneg.mpr h1

/-- Expected reduction in residual uncertainty at `xDesign n`:
$\alpha_{\mathrm{jKG}}^n(\tilde{x}_n) = H_n - P[H_{n+1} \mid \mathcal{F}_n]$ almost surely. -/
theorem jointKG_xDesign_ae_eq_residualUncertainty_sub_condExp (n : ℕ)
    (hadapt : ∀ k ≤ n, Measurable[seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε k] (xDesign k)) :
    (fun ω ↦ jointKG ν hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε n
        (xDesign n ω) ω) =ᵐ[P]
      fun ω ↦ residualUncertainty ν (seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε) P
          hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε n ω -
        P[residualUncertainty ν (seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε) P
          hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε (n + 1) |
          seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε n] ω := by
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  let ℱ := seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε
  let H := residualUncertainty ν ℱ P hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε
  have hce : P[H (n + 1) | ℱ n] =ᵐ[P]
      P[fun ω' ↦ P[fun ω'' ↦ twoStageMax ν (f ω'') | ℱ (n + 1)] ω' | ℱ n] -
      P[fun ω' ↦ twoStageMax ν
        (krigingMean hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε (n + 1) ω') |
        ℱ n] := by
    rw [show H (n + 1) = (fun ω ↦ P[fun ω' ↦ twoStageMax ν (f ω') | ℱ (n + 1)] ω) -
        (fun ω ↦ twoStageMax ν
          (krigingMean hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε (n + 1) ω)) by
      ext ω; exact residualUncertainty_def ..]
    exact condExp_sub integrable_condExp (integrable_twoStageMax_krigingMean hℱ₀ hf_meas hf hx hε
      hε_law h_init h_fε h_ε ν (n + 1) (fun k hk ↦ hadapt k (Nat.lt_succ_iff.mp hk))) (ℱ n)
  filter_upwards [jointKG_xDesign_ae_eq_condExp_twoStageMax_sub hℱ₀ hf_meas hf hx hε hε_law
      h_init h_fε h_ε ν n hadapt, hce,
    condExp_condExp_of_le (f := fun ω' ↦ twoStageMax ν (f ω'))
      (ℱ.mono (Nat.le_succ n)) (ℱ.le (n + 1))] with ω h1 h2 h3
  change jointKG ν hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε n
      (xDesign n ω) ω = H n ω - P[H (n + 1) | ℱ n] ω
  rw [h1, h2]; simp only [Pi.sub_apply]; dsimp only [H]; rw [h3, residualUncertainty_def]; ring

/-- $(H_n)_{n \ge 0}$ is a supermartingale with respect to the observation filtration
$(\mathcal{F}_n)$. -/
theorem supermartingale_residualUncertainty
    (hadapt : ∀ k, Measurable[seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε k] (xDesign k)) :
    Supermartingale (residualUncertainty ν (seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε) P
        hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε)
      (seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε) P := by
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  refine supermartingale_nat
    (fun n ↦ stronglyMeasurable_residualUncertainty ν hℱ₀ hf_meas hx hε _ _ σ P n
      (fun k _ ↦ hadapt k))
    (fun n ↦ integrable_residualUncertainty hℱ₀ hf_meas hf hx hε hε_law h_init h_fε h_ε ν n
      (fun k _ ↦ hadapt k)) fun n ↦ ?_
  filter_upwards [jointKG_xDesign_ae_eq_residualUncertainty_sub_condExp hℱ₀ hf_meas hf hx hε
      hε_law h_init h_fε h_ε ν n (fun k _ ↦ hadapt k)] with ω hω
  linarith [jointKG_nonneg ν hf.meanContinuousMap (isSymmetricPSD_covarianceContinuousMap hf)
    σ f xDesign ε n (xDesign n ω) ω]

/-- Under asymptotically optimal adaptive acquisition,
$\sup_{\tilde{x}} \alpha_{\mathrm{jKG}}^n(\tilde{x}) \to 0$ almost surely. -/
theorem tendsto_ae_iSup_jointKG_zero
    (hadapt : ∀ k, Measurable[seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε k] (xDesign k))
    {n₀ : ℕ} {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    (hopt : ∀ n ≥ n₀, ∀ᵐ ω ∂P,
      (⨆ xCand : X × Y × U, jointKG ν hf.meanContinuousMap hf.covarianceContinuousMap σ
        f xDesign ε n xCand ω) - η n ≤
      jointKG ν hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε n
        (xDesign n ω) ω) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ⨆ xCand : X × Y × U,
      jointKG ν hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε n xCand ω)
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  let ℱ := seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε
  let H := residualUncertainty ν ℱ P hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε
  let α : ℕ → Ω → ℝ := fun n ω ↦
    jointKG ν hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε n (xDesign n ω) ω
  have hα_nn : ∀ n ω, 0 ≤ α n ω := fun n ω ↦ jointKG_nonneg ν hf.meanContinuousMap
    (isSymmetricPSD_covarianceContinuousMap hf) σ f xDesign ε n (xDesign n ω) ω
  have hα_meas : ∀ n, Measurable[mΩ] (α n) := fun n ↦ (measurable_jointKG_xDesign ν hℱ₀ hf_meas
    hx hε _ _ σ n (fun k _ ↦ hadapt k)).mono (ℱ.le n) le_rfl
  have hα_eq : ∀ n, α n =ᵐ[P] fun ω ↦ H n ω - P[H (n + 1) | ℱ n] ω := fun n ↦
    jointKG_xDesign_ae_eq_residualUncertainty_sub_condExp hℱ₀ hf_meas hf hx hε hε_law h_init
      h_fε h_ε ν n (fun k _ ↦ hadapt k)
  have hH_int : ∀ n, Integrable (H n) P := fun n ↦ integrable_residualUncertainty hℱ₀ hf_meas hf hx
    hε hε_law h_init h_fε h_ε ν n (fun k _ ↦ hadapt k)
  have hα_int : ∀ n, Integrable (α n) P := fun n ↦
    ((hH_int n).sub integrable_condExp).congr (hα_eq n).symm
  have hlint_lt : ∫⁻ ω, ∑' j : ℕ, ENNReal.ofReal (α j ω) ∂P ≠ ⊤ := by
    rw [lintegral_tsum (f := fun j ω ↦ ENNReal.ofReal (α j ω))
      (fun j ↦ (ENNReal.measurable_ofReal.comp (hα_meas j)).aemeasurable),
      ENNReal.tsum_eq_iSup_nat]
    refine ne_of_lt (lt_of_le_of_lt (iSup_le fun N ↦ ?_)
      (ENNReal.ofReal_lt_top (r := ∫ ω, H 0 ω ∂P)))
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hα_int _) (Filter.Eventually.of_forall
      (hα_nn _))]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ integral_nonneg (hα_nn j))]
    refine ENNReal.ofReal_le_ofReal ?_
    have htelesc : ∑ j ∈ Finset.range N, ∫ ω, α j ω ∂P = ∫ ω, H 0 ω ∂P - ∫ ω, H N ω ∂P := by
      simp_rw [show ∀ n, ∫ ω, α n ω ∂P = ∫ ω, H n ω ∂P - ∫ ω, H (n + 1) ω ∂P from fun n ↦ by
        rw [integral_congr_ae (hα_eq n), integral_sub (hH_int n) integrable_condExp,
          integral_condExp (ℱ.le n)]]
      induction N with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih]; ring
    linarith [integral_nonneg_of_ae (residualUncertainty_nonneg_ae hℱ₀ hf_meas hf hx hε hε_law
      h_init h_fε h_ε ν N (fun k _ ↦ hadapt k))]
  have htsum_meas : Measurable (fun ω ↦ ∑' j : ℕ, ENNReal.ofReal (α j ω)) := by
    simp_rw [ENNReal.tsum_eq_iSup_nat]
    exact Measurable.iSup fun N ↦ Finset.measurable_sum _ fun j _ ↦
      ENNReal.measurable_ofReal.comp (hα_meas j)
  have hopt_ae : ∀ᵐ ω ∂P, ∀ n ≥ n₀, (⨆ xCand : X × Y × U, jointKG ν hf.meanContinuousMap
      hf.covarianceContinuousMap σ f xDesign ε n xCand ω) - η n ≤ α n ω :=
    ae_all_iff.mpr fun n ↦ if hn : n ≥ n₀ then (hopt n hn).mono fun _ h _ ↦ h
      else Filter.Eventually.of_forall fun _ h ↦ absurd h hn
  filter_upwards [ae_lt_top htsum_meas hlint_lt, hopt_ae] with ω htsum hω_opt
  have hα_zero : Tendsto (fun j ↦ α j ω) atTop (𝓝 0) := by
    simpa [Function.comp_def, ENNReal.toReal_ofReal (hα_nn _ ω)] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
        (ENNReal.tendsto_atTop_zero_of_tsum_ne_top (ne_of_lt htsum))
  refine squeeze_zero' (g := fun n ↦ α n ω + η n) (Filter.Eventually.of_forall fun n ↦
      le_trans (hα_nn n ω) (le_ciSup (bddAbove_range_jointKG ν hf.meanContinuousMap
        (isSymmetricPSD_covarianceContinuousMap hf) σ f xDesign ε n ω) (xDesign n ω)))
    (Filter.eventually_atTop.mpr ⟨n₀, fun n hn ↦ by linarith [hω_opt n hn]⟩)
    (by simpa using hα_zero.add hη)

/-- Probability-one form of `tendsto_ae_iSup_jointKG_zero`:
$\mathbb{P}(\sup_{\tilde{x}} \alpha_{\mathrm{jKG}}^n(\tilde{x}) \to 0) = 1$. -/
theorem prob_tendsto_iSup_jointKG_zero
    (hadapt : ∀ k, Measurable[seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε k] (xDesign k))
    {n₀ : ℕ} {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    (hopt : ∀ n ≥ n₀, ∀ᵐ ω ∂P,
      (⨆ xCand : X × Y × U, jointKG ν hf.meanContinuousMap hf.covarianceContinuousMap σ
        f xDesign ε n xCand ω) - η n ≤
      jointKG ν hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε n
        (xDesign n ω) ω) :
    P {ω | Tendsto (fun n ↦ ⨆ xCand : X × Y × U,
      jointKG ν hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε n xCand ω)
      atTop (𝓝 0)} = 1 := by
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  have hcompl := ae_iff.mp (tendsto_ae_iSup_jointKG_zero hℱ₀ hf_meas hf hx hε hε_law h_init h_fε
    h_ε ν hadapt hη hopt)
  exact (prob_compl_eq_zero_iff₀ (NullMeasurableSet.of_null hcompl).of_compl).mp hcompl

end TwoStagePosteriorKG

end Papers.arxiv_2408_17387
