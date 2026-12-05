module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramin Okhrati, "Dynamic Estimation of
   Learning Rates Using a Non-Linear Autoregressive Model", arXiv:2410.09943 (v1),
   https://arxiv.org/abs/2410.09943. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2410_09943.Basic
public import Papers.arxiv_2410_09943.OptimizerConsistency
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2410_09943.Algorithms

/-!
# Multi-Dimensional Non-Convex Uniform-Noise Realizations of Nlarcm and Nlarsm

Constructs concrete multi-dimensional (`𝒟 = Fin 2`) stochastic trajectories on the infinite
product probability space `Ω = (ℕ × Fin 2) → ℝ` with i.i.d. zero-mean unit-variance uniform noise
`uniformMeasure (-√3) (√3)`, smooth non-convex objective
`L(x) = 3 x₀ + 4 x₁ + (1/2) sin(x₀) + (1/2) cos(x₁)`, the natural parameter filtration
`nlarNaturalFiltration`, and non-vanishing dynamic momentum (`ρ = 1/2`), proving that all
hypotheses of `nlarcm_converges` (Theorem 5 `\label{th:momentum}`, Definition 6
`\label{def:nlarcm}`) and `nlarsm_converges` (Proposition 7 `\label{prop:Nlarsm}`, Definition 8
`\label{def:nlarsm}`) hold jointly and yield almost-sure learning-rate recovery along every
coordinate `d : Fin 2`.

## Main declarations

* `Papers.arxiv_2410_09943.nonconvexLoss`,
  `Papers.arxiv_2410_09943.not_convexOn_nonconvexLoss`: smooth non-convex loss on `Fin 2 → ℝ`.
* `Papers.arxiv_2410_09943.prodUnifMeasure`: infinite-product probability measure of
  `uniformMeasure (-√3) (√3)` over `ℕ × Fin 2`.
* `Papers.arxiv_2410_09943.nlarcm_nonvacuous_model`: joint hypothesis witness and almost-sure
  consistency for `Nlarcm` (Definition 6 `\label{def:nlarcm}`, Theorem 5 `\label{th:momentum}`).
* `Papers.arxiv_2410_09943.nlarsm_nonvacuous_model`: joint hypothesis witness and almost-sure
  consistency for `Nlarsm` (Definition 8 `\label{def:nlarsm}`, Proposition 7
  `\label{prop:Nlarsm}`).

## Source correspondence

Instantiates `sections/notation.tex` (`nlarNaturalFiltration`) and `sections/nlar_aglorithms.tex`
(Definition 6 `\label{def:nlarcm}`, Theorem 5 `\label{th:momentum}`, Definition 8
`\label{def:nlarsm}`, Proposition 7 `\label{prop:Nlarsm}`) on concrete non-convex 2D models.

## Formalization Notes

Uses `b = 1 ≠ 0`, boundary-repaired `lowerClip`, and `ℱ t`-independence
(`README.md#formalization-notes` items 2(b),
3, and 4).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2410_09943

/-! ### Smooth Non-Convex Objective on `Fin 2 → ℝ` -/

section NonconvexObjective

/-- Smooth non-convex two-parameter objective
`L(x) = 3 x₀ + 4 x₁ + (1/2) sin(x₀) + (1/2) cos(x₁)`. -/
noncomputable def nonconvexLoss (x : Fin 2 → ℝ) : ℝ :=
  3 * x 0 + 4 * x 1 + (1 / 2) * Real.sin (x 0) + (1 / 2) * Real.cos (x 1)

theorem nonconvexLoss_def (x : Fin 2 → ℝ) :
    nonconvexLoss x =
      3 * x 0 + 4 * x 1 + (1 / 2) * Real.sin (x 0) + (1 / 2) * Real.cos (x 1) := by rfl

/-- `nonconvexLoss` is genuinely non-convex on `Fin 2 → ℝ`. -/
theorem not_convexOn_nonconvexLoss : ¬ ConvexOn ℝ Set.univ nonconvexLoss := by
  intro hconv
  let x : Fin 2 → ℝ := ![0, 0]
  let y : Fin 2 → ℝ := ![Real.pi, 0]
  have hineq := hconv.2 (Set.mem_univ x) (Set.mem_univ y)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hmid0 : ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) 0 = Real.pi / 2 := by
    simp [x, y]; ring
  have hmid1 : ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) 1 = 0 := by
    simp [x, y]
  rw [nonconvexLoss_def, hmid0, hmid1, nonconvexLoss_def x, nonconvexLoss_def y] at hineq
  simp only [x, y, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.sin_zero, Real.cos_zero, Real.sin_pi, Real.sin_pi_div_two] at hineq
  linarith

/-- `nonconvexLoss` is Borel measurable on `Fin 2 → ℝ`. -/
theorem measurable_nonconvexLoss : Measurable nonconvexLoss := by
  have hcont : Continuous nonconvexLoss := by
    unfold nonconvexLoss
    fun_prop
  exact hcont.measurable

private lemma hasDerivAt_nonconvexLoss_zero (x : Fin 2 → ℝ) :
    HasDerivAt (fun u : ℝ ↦
      let _ := Classical.decEq (Fin 2); nonconvexLoss (Function.update x 0 u))
      (3 + (1 / 2) * Real.cos (x 0)) (x 0) := by
  have hne10 : (1 : Fin 2) ≠ 0 := by decide
  have heq : (fun u : ℝ ↦
      let _ := Classical.decEq (Fin 2); nonconvexLoss (Function.update x 0 u)) =
      fun u : ℝ ↦ 3 * u + 4 * x 1 + (1 / 2) * Real.sin u + (1 / 2) * Real.cos (x 1) := by
    ext u
    dsimp only
    rw [nonconvexLoss_def, @Function.update_self _ _ (Classical.decEq (Fin 2)) 0 u x,
      @Function.update_of_ne _ _ (Classical.decEq (Fin 2)) 1 0 hne10 u x]
  rw [heq]
  have hd1 : HasDerivAt (fun u : ℝ ↦ 3 * u + 4 * x 1) (3 * 1) (x 0) :=
    ((hasDerivAt_id (x 0)).const_mul (3 : ℝ)).add_const (4 * x 1)
  have hd2 : HasDerivAt (fun u : ℝ ↦ (1 / 2) * Real.sin u) ((1 / 2) * Real.cos (x 0)) (x 0) :=
    (Real.hasDerivAt_sin (x 0)).const_mul (1 / 2)
  exact ((hd1.fun_add hd2).add_const ((1 / 2) * Real.cos (x 1))).congr_deriv (by ring)

private lemma hasDerivAt_nonconvexLoss_one (x : Fin 2 → ℝ) :
    HasDerivAt (fun u : ℝ ↦
      let _ := Classical.decEq (Fin 2); nonconvexLoss (Function.update x 1 u))
      (4 - (1 / 2) * Real.sin (x 1)) (x 1) := by
  have hne01 : (0 : Fin 2) ≠ 1 := by decide
  have heq : (fun u : ℝ ↦
      let _ := Classical.decEq (Fin 2); nonconvexLoss (Function.update x 1 u)) =
      fun u : ℝ ↦ 3 * x 0 + 4 * u + (1 / 2) * Real.sin (x 0) + (1 / 2) * Real.cos u := by
    ext u
    dsimp only
    rw [nonconvexLoss_def, @Function.update_of_ne _ _ (Classical.decEq (Fin 2)) 0 1 hne01 u x,
      @Function.update_self _ _ (Classical.decEq (Fin 2)) 1 u x]
  rw [heq]
  have hd1 : HasDerivAt (fun u : ℝ ↦ 3 * x 0 + 4 * u + (1 / 2) * Real.sin (x 0)) (4 * 1) (x 1) :=
    (((hasDerivAt_id (x 1)).const_mul (4 : ℝ)).const_add (3 * x 0)).add_const
      ((1 / 2) * Real.sin (x 0))
  have hd2 : HasDerivAt (fun u : ℝ ↦ (1 / 2) * Real.cos u) ((1 / 2) * -Real.sin (x 1)) (x 1) :=
    (Real.hasDerivAt_cos (x 1)).const_mul (1 / 2)
  exact (hd1.fun_add hd2).congr_deriv (by ring)

/-- `nonconvexLoss` is differentiable along each coordinate direction `d : Fin 2`. -/
theorem differentiableAt_nonconvexLoss (d : Fin 2) (x : Fin 2 → ℝ) :
    DifferentiableAt ℝ
      (fun u : ℝ ↦ let _ := Classical.decEq (Fin 2); nonconvexLoss (Function.update x d u))
      (x d) := by
  fin_cases d <;> dsimp only
  · exact (hasDerivAt_nonconvexLoss_zero x).differentiableAt
  · exact (hasDerivAt_nonconvexLoss_one x).differentiableAt

/-- Every coordinate partial derivative of `nonconvexLoss` is strictly positive everywhere. -/
theorem partialDeriv_nonconvexLoss_pos (d : Fin 2) (x : Fin 2 → ℝ) :
    0 < partialDeriv nonconvexLoss d x := by
  fin_cases d <;> dsimp only
  · rw [partialDeriv_def]
    change 0 < deriv (fun u : ℝ ↦
      let _ := Classical.decEq (Fin 2); nonconvexLoss (Function.update x 0 u)) (x 0)
    rw [(hasDerivAt_nonconvexLoss_zero x).deriv]
    linarith [Real.neg_one_le_cos (x 0)]
  · rw [partialDeriv_def]
    change 0 < deriv (fun u : ℝ ↦
      let _ := Classical.decEq (Fin 2); nonconvexLoss (Function.update x 1 u)) (x 1)
    rw [(hasDerivAt_nonconvexLoss_one x).deriv]
    linarith [Real.sin_le_one (x 1)]

end NonconvexObjective

/-! ### Infinite-Product Uniform Probability Space on `(ℕ × Fin 2) → ℝ` -/

section ProductUniformSpace

/-- Infinite-product probability measure of i.i.d. `uniformMeasure (-√3) (√3)` coordinates
indexed by `ℕ × Fin 2`. -/
noncomputable def prodUnifMeasure : Measure ((ℕ × Fin 2) → ℝ) :=
  Measure.infinitePi (fun _ : ℕ × Fin 2 ↦ uniformMeasure (-Real.sqrt 3) (Real.sqrt 3))

private lemma neg_sqrt3_lt_sqrt3 : -Real.sqrt 3 < Real.sqrt 3 := by
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- `prodUnifMeasure` is a probability measure on `(ℕ × Fin 2) → ℝ`. -/
instance instIsProbabilityMeasureProdUnifMeasure : IsProbabilityMeasure prodUnifMeasure := by
  let _ : IsProbabilityMeasure (uniformMeasure (-Real.sqrt 3) (Real.sqrt 3)) :=
    isProbabilityMeasure_uniformMeasure neg_sqrt3_lt_sqrt3
  dsimp only [prodUnifMeasure]
  infer_instance

/-- Canonical coordinate noise process `ε t ω d = ω (t, d)` on `(ℕ × Fin 2) → ℝ`. -/
def prodUnifNoise (t : ℕ) (ω : (ℕ × Fin 2) → ℝ) (d : Fin 2) : ℝ :=
  ω (t, d)

@[simp, grind =] theorem prodUnifNoise_apply (t : ℕ) (ω : (ℕ × Fin 2) → ℝ) (d : Fin 2) :
    prodUnifNoise t ω d = ω (t, d) := by rfl

/-- Each coordinate `prodUnifNoise (t + 1) · d` has law `uniformMeasure (-√3) √3` under
`prodUnifMeasure`. -/
theorem hasLaw_prodUnifNoise (t : ℕ) (d : Fin 2) :
    HasLaw (fun ω ↦ prodUnifNoise (t + 1) ω d)
      (uniformMeasure (-Real.sqrt 3) (Real.sqrt 3)) prodUnifMeasure := by
  let _ : IsProbabilityMeasure (uniformMeasure (-Real.sqrt 3) (Real.sqrt 3)) :=
    isProbabilityMeasure_uniformMeasure neg_sqrt3_lt_sqrt3
  exact ⟨(measurable_pi_apply (t + 1, d)).aemeasurable,
    Measure.infinitePi_map_eval
      (fun _ : ℕ × Fin 2 ↦ uniformMeasure (-Real.sqrt 3) (Real.sqrt 3)) (t + 1, d)⟩

@[instance_reducible]
private def prefixCoordSigma (t : ℕ) : MeasurableSpace ((ℕ × Fin 2) → ℝ) :=
  ⨆ p ∈ {q : ℕ × Fin 2 | q.1 ≤ t},
    MeasurableSpace.comap (fun ω : (ℕ × Fin 2) → ℝ ↦ ω p) inferInstance

private lemma prefixCoordSigma_mono {s t : ℕ} (hst : s ≤ t) :
    prefixCoordSigma s ≤ prefixCoordSigma t :=
  biSup_mono fun _ hq ↦ le_trans hq hst

private lemma prefixCoordSigma_le_ambient (t : ℕ) :
    prefixCoordSigma t ≤ (inferInstance : MeasurableSpace ((ℕ × Fin 2) → ℝ)) :=
  iSup₂_le fun p _ ↦ (measurable_pi_apply p).comap_le

private lemma measurable_noise_prefixCoordSigma (t : ℕ) (d : Fin 2) :
    Measurable[prefixCoordSigma t] (fun ω : (ℕ × Fin 2) → ℝ ↦ ω (t, d)) :=
  Measurable.le
    (le_biSup (fun p ↦ MeasurableSpace.comap (fun ω : (ℕ × Fin 2) → ℝ ↦ ω p) inferInstance)
      (show ((t, d) : ℕ × Fin 2).1 ≤ t from le_rfl))
    (comap_measurable (fun ω : (ℕ × Fin 2) → ℝ ↦ ω (t, d)))

private lemma nlarNaturalFiltration_le_prefixCoordSigma
    {θ : ℕ → ((ℕ × Fin 2) → ℝ) → Fin 2 → ℝ}
    (hθ_amb : ∀ t d, StronglyMeasurable (fun ω ↦ θ t ω d))
    (hθ_pre : ∀ t d, Measurable[prefixCoordSigma t] (fun ω ↦ θ t ω d)) (t : ℕ) :
    nlarNaturalFiltration θ hθ_amb t ≤ prefixCoordSigma t := by
  rw [nlarNaturalFiltration_def, Filtration.natural]
  refine iSup₂_le fun s hs ↦ ?_
  have hvec : Measurable[prefixCoordSigma t] (θ s) :=
    (@measurable_pi_iff _ _ _ (prefixCoordSigma t) _ (θ s)).mpr fun d ↦
      (hθ_pre s d).mono (prefixCoordSigma_mono hs) le_rfl
  exact hvec.comap_le

private lemma indep_prodUnifNoise_nlarNaturalFiltration
    {θ : ℕ → ((ℕ × Fin 2) → ℝ) → Fin 2 → ℝ}
    (hθ_amb : ∀ t d, StronglyMeasurable (fun ω ↦ θ t ω d))
    (hθ_pre : ∀ t d, Measurable[prefixCoordSigma t] (fun ω ↦ θ t ω d))
    (t : ℕ) (d : Fin 2) :
    Indep (MeasurableSpace.comap (fun ω ↦ prodUnifNoise (t + 1) ω d) inferInstance)
      (nlarNaturalFiltration θ hθ_amb t) prodUnifMeasure := by
  let _ : IsProbabilityMeasure (uniformMeasure (-Real.sqrt 3) (Real.sqrt 3)) :=
    isProbabilityMeasure_uniformMeasure neg_sqrt3_lt_sqrt3
  let m0 : ℕ × Fin 2 → MeasurableSpace ((ℕ × Fin 2) → ℝ) :=
    fun p ↦ MeasurableSpace.comap (fun ω : (ℕ × Fin 2) → ℝ ↦ ω p) inferInstance
  have hiIndep : iIndep m0 prodUnifMeasure :=
    (iIndepFun_infinitePi
      (P := fun _ : ℕ × Fin 2 ↦ uniformMeasure (-Real.sqrt 3) (Real.sqrt 3))
      (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)).iIndep
  have hdisj : Disjoint ({(t + 1, d)} : Set (ℕ × Fin 2)) {q : ℕ × Fin 2 | q.1 ≤ t} := by
    rw [Set.disjoint_singleton_left]
    simp
  have hind_sup : Indep (⨆ p ∈ ({(t + 1, d)} : Set (ℕ × Fin 2)), m0 p)
      (prefixCoordSigma t) prodUnifMeasure :=
    indep_iSup_of_disjoint (fun p ↦ (measurable_pi_apply p).comap_le) hiIndep hdisj
  refine indep_of_indep_of_le hind_sup ?_
    (nlarNaturalFiltration_le_prefixCoordSigma hθ_amb hθ_pre t)
  exact le_biSup m0 (Set.mem_singleton (t + 1, d))

end ProductUniformSpace

/-! ### Concrete 2D Non-Convex Models for `Nlarcm` and `Nlarsm` -/

section ConcreteModels

/-- True coordinate-dependent learning rate vector `γ = ![1/10, 1/5]` on `Fin 2`. -/
noncomputable def modelTrueRate : Fin 2 → ℝ := ![1 / 10, 1 / 5]

private lemma modelTrueRate_pos (d : Fin 2) : 0 < modelTrueRate d := by
  fin_cases d <;> norm_num [modelTrueRate]

private noncomputable def nlarcmModelStep (t : ℕ) (εNext : Fin 2 → ℝ)
    (st : NlarMomState (Fin 2)) : NlarMomState (Fin 2) :=
  let g : Fin 2 → ℝ := fun d ↦ partialDeriv nonconvexLoss d st.theta
  let fstar : Fin 2 → ℝ := globalClip 1 g
  let σ : Fin 2 → ℝ := fun d ↦ noiseMag 1 (g d) (fstar d)
  let m : Fin 2 → ℝ := fun d ↦ nlarMomentumAux 1 (σ d) t
  let rho : Fin 2 → ℝ := fun d ↦ nlarMomentumWeight (1 / 2) (st.rate d) (m d) (st.v d)
  let vNext : Fin 2 → ℝ := fun d ↦ rho d * st.v d - modelTrueRate d * fstar d
  let thetaNext : Fin 2 → ℝ := fun d ↦
    st.theta d + rho d * st.v d - modelTrueRate d * fstar d + σ d * εNext d
  let delta : Fin 2 → ℝ := fun d ↦ thetaNext d - st.theta d
  let SNext : Fin 2 → ℝ := fun d ↦ st.S d + (σ d)⁻¹ ^ 2 * fstar d * delta d
  let GNext : Fin 2 → ℝ := fun d ↦ st.G d + (σ d)⁻¹ ^ 2 * (fstar d) ^ 2
  { theta := thetaNext
    v := vNext
    S := SNext
    G := GNext
    rate := fun d ↦ (1 - SNext d) / (1 + GNext d) }

private noncomputable def nlarcmModelRun (ω : (ℕ × Fin 2) → ℝ) : ℕ → NlarMomState (Fin 2)
  | 0 => { theta := 0, v := 0, S := 0, G := 0, rate := fun _ ↦ 1 }
  | t + 1 => nlarcmModelStep t (fun d ↦ ω (t + 1, d)) (nlarcmModelRun ω t)

private lemma measurable_nlarcmModelRun (t : ℕ) :
    (∀ d, Measurable[prefixCoordSigma t] (fun ω ↦ (nlarcmModelRun ω t).theta d)) ∧
    (∀ d, Measurable[prefixCoordSigma t] (fun ω ↦ (nlarcmModelRun ω t).v d)) ∧
    (∀ d, Measurable[prefixCoordSigma t] (fun ω ↦ (nlarcmModelRun ω t).S d)) ∧
    (∀ d, Measurable[prefixCoordSigma t] (fun ω ↦ (nlarcmModelRun ω t).G d)) ∧
    (∀ d, Measurable[prefixCoordSigma t] (fun ω ↦ (nlarcmModelRun ω t).rate d)) := by
  induction t with
  | zero =>
    exact ⟨fun _ ↦ measurable_const, fun _ ↦ measurable_const, fun _ ↦ measurable_const,
      fun _ ↦ measurable_const, fun _ ↦ measurable_const⟩
  | succ s ih =>
    rcases ih with ⟨ihtheta, ihv, ihS, ihG, ihrate⟩
    have htheta_s : ∀ d, Measurable[prefixCoordSigma (s + 1)]
        (fun ω ↦ (nlarcmModelRun ω s).theta d) :=
      fun d ↦ (ihtheta d).mono (prefixCoordSigma_mono (Nat.le_succ s)) le_rfl
    have hv_s : ∀ d, Measurable[prefixCoordSigma (s + 1)]
        (fun ω ↦ (nlarcmModelRun ω s).v d) :=
      fun d ↦ (ihv d).mono (prefixCoordSigma_mono (Nat.le_succ s)) le_rfl
    have hS_s : ∀ d, Measurable[prefixCoordSigma (s + 1)]
        (fun ω ↦ (nlarcmModelRun ω s).S d) :=
      fun d ↦ (ihS d).mono (prefixCoordSigma_mono (Nat.le_succ s)) le_rfl
    have hG_s : ∀ d, Measurable[prefixCoordSigma (s + 1)]
        (fun ω ↦ (nlarcmModelRun ω s).G d) :=
      fun d ↦ (ihG d).mono (prefixCoordSigma_mono (Nat.le_succ s)) le_rfl
    have hrate_s : ∀ d, Measurable[prefixCoordSigma (s + 1)]
        (fun ω ↦ (nlarcmModelRun ω s).rate d) :=
      fun d ↦ (ihrate d).mono (prefixCoordSigma_mono (Nat.le_succ s)) le_rfl
    have hvec : Measurable[prefixCoordSigma (s + 1)] (fun ω ↦ (nlarcmModelRun ω s).theta) :=
      (@measurable_pi_iff _ _ _ (prefixCoordSigma (s + 1)) _ _).mpr htheta_s
    have hg : ∀ d, Measurable[prefixCoordSigma (s + 1)]
        (fun ω ↦ partialDeriv nonconvexLoss d (nlarcmModelRun ω s).theta) :=
      fun d ↦ (measurable_partialDeriv nonconvexLoss d measurable_nonconvexLoss
        (differentiableAt_nonconvexLoss d)).comp hvec
    have hfstar : ∀ d, Measurable[prefixCoordSigma (s + 1)]
        (fun ω ↦ globalClip 1 (fun j ↦ partialDeriv nonconvexLoss j
          (nlarcmModelRun ω s).theta) d) :=
      fun d ↦ (stronglyMeasurable_globalClip (fun j ↦ (hg j).stronglyMeasurable) d).measurable
    have hσ : ∀ d, Measurable[prefixCoordSigma (s + 1)]
        (fun ω ↦ noiseMag 1 (partialDeriv nonconvexLoss d (nlarcmModelRun ω s).theta)
          (globalClip 1 (fun j ↦ partialDeriv nonconvexLoss j (nlarcmModelRun ω s).theta) d)) :=
      fun d ↦ (stronglyMeasurable_noiseMag stronglyMeasurable_const
        (hg d).stronglyMeasurable (hfstar d).stronglyMeasurable).measurable
    have hm : ∀ d, Measurable[prefixCoordSigma (s + 1)]
        (fun ω ↦ nlarMomentumAux 1
          (noiseMag 1 (partialDeriv nonconvexLoss d (nlarcmModelRun ω s).theta)
            (globalClip 1 (fun j ↦ partialDeriv nonconvexLoss j (nlarcmModelRun ω s).theta) d))
          s) := fun d ↦ by
      simp only [nlarMomentumAux_def]
      exact (measurable_const.mul ((hσ d).pow_const 2)).div_const _
    have hrho : ∀ d, Measurable[prefixCoordSigma (s + 1)]
        (fun ω ↦ nlarMomentumWeight (1 / 2) ((nlarcmModelRun ω s).rate d)
          (nlarMomentumAux 1
            (noiseMag 1 (partialDeriv nonconvexLoss d (nlarcmModelRun ω s).theta)
              (globalClip 1 (fun j ↦ partialDeriv nonconvexLoss j (nlarcmModelRun ω s).theta) d))
            s)
          ((nlarcmModelRun ω s).v d)) := fun d ↦ by
      simp only [nlarMomentumWeight_def]
      exact (measurable_const.div (measurable_const.add
        (continuous_abs.measurable.comp (hrate_s d)))).mul
        ((hm d).div ((hm d).add (continuous_abs.measurable.comp (hv_s d))))
    have hv_next : ∀ d, Measurable[prefixCoordSigma (s + 1)]
        (fun ω ↦ (nlarcmModelRun ω (s + 1)).v d) := fun d ↦ by
      simp only [nlarcmModelRun, nlarcmModelStep]
      exact ((hrho d).mul (hv_s d)).sub (measurable_const.mul (hfstar d))
    have htheta_next : ∀ d, Measurable[prefixCoordSigma (s + 1)]
        (fun ω ↦ (nlarcmModelRun ω (s + 1)).theta d) := fun d ↦ by
      simp only [nlarcmModelRun, nlarcmModelStep]
      exact (((htheta_s d).add ((hrho d).mul (hv_s d))).sub
        (measurable_const.mul (hfstar d))).add
        ((hσ d).mul (measurable_noise_prefixCoordSigma (s + 1) d))
    have hS_next : ∀ d, Measurable[prefixCoordSigma (s + 1)]
        (fun ω ↦ (nlarcmModelRun ω (s + 1)).S d) := fun d ↦ by
      have hdel : Measurable[prefixCoordSigma (s + 1)]
          (fun ω ↦ (nlarcmModelRun ω (s + 1)).theta d - (nlarcmModelRun ω s).theta d) :=
        (htheta_next d).sub (htheta_s d)
      have heq : (fun ω ↦ (nlarcmModelRun ω (s + 1)).S d) = fun ω ↦
          (nlarcmModelRun ω s).S d +
            (noiseMag 1 (partialDeriv nonconvexLoss d (nlarcmModelRun ω s).theta)
              (globalClip 1 (fun j ↦ partialDeriv nonconvexLoss j
                (nlarcmModelRun ω s).theta) d))⁻¹ ^ 2 *
            globalClip 1 (fun j ↦ partialDeriv nonconvexLoss j (nlarcmModelRun ω s).theta) d *
            ((nlarcmModelRun ω (s + 1)).theta d - (nlarcmModelRun ω s).theta d) := by
        ext ω; rfl
      rw [heq]
      exact (hS_s d).add ((((hσ d).inv.pow_const 2).mul (hfstar d)).mul hdel)
    have hG_next : ∀ d, Measurable[prefixCoordSigma (s + 1)]
        (fun ω ↦ (nlarcmModelRun ω (s + 1)).G d) := fun d ↦ by
      simp only [nlarcmModelRun, nlarcmModelStep]
      exact (hG_s d).add (((hσ d).inv.pow_const 2).mul ((hfstar d).pow_const 2))
    refine ⟨htheta_next, hv_next, hS_next, hG_next, fun d ↦ ?_⟩
    have heq : (fun ω ↦ (nlarcmModelRun ω (s + 1)).rate d) = fun ω ↦
        (1 - (nlarcmModelRun ω (s + 1)).S d) / (1 + (nlarcmModelRun ω (s + 1)).G d) := by
      ext ω; rfl
    rw [heq]
    exact (measurable_const.sub (hS_next d)).div (measurable_const.add (hG_next d))

private lemma nlarcmModelRun_rate_eq (ω : (ℕ × Fin 2) → ℝ) (t : ℕ) (d : Fin 2) :
    let θ := fun s ω' d' ↦ (nlarcmModelRun ω' s).theta d'
    let F := fun s ω' d' ↦
      globalClip 1 (fun j ↦ partialDeriv nonconvexLoss j (θ s ω')) d'
    let σ := fun s ω' d' ↦ noiseMag 1 (partialDeriv nonconvexLoss d' (θ s ω')) (F s ω' d')
    (nlarcmModelRun ω t).rate d = nlarMomentumRateSeq 1 1 σ F θ t ω d := by
  have hinv : ∀ n : ℕ,
      let θ := fun s ω' d' ↦ (nlarcmModelRun ω' s).theta d'
      let F := fun s ω' d' ↦
        globalClip 1 (fun j ↦ partialDeriv nonconvexLoss j (θ s ω')) d'
      let σ := fun s ω' d' ↦ noiseMag 1 (partialDeriv nonconvexLoss d' (θ s ω')) (F s ω' d')
      (nlarcmModelRun ω n).S d =
          ∑ s ∈ Finset.range n, (σ s ω d)⁻¹ ^ 2 * F s ω d * stepDiff θ s d ω ∧
        (nlarcmModelRun ω n).G d =
          ∑ s ∈ Finset.range n, ((σ s ω d)⁻¹ * F s ω d) ^ 2 := by
    intro n
    induction n with
    | zero => simp [nlarcmModelRun]
    | succ s ih =>
      rcases ih with ⟨ihS, ihG⟩
      dsimp only at ihS ihG ⊢
      constructor
      · simp only [nlarcmModelRun, nlarcmModelStep]
        rw [Finset.sum_range_succ, ← ihS, stepDiff_apply]
        rfl
      · simp only [nlarcmModelRun, nlarcmModelStep]
        rw [Finset.sum_range_succ, ← ihG]
        congr 1
        ring
  cases t with
  | zero => simp [nlarcmModelRun]
  | succ r =>
    have hinv1 := hinv (r + 1)
    dsimp only at hinv1 ⊢
    have hrate : (nlarcmModelRun ω (r + 1)).rate d =
        (1 * 1 - (nlarcmModelRun ω (r + 1)).S d) / (1 + (nlarcmModelRun ω (r + 1)).G d) := by
      simp [nlarcmModelRun, nlarcmModelStep]
    rw [hrate, hinv1.1, hinv1.2, nlarMomentumRateSeq_succ, nlarMomentumEstimator_def]

/-- Joint hypothesis realization and almost-sure consistency for `Nlarcm` on `Fin 2`: under the
smooth non-convex loss `nonconvexLoss`, `prodUnifMeasure`, `nlarNaturalFiltration`, and nonzero
momentum parameter `ρ = 1/2`, all hypotheses of `nlarcm_converges` hold simultaneously and
`nlarMomentumEstimator` converges almost surely to `modelTrueRate d` along each coordinate `d`. -/
theorem nlarcm_nonvacuous_model :
    ∃ (θ ρ_proc v σ : ℕ → ((ℕ × Fin 2) → ℝ) → Fin 2 → ℝ)
      (hθ_meas : ∀ t d, StronglyMeasurable (fun ω ↦ θ t ω d)),
      let ℱ := nlarNaturalFiltration θ hθ_meas
      let F := fun t ω d' ↦
        globalClip 1 (fun j ↦ partialDeriv nonconvexLoss j (θ t ω)) d'
      ¬ ConvexOn ℝ Set.univ nonconvexLoss ∧
      (∀ d, StronglyAdapted ℱ (fun t ω ↦ θ t ω d)) ∧
      (∀ d, HasNlarMomentumUpdate prodUnifMeasure θ ρ_proc v F σ prodUnifNoise
        modelTrueRate d) ∧
      (∀ d, HasNlarVelocityRecurrence prodUnifMeasure v ρ_proc F modelTrueRate d) ∧
      (∀ d, IsEventuallyNonzeroGrad prodUnifMeasure nonconvexLoss θ d) ∧
      (∀ d, IsNlarNoise prodUnifMeasure ℱ prodUnifNoise d) ∧
      (∀ ω d, ρ_proc 1 ω d * v 1 ω d ≠ 0) ∧
      (∀ d : Fin 2, ∀ᵐ ω ∂prodUnifMeasure,
        Tendsto (fun t : ℕ ↦ nlarMomentumEstimator 1 (fun _ _ ↦ 1) σ F θ t d ω)
          atTop (𝓝 (modelTrueRate d))) := by
  let θ : ℕ → ((ℕ × Fin 2) → ℝ) → Fin 2 → ℝ := fun t ω d ↦ (nlarcmModelRun ω t).theta d
  let v : ℕ → ((ℕ × Fin 2) → ℝ) → Fin 2 → ℝ := fun t ω d ↦ (nlarcmModelRun ω t).v d
  let F : ℕ → ((ℕ × Fin 2) → ℝ) → Fin 2 → ℝ := fun t ω d' ↦
    globalClip 1 (fun j ↦ partialDeriv nonconvexLoss j (θ t ω)) d'
  let σ : ℕ → ((ℕ × Fin 2) → ℝ) → Fin 2 → ℝ := fun t ω d' ↦
    noiseMag 1 (partialDeriv nonconvexLoss d' (θ t ω)) (F t ω d')
  let ρ_proc : ℕ → ((ℕ × Fin 2) → ℝ) → Fin 2 → ℝ := fun t ω d' ↦
    nlarMomentumWeight (1 / 2) ((nlarcmModelRun ω t).rate d')
      (nlarMomentumAux 1 (σ t ω d') t) (v t ω d')
  have hθ_pre : ∀ t d, Measurable[prefixCoordSigma t] (fun ω ↦ θ t ω d) :=
    fun t d ↦ (measurable_nlarcmModelRun t).1 d
  have hθ_meas : ∀ t d, StronglyMeasurable (fun ω ↦ θ t ω d) := fun t d ↦
    ((hθ_pre t d).mono (prefixCoordSigma_le_ambient t) le_rfl).stronglyMeasurable
  let ℱ := nlarNaturalFiltration θ hθ_meas
  have hθ_adp : ∀ d, StronglyAdapted ℱ (fun t ω ↦ θ t ω d) :=
    stronglyAdapted_coord_nlarNaturalFiltration θ hθ_meas
  have hmom_upd : ∀ d, HasNlarMomentumUpdate prodUnifMeasure θ ρ_proc v F σ
      prodUnifNoise modelTrueRate d := fun d ↦ by
    rw [hasNlarMomentumUpdate_iff]
    intro t
    refine Eventually.of_forall fun ω ↦ ?_
    simp only [stepDiff_apply, θ, nlarcmModelRun, nlarcmModelStep, ρ_proc, v, F, σ,
      prodUnifNoise_apply]
    ring
  have hv_rec : ∀ d, HasNlarVelocityRecurrence prodUnifMeasure v ρ_proc F modelTrueRate d :=
    fun d ↦ by
      rw [hasNlarVelocityRecurrence_iff]
      intro t
      exact Eventually.of_forall fun ω ↦ rfl
  have hgrad_nz : ∀ d, IsEventuallyNonzeroGrad prodUnifMeasure nonconvexLoss θ d := fun d ↦ by
    rw [isEventuallyNonzeroGrad_iff]
    exact Eventually.of_forall fun ω ↦ Eventually.of_forall fun t ↦
      (partialDeriv_nonconvexLoss_pos d (θ t ω)).ne'
  have hindep : ∀ d t, Indep (MeasurableSpace.comap (fun ω ↦ prodUnifNoise (t + 1) ω d)
      inferInstance) (ℱ t) prodUnifMeasure :=
    fun d t ↦ indep_prodUnifNoise_nlarNaturalFiltration hθ_meas hθ_pre t d
  have hnoise : ∀ d, IsNlarNoise prodUnifMeasure ℱ prodUnifNoise d := fun d ↦
    isNlarNoise_of_hasLaw_uniform (fun t ↦ measurable_pi_apply (t + 1, d))
      (fun t ↦ hasLaw_prodUnifNoise t d) (hindep d)
  have hρ_eq : ∀ d t, ∀ᵐ ω ∂prodUnifMeasure, ρ_proc t ω d =
      nlarMomentumWeight (1 / 2) (nlarMomentumRateSeq 1 1 σ F θ t ω d)
        (nlarMomentumAux 1 (σ t ω d) t) (v t ω d) := fun d t ↦
    Eventually.of_forall fun ω ↦ by
      dsimp only [ρ_proc]
      rw [nlarcmModelRun_rate_eq ω t d]
  refine ⟨θ, ρ_proc, v, σ, hθ_meas, not_convexOn_nonconvexLoss, hθ_adp, hmom_upd, hv_rec,
    hgrad_nz, hnoise, ?_, fun d ↦ ?_⟩
  · intro ω d
    have hf0 : F 0 ω d ≠ 0 :=
      globalClip_ne_zero one_ne_zero (partialDeriv_nonconvexLoss_pos d (θ 0 ω)).ne'
    have hv1 : v 1 ω d ≠ 0 := by
      have hv1_eq : v 1 ω d = -modelTrueRate d * F 0 ω d := by
        simp only [v, nlarcmModelRun, nlarcmModelStep, F, θ]
        have hθ0 : (0 : Fin 2 → ℝ) = fun _ ↦ 0 := rfl
        rw [hθ0]
        ring
      rw [hv1_eq]
      exact mul_ne_zero (neg_ne_zero.mpr (modelTrueRate_pos d).ne') hf0
    have hσ1_pos : 0 < σ 1 ω d :=
      noiseMag_pos zero_lt_one fun hg ↦ globalClip_ne_zero one_ne_zero hg
    have hm1_pos : 0 < nlarMomentumAux 1 (σ 1 ω d) 1 := by
      rw [nlarMomentumAux_def]
      positivity
    have hρ1_pos : 0 < ρ_proc 1 ω d := by
      dsimp only [ρ_proc]
      rw [nlarMomentumWeight_def]
      have h1 : 0 < (1 / 2 : ℝ) / (1 + |(nlarcmModelRun ω 1).rate d|) :=
        div_pos (by norm_num) (by linarith [abs_nonneg ((nlarcmModelRun ω 1).rate d)])
      have h2 : 0 < nlarMomentumAux 1 (σ 1 ω d) 1 /
          (nlarMomentumAux 1 (σ 1 ω d) 1 + |v 1 ω d|) :=
        div_pos hm1_pos (by linarith [abs_nonneg (v 1 ω d)])
      exact mul_pos h1 h2
    exact mul_ne_zero hρ1_pos.ne' hv1
  · exact nlarcm_converges (k := 1) (b := 1) (c := 1) (ρ := 1 / 2) (lam₀ := 1)
      zero_lt_one zero_lt_one one_ne_zero (by norm_num) (by norm_num)
      measurable_nonconvexLoss differentiableAt_nonconvexLoss hθ_adp stronglyMeasurable_const
      (hmom_upd d) (hv_rec d) (hgrad_nz d)
      (fun t ↦ measurable_pi_apply (t + 1, d)) (fun t ↦ hasLaw_prodUnifNoise t d)
      (hindep d) (fun _ ↦ Eventually.of_forall fun _ ↦ rfl) (hρ_eq d)

private noncomputable def nlarsmModelStep (t : ℕ) (εNext : Fin 2 → ℝ)
    (st : NlarMomState (Fin 2)) : NlarMomState (Fin 2) :=
  let g : Fin 2 → ℝ := fun d ↦ partialDeriv nonconvexLoss d st.theta
  let fclip : Fin 2 → ℝ := fun d ↦ lowerClip (1 / 4) (globalClip 1 g d)
  let m : ℝ := nlarSimpleMomentumAux t
  let rho : Fin 2 → ℝ := fun d ↦ nlarMomentumWeight (1 / 2) (st.rate d) m (st.v d)
  let vNext : Fin 2 → ℝ := fun d ↦ rho d * st.v d - modelTrueRate d * fclip d
  let thetaNext : Fin 2 → ℝ := fun d ↦
    st.theta d + rho d * st.v d - modelTrueRate d * fclip d + 1 * εNext d
  let delta : Fin 2 → ℝ := fun d ↦ thetaNext d - st.theta d
  let SNext : Fin 2 → ℝ := fun d ↦ st.S d + fclip d * delta d
  let GNext : Fin 2 → ℝ := fun d ↦ st.G d + (fclip d) ^ 2
  { theta := thetaNext
    v := vNext
    S := SNext
    G := GNext
    rate := fun d ↦ (1 - SNext d) / (1 + GNext d) }

private noncomputable def nlarsmModelRun (ω : (ℕ × Fin 2) → ℝ) : ℕ → NlarMomState (Fin 2)
  | 0 => { theta := 0, v := 0, S := 0, G := 0, rate := fun _ ↦ 1 }
  | t + 1 => nlarsmModelStep t (fun d ↦ ω (t + 1, d)) (nlarsmModelRun ω t)

private lemma measurable_nlarsmModelRun (t : ℕ) :
    (∀ d, Measurable[prefixCoordSigma t] (fun ω ↦ (nlarsmModelRun ω t).theta d)) ∧
    (∀ d, Measurable[prefixCoordSigma t] (fun ω ↦ (nlarsmModelRun ω t).v d)) ∧
    (∀ d, Measurable[prefixCoordSigma t] (fun ω ↦ (nlarsmModelRun ω t).S d)) ∧
    (∀ d, Measurable[prefixCoordSigma t] (fun ω ↦ (nlarsmModelRun ω t).G d)) ∧
    (∀ d, Measurable[prefixCoordSigma t] (fun ω ↦ (nlarsmModelRun ω t).rate d)) := by
  induction t with
  | zero =>
    exact ⟨fun _ ↦ measurable_const, fun _ ↦ measurable_const, fun _ ↦ measurable_const,
      fun _ ↦ measurable_const, fun _ ↦ measurable_const⟩
  | succ s ih =>
    rcases ih with ⟨ihtheta, ihv, ihS, ihG, ihrate⟩
    have htheta_s : ∀ d, Measurable[prefixCoordSigma (s + 1)]
        (fun ω ↦ (nlarsmModelRun ω s).theta d) :=
      fun d ↦ (ihtheta d).mono (prefixCoordSigma_mono (Nat.le_succ s)) le_rfl
    have hv_s : ∀ d, Measurable[prefixCoordSigma (s + 1)]
        (fun ω ↦ (nlarsmModelRun ω s).v d) :=
      fun d ↦ (ihv d).mono (prefixCoordSigma_mono (Nat.le_succ s)) le_rfl
    have hS_s : ∀ d, Measurable[prefixCoordSigma (s + 1)]
        (fun ω ↦ (nlarsmModelRun ω s).S d) :=
      fun d ↦ (ihS d).mono (prefixCoordSigma_mono (Nat.le_succ s)) le_rfl
    have hG_s : ∀ d, Measurable[prefixCoordSigma (s + 1)]
        (fun ω ↦ (nlarsmModelRun ω s).G d) :=
      fun d ↦ (ihG d).mono (prefixCoordSigma_mono (Nat.le_succ s)) le_rfl
    have hrate_s : ∀ d, Measurable[prefixCoordSigma (s + 1)]
        (fun ω ↦ (nlarsmModelRun ω s).rate d) :=
      fun d ↦ (ihrate d).mono (prefixCoordSigma_mono (Nat.le_succ s)) le_rfl
    have hvec : Measurable[prefixCoordSigma (s + 1)] (fun ω ↦ (nlarsmModelRun ω s).theta) :=
      (@measurable_pi_iff _ _ _ (prefixCoordSigma (s + 1)) _ _).mpr htheta_s
    have hg : ∀ d, Measurable[prefixCoordSigma (s + 1)]
        (fun ω ↦ partialDeriv nonconvexLoss d (nlarsmModelRun ω s).theta) :=
      fun d ↦ (measurable_partialDeriv nonconvexLoss d measurable_nonconvexLoss
        (differentiableAt_nonconvexLoss d)).comp hvec
    have hfclip : ∀ d, Measurable[prefixCoordSigma (s + 1)]
        (fun ω ↦ lowerClip (1 / 4) (globalClip 1
          (fun j ↦ partialDeriv nonconvexLoss j (nlarsmModelRun ω s).theta) d)) := fun d ↦
      (stronglyMeasurable_lowerClip_comp
        (stronglyMeasurable_globalClip (fun j ↦ (hg j).stronglyMeasurable) d)).measurable
    have hrho : ∀ d, Measurable[prefixCoordSigma (s + 1)]
        (fun ω ↦ nlarMomentumWeight (1 / 2) ((nlarsmModelRun ω s).rate d)
          (nlarSimpleMomentumAux s) ((nlarsmModelRun ω s).v d)) := fun d ↦ by
      simp only [nlarMomentumWeight_def]
      exact (measurable_const.div (measurable_const.add
        (continuous_abs.measurable.comp (hrate_s d)))).mul
        (measurable_const.div (measurable_const.add (continuous_abs.measurable.comp (hv_s d))))
    have hv_next : ∀ d, Measurable[prefixCoordSigma (s + 1)]
        (fun ω ↦ (nlarsmModelRun ω (s + 1)).v d) := fun d ↦ by
      simp only [nlarsmModelRun, nlarsmModelStep]
      exact ((hrho d).mul (hv_s d)).sub (measurable_const.mul (hfclip d))
    have htheta_next : ∀ d, Measurable[prefixCoordSigma (s + 1)]
        (fun ω ↦ (nlarsmModelRun ω (s + 1)).theta d) := fun d ↦ by
      simp only [nlarsmModelRun, nlarsmModelStep]
      exact (((htheta_s d).add ((hrho d).mul (hv_s d))).sub
        (measurable_const.mul (hfclip d))).add
        (measurable_const.mul (measurable_noise_prefixCoordSigma (s + 1) d))
    have hS_next : ∀ d, Measurable[prefixCoordSigma (s + 1)]
        (fun ω ↦ (nlarsmModelRun ω (s + 1)).S d) := fun d ↦ by
      have hdel : Measurable[prefixCoordSigma (s + 1)]
          (fun ω ↦ (nlarsmModelRun ω (s + 1)).theta d - (nlarsmModelRun ω s).theta d) :=
        (htheta_next d).sub (htheta_s d)
      have heq : (fun ω ↦ (nlarsmModelRun ω (s + 1)).S d) = fun ω ↦
          (nlarsmModelRun ω s).S d +
            lowerClip (1 / 4) (globalClip 1 (fun j ↦ partialDeriv nonconvexLoss j
              (nlarsmModelRun ω s).theta) d) *
            ((nlarsmModelRun ω (s + 1)).theta d - (nlarsmModelRun ω s).theta d) := by
        ext ω; rfl
      rw [heq]
      exact (hS_s d).add ((hfclip d).mul hdel)
    have hG_next : ∀ d, Measurable[prefixCoordSigma (s + 1)]
        (fun ω ↦ (nlarsmModelRun ω (s + 1)).G d) := fun d ↦ by
      simp only [nlarsmModelRun, nlarsmModelStep]
      exact (hG_s d).add ((hfclip d).pow_const 2)
    refine ⟨htheta_next, hv_next, hS_next, hG_next, fun d ↦ ?_⟩
    have heq : (fun ω ↦ (nlarsmModelRun ω (s + 1)).rate d) = fun ω ↦
        (1 - (nlarsmModelRun ω (s + 1)).S d) / (1 + (nlarsmModelRun ω (s + 1)).G d) := by
      ext ω; rfl
    rw [heq]
    exact (measurable_const.sub (hS_next d)).div (measurable_const.add (hG_next d))

private lemma nlarsmModelRun_rate_eq (ω : (ℕ × Fin 2) → ℝ) (t : ℕ) (d : Fin 2) :
    let θ := fun s ω' d' ↦ (nlarsmModelRun ω' s).theta d'
    let F := fun s ω' d' ↦
      lowerClip (1 / 4) (globalClip 1 (fun j ↦ partialDeriv nonconvexLoss j (θ s ω')) d')
    (nlarsmModelRun ω t).rate d = nlarSimpleMomentumRateSeq 1 1 F θ t ω d := by
  have hinv : ∀ n : ℕ,
      let θ := fun s ω' d' ↦ (nlarsmModelRun ω' s).theta d'
      let F := fun s ω' d' ↦
        lowerClip (1 / 4) (globalClip 1 (fun j ↦ partialDeriv nonconvexLoss j (θ s ω')) d')
      (nlarsmModelRun ω n).S d = ∑ s ∈ Finset.range n, F s ω d * stepDiff θ s d ω ∧
        (nlarsmModelRun ω n).G d = ∑ s ∈ Finset.range n, (F s ω d) ^ 2 := by
    intro n
    induction n with
    | zero => simp [nlarsmModelRun]
    | succ s ih =>
      rcases ih with ⟨ihS, ihG⟩
      dsimp only at ihS ihG ⊢
      constructor
      · simp only [nlarsmModelRun, nlarsmModelStep]
        rw [Finset.sum_range_succ, ← ihS, stepDiff_apply]
        rfl
      · simp only [nlarsmModelRun, nlarsmModelStep]
        rw [Finset.sum_range_succ, ← ihG]
  cases t with
  | zero => simp [nlarsmModelRun]
  | succ r =>
    have hinv1 := hinv (r + 1)
    dsimp only at hinv1 ⊢
    have hrate : (nlarsmModelRun ω (r + 1)).rate d =
        (1 * 1 - (nlarsmModelRun ω (r + 1)).S d) / (1 + (nlarsmModelRun ω (r + 1)).G d) := by
      simp [nlarsmModelRun, nlarsmModelStep]
    rw [hrate, hinv1.1, hinv1.2, nlarSimpleMomentumRateSeq_succ,
      nlarSimpleMomentumEstimator_def]

/-- Joint hypothesis realization and almost-sure consistency for `Nlarsm` on `Fin 2`: under the
smooth non-convex loss `nonconvexLoss`, `prodUnifMeasure`, `nlarNaturalFiltration`, `B' = 1/4`,
`c' = 1`, and nonzero momentum parameter `ρ = 1/2`, all hypotheses of `nlarsm_converges` hold
simultaneously and `nlarSimpleMomentumEstimator` converges almost surely to `modelTrueRate d`
along each coordinate `d`. -/
theorem nlarsm_nonvacuous_model :
    ∃ (θ ρ_proc v : ℕ → ((ℕ × Fin 2) → ℝ) → Fin 2 → ℝ)
      (hθ_meas : ∀ t d, StronglyMeasurable (fun ω ↦ θ t ω d)),
      let ℱ := nlarNaturalFiltration θ hθ_meas
      let F := fun t ω d' ↦
        lowerClip (1 / 4) (globalClip 1 (fun j ↦ partialDeriv nonconvexLoss j (θ t ω)) d')
      ¬ ConvexOn ℝ Set.univ nonconvexLoss ∧
      (∀ d, StronglyAdapted ℱ (fun t ω ↦ θ t ω d)) ∧
      (∀ d, HasNlarSimpleMomentumUpdate prodUnifMeasure θ ρ_proc v F (fun _ _ _ ↦ 1)
        prodUnifNoise modelTrueRate d) ∧
      (∀ d, HasNlarVelocityRecurrence prodUnifMeasure v ρ_proc F modelTrueRate d) ∧
      (∀ d, IsNlarNoise prodUnifMeasure ℱ prodUnifNoise d) ∧
      (∀ ω d, ρ_proc 1 ω d * v 1 ω d ≠ 0) ∧
      (∀ d : Fin 2, ∀ᵐ ω ∂prodUnifMeasure,
        Tendsto (fun t : ℕ ↦ nlarSimpleMomentumEstimator 1 (fun _ _ ↦ 1) F θ t d ω)
          atTop (𝓝 (modelTrueRate d))) := by
  let θ : ℕ → ((ℕ × Fin 2) → ℝ) → Fin 2 → ℝ := fun t ω d ↦ (nlarsmModelRun ω t).theta d
  let v : ℕ → ((ℕ × Fin 2) → ℝ) → Fin 2 → ℝ := fun t ω d ↦ (nlarsmModelRun ω t).v d
  let F : ℕ → ((ℕ × Fin 2) → ℝ) → Fin 2 → ℝ := fun t ω d' ↦
    lowerClip (1 / 4) (globalClip 1 (fun j ↦ partialDeriv nonconvexLoss j (θ t ω)) d')
  let ρ_proc : ℕ → ((ℕ × Fin 2) → ℝ) → Fin 2 → ℝ := fun t ω d' ↦
    nlarMomentumWeight (1 / 2) ((nlarsmModelRun ω t).rate d')
      (nlarSimpleMomentumAux t) (v t ω d')
  have hθ_pre : ∀ t d, Measurable[prefixCoordSigma t] (fun ω ↦ θ t ω d) :=
    fun t d ↦ (measurable_nlarsmModelRun t).1 d
  have hθ_meas : ∀ t d, StronglyMeasurable (fun ω ↦ θ t ω d) := fun t d ↦
    ((hθ_pre t d).mono (prefixCoordSigma_le_ambient t) le_rfl).stronglyMeasurable
  let ℱ := nlarNaturalFiltration θ hθ_meas
  have hθ_adp : ∀ d, StronglyAdapted ℱ (fun t ω ↦ θ t ω d) :=
    stronglyAdapted_coord_nlarNaturalFiltration θ hθ_meas
  have hsimp_upd : ∀ d, HasNlarSimpleMomentumUpdate prodUnifMeasure θ ρ_proc v F
      (fun _ _ _ ↦ 1) prodUnifNoise modelTrueRate d := fun d ↦ by
    rw [hasNlarSimpleMomentumUpdate_iff]
    intro t
    refine Eventually.of_forall fun ω ↦ ?_
    simp only [stepDiff_apply, θ, nlarsmModelRun, nlarsmModelStep, ρ_proc, v, F,
      prodUnifNoise_apply]
    ring
  have hv_rec : ∀ d, HasNlarVelocityRecurrence prodUnifMeasure v ρ_proc F modelTrueRate d :=
    fun d ↦ by
      rw [hasNlarVelocityRecurrence_iff]
      intro t
      exact Eventually.of_forall fun ω ↦ rfl
  have hindep : ∀ d t, Indep (MeasurableSpace.comap (fun ω ↦ prodUnifNoise (t + 1) ω d)
      inferInstance) (ℱ t) prodUnifMeasure :=
    fun d t ↦ indep_prodUnifNoise_nlarNaturalFiltration hθ_meas hθ_pre t d
  have hnoise : ∀ d, IsNlarNoise prodUnifMeasure ℱ prodUnifNoise d := fun d ↦
    isNlarNoise_of_hasLaw_uniform (fun t ↦ measurable_pi_apply (t + 1, d))
      (fun t ↦ hasLaw_prodUnifNoise t d) (hindep d)
  have hρ_eq : ∀ d t, ∀ᵐ ω ∂prodUnifMeasure, ρ_proc t ω d =
      nlarMomentumWeight (1 / 2) (nlarSimpleMomentumRateSeq 1 1 F θ t ω d)
        (nlarSimpleMomentumAux t) (v t ω d) := fun d t ↦
    Eventually.of_forall fun ω ↦ by
      dsimp only [ρ_proc]
      rw [nlarsmModelRun_rate_eq ω t d]
  refine ⟨θ, ρ_proc, v, hθ_meas, not_convexOn_nonconvexLoss, hθ_adp, hsimp_upd, hv_rec,
    hnoise, ?_, fun d ↦ ?_⟩
  · intro ω d
    have hf0 : F 0 ω d ≠ 0 := by
      have hge : (1 / 4 : ℝ) ≤ |F 0 ω d| := le_abs_lowerClip (by norm_num) _
      exact abs_pos.mp (lt_of_lt_of_le (by norm_num) hge)
    have hv1 : v 1 ω d ≠ 0 := by
      have hv1_eq : v 1 ω d = -modelTrueRate d * F 0 ω d := by
        simp only [v, nlarsmModelRun, nlarsmModelStep, F, θ]
        have hθ0 : (0 : Fin 2 → ℝ) = fun _ ↦ 0 := rfl
        rw [hθ0]
        ring
      rw [hv1_eq]
      exact mul_ne_zero (neg_ne_zero.mpr (modelTrueRate_pos d).ne') hf0
    have hm1_pos : 0 < nlarSimpleMomentumAux 1 := nlarSimpleMomentumAux_pos 1
    have hρ1_pos : 0 < ρ_proc 1 ω d := by
      dsimp only [ρ_proc]
      rw [nlarMomentumWeight_def]
      have h1 : 0 < (1 / 2 : ℝ) / (1 + |(nlarsmModelRun ω 1).rate d|) :=
        div_pos (by norm_num) (by linarith [abs_nonneg ((nlarsmModelRun ω 1).rate d)])
      have h2 : 0 < nlarSimpleMomentumAux 1 / (nlarSimpleMomentumAux 1 + |v 1 ω d|) :=
        div_pos hm1_pos (by linarith [abs_nonneg (v 1 ω d)])
      exact mul_pos h1 h2
    exact mul_ne_zero hρ1_pos.ne' hv1
  · exact nlarsm_converges (k := 1) (b := 1) (ρ := 1 / 2) (B' := 1 / 4) (c' := 1) (lam₀ := 1)
      zero_lt_one (by norm_num) (by norm_num) zero_lt_one (by norm_num) (by norm_num)
      measurable_nonconvexLoss differentiableAt_nonconvexLoss hθ_adp stronglyMeasurable_const
      (hsimp_upd d) (hv_rec d)
      (fun t ↦ measurable_pi_apply (t + 1, d)) (fun t ↦ hasLaw_prodUnifNoise t d)
      (hindep d) (fun _ ↦ Eventually.of_forall fun _ ↦ rfl) (hρ_eq d)

end ConcreteModels

end Papers.arxiv_2410_09943
