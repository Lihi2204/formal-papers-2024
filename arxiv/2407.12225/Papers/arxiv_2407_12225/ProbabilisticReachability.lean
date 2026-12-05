module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saber Jafarpour, Zishun Liu, Yongxin Chen,
   "Probabilistic Reachability Analysis of Stochastic Control Systems", arXiv:2407.12225 (v1),
   https://arxiv.org/abs/2407.12225v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.MultiDriverIto
public import Papers.arxiv_2407_12225.DeterministicReachability
public import Papers.arxiv_2407_12225.LtiComparison
public import Papers.arxiv_2407_12225.StochasticDeviation

import PaperLib.Analysis.ODE.LogarithmicNorm
import PaperLib.LinearAlgebra.Matrix.Metzler
import PaperLib.Probability.LinearQuadraticGaussian.Picard

/-!
# Probabilistic Reachable Sets, Case Studies, and Linear SDE Witness (`arXiv:2407.12225v1`)

Formalizes Sections VI, VII, and VIII-A of Jafarpour, Liu, and Chen (`arXiv:2407.12225v1`):
Theorem 2 (`\label{thm: PRS}`, `\eqref{eq:dPRS}`), tightness monotonicity, minimum-distance
membership equivalence and convexity of the distance oracle, Proposition 2,
Proposition 3, and the 2D `MultiWienerSpace (Fin 2)` witness for
`\eqref{sys: linear}`.

## Main declarations

* `Papers.arxiv_2407_12225.thm_prob_reachable_set`,
  `Papers.arxiv_2407_12225.thm_prob_reachable_set_of_continuous`: Theorem 2.
* `Papers.arxiv_2407_12225.probReachableSet_tightness_mono`,
  `Papers.arxiv_2407_12225.probReachableSet_tightness_order`: tightness monotonicity.
* `Papers.arxiv_2407_12225.exists_mem_dist_eq_infDist`,
  `Papers.arxiv_2407_12225.mem_add_closedBall_iff_infDist_le`,
  `Papers.arxiv_2407_12225.convexOn_dist_of_convex`: nearest-point attainment,
  membership oracle `x ∈ R_bar + closedBall 0 r ↔ infDist x R_bar ≤ r`, and convexity.
* `Papers.arxiv_2407_12225.prop_contraction_reachability`,
  `Papers.arxiv_2407_12225.prop_contraction_reachability_of_ne_zero`,
  `Papers.arxiv_2407_12225.isProbReachableSet_contraction`,
  `Papers.arxiv_2407_12225.isProbReachableSet_contraction_of_ne_zero`: Proposition 2.
* `Papers.arxiv_2407_12225.prop_interval_reachability`: Proposition 3.
* `Papers.arxiv_2407_12225.linear_example_nonvacuity`: `MultiWienerSpace (Fin 2)` solution to
  `\eqref{sys: linear}` (`dX_t = -0.4 I_2 X_t dt + \sqrt{2} dW_t`, `X_0 = 0`), checking both
  `thm_stochastic_deviation` and `prob_lti_gaussian_bound`.

## Source correspondence

* `main.tex` (`arXiv:2407.12225v1`):
  * Section VI (`\label{thm: PRS}`, `\eqref{eq:dPRS}`): `thm_prob_reachable_set`,
    `thm_prob_reachable_set_of_continuous`, `probReachableSet_tightness_mono`,
    `mem_add_closedBall_iff_infDist_le`, `convexOn_dist_of_convex`.
  * Section VII-A: `prop_contraction_reachability`,
    `prop_contraction_reachability_of_ne_zero`, `isProbReachableSet_contraction`,
    `isProbReachableSet_contraction_of_ne_zero`.
  * Section VII-B: `prop_interval_reachability`.
  * Section VIII-A (`\eqref{sys: linear}`): `linear_example_nonvacuity`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Function MeasureTheory Matrix ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal Pointwise Topology

namespace Papers.arxiv_2407_12225

private lemma exists_isDetTrajectory_of_hasBoundedSystemRates_any {n p m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {𝒰 : Set (EuclideanSpace ℝ (Fin p))} {c σ : ℝ≥0 → ℝ}
    (hf_cont : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) × ℝ≥0 ↦
      f q.1 q.2.1 q.2.2))
    (hf_fderiv_cont : Continuous
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) × ℝ≥0 ↦
        fderiv ℝ (fun z ↦ f z q.2.1 q.2.2) q.1))
    (hA : HasBoundedSystemRates f g 𝒰 c σ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)}
    (hu_pc : IsPiecewiseContinuous u) (hu_mem : ∀ τ, u τ ∈ 𝒰) :
    ∃ x, IsDetTrajectory f u x₀ x := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨fun _ ↦ x₀, ?_⟩
    rw [isDetTrajectory_iff]
    refine ⟨rfl, continuous_const, fun _ ↦ ?_, fun _ ↦ Subsingleton.elim _ _⟩
    exact integrableOn_zero.congr_fun (fun _ _ ↦ Subsingleton.elim _ _) measurableSet_Iic
  · have : NeZero n := ⟨hn⟩
    exact (existsUnique_isDetTrajectory_of_hasBoundedSystemRates hf_cont hf_fderiv_cont hA x₀
      hu_pc hu_mem).exists

private lemma hasBoundedSystemRates_mono {n p m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {𝒰 𝒰' : Set (EuclideanSpace ℝ (Fin p))} {c σ : ℝ≥0 → ℝ}
    (hA : HasBoundedSystemRates f g 𝒰 c σ) (hsub : 𝒰' ⊆ 𝒰) :
    HasBoundedSystemRates f g 𝒰' c σ :=
  ⟨fun x u hu t ↦ hA.diff_x x u (hsub hu) t, hA.integrable_c, hA.integrable_sigma,
    hA.integrable_sigma_sq, fun t u hu x ↦ hA.matrixMeasure_le t u (hsub hu) x, hA.diffusion_le⟩

/-! ### 1. Section VI: Probabilistic Reachable Set, Tightness, and Distance Equivalence -/

/-- Theorem 2 (`\label{thm: PRS}`, `\eqref{eq:dPRS}`): under `HasBoundedSystemRates`, if
`R_bar` over-approximates `detReachableSet f 𝒳₀ 𝒰 t` and deterministic trajectories exist on
`𝒳₀ × 𝒰`, then `R_bar + Metric.closedBall 0 (stochDevBound c σ n δ ε t)` is a `\delta`-PRS. -/
theorem thm_prob_reachable_set {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n p m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {𝒳₀ : Set (EuclideanSpace ℝ (Fin n))} {𝒰 : Set (EuclideanSpace ℝ (Fin p))}
    {c σ : ℝ≥0 → ℝ} (hA : HasBoundedSystemRates f g 𝒰 c σ)
    {t : ℝ≥0} {R_bar : Set (EuclideanSpace ℝ (Fin n))}
    (hR_bar : detReachableSet f 𝒳₀ 𝒰 t ⊆ R_bar)
    (hex_det : ∀ x₀ ∈ 𝒳₀, ∀ u : ℝ≥0 → EuclideanSpace ℝ (Fin p),
      IsPiecewiseContinuous u → (∀ τ, u τ ∈ 𝒰) → ∃ x, IsDetTrajectory f u x₀ x)
    {δ ε : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1) :
    IsProbReachableSet hW f g 𝒳₀ 𝒰 δ t
      (R_bar + Metric.closedBall 0 (stochDevBound c σ n δ ε t)) :=
  prop_separation hW (Set.Ioo_subset_Ioc_self hδ) hR_bar hex_det
    fun _ _ _ _ hu_mem _ hx _ hX ↦ thm_stochastic_deviation hW hA hu_mem hx hX hδ hε t

/-- Theorem 2 (`\label{thm: PRS}`, `\eqref{eq:dPRS}`) deriving deterministic trajectory existence
automatically from joint continuity of `f` and `D_x f`. -/
theorem thm_prob_reachable_set_of_continuous {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n p m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {𝒳₀ : Set (EuclideanSpace ℝ (Fin n))} {𝒰 : Set (EuclideanSpace ℝ (Fin p))}
    {c σ : ℝ≥0 → ℝ}
    (hf_cont : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) × ℝ≥0 ↦
      f q.1 q.2.1 q.2.2))
    (hf_fderiv_cont : Continuous
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) × ℝ≥0 ↦
        fderiv ℝ (fun z ↦ f z q.2.1 q.2.2) q.1))
    (hA : HasBoundedSystemRates f g 𝒰 c σ)
    {t : ℝ≥0} {R_bar : Set (EuclideanSpace ℝ (Fin n))}
    (hR_bar : detReachableSet f 𝒳₀ 𝒰 t ⊆ R_bar)
    {δ ε : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1) :
    IsProbReachableSet hW f g 𝒳₀ 𝒰 δ t
      (R_bar + Metric.closedBall 0 (stochDevBound c σ n δ ε t)) :=
  thm_prob_reachable_set hW hA hR_bar
    (fun x₀ _ _ hu_pc hu_mem ↦
      exists_isDetTrajectory_of_hasBoundedSystemRates_any hf_cont hf_fderiv_cont hA x₀ hu_pc
        hu_mem)
    hδ hε

/-- Tightness monotonicity of Minkowski-sum `\delta`-PRS enclosures (`main.tex:699-700`):
if `R_bar₁ ⊆ R_bar₂`, then `R_bar₁ + Metric.closedBall 0 r ⊆ R_bar₂ + Metric.closedBall 0 r`. -/
theorem probReachableSet_tightness_mono {E : Type*} [SeminormedAddCommGroup E]
    {R_bar₁ R_bar₂ : Set E} (hsub : R_bar₁ ⊆ R_bar₂) (r : ℝ) :
    R_bar₁ + Metric.closedBall 0 r ⊆ R_bar₂ + Metric.closedBall 0 r :=
  Set.add_subset_add_right hsub

/-- Exact deterministic reachable set yields the tightest `\delta`-PRS in the family
`\overline{\mathcal{R}}_t + \mathcal{B}^n(r_{\delta,t}, 0)` (`main.tex:699-700`). -/
theorem probReachableSet_tightness_order {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n p m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {𝒳₀ : Set (EuclideanSpace ℝ (Fin n))} {𝒰 : Set (EuclideanSpace ℝ (Fin p))}
    {c σ : ℝ≥0 → ℝ} (hA : HasBoundedSystemRates f g 𝒰 c σ)
    (hex_det : ∀ x₀ ∈ 𝒳₀, ∀ u : ℝ≥0 → EuclideanSpace ℝ (Fin p),
      IsPiecewiseContinuous u → (∀ τ, u τ ∈ 𝒰) → ∃ x, IsDetTrajectory f u x₀ x)
    {t : ℝ≥0} {R_bar₁ R_bar₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hR₁ : detReachableSet f 𝒳₀ 𝒰 t ⊆ R_bar₁) (hsub : R_bar₁ ⊆ R_bar₂)
    {δ ε : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1) :
    IsProbReachableSet hW f g 𝒳₀ 𝒰 δ t
        (detReachableSet f 𝒳₀ 𝒰 t + Metric.closedBall 0 (stochDevBound c σ n δ ε t)) ∧
      detReachableSet f 𝒳₀ 𝒰 t + Metric.closedBall 0 (stochDevBound c σ n δ ε t) ⊆
        R_bar₁ + Metric.closedBall 0 (stochDevBound c σ n δ ε t) ∧
      R_bar₁ + Metric.closedBall 0 (stochDevBound c σ n δ ε t) ⊆
        R_bar₂ + Metric.closedBall 0 (stochDevBound c σ n δ ε t) :=
  ⟨thm_prob_reachable_set hW hA Subset.rfl hex_det hδ hε,
    probReachableSet_tightness_mono hR₁ _, probReachableSet_tightness_mono hsub _⟩

/-- Distance attainment (`main.tex:702`): for any nonempty closed set `R_bar` in `ℝ^n`, every
`x : ℝ^n` admits a nearest point `y ∈ R_bar` realizing `dist x y = Metric.infDist x R_bar`. -/
theorem exists_mem_dist_eq_infDist {n : ℕ} {R_bar : Set (EuclideanSpace ℝ (Fin n))}
    (hR_ne : R_bar.Nonempty) (hR_closed : IsClosed R_bar) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ y ∈ R_bar, dist x y = Metric.infDist x R_bar := by
  obtain ⟨y, hy, h⟩ := hR_closed.exists_infDist_eq_dist hR_ne x
  exact ⟨y, hy, h.symm⟩

/-- Membership oracle equivalence (`main.tex:702`): for any nonempty closed set `R_bar` in
`ℝ^n` and radius `r : ℝ`,
`x ∈ R_bar + Metric.closedBall 0 r ↔ Metric.infDist x R_bar ≤ r`. -/
theorem mem_add_closedBall_iff_infDist_le {n : ℕ} {R_bar : Set (EuclideanSpace ℝ (Fin n))}
    (hR_ne : R_bar.Nonempty) (hR_closed : IsClosed R_bar)
    (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ R_bar + Metric.closedBall 0 r ↔ Metric.infDist x R_bar ≤ r := by
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    refine (Metric.infDist_le_dist_of_mem hy).trans ?_
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  · intro hle
    obtain ⟨y, hy, hy_eq⟩ := exists_mem_dist_eq_infDist hR_ne hR_closed x
    refine ⟨y, hy, x - y, ?_, add_sub_cancel y x⟩
    rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm, hy_eq]
    exact hle

/-- When `R_bar` is convex, minimizing `y ↦ dist x y` over `y ∈ R_bar` is a convex optimization
problem (`main.tex:702`). -/
theorem convexOn_dist_of_convex {n : ℕ} {R_bar : Set (EuclideanSpace ℝ (Fin n))}
    (hR_conv : Convex ℝ R_bar) (x : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ R_bar (fun y ↦ dist x y) := by
  refine ⟨hR_conv, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  simp only [dist_eq_norm, smul_eq_mul]
  calc ‖x - (a • y₁ + b • y₂)‖
    _ = ‖a • (x - y₁) + b • (x - y₂)‖ := congrArg norm <| by
        conv_lhs => rw [← one_smul ℝ x, ← hab, add_smul]
        rw [smul_sub, smul_sub]; abel
    _ ≤ ‖a • (x - y₁)‖ + ‖b • (x - y₂)‖ := norm_add_le _ _
    _ = a * ‖x - y₁‖ + b * ‖x - y₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

/-! ### 2. Section VII: Contraction-Based and Interval-Based Probabilistic Reachability -/

/-- Proposition 2: contraction-based probabilistic reachability along any
nominal trajectory `(u_star, x_star)` under Assumptions 1 and 2. -/
theorem prop_contraction_reachability {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n p m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {eX : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X} {eU : EuclideanSpace ℝ (Fin p) ≃L[ℝ] U}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {𝒰 : Set (EuclideanSpace ℝ (Fin p))} {c_sys σ : ℝ≥0 → ℝ} {c ρ r₁ r₂ : ℝ}
    (hf_cont : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) × ℝ≥0 ↦
      f q.1 q.2.1 q.2.2))
    (hf_fderiv_cont : Continuous
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) × ℝ≥0 ↦
        fderiv ℝ (fun z ↦ f z q.2.1 q.2.2) q.1))
    (hA : HasBoundedSystemRates f g 𝒰 c_sys σ)
    (hA2 : HasContractionInputBounds eX eU f 𝒰 c ρ)
    {u_star : ℝ≥0 → EuclideanSpace ℝ (Fin p)} {x_star₀ : EuclideanSpace ℝ (Fin n)}
    {x_star : ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    (hx_star : IsDetTrajectory f u_star x_star₀ x_star)
    (hball_sub : ∀ τ, normedBall eU r₂ (u_star τ) ⊆ 𝒰)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ normedBall eX r₁ x_star₀)
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)} (hu_pc : IsPiecewiseContinuous u)
    (hu_ball : ∀ τ, u τ ∈ normedBall eU r₂ (u_star τ))
    {X_traj : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsStochTrajectory hW f g u x₀ X_traj)
    {δ ε : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1) (t : ℝ≥0) :
    P.real {ω | X_traj t ω ∈
      normedBall eX (contractionDetRadius c ρ r₁ r₂ t) (x_star t) +
        Metric.closedBall 0 (stochDevBound c_sys σ n δ ε t)} ≥ 1 - δ := by
  have := hW.isProbabilityMeasure
  have hu_mem : ∀ τ, u τ ∈ 𝒰 := fun τ ↦ hball_sub τ (hu_ball τ)
  obtain ⟨x, hx⟩ := exists_isDetTrajectory_of_hasBoundedSystemRates_any hf_cont hf_fderiv_cont hA
    x₀ hu_pc hu_mem
  have hdet_mem : x t ∈ normedBall eX (contractionDetRadius c ρ r₁ r₂ t) (x_star t) :=
    norm_sub_traj_contraction_input_le hA2 hx_star hx hx₀ hu_ball hball_sub t
  refine (thm_stochastic_deviation hW hA hu_mem hx hX hδ hε t).trans
    (measureReal_mono (fun ω (hω : ‖X_traj t ω - x t‖ ≤ stochDevBound c_sys σ n δ ε t) ↦ ?_)
      (measure_ne_top P _))
  refine Set.mem_add.mpr ⟨x t, hdet_mem, X_traj t ω - x t, ?_, add_sub_cancel _ _⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using hω

/-- Literal `\label{prop:cbr}` statement (`main.tex:751`) with closed-form radius
`exp (c * t) * r₁ + (ρ / c) * (exp (c * t) - 1) * r₂` when `c ≠ 0`. -/
theorem prop_contraction_reachability_of_ne_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {n p m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {eX : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X} {eU : EuclideanSpace ℝ (Fin p) ≃L[ℝ] U}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {𝒰 : Set (EuclideanSpace ℝ (Fin p))} {c_sys σ : ℝ≥0 → ℝ} {c ρ r₁ r₂ : ℝ} (hc : c ≠ 0)
    (hf_cont : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) × ℝ≥0 ↦
      f q.1 q.2.1 q.2.2))
    (hf_fderiv_cont : Continuous
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) × ℝ≥0 ↦
        fderiv ℝ (fun z ↦ f z q.2.1 q.2.2) q.1))
    (hA : HasBoundedSystemRates f g 𝒰 c_sys σ)
    (hA2 : HasContractionInputBounds eX eU f 𝒰 c ρ)
    {u_star : ℝ≥0 → EuclideanSpace ℝ (Fin p)} {x_star₀ : EuclideanSpace ℝ (Fin n)}
    {x_star : ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    (hx_star : IsDetTrajectory f u_star x_star₀ x_star)
    (hball_sub : ∀ τ, normedBall eU r₂ (u_star τ) ⊆ 𝒰)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ normedBall eX r₁ x_star₀)
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)} (hu_pc : IsPiecewiseContinuous u)
    (hu_ball : ∀ τ, u τ ∈ normedBall eU r₂ (u_star τ))
    {X_traj : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsStochTrajectory hW f g u x₀ X_traj)
    {δ ε : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1) (t : ℝ≥0) :
    P.real {ω | X_traj t ω ∈
      normedBall eX (Real.exp (c * (t : ℝ)) * r₁ +
          (ρ / c) * (Real.exp (c * (t : ℝ)) - 1) * r₂) (x_star t) +
        Metric.closedBall 0 (stochDevBound c_sys σ n δ ε t)} ≥ 1 - δ :=
  contractionDetRadius_of_ne_zero hc ρ r₁ r₂ t ▸
    prop_contraction_reachability hW hf_cont hf_fderiv_cont hA hA2 hx_star hball_sub hx₀ hu_pc
      hu_ball hX hδ hε t

/-- `IsProbReachableSet` formulation of Proposition 2 for a constant nominal
input `u_star₀`, obtained directly by combining `thm_prob_reachable_set_of_continuous` with
`detReachableSet_subset_contractionBall`. -/
theorem isProbReachableSet_contraction {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n p m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {eX : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X} {eU : EuclideanSpace ℝ (Fin p) ≃L[ℝ] U}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {𝒰 : Set (EuclideanSpace ℝ (Fin p))} {c_sys σ : ℝ≥0 → ℝ} {c ρ r₁ r₂ : ℝ}
    (hf_cont : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) × ℝ≥0 ↦
      f q.1 q.2.1 q.2.2))
    (hf_fderiv_cont : Continuous
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) × ℝ≥0 ↦
        fderiv ℝ (fun z ↦ f z q.2.1 q.2.2) q.1))
    (hA : HasBoundedSystemRates f g 𝒰 c_sys σ)
    (hA2 : HasContractionInputBounds eX eU f 𝒰 c ρ)
    (u_star₀ : EuclideanSpace ℝ (Fin p)) {x_star₀ : EuclideanSpace ℝ (Fin n)}
    {x_star : ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    (hx_star : IsDetTrajectory f (fun _ ↦ u_star₀) x_star₀ x_star)
    (hball_sub : normedBall eU r₂ u_star₀ ⊆ 𝒰)
    {δ ε : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1) (t : ℝ≥0) :
    IsProbReachableSet hW f g (normedBall eX r₁ x_star₀) (normedBall eU r₂ u_star₀) δ t
      (normedBall eX (contractionDetRadius c ρ r₁ r₂ t) (x_star t) +
        Metric.closedBall 0 (stochDevBound c_sys σ n δ ε t)) :=
  thm_prob_reachable_set_of_continuous hW hf_cont hf_fderiv_cont
    (hasBoundedSystemRates_mono hA hball_sub)
    (detReachableSet_subset_contractionBall hA2 u_star₀ hx_star hball_sub t) hδ hε

/-- Closed-form `c ≠ 0` `IsProbReachableSet` formulation of Proposition 2. -/
theorem isProbReachableSet_contraction_of_ne_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {n p m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {eX : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X} {eU : EuclideanSpace ℝ (Fin p) ≃L[ℝ] U}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {𝒰 : Set (EuclideanSpace ℝ (Fin p))} {c_sys σ : ℝ≥0 → ℝ} {c ρ r₁ r₂ : ℝ} (hc : c ≠ 0)
    (hf_cont : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) × ℝ≥0 ↦
      f q.1 q.2.1 q.2.2))
    (hf_fderiv_cont : Continuous
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) × ℝ≥0 ↦
        fderiv ℝ (fun z ↦ f z q.2.1 q.2.2) q.1))
    (hA : HasBoundedSystemRates f g 𝒰 c_sys σ)
    (hA2 : HasContractionInputBounds eX eU f 𝒰 c ρ)
    (u_star₀ : EuclideanSpace ℝ (Fin p)) {x_star₀ : EuclideanSpace ℝ (Fin n)}
    {x_star : ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    (hx_star : IsDetTrajectory f (fun _ ↦ u_star₀) x_star₀ x_star)
    (hball_sub : normedBall eU r₂ u_star₀ ⊆ 𝒰)
    {δ ε : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1) (t : ℝ≥0) :
    IsProbReachableSet hW f g (normedBall eX r₁ x_star₀) (normedBall eU r₂ u_star₀) δ t
      (normedBall eX (Real.exp (c * (t : ℝ)) * r₁ +
          (ρ / c) * (Real.exp (c * (t : ℝ)) - 1) * r₂) (x_star t) +
        Metric.closedBall 0 (stochDevBound c_sys σ n δ ε t)) :=
  contractionDetRadius_of_ne_zero hc ρ r₁ r₂ t ▸
    isProbReachableSet_contraction hW hf_cont hf_fderiv_cont hA hA2 u_star₀ hx_star hball_sub hδ
      hε t

/-- Proposition 3: interval-based probabilistic reachability obtained by
combining Theorem 2 with the embedding-system interval over-approximation
`\eqref{eq:interval}`. -/
theorem prop_interval_reachability {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n p m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {F_low F_high : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {u_low u_high : EuclideanSpace ℝ (Fin p)} {x₀_low x₀_high : EuclideanSpace ℝ (Fin n)}
    {x_low x_high : ℝ≥0 → EuclideanSpace ℝ (Fin n)} {c σ : ℝ≥0 → ℝ}
    (hf_cont : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) × ℝ≥0 ↦
      f q.1 q.2.1 q.2.2))
    (hf_fderiv_cont : Continuous
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) × ℝ≥0 ↦
        fderiv ℝ (fun z ↦ f z q.2.1 q.2.2) q.1))
    (hA : HasBoundedSystemRates f g (vecInterval u_low u_high) c σ)
    (hF : IsInclusionFunction f F_low F_high)
    (hF_lip : ∀ R T : ℝ≥0, ∃ L : ℝ≥0, ∀ s ≤ T,
      LipschitzOnWith L (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (F_low q.1 q.2 u_low u_high s, F_high q.1 q.2 u_low u_high s)) (Metric.closedBall 0 R))
    (hemb : IsEmbeddingTrajectory F_low F_high u_low u_high x₀_low x₀_high x_low x_high)
    {δ ε : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1) (t : ℝ≥0) :
    IsProbReachableSet hW f g (vecInterval x₀_low x₀_high) (vecInterval u_low u_high) δ t
      (vecInterval (x_low t) (x_high t) + Metric.closedBall 0 (stochDevBound c σ n δ ε t)) :=
  thm_prob_reachable_set_of_continuous hW hf_cont hf_fderiv_cont hA
    (detReachableSet_subset_vecInterval hF
      (lipschitzOnWith_closedBall_of_continuous_fderiv hA.diff_x hf_fderiv_cont) hF_lip hemb t)
    hδ hε

/-! ### 3. Section VIII-A: Linear Example Non-Vacuity Witness on `MultiWienerSpace (Fin 2)` -/

/-- Matrix measure of a real scalar multiple of the identity matrix: `\mu(a I_n) = a` for
`n ≥ 1`. -/
theorem matrixMeasure_smul_one {n : ℕ} [NeZero n] (a : ℝ) :
    matrixMeasure (a • (1 : Matrix (Fin n) (Fin n) ℝ)) = a := by
  have hdiag : a • (1 : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun _ ↦ a) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [matrixMeasure_def, hdiag, Matrix.lpLogNorm_diagonal]
  simp

/-- Closed-form variance factor for the linear example `\eqref{sys: linear}` (`c = -0.4`,
`\sigma = \sqrt{2}`): `\Psi_t = (5 / 2)(1 - \exp(-4 t / 5))`. -/
theorem linearExample_varianceFactor (t : ℝ≥0) :
    varianceFactor (fun _ ↦ (-2 / 5 : ℝ)) (fun _ ↦ Real.sqrt 2) t =
      5 / 2 * (1 - Real.exp (-4 / 5 * (t : ℝ))) := by
  rw [varianceFactor_const_of_ne_zero (by norm_num : (-2 / 5 : ℝ) ≠ 0) (Real.sqrt 2) t,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring_nf

/-- Closed-form covariance matrix for `\eqref{sys: linear}`:
`\Sigma(t) = (5 / 2)(1 - \exp(-4 t / 5)) I_n`. -/
theorem linearExample_ltiCovMatrix {n : ℕ} (t : ℝ≥0) :
    ltiCovMatrix ((-2 / 5 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) (Real.sqrt 2) t =
      (5 / 2 * (1 - Real.exp (-4 / 5 * (t : ℝ)))) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  rw [ltiCovMatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have heq : ∀ τ : ℝ, Real.sqrt 2 ^ 2 *
      (NormedSpace.exp (((t : ℝ) - τ) • ((-2 / 5 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))) *
        (NormedSpace.exp
          (((t : ℝ) - τ) • ((-2 / 5 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))))ᵀ) i j =
      if i = j then 2 * Real.exp (-4 / 5 * ((t : ℝ) - τ)) else 0 := fun τ ↦ by
    rw [smul_smul, Matrix.exp_smul_one, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, Matrix.smul_apply,
      Matrix.one_apply, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← Real.exp_add]
    split_ifs <;> [simp [show (((t : ℝ) - τ) * (-2 / 5) + ((t : ℝ) - τ) * (-2 / 5)) =
      -4 / 5 * ((t : ℝ) - τ) by ring]; simp]
  simp_rw [heq]
  split_ifs with hij
  · have hd : ∀ τ : ℝ, HasDerivAt (fun s ↦ 5 / 2 * Real.exp (-4 / 5 * ((t : ℝ) - s)))
        (2 * Real.exp (-4 / 5 * ((t : ℝ) - τ))) τ := fun τ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ -4 / 5 * ((t : ℝ) - s)) (4 / 5) τ :=
        (((hasDerivAt_const τ (t : ℝ)).sub (hasDerivAt_id τ)).const_mul (-4 / 5)).congr_deriv
          (by ring)
      exact (h1.exp.const_mul (5 / 2 : ℝ)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hd τ)
      (Continuous.intervalIntegrable (by fun_prop) 0 (t : ℝ))]
    simp only [sub_self, mul_zero, Real.exp_zero, sub_zero, mul_one]; ring
  · simp

/-- Section VIII-A Linear Example non-vacuity witness (`\eqref{sys: linear}`, `main.tex:859-876`)
on `MultiWienerSpace (Fin 2)`: constructs an actual strong solution `X` of
`dX_t = -0.4 I_2 X_t dt + \sqrt{2} dW_t`, `X_0 = 0`, verifying `matrixMeasure`,
`HasBoundedSystemRates`, deterministic trajectory `x_t ≡ 0`, closed-form `varianceFactor` and
`ltiCovMatrix`, zero-mean Gaussianity, and both `thm_stochastic_deviation` and
`prob_lti_gaussian_bound` (for general `δ, ε ∈ (0, 1)`, `t ≥ 0`, and at the paper's parameters
`t ∈ [0, 3/2]`, `δ = 1/1000`, `ε = 1/16`). -/
theorem linear_example_nonvacuity :
    let A : Matrix (Fin 2) (Fin 2) ℝ := (-2 / 5 : ℝ) • 1
    let B : Matrix (Fin 2) (Fin 0) ℝ := 0
    let σ : ℝ := Real.sqrt 2
    let hW := isFilteredIndepPreBrownian_multiWiener (Fin 2)
    matrixMeasure A = -2 / 5 ∧
      HasBoundedSystemRates (ltiDrift A B) (ltiDiffusion 2 σ) Set.univ
        (fun _ ↦ -2 / 5) (fun _ ↦ σ) ∧
      IsDetTrajectory (ltiDrift A B) (fun _ ↦ 0) 0 (fun _ ↦ 0) ∧
      ∃ X : ℝ≥0 → MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2),
        IsStochTrajectory hW (ltiDrift A B) (ltiDiffusion 2 σ) (fun _ ↦ 0) 0 X ∧
        (∀ t : ℝ≥0,
          varianceFactor (fun _ ↦ -2 / 5) (fun _ ↦ σ) t =
            5 / 2 * (1 - Real.exp (-4 / 5 * (t : ℝ))) ∧
          ltiCovMatrix A σ t = (5 / 2 * (1 - Real.exp (-4 / 5 * (t : ℝ)))) • 1 ∧
          vecCrossMoment (multiWienerMeasure (Fin 2)) (fun ω ↦ X t ω) (fun ω ↦ X t ω) =
            ltiCovMatrix A σ t ∧
          IsGaussian ((multiWienerMeasure (Fin 2)).map (fun ω ↦ X t ω)) ∧
          ∫ ω, X t ω ∂(multiWienerMeasure (Fin 2)) = 0) ∧
        (∀ (t : ℝ≥0) {δ ε : ℝ}, δ ∈ Set.Ioo 0 1 → ε ∈ Set.Ioo 0 1 →
          (multiWienerMeasure (Fin 2)).real
            {ω | ‖X t ω‖ ≤ stochDevBound (fun _ ↦ -2 / 5) (fun _ ↦ σ) 2 δ ε t} ≥ 1 - δ ∧
          (multiWienerMeasure (Fin 2)).real
            {ω | ‖X t ω‖ ≤ ltiGaussianRadius A σ δ t} ≥ 1 - δ) ∧
        (∀ t ∈ Set.Icc (0 : ℝ≥0) (3 / 2 : ℝ≥0),
          (multiWienerMeasure (Fin 2)).real
            {ω | ‖X t ω‖ ≤ stochDevBound (fun _ ↦ -2 / 5) (fun _ ↦ σ) 2
              (1 / 1000) (1 / 16) t} ≥ 1 - 1 / 1000 ∧
          (multiWienerMeasure (Fin 2)).real
            {ω | ‖X t ω‖ ≤ ltiGaussianRadius A σ (1 / 1000) t} ≥ 1 - 1 / 1000) := by
  intro A B σ hW
  have hmu : matrixMeasure A = -2 / 5 := matrixMeasure_smul_one (-2 / 5)
  have hA : HasBoundedSystemRates (ltiDrift A B) (ltiDiffusion 2 σ) Set.univ
      (fun _ ↦ -2 / 5) (fun _ ↦ σ) := by
    have h := hasBoundedSystemRates_lti A B σ Set.univ
    rwa [hmu] at h
  have hx : IsDetTrajectory (ltiDrift A B) (fun _ ↦ 0) 0 (fun _ ↦ 0) := by
    rw [isDetTrajectory_iff]
    have hf0 : ∀ s : ℝ≥0, ltiDrift A B 0 0 s = 0 := fun s ↦ by
      ext i; simp [ltiDrift_apply]
    refine ⟨rfl, continuous_const, fun T ↦ integrableOn_zero.congr_fun (fun s _ ↦ (hf0 s).symm)
      measurableSet_Iic, fun t ↦ by simp [hf0]⟩
  let A_sde : ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ A
  let B_sde : ℝ≥0 → Matrix (Fin 2) (Fin 0) ℝ := fun _ ↦ B
  let C_sde : Fin 2 → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 0
  let σ_sde : Fin 2 → ℝ≥0 → EuclideanSpace ℝ (Fin 2) := fun j _ ↦ EuclideanSpace.single j σ
  have hW_cont : ∀ k : Fin 2, ∀ᵐ ω ∂multiWienerMeasure (Fin 2),
      Continuous (fun t ↦ multiWienerCoord k t ω) := fun k ↦
    Eventually.of_forall (continuous_multiWienerCoord k)
  have hb_bi : ∀ i : Fin 2, BrownianIntegrable (multiWienerFiltration (Fin 2))
      (multiWienerMeasure (Fin 2))
      (fun s _ ↦ (WithLp.toLp 2 (B_sde s *ᵥ (0 : EuclideanSpace ℝ (Fin 0)).ofLp)).ofLp i) :=
    fun i ↦ brownianIntegrable_of_bound ((show StronglyAdapted (multiWienerFiltration (Fin 2)) _
      from fun _ ↦ stronglyMeasurable_const).isStronglyPredictable_of_continuous
        fun _ ↦ continuous_const) (K := 0) fun _ _ ↦ by simp [B_sde, B]
  have hσ_bi : ∀ j i : Fin 2, BrownianIntegrable (multiWienerFiltration (Fin 2))
      (multiWienerMeasure (Fin 2)) (fun s _ ↦ (σ_sde j s).ofLp i) := fun j i ↦
    brownianIntegrable_of_bound ((show StronglyAdapted (multiWienerFiltration (Fin 2)) _
      from fun _ ↦ stronglyMeasurable_const).isStronglyPredictable_of_continuous
        fun _ ↦ continuous_const) (K := |(EuclideanSpace.single j σ).ofLp i|)
      fun _ _ ↦ le_rfl
  obtain ⟨X, hsol, -⟩ := exists_isLinearItoSDESolution hW.coord_isFilteredPreBrownianReal hW_cont
    measurable_const (fun _ i j ↦ ⟨|A i j|, fun _ ⟨_, _, h⟩ ↦ h ▸ le_rfl⟩) hb_bi
    (C := C_sde) (fun _ ↦ measurable_const)
    (fun _ _ _ _ ↦ ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ by simp [C_sde]⟩)
    hσ_bi stronglyMeasurable_const (memLp_const 0)
  have hX_raw := isStochTrajectory_of_isLinearItoSDESolution hW hW_cont (u := fun _ ↦ 0) hsol
  have hf_eq : (fun x (v : EuclideanSpace ℝ (Fin 0)) s ↦
      WithLp.toLp 2 (A_sde s *ᵥ x.ofLp) + WithLp.toLp 2 (B_sde s *ᵥ v.ofLp)) = ltiDrift A B := by
    ext x v s i; simp [A_sde, B_sde, ltiDrift_apply]
  have hg_eq : (fun s x i j ↦ (C_sde j s *ᵥ x.ofLp) i + (σ_sde j s).ofLp i) =
      ltiDiffusion 2 σ := by
    ext s x i j; simp [C_sde, σ_sde, ltiDiffusion_apply, EuclideanSpace.single]
  rw [hf_eq, hg_eq] at hX_raw
  have hmu_ne : matrixMeasure A ≠ 0 := by rw [hmu]; norm_num
  refine ⟨hmu, hA, hx, X, hX_raw, fun t ↦ ⟨linearExample_varianceFactor t,
    linearExample_ltiCovMatrix t, ?_, isGaussian_map_lti hW hx hX_raw t, ?_⟩, fun t δ ε hδ hε ↦ ?_,
    fun t _ ↦ ?_⟩
  · simpa only [sub_zero] using vecCrossMoment_lti_sub_det hW hx hX_raw t
  · simpa using integral_lti_eq_det hW hx hX_raw t
  · refine ⟨?_, ?_⟩
    · simpa only [sub_zero] using
        thm_stochastic_deviation hW hA (fun _ ↦ Set.mem_univ _) hx hX_raw hδ hε t
    · simpa only [sub_zero] using prob_lti_gaussian_bound hW hmu_ne hx hX_raw hδ t
  · have hδ₀ : (1 / 1000 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
    have hε₀ : (1 / 16 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
    refine ⟨?_, ?_⟩
    · simpa only [sub_zero] using
        thm_stochastic_deviation hW hA (fun _ ↦ Set.mem_univ _) hx hX_raw hδ₀ hε₀ t
    · simpa only [sub_zero] using prob_lti_gaussian_bound hW hmu_ne hx hX_raw hδ₀ t

end Papers.arxiv_2407_12225
end
