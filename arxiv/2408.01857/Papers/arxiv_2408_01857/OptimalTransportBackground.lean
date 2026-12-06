/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Karris, Evangelos A. Nikitopoulos,
   Ioannis G. Kevrekidis, Seungjoon Lee, Alexander Cloninger, "Using Linearized Optimal
   Transport to Predict the Evolution of Stochastic Particle Systems", arXiv:2408.01857,
   https://arxiv.org/abs/2408.01857. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.BirkhoffMatching
public import TauCeti.MeasureTheory.OptimalTransport.Brenier
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

import TauCeti.Analysis.Calculus.Gradient

/-!
# Optimal Transport Background (Section 2.1 of `arXiv:2408.01857`)

This module formalizes Section 2.1 of Karris, Nikitopoulos, Kevrekidis, Lee, and Cloninger,
*Using Linearized Optimal Transport to Predict the Evolution of Stochastic Particle Systems*,
`arXiv:2408.01857` (2025-11-16):

1. **Kantorovich Wasserstein-2 characterization and pushforward coupling bounds** (`eqn:wass-defn`):
   `wassersteinTwo_sq_isLeast_couplings`, `wassersteinTwo_isLeast_couplings`,
   `dist_map_le_sqrt_integral_sub_sq`, `dist_map_le_toReal_eLpNorm_sub`,
   `dist_map_le_lipschitz_mul`, and `dist_wassersteinSpace_map_le`.
2. **Repaired Brenier's theorem (`thm:brenier`) and canonical transport map `brenierMap`
   (`T_σ^μ`)**:
   `brenier_theorem`, `brenierMap`, `brenierMap_isKantorovichOptimal_of_ac`,
   `brenierMap_ae_eq_of_ac`, `brenierMap_hasLaw_of_ac`, and `brenierMap_memLp_of_ac`.
   (Counterexamples to literal inaccuracies in the source statement of `thm:brenier` live in
   `Papers.arxiv_2408_01857.BrenierCounterexamples`.)
3. **Empirical permutation optimality (`prop:permutation`)**:
   `discrete_optimal_transport_map` and `permutation_of_discrete_transport_map`.

## Main declarations

* `Papers.arxiv_2408_01857.wassersteinTwo_sq_isLeast_couplings`,
  `Papers.arxiv_2408_01857.wassersteinTwo_isLeast_couplings`
* `Papers.arxiv_2408_01857.dist_map_le_sqrt_integral_sub_sq`,
  `Papers.arxiv_2408_01857.dist_map_le_toReal_eLpNorm_sub`,
  `Papers.arxiv_2408_01857.dist_map_le_lipschitz_mul`,
  `Papers.arxiv_2408_01857.dist_wassersteinSpace_map_le`
* `Papers.arxiv_2408_01857.brenier_theorem`, `Papers.arxiv_2408_01857.brenierMap`,
  `Papers.arxiv_2408_01857.brenierMap_def`,
  `Papers.arxiv_2408_01857.brenierMap_isKantorovichOptimal_of_ac`,
  `Papers.arxiv_2408_01857.brenierMap_ae_eq_of_ac`,
  `Papers.arxiv_2408_01857.brenierMap_hasLaw_of_ac`,
  `Papers.arxiv_2408_01857.brenierMap_memLp_of_ac`
* `Papers.arxiv_2408_01857.discrete_optimal_transport_map`,
  `Papers.arxiv_2408_01857.permutation_of_discrete_transport_map`

## Source correspondence

* `ArXivSubmission20251116.tex` (`L248–294`):
  `eqn:wass-defn`, `thm:brenier`, definition of `T_σ^μ`, and `prop:permutation`.

## Formalization Notes

* `thm:brenier` (`L273`, `L275`): repaired statement integrates against `σ`, uses `EReal`-valued
  convex potential, and omits unconditional additive-constant potential uniqueness; see
  `README.md#formalization-notes` and `Papers/arxiv_2408_01857/BrenierCounterexamples.lean`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Gradient NNReal RealInnerProductSpace

namespace Papers.arxiv_2408_01857

section CouplingAndPushforward

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- **Kantorovich minimization characterization of `W₂²`** (`eqn:wass-defn`, L251–261):
`dist σ μ ^ 2` is the least quadratic integral over all couplings `γ ∈ Γ_{σ, μ}`. -/
theorem wassersteinTwo_sq_isLeast_couplings (σ μ : TauCeti.WassersteinSpace 2 E) :
    IsLeast
      ((fun γ : Measure (E × E) ↦ ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ) ''
        {γ | TauCeti.IsCoupling γ ((σ : ProbabilityMeasure E) : Measure E)
          ((μ : ProbabilityMeasure E) : Measure E)})
      (dist σ μ ^ 2) := by
  obtain ⟨π, hπ, hπ_opt⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
    two_ne_zero ENNReal.ofNat_ne_top
    ((σ : ProbabilityMeasure E) : Measure E) ((μ : ProbabilityMeasure E) : Measure E)
    ⟨((σ : ProbabilityMeasure E) : Measure E).prod ((μ : ProbabilityMeasure E) : Measure E),
      TauCeti.isCoupling_prod _ _⟩
  have hπ_opt' : TauCeti.IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) π
      ((σ : ProbabilityMeasure E) : Measure E) ((μ : ProbabilityMeasure E) : Measure E) := by
    refine (TauCeti.isOptimalCoupling_edist_rpow_iff measurable_edist two_ne_zero
      ENNReal.ofNat_ne_top).2 ?_
    simpa only [ENNReal.toReal_ofNat] using ⟨hπ, hπ_opt⟩
  refine ⟨⟨π, hπ, (TauCeti.WassersteinSpace.dist_sq_eq_integral hπ_opt').symm⟩, ?_⟩
  rintro _ ⟨γ, hγ, rfl⟩
  exact TauCeti.WassersteinSpace.dist_sq_le_integral hγ

/-- **Square-root Kantorovich characterization** (`eqn:wass-defn`, L251–261):
`W₂(σ, μ)` is the least value of `(∫ ‖x - y‖² dγ)^{1/2}` over couplings `γ ∈ Γ_{σ, μ}`. -/
theorem wassersteinTwo_isLeast_couplings (σ μ : TauCeti.WassersteinSpace 2 E) :
    IsLeast
      ((fun γ : Measure (E × E) ↦ Real.sqrt (∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ)) ''
        {γ | TauCeti.IsCoupling γ ((σ : ProbabilityMeasure E) : Measure E)
          ((μ : ProbabilityMeasure E) : Measure E)})
      (dist σ μ) := by
  obtain ⟨⟨π, hπ, hπ_eq⟩, hlb⟩ := wassersteinTwo_sq_isLeast_couplings σ μ
  refine ⟨⟨π, hπ, ?_⟩, ?_⟩
  · change Real.sqrt (∫ z, ‖z.1 - z.2‖ ^ 2 ∂π) = dist σ μ
    have hπ_eq' : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π = dist σ μ ^ 2 := hπ_eq
    rw [hπ_eq', Real.sqrt_sq dist_nonneg]
  · rintro _ ⟨γ, hγ, rfl⟩
    exact Real.le_sqrt_of_sq_le (hlb ⟨γ, hγ, rfl⟩)

/-- **Diagonal-pushforward `W₂` bound** (used in `thm:w2-euler-global-error` `(∗)`, L592–594,
and `cor:ptwise`, L719): if `T, S ∈ L²(μ)`, then `W₂(T_# μ, S_# μ) ≤ (∫ ‖T x - S x‖² dμ)^{1/2}`. -/
theorem dist_map_le_sqrt_integral_sub_sq
    {μ μT μS : TauCeti.WassersteinSpace 2 E} {T S : E → E}
    (hT : MemLp T 2 ((μ : ProbabilityMeasure E) : Measure E))
    (hS : MemLp S 2 ((μ : ProbabilityMeasure E) : Measure E))
    (hμT : ((μT : ProbabilityMeasure E) : Measure E) =
      ((μ : ProbabilityMeasure E) : Measure E).map T)
    (hμS : ((μS : ProbabilityMeasure E) : Measure E) =
      ((μ : ProbabilityMeasure E) : Measure E).map S) :
    dist μT μS ≤ Real.sqrt (∫ x, ‖T x - S x‖ ^ 2 ∂((μ : ProbabilityMeasure E) : Measure E)) := by
  let μ₀ : Measure E := ((μ : ProbabilityMeasure E) : Measure E)
  let T' : E → E := hT.aemeasurable.mk T
  let S' : E → E := hS.aemeasurable.mk S
  have hT'_meas : Measurable T' := hT.aemeasurable.measurable_mk
  have hS'_meas : Measurable S' := hS.aemeasurable.measurable_mk
  have hcoupl₀ := (Measure.isCoupling_diagonalCoupling μ₀).map hT'_meas hS'_meas
  have hmapT : μ₀.map T' = ((μT : ProbabilityMeasure E) : Measure E) :=
    (Measure.map_congr hT.aemeasurable.ae_eq_mk).symm.trans hμT.symm
  have hmapS : μ₀.map S' = ((μS : ProbabilityMeasure E) : Measure E) :=
    (Measure.map_congr hS.aemeasurable.ae_eq_mk).symm.trans hμS.symm
  have hcoupl : TauCeti.IsCoupling (Measure.map (Prod.map T' S') μ₀.diagonalCoupling)
      ((μT : ProbabilityMeasure E) : Measure E) ((μS : ProbabilityMeasure E) : Measure E) := by
    rwa [← hmapT, ← hmapS]
  have hsq : dist μT μS ^ 2 ≤ ∫ z : E × E, ‖z.1 - z.2‖ ^ 2
      ∂(Measure.map (Prod.map T' S') μ₀.diagonalCoupling) :=
    TauCeti.WassersteinSpace.dist_sq_le_integral hcoupl
  have hdp : μ₀.diagonalCoupling = μ₀.map fun x ↦ (x, x) :=
    (Measure.measurePreserving_diagonal μ₀).map_eq.symm
  have hmap_prod : Measure.map (Prod.map T' S') μ₀.diagonalCoupling =
      μ₀.map fun x ↦ (T' x, S' x) := by
    have hm : Measurable (fun x : E ↦ (x, x)) := measurable_id.prodMk measurable_id
    rw [hdp, Measure.map_map (hT'_meas.prodMap hS'_meas) hm]
    rfl
  have hint1 : ∫ z : E × E, ‖z.1 - z.2‖ ^ 2 ∂(Measure.map (Prod.map T' S') μ₀.diagonalCoupling) =
      ∫ x, ‖T' x - S' x‖ ^ 2 ∂μ₀ := by
    rw [hmap_prod]
    exact integral_map (hT'_meas.prodMk hS'_meas).aemeasurable
      ((continuous_norm.comp (continuous_fst.sub continuous_snd)).pow 2).aestronglyMeasurable
  have hint2 : ∫ x, ‖T' x - S' x‖ ^ 2 ∂μ₀ = ∫ x, ‖T x - S x‖ ^ 2 ∂μ₀ :=
    integral_congr_ae ((hT.aemeasurable.ae_eq_mk.symm.sub hS.aemeasurable.ae_eq_mk.symm).mono
      fun x hx ↦ congrArg (‖·‖ ^ 2) hx)
  exact Real.le_sqrt_of_sq_le (hsq.trans_eq (hint1.trans hint2))

/-- **Diagonal-pushforward `L²` bound using `eLpNorm`**. -/
theorem dist_map_le_toReal_eLpNorm_sub
    {μ μT μS : TauCeti.WassersteinSpace 2 E} {T S : E → E}
    (hT : MemLp T 2 ((μ : ProbabilityMeasure E) : Measure E))
    (hS : MemLp S 2 ((μ : ProbabilityMeasure E) : Measure E))
    (hμT : ((μT : ProbabilityMeasure E) : Measure E) =
      ((μ : ProbabilityMeasure E) : Measure E).map T)
    (hμS : ((μS : ProbabilityMeasure E) : Measure E) =
      ((μ : ProbabilityMeasure E) : Measure E).map S) :
    dist μT μS ≤ (eLpNorm (fun x ↦ T x - S x) 2
      ((μ : ProbabilityMeasure E) : Measure E)).toReal := by
  refine (dist_map_le_sqrt_integral_sub_sq hT hS hμT hμS).trans_eq ?_
  have hsub : MemLp (fun x ↦ T x - S x) 2 ((μ : ProbabilityMeasure E) : Measure E) := hT.sub hS
  rw [hsub.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofReal (by positivity)]
  simp [ENNReal.toReal_ofNat, Real.sqrt_eq_rpow]

/-- **Lipschitz pushforward contraction bound** (used in `thm:w2-euler-global-error` `(†)`,
L603–608): for a `K`-Lipschitz map `T : E → E`, `W₂(T_# σ, T_# μ) ≤ K * W₂(σ, μ)`. -/
theorem dist_map_le_lipschitz_mul
    {σ μ σT μT : TauCeti.WassersteinSpace 2 E} {T : E → E} {K : ℝ≥0}
    (hTm : Measurable T) (hLip : LipschitzWith K T)
    (hσT : ((σT : ProbabilityMeasure E) : Measure E) =
      ((σ : ProbabilityMeasure E) : Measure E).map T)
    (hμT : ((μT : ProbabilityMeasure E) : Measure E) =
      ((μ : ProbabilityMeasure E) : Measure E).map T) :
    dist σT μT ≤ (K : ℝ) * dist σ μ := by
  have h_ed : edist σT μT ≤ (K : ℝ≥0∞) * edist σ μ := by
    rw [TauCeti.WassersteinSpace.edist_def, TauCeti.WassersteinSpace.edist_def, hσT, hμT]
    exact TauCeti.wassersteinEDist_map_le_mul measurable_edist hTm hLip _ _
  have hfin : (K : ℝ≥0∞) * edist σ μ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (edist_ne_top σ μ)
  calc
    dist σT μT = (edist σT μT).toReal := dist_edist σT μT
    _ ≤ ((K : ℝ≥0∞) * edist σ μ).toReal := ENNReal.toReal_mono hfin h_ed
    _ = (K : ℝ) * dist σ μ := by
      rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ← dist_edist]

/-- **Pushforward map contraction in `TauCeti.WassersteinSpace.map`**. -/
theorem dist_wassersteinSpace_map_le
    (T : E → E) {K : ℝ≥0} (hTm : Measurable T) (hLip : LipschitzWith K T)
    (σ μ : TauCeti.WassersteinSpace 2 E) :
    dist (TauCeti.WassersteinSpace.map T (fun _ ↦ measurable_edist_right) hTm hLip σ)
        (TauCeti.WassersteinSpace.map T (fun _ ↦ measurable_edist_right) hTm hLip μ) ≤
      (K : ℝ) * dist σ μ :=
  dist_map_le_lipschitz_mul hTm hLip
    (by simp [TauCeti.WassersteinSpace.coe_map])
    (by simp [TauCeti.WassersteinSpace.coe_map])

end CouplingAndPushforward

section RepairedBrenierAndPermutation

/-- **Repaired Brenier's theorem (`thm:brenier`, L268–276)** on a finite-dimensional real inner
product space `E`: under `σ ≪ ρ` (for an additive Haar measure `ρ`), there is a unique optimal
coupling `γ` (`graphPlan T σ`), a `σ`-a.e. unique optimal transport map `T` satisfying
`W₂(σ, μ) = (∫ ‖x - T(x)‖² dσ(x))^{1/2}` (integrating against `σ`, not `μ`), and a lower
semicontinuous proper convex function `u : E → EReal` (`(-∞, +∞]`, not `ℝ`) whose gradient
`∇ (fun x ↦ (u x).toReal)` equals `T` `σ`-a.e. -/
theorem brenier_theorem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ρ : Measure E} [ρ.IsAddHaarMeasure]
    (σ μ : TauCeti.WassersteinSpace 2 E)
    (hσ : ((σ : ProbabilityMeasure E) : Measure E) ≪ ρ) :
    ∃ u : E → EReal,
      Convex ℝ {p : E × ℝ | u p.1 ≤ p.2} ∧
      LowerSemicontinuous u ∧
      (∀ x, u x ≠ ⊥) ∧
      (∀ᵐ x ∂((σ : ProbabilityMeasure E) : Measure E),
        (∀ᶠ x' in 𝓝 x, u x' ≠ ⊤) ∧ DifferentiableAt ℝ (fun x' ↦ (u x').toReal) x) ∧
      let T : E → E := ∇ fun x ↦ (u x).toReal
      TauCeti.IsKantorovichOptimalTransportMap
        (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        ((σ : ProbabilityMeasure E) : Measure E) ((μ : ProbabilityMeasure E) : Measure E) T ∧
      dist σ μ = Real.sqrt (∫ x, ‖x - T x‖ ^ 2
        ∂((σ : ProbabilityMeasure E) : Measure E)) ∧
      (∀ π, TauCeti.IsOptimalCoupling
          (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) π
          ((σ : ProbabilityMeasure E) : Measure E) ((μ : ProbabilityMeasure E) : Measure E) ↔
        π = TauCeti.graphPlan T ((σ : ProbabilityMeasure E) : Measure E)) ∧
      (∀ S : E → E, TauCeti.IsKantorovichOptimalTransportMap
          (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
          ((σ : ProbabilityMeasure E) : Measure E) ((μ : ProbabilityMeasure E) : Measure E) S →
        S =ᵐ[((σ : ProbabilityMeasure E) : Measure E)] T) := by
  have hfin := TauCeti.transportCost_norm_sub_sq_div_two_ne_top σ μ
  obtain ⟨u, hconv, hlsc, hbot, hdiff, hopt, hcoupl, huniq⟩ :=
    TauCeti.exists_isKantorovichOptimalTransportMap_gradient hσ hfin
  refine ⟨u, hconv, hlsc, hbot, hdiff, hopt, ?_, hcoupl, huniq⟩
  let T : E → E := ∇ fun x ↦ (u x).toReal
  have hc : Continuous (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) :=
    ENNReal.continuous_ofReal.comp
      (((continuous_norm.comp (continuous_fst.sub continuous_snd)).pow 2).div_const 2)
  have hπ := (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan
    hopt.toHasLaw hc.measurable.aemeasurable).1 hopt
  have hπ2 : TauCeti.IsOptimalCoupling
      (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ))
      (TauCeti.graphPlan T ((σ : ProbabilityMeasure E) : Measure E))
      ((σ : ProbabilityMeasure E) : Measure E) ((μ : ProbabilityMeasure E) : Measure E) := by
    have hcost : (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) =
        fun z ↦ (2 : ℝ≥0∞) * ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2) := by
      funext z
      exact TauCeti.edist_rpow_two_eq_two_mul_ofReal_norm_sub_sq_div_two z
    rw [hcost]
    exact hπ.const_mul ENNReal.ofNat_ne_top
  have hsq := TauCeti.WassersteinSpace.dist_sq_eq_integral hπ2
  have hTm : Measurable T := TauCeti.measurable_gradient fun x ↦ (u x).toReal
  have h_int_eq : ∫ z : E × E, ‖z.1 - z.2‖ ^ 2
        ∂(TauCeti.graphPlan T ((σ : ProbabilityMeasure E) : Measure E)) =
      ∫ x, ‖x - T x‖ ^ 2 ∂((σ : ProbabilityMeasure E) : Measure E) := by
    rw [TauCeti.graphPlan_def]
    exact integral_map (measurable_id.prodMk hTm).aemeasurable
      ((continuous_norm.comp (continuous_fst.sub continuous_snd)).pow 2).aestronglyMeasurable
  rw [h_int_eq] at hsq
  calc
    dist σ μ = Real.sqrt (dist σ μ ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ = Real.sqrt (∫ x, ‖x - T x‖ ^ 2 ∂((σ : ProbabilityMeasure E) : Measure E)) := by rw [hsq]

/-- **Canonical optimal transport map `T_σ^μ`** (L278–280 and L293–294): selects an optimal
Kantorovich transport map from `σ` to `μ` for the quadratic cost `‖x - y‖² / 2` whenever one
exists (covering both the `σ ≪ ρ` Brenier case and the uniform empirical discrete case). -/
@[nolint defsWithUnderscore]
def brenierMap {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (σ μ : TauCeti.WassersteinSpace 2 E) : E → E :=
  have := Classical.propDecidable (∃ T : E → E, TauCeti.IsKantorovichOptimalTransportMap
      (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      ((σ : ProbabilityMeasure E) : Measure E) ((μ : ProbabilityMeasure E) : Measure E) T)
  if h : ∃ T : E → E, TauCeti.IsKantorovichOptimalTransportMap
      (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      ((σ : ProbabilityMeasure E) : Measure E) ((μ : ProbabilityMeasure E) : Measure E) T
  then Classical.choose h else id

/-- Definitional unfolding of `brenierMap`. -/
theorem brenierMap_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (σ μ : TauCeti.WassersteinSpace 2 E) :
    brenierMap σ μ =
      (have := Classical.propDecidable (∃ T : E → E, TauCeti.IsKantorovichOptimalTransportMap
          (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
          ((σ : ProbabilityMeasure E) : Measure E) ((μ : ProbabilityMeasure E) : Measure E) T)
       if h : ∃ T : E → E, TauCeti.IsKantorovichOptimalTransportMap
          (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
          ((σ : ProbabilityMeasure E) : Measure E) ((μ : ProbabilityMeasure E) : Measure E) T
       then Classical.choose h else id) := by
  rfl

/-- When `σ ≪ ρ` for an additive Haar measure `ρ`, `brenierMap σ μ` is a Kantorovich optimal
transport map from `σ` to `μ`. -/
theorem brenierMap_isKantorovichOptimal_of_ac {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ρ : Measure E} [ρ.IsAddHaarMeasure]
    (σ μ : TauCeti.WassersteinSpace 2 E)
    (hσ : ((σ : ProbabilityMeasure E) : Measure E) ≪ ρ) :
    TauCeti.IsKantorovichOptimalTransportMap
      (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      ((σ : ProbabilityMeasure E) : Measure E) ((μ : ProbabilityMeasure E) : Measure E)
      (brenierMap σ μ) := by
  classical
  obtain ⟨u, -, -, -, -, hopt, -, -, -⟩ := brenier_theorem σ μ hσ
  have hex : ∃ T : E → E, TauCeti.IsKantorovichOptimalTransportMap
      (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      ((σ : ProbabilityMeasure E) : Measure E) ((μ : ProbabilityMeasure E) : Measure E) T :=
    ⟨_, hopt⟩
  rw [brenierMap_def]
  dsimp only
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

/-- `σ`-a.e. uniqueness of `brenierMap σ μ` when `σ ≪ ρ`. -/
theorem brenierMap_ae_eq_of_ac {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ρ : Measure E} [ρ.IsAddHaarMeasure]
    (σ μ : TauCeti.WassersteinSpace 2 E)
    (hσ : ((σ : ProbabilityMeasure E) : Measure E) ≪ ρ)
    {S : E → E}
    (hS : TauCeti.IsKantorovichOptimalTransportMap
      (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      ((σ : ProbabilityMeasure E) : Measure E) ((μ : ProbabilityMeasure E) : Measure E) S) :
    S =ᵐ[((σ : ProbabilityMeasure E) : Measure E)] brenierMap σ μ := by
  obtain ⟨u, -, -, -, -, -, -, -, huniq⟩ := brenier_theorem σ μ hσ
  exact (huniq S hS).trans (huniq _ (brenierMap_isKantorovichOptimal_of_ac σ μ hσ)).symm

/-- `brenierMap σ μ` has law `μ` under `σ` whenever `σ ≪ ρ`. -/
theorem brenierMap_hasLaw_of_ac {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ρ : Measure E} [ρ.IsAddHaarMeasure]
    (σ μ : TauCeti.WassersteinSpace 2 E)
    (hσ : ((σ : ProbabilityMeasure E) : Measure E) ≪ ρ) :
    HasLaw (brenierMap σ μ) ((μ : ProbabilityMeasure E) : Measure E)
      ((σ : ProbabilityMeasure E) : Measure E) :=
  (brenierMap_isKantorovichOptimal_of_ac σ μ hσ).toHasLaw

/-- `brenierMap σ μ ∈ L²(σ)` whenever `σ ≪ ρ`. -/
theorem brenierMap_memLp_of_ac {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ρ : Measure E} [ρ.IsAddHaarMeasure]
    (σ μ : TauCeti.WassersteinSpace 2 E)
    (hσ : ((σ : ProbabilityMeasure E) : Measure E) ≪ ρ) :
    MemLp (brenierMap σ μ) 2 ((σ : ProbabilityMeasure E) : Measure E) :=
  (brenierMap_hasLaw_of_ac σ μ hσ).memLp μ.hasFiniteMoment.memLp_id

/-- **Discrete empirical optimal transport via permutations** (`prop:permutation`, L285–291):
for uniform empirical measures `σ = N⁻¹ ∑ δ_{x_i}` and `μ = N⁻¹ ∑ δ_{y_i}` (`x` injective), the
optimal empirical permutation `τ = MeasureTheory.optimalEmpiricalPerm x y` induces an optimal
transport map `T` satisfying `T (x i) = y (τ i)` and `W₂(σ, μ) = (N⁻¹ ∑ ‖x_i - T(x_i)‖²)^{1/2}`.
-/
theorem discrete_optimal_transport_map {N : ℕ} [NeZero N] {E : Type*}
    [NormedAddCommGroup E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {x y : Fin N → E} (hx : Function.Injective x) :
    let σ := MeasureTheory.empiricalMeasureToWassersteinSpace 2 x
    let μ := MeasureTheory.empiricalMeasureToWassersteinSpace 2 y
    let τ := MeasureTheory.optimalEmpiricalPerm x y
    ∃ T : E → E,
      (∀ i : Fin N, T (x i) = y (τ i)) ∧
      HasLaw T ((μ : ProbabilityMeasure E) : Measure E)
        ((σ : ProbabilityMeasure E) : Measure E) ∧
      TauCeti.IsKantorovichOptimalTransportMap
        (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        ((σ : ProbabilityMeasure E) : Measure E) ((μ : ProbabilityMeasure E) : Measure E) T ∧
      dist σ μ = Real.sqrt ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖x i - T (x i)‖ ^ 2) := by
  classical
  intro σ μ τ
  let T : E → E := fun z ↦ if h : ∃ i : Fin N, x i = z then y (τ (Classical.choose h)) else z
  have hT_apply (i : Fin N) : T (x i) = y (τ i) := by
    have hex : ∃ j : Fin N, x j = x i := ⟨i, rfl⟩
    dsimp only [T]
    rw [dite_eq_left hex, hx (Classical.choose_spec hex)]
  have hT_meas : Measurable T := by
    intro A hA
    have hpre : T ⁻¹' A = ((Set.range x)ᶜ ∩ A) ∪
        ⋃ i : Fin N, if y (τ i) ∈ A then {x i} else ∅ := by
      ext z
      simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff, mem_range, mem_iUnion]
      by_cases hex : ∃ i : Fin N, x i = z
      · obtain ⟨i, hi⟩ := hex
        have hTz : T z = y (τ i) := by rw [← hi, hT_apply i]
        rw [hTz]
        constructor
        · rintro hy
          right
          refine ⟨i, ?_⟩
          simp [hy, hi]
        · rintro (⟨hno, _⟩ | ⟨j, hj⟩)
          · exact (hno ⟨i, hi⟩).elim
          · split_ifs at hj with hjA
            · rw [mem_singleton_iff] at hj
              have hij : i = j := hx (hi.trans hj)
              rwa [hij]
            · simp at hj
      · have hTz : T z = z := by
          dsimp only [T]
          exact dite_eq_right hex
        rw [hTz]
        refine ⟨fun hz ↦ Or.inl ⟨hex, hz⟩, ?_⟩
        rintro (⟨_, hz⟩ | ⟨j, hj⟩)
        · exact hz
        · split_ifs at hj with hjA
          · exact (hex ⟨j, (mem_singleton_iff.1 hj).symm⟩).elim
          · simp at hj
    rw [hpre]
    have hrange : MeasurableSet (Set.range x) := (Set.finite_range x).measurableSet
    refine (hrange.compl.inter hA).union (MeasurableSet.iUnion fun i ↦ ?_)
    split_ifs
    · exact measurableSet_singleton (x i)
    · exact MeasurableSet.empty
  have hσ_eq : ((σ : ProbabilityMeasure E) : Measure E) =
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E) := by
    simp [σ, MeasureTheory.coe_empiricalMeasureToWassersteinSpace]
  have hμ_eq : ((μ : ProbabilityMeasure E) : Measure E) =
      (TauCeti.Probability.empiricalMeasureOfFintype y : Measure E) := by
    simp [μ, MeasureTheory.coe_empiricalMeasureToWassersteinSpace]
  have hT_law : HasLaw T ((μ : ProbabilityMeasure E) : Measure E)
      ((σ : ProbabilityMeasure E) : Measure E) := by
    refine ⟨hT_meas.aemeasurable, ?_⟩
    rw [hσ_eq, hμ_eq]
    have hmap := TauCeti.Probability.map_empiricalMeasureOfFintype hT_meas x
    have hcoe := congrArg (fun ν : ProbabilityMeasure E ↦ (ν : Measure E)) hmap
    rw [ProbabilityMeasure.toMeasure_map] at hcoe
    rw [hcoe, show T ∘ x = y ∘ τ from funext hT_apply]
    exact congrArg (fun ν : ProbabilityMeasure E ↦ (ν : Measure E))
      (TauCeti.Probability.empiricalMeasureOfFintype_comp_equiv τ y)
  let cHalf : E × E → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)
  have hcost_eq : (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) =
      fun z ↦ (2 : ℝ≥0∞) * cHalf z := by
    funext z
    exact TauCeti.edist_rpow_two_eq_two_mul_ofReal_norm_sub_sq_div_two z
  have h2_map : (2 : ℝ≥0∞) * TauCeti.transportMapCost cHalf
      ((σ : ProbabilityMeasure E) : Measure E) T =
      (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (x i) (y (τ i)) ^ 2 := by
    rw [TauCeti.transportMapCost_def, ← lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top]
    have heq : (fun z ↦ (2 : ℝ≥0∞) * cHalf (z, T z)) = fun z ↦ edist z (T z) ^ 2 := by
      funext z
      have hz := congrFun hcost_eq (z, T z)
      rw [ENNReal.rpow_two] at hz
      exact hz.symm
    simp_rw [heq]
    have hl := TauCeti.Probability.lintegral_empiricalMeasureOfFintype (x := x)
      (f := fun z ↦ edist z (T z) ^ 2)
      ((measurable_edist.comp (measurable_id.prodMk hT_meas)).pow_const 2)
    rw [hσ_eq, hl, Fintype.card_fin]
    refine congrArg ((N : ℝ≥0∞)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [hT_apply i]
  have h2_cost : (2 : ℝ≥0∞) * TauCeti.transportCost cHalf
      ((σ : ProbabilityMeasure E) : Measure E) ((μ : ProbabilityMeasure E) : Measure E) =
      (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (x i) (y (τ i)) ^ 2 := by
    rw [← TauCeti.transportCost_const_mul two_ne_zero ENNReal.ofNat_ne_top]
    have hc2 : (fun z : E × E ↦ (2 : ℝ≥0∞) * cHalf z) =
        fun z ↦ edist z.1 z.2 ^ (2 : ℝ≥0∞).toReal := by
      funext z
      rw [ENNReal.toReal_ofNat]
      exact (congrFun hcost_eq z).symm
    simp_rw [hc2]
    rw [← TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist two_ne_zero
        ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofNat, ENNReal.rpow_two, hσ_eq, hμ_eq,
      MeasureTheory.wassersteinEDist_two_empiricalMeasureOfFintype_sq x y,
      ← MeasureTheory.optimalEmpiricalPerm_cost_eq x y]
  have hT_opt : TauCeti.IsKantorovichOptimalTransportMap cHalf
      ((σ : ProbabilityMeasure E) : Measure E) ((μ : ProbabilityMeasure E) : Measure E) T :=
    ⟨hT_law, (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).1
      (h2_map.trans h2_cost.symm)⟩
  have hdist : dist σ μ = Real.sqrt ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖x i - T (x i)‖ ^ 2) := by
    have hed : edist σ μ ^ 2 =
        ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖x i - T (x i)‖ ^ 2) := by
      rw [TauCeti.WassersteinSpace.edist_def, hσ_eq, hμ_eq,
        MeasureTheory.wassersteinEDist_two_empiricalMeasureOfFintype_sq x y,
        ← MeasureTheory.optimalEmpiricalPerm_cost_eq x y]
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
      rw [ENNReal.ofReal_mul (inv_nonneg.2 hNpos.le), ENNReal.ofReal_inv_of_pos hNpos,
        ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
      refine congrArg ((N : ℝ≥0∞)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [hT_apply i, edist_dist, dist_eq_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    have hsq : dist σ μ ^ 2 = (N : ℝ)⁻¹ * ∑ i : Fin N, ‖x i - T (x i)‖ ^ 2 := by
      rw [dist_edist, ← ENNReal.toReal_pow, hed, ENNReal.toReal_ofReal (by positivity)]
    rw [← hsq, Real.sqrt_sq dist_nonneg]
  exact ⟨T, hT_apply, hT_law, hT_opt, hdist⟩

/-- **Permutation realization for empirical transport maps** (`prop:permutation`, L290–291):
if `σ = N⁻¹ ∑ δ_{x_i}` and `μ = N⁻¹ ∑ δ_{y_i}` are uniform empirical measures on `N` distinct
points (`x, y` injective) and `T` pushes `σ` forward to `μ` (in particular, if `T` is any optimal
transport map), then there exists `τ : Equiv.Perm (Fin N)` such that `T (x i) = y (τ i)` for all
`i : Fin N`. -/
theorem permutation_of_discrete_transport_map {N : ℕ} [NeZero N] {E : Type*}
    [NormedAddCommGroup E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {x y : Fin N → E} (_hx : Function.Injective x) (hy : Function.Injective y)
    {T : E → E}
    (hT : HasLaw T
      ((MeasureTheory.empiricalMeasureToWassersteinSpace 2 y : ProbabilityMeasure E) : Measure E)
      ((MeasureTheory.empiricalMeasureToWassersteinSpace 2 x : ProbabilityMeasure E) : Measure E)) :
    ∃ τ : Equiv.Perm (Fin N), ∀ i : Fin N, T (x i) = y (τ i) := by
  classical
  have hσ_eq : ((MeasureTheory.empiricalMeasureToWassersteinSpace 2 x : ProbabilityMeasure E) :
      Measure E) = (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E) := by
    simp [MeasureTheory.coe_empiricalMeasureToWassersteinSpace]
  have hμ_eq : ((MeasureTheory.empiricalMeasureToWassersteinSpace 2 y : ProbabilityMeasure E) :
      Measure E) = (TauCeti.Probability.empiricalMeasureOfFintype y : Measure E) := by
    simp [MeasureTheory.coe_empiricalMeasureToWassersteinSpace]
  let T' : E → E := hT.aemeasurable.mk T
  have hT'_meas : Measurable T' := hT.aemeasurable.measurable_mk
  have hTT' : T =ᵐ[((MeasureTheory.empiricalMeasureToWassersteinSpace 2 x : ProbabilityMeasure E) :
      Measure E)] T' := hT.aemeasurable.ae_eq_mk
  have h_exists : ∀ j : Fin N, ∃ i : Fin N, T (x i) = y j := by
    intro j
    have hpos : (TauCeti.Probability.empiricalMeasureOfFintype y : Measure E) {y j} ≠ 0 := by
      rw [TauCeti.Probability.empiricalMeasureOfFintype_apply (measurableSet_singleton _),
        Fintype.card_fin]
      have hj_pos : (0 : ℝ≥0∞) < ∑ k : Fin N, ({y j} : Set E).indicator 1 (y k) :=
        lt_of_lt_of_le (by simp)
          (Finset.single_le_sum (f := fun k ↦ ({y j} : Set E).indicator (1 : E → ℝ≥0∞) (y k))
            (fun _ _ ↦ zero_le) (Finset.mem_univ j))
      exact mul_ne_zero (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top N)) hj_pos.ne'
    have hmap : (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E).map T' =
        (TauCeti.Probability.empiricalMeasureOfFintype y : Measure E) := by
      rw [← hσ_eq, ← Measure.map_congr hTT', hT.map_eq, hμ_eq]
    have hpre_pos : (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E)
        (T' ⁻¹' {y j}) ≠ 0 := by
      rwa [← Measure.map_apply hT'_meas (measurableSet_singleton _), hmap]
    rw [TauCeti.Probability.empiricalMeasureOfFintype_apply
      (hT'_meas (measurableSet_singleton _)), Fintype.card_fin] at hpre_pos
    have hsum_pos : ∑ i : Fin N, (T' ⁻¹' {y j}).indicator (1 : E → ℝ≥0∞) (x i) ≠ 0 :=
      fun h0 ↦ hpre_pos (by simp [h0])
    have hex_i : ∃ i : Fin N, (T' ⁻¹' {y j}).indicator (1 : E → ℝ≥0∞) (x i) ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact hsum_pos (Finset.sum_eq_zero fun i _ ↦ hnone i)
    obtain ⟨i, hi⟩ := hex_i
    have hT'xi : T' (x i) = y j := by
      by_contra hne
      apply hi
      simp [Set.indicator_of_notMem, hne]
    have hxi_pos : (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E) {x i} ≠ 0 := by
      rw [TauCeti.Probability.empiricalMeasureOfFintype_apply (measurableSet_singleton _),
        Fintype.card_fin]
      have hi_pos : (0 : ℝ≥0∞) < ∑ k : Fin N, ({x i} : Set E).indicator 1 (x k) :=
        lt_of_lt_of_le (by simp)
          (Finset.single_le_sum (f := fun k ↦ ({x i} : Set E).indicator (1 : E → ℝ≥0∞) (x k))
            (fun _ _ ↦ zero_le) (Finset.mem_univ i))
      exact mul_ne_zero (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top N)) hi_pos.ne'
    have hTxi_eq : T (x i) = T' (x i) := by
      by_contra hne
      apply hxi_pos
      refine measure_mono_null (fun z hz ↦ ?_) (ae_iff.1 (hσ_eq ▸ hTT'))
      rw [mem_singleton_iff.1 hz]
      exact hne
    exact ⟨i, hTxi_eq.trans hT'xi⟩
  let g : Fin N → Fin N := fun j ↦ Classical.choose (h_exists j)
  have hg_spec (j : Fin N) : T (x (g j)) = y j := Classical.choose_spec (h_exists j)
  have hg_inj : Function.Injective g := fun j₁ j₂ h12 ↦
    hy ((hg_spec j₁).symm.trans ((congrArg (fun k ↦ T (x k)) h12).trans (hg_spec j₂)))
  let e : Fin N ≃ Fin N := Equiv.ofBijective g (Finite.injective_iff_bijective.1 hg_inj)
  refine ⟨e.symm, fun i ↦ ?_⟩
  have he : g (e.symm i) = i := e.apply_symm_apply i
  rw [← hg_spec (e.symm i), he]

end RepairedBrenierAndPermutation

end Papers.arxiv_2408_01857
