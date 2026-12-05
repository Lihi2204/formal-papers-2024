module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Tornabene, Marco Veneroni,
   Giuseppe Savaré, "Generalized Wasserstein Barycenters", arXiv:2411.06838,
   https://arxiv.org/abs/2411.06838. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Papers.arxiv_2411_06838.Defs
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.OptimalTransport.Gluing
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Complete
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.GeneralizedGeodesic.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Measurable
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Separable

/-!
# Generalized Wasserstein Barycenters: Uniqueness in Hilbert Spaces

This module formalizes Lemma 2.1, Section 5.1, Section 5.2, and Theorem 1.1-(ii) of Tornabene,
Veneroni, and Savaré, *Generalized Wasserstein Barycenters* (`arXiv:2411.06838v2`):
- Three-plan gluing along a common marginal (Lemma 2.1);
- Generalized geodesics with basepoint `ν₀ ∈ 𝒫₂(H)` (Definition 5.1);
- The curve extension lemma via measure gluing (Lemma 5.2, Ambrosio–Gigli–Savaré Prop. 7.3.1);
- `1`-convexity of the single-positive-weight energy `onePositiveEnergy` along generalized
  geodesics with basepoint `ν₀` (Theorem 5.3);
- The Cauchy property of minimizing sequences (Corollary 5.4);
- Existence and uniqueness of the minimizer when `λ⁺` is concentrated on a single Dirac mass
  (Theorem 1.1-(ii)).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_06838

private instance instFactOneLeTwoUniq : Fact (1 ≤ (2 : ℝ≥0∞)) :=
  ⟨one_le_two⟩

private theorem isProbabilityMeasure_map_of_measurable
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ]; exact measure_univ⟩

section GluingLemma

/-- **Lemma 2.1** (Gluing Lemma; Ambrosio–Gigli–Savaré, Lemma 5.3.2): given
`ν₀, ν₁, ν₂ ∈ 𝒫₂(H)` and couplings `γ01 ∈ Γ(ν₀, ν₁)` and `γ02 ∈ Γ(ν₀, ν₂)`, there exists a
probability 3-plan `γ` on `H × H × H` with `(x₀, x₁)`-marginal `γ01` and `(x₀, x₂)`-marginal
`γ02`. -/
theorem exists_threePlan_gluing
    {H : Type*} [NormedAddCommGroup H] [CompleteSpace H] [SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H]
    (ν₀ ν₁ ν₂ : TauCeti.WassersteinSpace 2 H)
    {γ01 γ02 : Measure (H × H)}
    (hγ01 : TauCeti.IsCoupling γ01 ((ν₀ : ProbabilityMeasure H) : Measure H)
      ((ν₁ : ProbabilityMeasure H) : Measure H))
    (hγ02 : TauCeti.IsCoupling γ02 ((ν₀ : ProbabilityMeasure H) : Measure H)
      ((ν₂ : ProbabilityMeasure H) : Measure H)) :
    ∃ γ : Measure (H × H × H),
      IsProbabilityMeasure γ ∧
      γ.map (fun w ↦ (w.1, w.2.1)) = γ01 ∧
      γ.map (fun w ↦ (w.1, w.2.2)) = γ02 := by
  have : IsProbabilityMeasure γ01 := hγ01.isProbabilityMeasure
  have : IsProbabilityMeasure γ02 := hγ02.isProbabilityMeasure
  have hfst_eq : γ01.fst = γ02.fst := hγ01.fst_eq.trans hγ02.fst_eq.symm
  obtain ⟨γ, h1, h2⟩ := Measure.exists_glue_of_fst_eq γ01 hfst_eq
  refine ⟨γ, ⟨?_⟩, h1, h2⟩
  have huniv : (γ.map (Prod.map id Prod.fst)) Set.univ = 1 := by
    rw [h1]
    exact measure_univ
  rwa [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ] at huniv

end GluingLemma

section GeneralizedGeodesics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]

/-- **Definition 5.1** (Generalized geodesic with basepoint): a curve `γ_curve : ℝ → 𝒫₂(H)` is a
generalized geodesic connecting `γ₀` to `γ₁` with basepoint `ν₀` if there exists a 3-plan
`γ ∈ 𝒫(H × H × H)` whose `(x₀, x₂)` and `(x₁, x₂)` marginals are quadratic optimal couplings of
`(γ₀, ν₀)` and `(γ₁, ν₀)` respectively, and such that `γ_curve t = ((1 - t) x₀ + t x₁)_# γ` for
every `t ∈ [0, 1]`. -/
def IsGeneralizedGeodesicWithBasepoint
    (ν₀ γ₀ γ₁ : TauCeti.WassersteinSpace 2 H)
    (γ_curve : ℝ → TauCeti.WassersteinSpace 2 H) : Prop :=
  ∃ γ : Measure (H × H × H),
    TauCeti.IsOptimalCoupling (fun z : H × H ↦ edist z.1 z.2 ^ (2 : ℝ))
      (γ.map (fun w ↦ (w.1, w.2.2)))
      ((γ₀ : ProbabilityMeasure H) : Measure H)
      ((ν₀ : ProbabilityMeasure H) : Measure H) ∧
    TauCeti.IsOptimalCoupling (fun z : H × H ↦ edist z.1 z.2 ^ (2 : ℝ))
      (γ.map (fun w ↦ (w.2.1, w.2.2)))
      ((γ₁ : ProbabilityMeasure H) : Measure H)
      ((ν₀ : ProbabilityMeasure H) : Measure H) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ((γ_curve t : ProbabilityMeasure H) : Measure H) =
        γ.map (fun w ↦ (1 - t) • w.1 + t • w.2.1)

omit [CompleteSpace H] [SeparableSpace H] [BorelSpace H] in
/-- Characterization lemma for `IsGeneralizedGeodesicWithBasepoint`. -/
theorem isGeneralizedGeodesicWithBasepoint_iff
    (ν₀ γ₀ γ₁ : TauCeti.WassersteinSpace 2 H)
    (γ_curve : ℝ → TauCeti.WassersteinSpace 2 H) :
    IsGeneralizedGeodesicWithBasepoint ν₀ γ₀ γ₁ γ_curve ↔
      ∃ γ : Measure (H × H × H),
        TauCeti.IsOptimalCoupling (fun z : H × H ↦ edist z.1 z.2 ^ (2 : ℝ))
          (γ.map (fun w ↦ (w.1, w.2.2)))
          ((γ₀ : ProbabilityMeasure H) : Measure H)
          ((ν₀ : ProbabilityMeasure H) : Measure H) ∧
        TauCeti.IsOptimalCoupling (fun z : H × H ↦ edist z.1 z.2 ^ (2 : ℝ))
          (γ.map (fun w ↦ (w.2.1, w.2.2)))
          ((γ₁ : ProbabilityMeasure H) : Measure H)
          ((ν₀ : ProbabilityMeasure H) : Measure H) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ((γ_curve t : ProbabilityMeasure H) : Measure H) =
            γ.map (fun w ↦ (1 - t) • w.1 + t • w.2.1) := by
  unfold IsGeneralizedGeodesicWithBasepoint
  exact Iff.rfl

omit [CompleteSpace H] [SeparableSpace H] [BorelSpace H] in
/-- A generalized geodesic with basepoint starts at `γ₀` at time `t = 0`. -/
theorem IsGeneralizedGeodesicWithBasepoint.apply_zero
    {ν₀ γ₀ γ₁ : TauCeti.WassersteinSpace 2 H}
    {γ_curve : ℝ → TauCeti.WassersteinSpace 2 H}
    (hγ : IsGeneralizedGeodesicWithBasepoint ν₀ γ₀ γ₁ γ_curve) :
    γ_curve 0 = γ₀ := by
  obtain ⟨γ, h02, _, hcurve⟩ := (isGeneralizedGeodesicWithBasepoint_iff _ _ _ _).1 hγ
  apply TauCeti.WassersteinSpace.ext
  apply ProbabilityMeasure.toMeasure_injective
  rw [hcurve 0 ⟨le_rfl, zero_le_one⟩, ← h02.toIsCoupling.fst_eq, Measure.fst,
    Measure.map_map measurable_fst (by fun_prop)]
  congr 1
  ext w
  simp

omit [CompleteSpace H] [SeparableSpace H] [BorelSpace H] in
/-- A generalized geodesic with basepoint ends at `γ₁` at time `t = 1`. -/
theorem IsGeneralizedGeodesicWithBasepoint.apply_one
    {ν₀ γ₀ γ₁ : TauCeti.WassersteinSpace 2 H}
    {γ_curve : ℝ → TauCeti.WassersteinSpace 2 H}
    (hγ : IsGeneralizedGeodesicWithBasepoint ν₀ γ₀ γ₁ γ_curve) :
    γ_curve 1 = γ₁ := by
  obtain ⟨γ, _, h12, hcurve⟩ := (isGeneralizedGeodesicWithBasepoint_iff _ _ _ _).1 hγ
  apply TauCeti.WassersteinSpace.ext
  apply ProbabilityMeasure.toMeasure_injective
  rw [hcurve 1 ⟨zero_le_one, le_rfl⟩, ← h12.toIsCoupling.fst_eq, Measure.fst,
    Measure.map_map measurable_fst (by fun_prop)]
  congr 1
  ext w
  simp

omit [InnerProductSpace ℝ H] in
private theorem isOptimalCoupling_sq_swap
    {μ ν : Measure H} {π : Measure (H × H)}
    (hπ : TauCeti.IsCoupling π μ ν)
    (he : eLpNorm (fun z : H × H ↦ edist z.1 z.2) 2 π = TauCeti.wassersteinEDist 2 μ ν) :
    TauCeti.IsOptimalCoupling (fun z : H × H ↦ edist z.1 z.2 ^ (2 : ℝ))
      (π.map Prod.swap) ν μ := by
  have hiff :
      TauCeti.IsOptimalCoupling (fun z : H × H ↦ edist z.1 z.2 ^ (2 : ℝ))
        (π.map Prod.swap) ν μ ↔
        TauCeti.IsCoupling (π.map Prod.swap) ν μ ∧
          eLpNorm (fun z : H × H ↦ edist z.1 z.2) 2 (π.map Prod.swap) =
            TauCeti.wassersteinEDist 2 ν μ := by
    simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using
      TauCeti.isOptimalCoupling_edist_rpow_iff (π := π.map Prod.swap) (μ := ν) (ν := μ)
        measurable_edist two_ne_zero ENNReal.ofNat_ne_top
  rw [hiff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Measure.fst, Measure.map_map measurable_fst measurable_swap]
    exact hπ.snd_eq
  · rw [Measure.snd, Measure.map_map measurable_snd measurable_swap]
    exact hπ.fst_eq
  · have hswap :
        eLpNorm (fun z : H × H ↦ edist z.1 z.2) 2 (π.map Prod.swap) =
          eLpNorm (fun z : H × H ↦ edist z.1 z.2) 2 π := by
      rw [eLpNorm_map_measure (by fun_prop) measurable_swap.aemeasurable]
      refine eLpNorm_congr_ae (.of_forall fun z ↦ ?_)
      exact edist_comm z.2 z.1
    rw [hswap, he, TauCeti.wassersteinEDist_comm measurable_edist]

/-- **Existence of generalized geodesics with basepoint** (Section 5.1): for any
`ν₀, γ₀, γ₁ ∈ 𝒫₂(H)`, there exists a generalized geodesic connecting `γ₀` to `γ₁` with basepoint
`ν₀`. -/
theorem exists_generalizedGeodesicWithBasepoint
    (ν₀ γ₀ γ₁ : TauCeti.WassersteinSpace 2 H) :
    ∃ γ_curve : ℝ → TauCeti.WassersteinSpace 2 H,
      IsGeneralizedGeodesicWithBasepoint ν₀ γ₀ γ₁ γ_curve := by
  let mν₀ : Measure H := ((ν₀ : ProbabilityMeasure H) : Measure H)
  let mγ₀ : Measure H := ((γ₀ : ProbabilityMeasure H) : Measure H)
  let mγ₁ : Measure H := ((γ₁ : ProbabilityMeasure H) : Measure H)
  obtain ⟨π₀, hπ₀⟩ := exists_isOptimalCoupling_sq ν₀ γ₀
  obtain ⟨π₁, hπ₁⟩ := exists_isOptimalCoupling_sq ν₀ γ₁
  obtain ⟨γ_tc, hγ_tc⟩ := TauCeti.exists_isGeneralizedGeodesicPlan two_ne_zero mν₀ mγ₀ mγ₁
    ⟨π₀, hπ₀.toIsCoupling⟩ ⟨π₁, hπ₁.toIsCoupling⟩
  let perm : H × H × H → H × H × H := fun w ↦ (w.2.1, w.2.2, w.1)
  have hperm : Measurable perm := by fun_prop
  let γ : Measure (H × H × H) := γ_tc.map perm
  have hchoose (t : ℝ) :
      ∃ μ : TauCeti.WassersteinSpace 2 H,
        ((μ : ProbabilityMeasure H) : Measure H) = TauCeti.generalizedGeodesic γ_tc t :=
    TauCeti.exists_coe_eq_generalizedGeodesic hγ_tc.isCoupling_snd t
  classical
  refine ⟨fun t ↦ (hchoose t).choose, ?_⟩
  rw [isGeneralizedGeodesicWithBasepoint_iff]
  refine ⟨γ, ?_, ?_, ?_⟩
  · have hmap02 :
        γ.map (fun w ↦ (w.1, w.2.2)) =
          (γ_tc.map (Prod.map id Prod.fst)).map Prod.swap := by
      dsimp only [γ, perm]
      rw [Measure.map_map (by fun_prop) hperm, Measure.map_map measurable_swap (by fun_prop)]
      rfl
    rw [hmap02]
    exact isOptimalCoupling_sq_swap hγ_tc.isCoupling_left hγ_tc.eLpNorm_left
  · have hmap12 :
        γ.map (fun w ↦ (w.2.1, w.2.2)) =
          (γ_tc.map (Prod.map id Prod.snd)).map Prod.swap := by
      dsimp only [γ, perm]
      rw [Measure.map_map (by fun_prop) hperm, Measure.map_map measurable_swap (by fun_prop)]
      rfl
    rw [hmap12]
    exact isOptimalCoupling_sq_swap hγ_tc.isCoupling_right hγ_tc.eLpNorm_right
  · intro t _
    rw [(hchoose t).choose_spec, TauCeti.generalizedGeodesic_def]
    dsimp only [γ, perm]
    rw [Measure.map_map (by fun_prop) hperm]
    rfl

end GeneralizedGeodesics

section CurveExtension

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]

/-- **Lemma 5.2** (Curve extension lemma; Ambrosio–Gigli–Savaré, Proposition 7.3.1): given a
probability plan `γ` on `H × H` with finite quadratic moments, a target measure `ν ∈ 𝒫₂(H)`, and
`t ∈ [0, 1]`, there exists a probability 3-plan `ν_t` on `H × H × H` with `(x₀, x₁)`-marginal `γ`
whose `((1 - t) x₀ + t x₁, x₂)`-marginal is a quadratic optimal coupling of
`((1 - t) x₀ + t x₁)_# γ` and `ν`. -/
theorem exists_curveExtension_plan
    {γ : Measure (H × H)} [IsProbabilityMeasure γ]
    (hγ₀ : TauCeti.HasFiniteMoment 2 γ.fst)
    (hγ₁ : TauCeti.HasFiniteMoment 2 γ.snd)
    (ν : TauCeti.WassersteinSpace 2 H)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ ν_t : Measure (H × H × H),
      IsProbabilityMeasure ν_t ∧
      ν_t.map (fun w ↦ (w.1, w.2.1)) = γ ∧
      TauCeti.IsOptimalCoupling (fun z : H × H ↦ edist z.1 z.2 ^ (2 : ℝ))
        (ν_t.map (fun w ↦ ((1 - t) • w.1 + t • w.2.1, w.2.2)))
        (γ.map (fun z : H × H ↦ (1 - t) • z.1 + t • z.2))
        ((ν : ProbabilityMeasure H) : Measure H) := by
  have _ := ht
  let interp : H × H → H := fun z ↦ (1 - t) • z.1 + t • z.2
  have hinterp_meas : Measurable interp := by fun_prop
  have hpair_meas : Measurable (fun z : H × H ↦ (z, interp z)) := by fun_prop
  let π₁ : Measure ((H × H) × H) := γ.map (fun z : H × H ↦ (z, interp z))
  have hπ₁_fst : π₁.fst = γ := by
    dsimp only [π₁]
    rw [Measure.fst_map_prodMk measurable_id' hinterp_meas]
    exact Measure.map_id
  have hπ₁_snd : π₁.snd = γ.map interp := by
    dsimp only [π₁]
    exact Measure.snd_map_prodMk measurable_id' hinterp_meas
  let liftFn : H × H → H × H × H := fun z ↦ ((0 : H), z)
  have hlift0_meas : Measurable liftFn := by fun_prop
  let lift0 : Measure (H × H × H) := γ.map liftFn
  have hlift0_snd : lift0.snd = γ := by
    dsimp only [lift0, liftFn]
    rw [Measure.snd, Measure.map_map measurable_snd hlift0_meas]
    exact Measure.map_id
  have hmom_interp : TauCeti.HasFiniteMoment 2 (γ.map interp) := by
    have hgen : TauCeti.generalizedGeodesic lift0 t = γ.map interp := by
      rw [TauCeti.generalizedGeodesic_def]
      dsimp only [lift0, liftFn, interp]
      rw [Measure.map_map (g := fun w : H × H × H ↦ (1 - t) • w.2.1 + t • w.2.2)
        (f := fun z : H × H ↦ ((0 : H), z)) (by fun_prop) hlift0_meas]
      rfl
    rw [← hgen]
    exact TauCeti.hasFiniteMoment_generalizedGeodesic
      (by rwa [hlift0_snd]) (by rwa [hlift0_snd]) t
  let mν : Measure H := ((ν : ProbabilityMeasure H) : Measure H)
  obtain ⟨π₂, hπ₂⟩ := TauCeti.exists_isOptimalCoupling_edist_rpow (γ.map interp) mν 2
  have : IsProbabilityMeasure π₂ := hπ₂.toIsCoupling.isProbabilityMeasure
  have hglue_eq : π₁.snd = π₂.fst := hπ₁_snd.trans hπ₂.toIsCoupling.fst_eq.symm
  obtain ⟨ζ, hζ₁, hζ₂⟩ :=
    MeasureTheory.Measure.exists_glue_of_standardBorel_right (π := π₁) (σ := π₂) hglue_eq
  let proj : (H × H) × H × H → H × H × H := fun u ↦ (u.1.1, u.1.2, u.2.2)
  have hproj_meas : Measurable proj := by fun_prop
  let ν_t : Measure (H × H × H) := ζ.map proj
  have hζ_prob : IsProbabilityMeasure ζ := by
    refine ⟨?_⟩
    have huniv : (ζ.snd) Set.univ = 1 := by
      rw [hζ₂]
      exact measure_univ
    rwa [Measure.snd_apply MeasurableSet.univ, preimage_univ] at huniv
  have hν_t_prob : IsProbabilityMeasure ν_t :=
    isProbabilityMeasure_map_of_measurable hproj_meas
  have hae_mid : ∀ᵐ u ∂ζ, u.2.1 = interp u.1 := by
    have hzero : ∫⁻ u, edist u.2.1 (interp u.1) ∂ζ = 0 := by
      have hmap_eq :
          ∫⁻ u, edist u.2.1 (interp u.1) ∂ζ =
            ∫⁻ p : (H × H) × H, edist p.2 (interp p.1) ∂(ζ.map (Prod.map id Prod.fst)) := by
        rw [lintegral_map (f := fun p : (H × H) × H ↦ edist p.2 (interp p.1))
          (by fun_prop) (measurable_id.prodMap measurable_fst)]
        rfl
      rw [hmap_eq, hζ₁]
      dsimp only [π₁]
      rw [lintegral_map (f := fun p : (H × H) × H ↦ edist p.2 (interp p.1))
        (by fun_prop) hpair_meas]
      simp
    rw [lintegral_eq_zero_iff (by fun_prop)] at hzero
    filter_upwards [hzero] with u hu
    exact edist_eq_zero.1 hu
  refine ⟨ν_t, hν_t_prob, ?_, ?_⟩
  · have h1 : ν_t.map (fun w ↦ (w.1, w.2.1)) = ζ.fst := by
      dsimp only [ν_t, proj]
      rw [Measure.map_map (by fun_prop) hproj_meas]
      rfl
    have h2 : ζ.fst = (ζ.map (Prod.map id Prod.fst)).fst := by
      rw [Measure.fst, Measure.fst,
        Measure.map_map measurable_fst (measurable_id.prodMap measurable_fst)]
      rfl
    rw [h1, h2, hζ₁, hπ₁_fst]
  · have hmap_opt : ν_t.map (fun w ↦ (interp (w.1, w.2.1), w.2.2)) = π₂ := by
      have h1 :
          ν_t.map (fun w ↦ (interp (w.1, w.2.1), w.2.2)) =
            ζ.map (fun u ↦ (interp u.1, u.2.2)) := by
        dsimp only [ν_t, proj]
        rw [Measure.map_map (by fun_prop) hproj_meas]
        rfl
      have h2 : ζ.map (fun u ↦ (interp u.1, u.2.2)) = ζ.snd := by
        rw [Measure.snd]
        refine Measure.map_congr ?_
        filter_upwards [hae_mid] with u hu
        exact Prod.ext hu.symm rfl
      rw [h1, h2, hζ₂]
    change TauCeti.IsOptimalCoupling (fun z : H × H ↦ edist z.1 z.2 ^ (2 : ℝ))
      (ν_t.map (fun w ↦ (interp (w.1, w.2.1), w.2.2))) (γ.map interp) mν
    rw [hmap_opt]
    exact hπ₂

end CurveExtension

section OnePositiveEnergyAndConvexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]

/-- **Definition `def:onepos`**: the generalized barycenter energy functional in the single
positive-weight regime `λ⁺ = (1 + α) δ_{ν₀}`, `λ⁻ = σ`:
`ℰ(μ) = (1 + α) W₂²(μ, ν₀) - ∫ W₂²(μ, ν) dσ(ν)`. -/
def onePositiveEnergy
    (α : ℝ) (ν₀ : TauCeti.WassersteinSpace 2 H)
    (σ : Measure (TauCeti.WassersteinSpace 2 H))
    (μ : TauCeti.WassersteinSpace 2 H) : ℝ :=
  (1 + α) * dist μ ν₀ ^ 2 - ∫ ν, dist μ ν ^ 2 ∂σ

omit [InnerProductSpace ℝ H] in
/-- Definitional unfolding lemma for `onePositiveEnergy`. -/
theorem onePositiveEnergy_def
    (α : ℝ) (ν₀ : TauCeti.WassersteinSpace 2 H)
    (σ : Measure (TauCeti.WassersteinSpace 2 H))
    (μ : TauCeti.WassersteinSpace 2 H) :
    onePositiveEnergy α ν₀ σ μ =
      (1 + α) * dist μ ν₀ ^ 2 - ∫ ν, dist μ ν ^ 2 ∂σ := by
  unfold onePositiveEnergy
  rfl

omit [InnerProductSpace ℝ H] in
/-- When `λ⁺ = (1 + α) δ_{ν₀}` with `0 ≤ α`, `barycenterEnergy lam μ` coincides with
`onePositiveEnergy α ν₀ (negPart lam) μ`. -/
theorem barycenterEnergy_eq_onePositiveEnergy_of_posPart_dirac
    {lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    {α : ℝ} (hα : 0 ≤ α) {ν₀ : TauCeti.WassersteinSpace 2 H}
    (hpos : posPart lam = ENNReal.ofReal (1 + α) • Measure.dirac ν₀)
    (μ : TauCeti.WassersteinSpace 2 H) :
    barycenterEnergy lam μ = onePositiveEnergy α ν₀ (negPart lam) μ := by
  rw [barycenterEnergy_def, onePositiveEnergy_def, hpos, integral_smul_measure,
    ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
  have hmeas : Measurable (fun ν : TauCeti.WassersteinSpace 2 H ↦ dist μ ν ^ 2) :=
    (TauCeti.WassersteinSpace.measurable_dist.comp
      (measurable_const.prodMk measurable_id)).pow_const 2
  rw [integral_dirac' (fun ν ↦ dist μ ν ^ 2) ν₀ hmeas.stronglyMeasurable]

omit [InnerProductSpace ℝ H] in
/-- Continuity of `onePositiveEnergy α ν₀ σ` with respect to the `W₂` metric when `σ` is a finite
measure with finite quadratic moment `∫ m₂²(ν) dσ(ν) < ∞`. -/
theorem continuous_onePositiveEnergy
    (α : ℝ) (ν₀ : TauCeti.WassersteinSpace 2 H)
    {σ : Measure (TauCeti.WassersteinSpace 2 H)} [IsFiniteMeasure σ]
    (hσ : Integrable secondMomentSq σ) :
    Continuous (onePositiveEnergy α ν₀ σ) := by
  have h1 : Continuous (fun μ : TauCeti.WassersteinSpace 2 H ↦ (1 + α) * dist μ ν₀ ^ 2) := by
    fun_prop
  have h2 : Continuous (fun μ : TauCeti.WassersteinSpace 2 H ↦ ∫ ν, dist μ ν ^ 2 ∂σ) := by
    refine continuous_iff_continuousAt.2 fun μ₀ ↦ ?_
    refine continuousAt_of_dominated
      (bound := fun ν ↦ 4 + 4 * secondMomentSq μ₀ + 4 * secondMomentSq ν) ?_ ?_ ?_ ?_
    · filter_upwards with μ
      have hmeas : Measurable (fun ν : TauCeti.WassersteinSpace 2 H ↦ dist μ ν ^ 2) :=
        (TauCeti.WassersteinSpace.measurable_dist.comp
          (measurable_const.prodMk measurable_id)).pow_const 2
      exact hmeas.aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds μ₀ zero_lt_one] with μ hμ
      filter_upwards with ν
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have htri : dist μ ν ≤ dist μ μ₀ + dist μ₀ ν := dist_triangle μ μ₀ ν
      have hsq0 : dist μ ν ^ 2 ≤ (dist μ μ₀ + dist μ₀ ν) ^ 2 :=
        pow_le_pow_left₀ dist_nonneg htri 2
      have hsq1 : dist μ ν ^ 2 ≤ 2 * dist μ μ₀ ^ 2 + 2 * dist μ₀ ν ^ 2 := by
        nlinarith [sq_nonneg (dist μ μ₀ - dist μ₀ ν)]
      have hball : dist μ μ₀ ^ 2 ≤ 1 := by
        rw [Metric.mem_ball] at hμ
        nlinarith [dist_nonneg (x := μ) (y := μ₀)]
      have hsq2 : dist μ₀ ν ^ 2 ≤ 2 * secondMomentSq μ₀ + 2 * secondMomentSq ν :=
        dist_sq_le_two_mul_secondMomentSq_add μ₀ ν
      calc dist μ ν ^ 2
          ≤ 2 * dist μ μ₀ ^ 2 + 2 * dist μ₀ ν ^ 2 := hsq1
        _ ≤ 2 * 1 + 2 * (2 * secondMomentSq μ₀ + 2 * secondMomentSq ν) := by gcongr
        _ ≤ 4 + 4 * secondMomentSq μ₀ + 4 * secondMomentSq ν := by linarith
    · exact ((integrable_const _).add (integrable_const _)).add (hσ.const_mul 4)
    · filter_upwards with ν
      fun_prop
  have heq : onePositiveEnergy α ν₀ σ =
      fun μ ↦ (1 + α) * dist μ ν₀ ^ 2 - ∫ ν, dist μ ν ^ 2 ∂σ := by
    ext μ
    exact onePositiveEnergy_def α ν₀ σ μ
  rw [heq]
  exact h1.sub h2

omit [InnerProductSpace ℝ H] in
/-- Under `0 ≤ α`, `σ Set.univ = ENNReal.ofReal α`, and `Integrable secondMomentSq σ`, the
functional `onePositiveEnergy α ν₀ σ` is bounded below on `𝒫₂(H)`. -/
theorem bddBelow_range_onePositiveEnergy
    {α : ℝ} (hα : 0 ≤ α)
    (ν₀ : TauCeti.WassersteinSpace 2 H)
    {σ : Measure (TauCeti.WassersteinSpace 2 H)}
    (hσ_mass : σ Set.univ = ENNReal.ofReal α)
    (hσ_mom : Integrable secondMomentSq σ) :
    BddBelow (Set.range (onePositiveEnergy α ν₀ σ)) := by
  have hfin : IsFiniteMeasure σ := ⟨by rw [hσ_mass]; exact ENNReal.ofReal_lt_top⟩
  have hσ_real : σ.real Set.univ = α := by
    rw [Measure.real, hσ_mass, ENNReal.toReal_ofReal hα]
  refine ⟨-(2 + α) * (2 * α * secondMomentSq ν₀ + 2 * ∫ ν, secondMomentSq ν ∂σ), ?_⟩
  rintro _ ⟨μ, rfl⟩
  rw [onePositiveEnergy_def]
  have hσ_dist_int : Integrable (fun ν ↦ dist μ ν ^ 2) σ := by
    have hmeas : Measurable (fun ν : TauCeti.WassersteinSpace 2 H ↦ dist μ ν ^ 2) :=
      (TauCeti.WassersteinSpace.measurable_dist.comp
        (measurable_const.prodMk measurable_id)).pow_const 2
    refine ((integrable_const (2 * secondMomentSq μ)).add (hσ_mom.const_mul 2)).mono'
      hmeas.aestronglyMeasurable (.of_forall fun ν ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact dist_sq_le_two_mul_secondMomentSq_add μ ν
  set ε : ℝ := 1 / (1 + α)
  have hε : 0 < ε := by positivity
  have hpt (ν : TauCeti.WassersteinSpace 2 H) :
      dist μ ν ^ 2 ≤ (1 + ε) * dist μ ν₀ ^ 2 + (2 + α) * dist ν₀ ν ^ 2 := by
    have htri : dist μ ν ≤ dist μ ν₀ + dist ν₀ ν := dist_triangle μ ν₀ ν
    have hsq : dist μ ν ^ 2 ≤ (dist μ ν₀ + dist ν₀ ν) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg htri 2
    have hyoung :
        ε * (dist μ ν₀ + dist ν₀ ν) ^ 2 ≤
          ε * (1 + ε) * dist μ ν₀ ^ 2 + (1 + ε) * dist ν₀ ν ^ 2 := by
      nlinarith [sq_nonneg (ε * dist μ ν₀ - dist ν₀ ν)]
    have hyoung_div :
        (dist μ ν₀ + dist ν₀ ν) ^ 2 ≤
          (1 + ε) * dist μ ν₀ ^ 2 + (1 + 1 / ε) * dist ν₀ ν ^ 2 := by
      have h1 :
          ε * (dist μ ν₀ + dist ν₀ ν) ^ 2 ≤
            ε * ((1 + ε) * dist μ ν₀ ^ 2 + (1 + 1 / ε) * dist ν₀ ν ^ 2) := by
        have hε_ne : ε ≠ 0 := ne_of_gt hε
        calc ε * (dist μ ν₀ + dist ν₀ ν) ^ 2
            ≤ ε * (1 + ε) * dist μ ν₀ ^ 2 + (1 + ε) * dist ν₀ ν ^ 2 := hyoung
          _ = ε * ((1 + ε) * dist μ ν₀ ^ 2 + (1 + 1 / ε) * dist ν₀ ν ^ 2) := by
              field_simp [hε_ne]
              ring
      exact le_of_mul_le_mul_left h1 hε
    have h1_add_inv : 1 + 1 / ε = 2 + α := by
      dsimp only [ε]
      rw [one_div_one_div]
      ring
    rw [h1_add_inv] at hyoung_div
    linarith
  have hν₀_dist_int : Integrable (fun ν ↦ dist ν₀ ν ^ 2) σ := by
    have hmeas : Measurable (fun ν : TauCeti.WassersteinSpace 2 H ↦ dist ν₀ ν ^ 2) :=
      (TauCeti.WassersteinSpace.measurable_dist.comp
        (measurable_const.prodMk measurable_id)).pow_const 2
    refine ((integrable_const (2 * secondMomentSq ν₀)).add (hσ_mom.const_mul 2)).mono'
      hmeas.aestronglyMeasurable (.of_forall fun ν ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact dist_sq_le_two_mul_secondMomentSq_add ν₀ ν
  have hint1 :
      ∫ ν, dist μ ν ^ 2 ∂σ ≤
        α * ((1 + ε) * dist μ ν₀ ^ 2) + (2 + α) * ∫ ν, dist ν₀ ν ^ 2 ∂σ := by
    calc ∫ ν, dist μ ν ^ 2 ∂σ
        ≤ ∫ ν, ((1 + ε) * dist μ ν₀ ^ 2 + (2 + α) * dist ν₀ ν ^ 2) ∂σ :=
          integral_mono hσ_dist_int ((integrable_const _).add (hν₀_dist_int.const_mul (2 + α))) hpt
      _ = α * ((1 + ε) * dist μ ν₀ ^ 2) + (2 + α) * ∫ ν, dist ν₀ ν ^ 2 ∂σ := by
          rw [integral_add (integrable_const _) (hν₀_dist_int.const_mul (2 + α)), integral_const,
            smul_eq_mul, hσ_real, integral_const_mul]
  have hint2 :
      ∫ ν, dist ν₀ ν ^ 2 ∂σ ≤ 2 * α * secondMomentSq ν₀ + 2 * ∫ ν, secondMomentSq ν ∂σ := by
    calc ∫ ν, dist ν₀ ν ^ 2 ∂σ
        ≤ ∫ ν, (2 * secondMomentSq ν₀ + 2 * secondMomentSq ν) ∂σ :=
          integral_mono hν₀_dist_int ((integrable_const _).add (hσ_mom.const_mul 2))
            (dist_sq_le_two_mul_secondMomentSq_add ν₀)
      _ = 2 * α * secondMomentSq ν₀ + 2 * ∫ ν, secondMomentSq ν ∂σ := by
          rw [integral_add (integrable_const _) (hσ_mom.const_mul 2), integral_const,
            smul_eq_mul, hσ_real, integral_const_mul]
          ring
  have hα_le : α * (1 + ε) ≤ 1 + α := by
    dsimp only [ε]
    rw [mul_add, mul_one, mul_one_div, add_comm 1 α, add_le_add_iff_left,
      div_le_one (by positivity)]
    linarith
  have hpos_le : α * ((1 + ε) * dist μ ν₀ ^ 2) ≤ (1 + α) * dist μ ν₀ ^ 2 := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hα_le (sq_nonneg _)
  have h2α : 0 ≤ 2 + α := by positivity
  nlinarith

omit [CompleteSpace H] [SeparableSpace H] [MeasurableSpace H] [BorelSpace H] in
private theorem hilbert_affine_norm_sq (t : ℝ) (x₀ x₁ x₂ : H) :
    ‖(1 - t) • x₀ + t • x₁ - x₂‖ ^ 2 =
      (1 - t) * ‖x₀ - x₂‖ ^ 2 + t * ‖x₁ - x₂‖ ^ 2 - t * (1 - t) * ‖x₀ - x₁‖ ^ 2 := by
  have hsplit : (1 - t) • x₀ + t • x₁ - x₂ = (1 - t) • (x₀ - x₂) + t • (x₁ - x₂) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, sub_add_cancel, one_smul]
  have hid : ‖x₀ - x₁‖ ^ 2 = ‖(x₀ - x₂) - (x₁ - x₂)‖ ^ 2 := by
    congr 2
    abel
  rw [hsplit, hid, norm_add_sq_real, norm_sub_sq_real (x₀ - x₂) (x₁ - x₂)]
  simp only [norm_smul, Real.norm_eq_abs, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  rw [mul_pow, mul_pow, sq_abs, sq_abs]
  ring

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private theorem integrable_threePlan_proj_sq
    {γ : Measure (H × H × H)} [IsProbabilityMeasure γ]
    {f g : H × H × H → H} (hf : Measurable f) (hg : Measurable g)
    (hmf : TauCeti.HasFiniteMoment 2 (γ.map f))
    (hmg : TauCeti.HasFiniteMoment 2 (γ.map g)) :
    Integrable (fun w : H × H × H ↦ ‖f w - g w‖ ^ 2) γ := by
  let π : Measure (H × H) := γ.map (fun w ↦ (f w, g w))
  have hπ_meas : Measurable (fun w : H × H × H ↦ (f w, g w)) := hf.prodMk hg
  have hπ_prob : IsProbabilityMeasure π := isProbabilityMeasure_map_of_measurable hπ_meas
  have hπ_fst : π.fst = γ.map f := by
    dsimp only [π]
    rw [Measure.fst, Measure.map_map measurable_fst hπ_meas]
    rfl
  have hπ_snd : π.snd = γ.map g := by
    dsimp only [π]
    rw [Measure.snd, Measure.map_map measurable_snd hπ_meas]
    rfl
  have hint : Integrable (fun z : H × H ↦ ‖z.1 - z.2‖ ^ 2) π :=
    TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment (hπ_fst ▸ hmf) (hπ_snd ▸ hmg)
  have hmeas : Measurable (fun z : H × H ↦ ‖z.1 - z.2‖ ^ 2) :=
    (measurable_norm.comp (measurable_fst.sub measurable_snd)).pow_const 2
  exact (integrable_map_measure hmeas.aestronglyMeasurable hπ_meas.aemeasurable).1 hint

/-- **Theorem 5.3** (`1`-convexity along generalized geodesics): for `0 ≤ α`, `σ(𝒫₂(H)) = α`, and
`∫ m₂²(ν) dσ(ν) < ∞`, the energy `onePositiveEnergy α ν₀ σ` is `1`-convex along any generalized
geodesic `γ_curve` connecting `γ₀` to `γ₁` with basepoint `ν₀`. -/
theorem onePositiveEnergy_one_convex
    {α : ℝ} (hα : 0 ≤ α)
    {ν₀ : TauCeti.WassersteinSpace 2 H}
    {σ : Measure (TauCeti.WassersteinSpace 2 H)}
    (hσ_mass : σ Set.univ = ENNReal.ofReal α)
    (hσ_mom : Integrable secondMomentSq σ)
    {γ₀ γ₁ : TauCeti.WassersteinSpace 2 H}
    {γ_curve : ℝ → TauCeti.WassersteinSpace 2 H}
    (hγ : IsGeneralizedGeodesicWithBasepoint ν₀ γ₀ γ₁ γ_curve)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    onePositiveEnergy α ν₀ σ (γ_curve t) ≤
      (1 - t) * onePositiveEnergy α ν₀ σ γ₀ +
        t * onePositiveEnergy α ν₀ σ γ₁ -
        t * (1 - t) * dist γ₀ γ₁ ^ 2 := by
  have hfin : IsFiniteMeasure σ := ⟨by rw [hσ_mass]; exact ENNReal.ofReal_lt_top⟩
  have hσ_real : σ.real Set.univ = α := by
    rw [Measure.real, hσ_mass, ENNReal.toReal_ofReal hα]
  obtain ⟨γ, h02, h12, hcurve⟩ := (isGeneralizedGeodesicWithBasepoint_iff _ _ _ _).1 hγ
  have hγ_prob : IsProbabilityMeasure γ := by
    refine ⟨?_⟩
    have huniv : (γ.map (fun w ↦ (w.1, w.2.2))) Set.univ = 1 := by
      have := h02.toIsCoupling.isProbabilityMeasure
      exact measure_univ
    rwa [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ] at huniv
  have hm0 : γ.map (fun w ↦ w.1) = ((γ₀ : ProbabilityMeasure H) : Measure H) := by
    rw [← h02.toIsCoupling.fst_eq, Measure.fst, Measure.map_map measurable_fst (by fun_prop)]
    rfl
  have hm1 : γ.map (fun w ↦ w.2.1) = ((γ₁ : ProbabilityMeasure H) : Measure H) := by
    rw [← h12.toIsCoupling.fst_eq, Measure.fst, Measure.map_map measurable_fst (by fun_prop)]
    rfl
  have hm2 : γ.map (fun w ↦ w.2.2) = ((ν₀ : ProbabilityMeasure H) : Measure H) := by
    rw [← h02.toIsCoupling.snd_eq, Measure.snd, Measure.map_map measurable_snd (by fun_prop)]
    rfl
  have hmom0 : TauCeti.HasFiniteMoment 2 (γ.map fun w ↦ w.1) := hm0 ▸ γ₀.hasFiniteMoment
  have hmom1 : TauCeti.HasFiniteMoment 2 (γ.map fun w ↦ w.2.1) := hm1 ▸ γ₁.hasFiniteMoment
  have hmom2 : TauCeti.HasFiniteMoment 2 (γ.map fun w ↦ w.2.2) := hm2 ▸ ν₀.hasFiniteMoment
  let I01 : ℝ := ∫ w, ‖w.1 - w.2.1‖ ^ 2 ∂γ
  have hint_01 : Integrable (fun w : H × H × H ↦ ‖w.1 - w.2.1‖ ^ 2) γ :=
    integrable_threePlan_proj_sq (by fun_prop) (by fun_prop) hmom0 hmom1
  have hint_02 : Integrable (fun w : H × H × H ↦ ‖w.1 - w.2.2‖ ^ 2) γ :=
    integrable_threePlan_proj_sq (by fun_prop) (by fun_prop) hmom0 hmom2
  have hint_12 : Integrable (fun w : H × H × H ↦ ‖w.2.1 - w.2.2‖ ^ 2) γ :=
    integrable_threePlan_proj_sq (by fun_prop) (by fun_prop) hmom1 hmom2
  -- Step 1: Upper bound on `W₂²(γ_t, ν₀)` along `γ`.
  have hbase_bound :
      dist (γ_curve t) ν₀ ^ 2 ≤
        (1 - t) * dist γ₀ ν₀ ^ 2 + t * dist γ₁ ν₀ ^ 2 - t * (1 - t) * I01 := by
    let πt2 : Measure (H × H) := γ.map (fun w ↦ ((1 - t) • w.1 + t • w.2.1, w.2.2))
    have hπt2_coup :
        TauCeti.IsCoupling πt2 ((γ_curve t : ProbabilityMeasure H) : Measure H)
          ((ν₀ : ProbabilityMeasure H) : Measure H) := by
      refine ⟨?_, ?_⟩
      · dsimp only [πt2]
        rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop), hcurve t ht]
        rfl
      · dsimp only [πt2]
        rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop)]
        exact hm2
    have hdist_le : dist (γ_curve t) ν₀ ^ 2 ≤ ∫ z, ‖z.1 - z.2‖ ^ 2 ∂πt2 :=
      TauCeti.WassersteinSpace.dist_sq_le_integral (ν₀ := γ_curve t) (ν₁ := ν₀) hπt2_coup
    have hmap_t2 :
        ∫ z, ‖z.1 - z.2‖ ^ 2 ∂πt2 = ∫ w, ‖(1 - t) • w.1 + t • w.2.1 - w.2.2‖ ^ 2 ∂γ := by
      dsimp only [πt2]
      rw [integral_map (by fun_prop) (by fun_prop)]
    have haff :
        ∫ w, ‖(1 - t) • w.1 + t • w.2.1 - w.2.2‖ ^ 2 ∂γ =
          (1 - t) * ∫ w, ‖w.1 - w.2.2‖ ^ 2 ∂γ +
            t * ∫ w, ‖w.2.1 - w.2.2‖ ^ 2 ∂γ -
            t * (1 - t) * I01 := by
      have hcongr :
          ∫ w, ‖(1 - t) • w.1 + t • w.2.1 - w.2.2‖ ^ 2 ∂γ =
            ∫ w, (((1 - t) * ‖w.1 - w.2.2‖ ^ 2 + t * ‖w.2.1 - w.2.2‖ ^ 2) -
              t * (1 - t) * ‖w.1 - w.2.1‖ ^ 2) ∂γ := by
        refine integral_congr_ae (.of_forall fun w ↦ ?_)
        exact hilbert_affine_norm_sq t w.1 w.2.1 w.2.2
      rw [hcongr,
        integral_sub (f := fun w ↦ (1 - t) * ‖w.1 - w.2.2‖ ^ 2 + t * ‖w.2.1 - w.2.2‖ ^ 2)
          ((hint_02.const_mul (1 - t)).add (hint_12.const_mul t))
          (hint_01.const_mul (t * (1 - t))),
        integral_add (f := fun w ↦ (1 - t) * ‖w.1 - w.2.2‖ ^ 2)
          (hint_02.const_mul (1 - t)) (hint_12.const_mul t),
        integral_const_mul, integral_const_mul, integral_const_mul]
    have hopt02 : ∫ w, ‖w.1 - w.2.2‖ ^ 2 ∂γ = dist γ₀ ν₀ ^ 2 := by
      rw [TauCeti.WassersteinSpace.dist_sq_eq_integral (ν₀ := γ₀) (ν₁ := ν₀) h02,
        integral_map (by fun_prop) (by fun_prop)]
    have hopt12 : ∫ w, ‖w.2.1 - w.2.2‖ ^ 2 ∂γ = dist γ₁ ν₀ ^ 2 := by
      rw [TauCeti.WassersteinSpace.dist_sq_eq_integral (ν₀ := γ₁) (ν₁ := ν₀) h12,
        integral_map (by fun_prop) (by fun_prop)]
    rw [hmap_t2, haff, hopt02, hopt12] at hdist_le
    exact hdist_le
  -- Step 2: Lower bound on `W₂²(γ_t, ν)` for each `ν ∈ 𝒫₂(H)` via Lemma 5.2.
  have htarget_bound (ν : TauCeti.WassersteinSpace 2 H) :
      (1 - t) * dist γ₀ ν ^ 2 + t * dist γ₁ ν ^ 2 - t * (1 - t) * I01 ≤
        dist (γ_curve t) ν ^ 2 := by
    let γ01 : Measure (H × H) := γ.map (fun w ↦ (w.1, w.2.1))
    have hγ01_meas : Measurable (fun w : H × H × H ↦ (w.1, w.2.1)) := by fun_prop
    have hγ01_prob : IsProbabilityMeasure γ01 := isProbabilityMeasure_map_of_measurable hγ01_meas
    have hγ01_fst : γ01.fst = ((γ₀ : ProbabilityMeasure H) : Measure H) := by
      dsimp only [γ01]
      rw [Measure.fst, Measure.map_map measurable_fst hγ01_meas]
      exact hm0
    have hγ01_snd : γ01.snd = ((γ₁ : ProbabilityMeasure H) : Measure H) := by
      dsimp only [γ01]
      rw [Measure.snd, Measure.map_map measurable_snd hγ01_meas]
      exact hm1
    obtain ⟨ν_t, hν_t_prob, hν_t_01, hν_t_opt⟩ := exists_curveExtension_plan
      (hγ01_fst ▸ γ₀.hasFiniteMoment) (hγ01_snd ▸ γ₁.hasFiniteMoment) ν ht
    have hν_t_m0 : ν_t.map (fun w ↦ w.1) = ((γ₀ : ProbabilityMeasure H) : Measure H) := by
      have h1 : ν_t.map (fun w ↦ w.1) = (ν_t.map (fun w ↦ (w.1, w.2.1))).fst := by
        rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop)]
        rfl
      rw [h1, hν_t_01, hγ01_fst]
    have hν_t_m1 : ν_t.map (fun w ↦ w.2.1) = ((γ₁ : ProbabilityMeasure H) : Measure H) := by
      have h1 : ν_t.map (fun w ↦ w.2.1) = (ν_t.map (fun w ↦ (w.1, w.2.1))).snd := by
        rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop)]
        rfl
      rw [h1, hν_t_01, hγ01_snd]
    have hν_t_m2 : ν_t.map (fun w ↦ w.2.2) = ((ν : ProbabilityMeasure H) : Measure H) := by
      have h1 :
          ν_t.map (fun w ↦ w.2.2) =
            (ν_t.map (fun w ↦ ((1 - t) • w.1 + t • w.2.1, w.2.2))).snd := by
        rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop)]
        rfl
      rw [h1, hν_t_opt.toIsCoupling.snd_eq]
    have hint_ν01 : Integrable (fun w : H × H × H ↦ ‖w.1 - w.2.1‖ ^ 2) ν_t :=
      integrable_threePlan_proj_sq (by fun_prop) (by fun_prop)
        (hν_t_m0 ▸ γ₀.hasFiniteMoment) (hν_t_m1 ▸ γ₁.hasFiniteMoment)
    have hint_ν02 : Integrable (fun w : H × H × H ↦ ‖w.1 - w.2.2‖ ^ 2) ν_t :=
      integrable_threePlan_proj_sq (by fun_prop) (by fun_prop)
        (hν_t_m0 ▸ γ₀.hasFiniteMoment) (hν_t_m2 ▸ ν.hasFiniteMoment)
    have hint_ν12 : Integrable (fun w : H × H × H ↦ ‖w.2.1 - w.2.2‖ ^ 2) ν_t :=
      integrable_threePlan_proj_sq (by fun_prop) (by fun_prop)
        (hν_t_m1 ▸ γ₁.hasFiniteMoment) (hν_t_m2 ▸ ν.hasFiniteMoment)
    have hopt_eq :
        dist (γ_curve t) ν ^ 2 = ∫ w, ‖(1 - t) • w.1 + t • w.2.1 - w.2.2‖ ^ 2 ∂ν_t := by
      have hmap_curve :
          γ01.map (fun z : H × H ↦ (1 - t) • z.1 + t • z.2) =
            ((γ_curve t : ProbabilityMeasure H) : Measure H) := by
        dsimp only [γ01]
        rw [Measure.map_map (by fun_prop) hγ01_meas, hcurve t ht]
        rfl
      have hopt' :
          TauCeti.IsOptimalCoupling (fun z : H × H ↦ edist z.1 z.2 ^ (2 : ℝ))
            (ν_t.map (fun w ↦ ((1 - t) • w.1 + t • w.2.1, w.2.2)))
            ((γ_curve t : ProbabilityMeasure H) : Measure H)
            ((ν : ProbabilityMeasure H) : Measure H) := by
        rwa [hmap_curve] at hν_t_opt
      rw [TauCeti.WassersteinSpace.dist_sq_eq_integral (ν₀ := γ_curve t) (ν₁ := ν) hopt',
        integral_map (by fun_prop) (by fun_prop)]
    have haff_ν :
        ∫ w, ‖(1 - t) • w.1 + t • w.2.1 - w.2.2‖ ^ 2 ∂ν_t =
          (1 - t) * ∫ w, ‖w.1 - w.2.2‖ ^ 2 ∂ν_t +
            t * ∫ w, ‖w.2.1 - w.2.2‖ ^ 2 ∂ν_t -
            t * (1 - t) * ∫ w, ‖w.1 - w.2.1‖ ^ 2 ∂ν_t := by
      have hcongr :
          ∫ w, ‖(1 - t) • w.1 + t • w.2.1 - w.2.2‖ ^ 2 ∂ν_t =
            ∫ w, (((1 - t) * ‖w.1 - w.2.2‖ ^ 2 + t * ‖w.2.1 - w.2.2‖ ^ 2) -
              t * (1 - t) * ‖w.1 - w.2.1‖ ^ 2) ∂ν_t := by
        refine integral_congr_ae (.of_forall fun w ↦ ?_)
        exact hilbert_affine_norm_sq t w.1 w.2.1 w.2.2
      rw [hcongr,
        integral_sub (f := fun w ↦ (1 - t) * ‖w.1 - w.2.2‖ ^ 2 + t * ‖w.2.1 - w.2.2‖ ^ 2)
          ((hint_ν02.const_mul (1 - t)).add (hint_ν12.const_mul t))
          (hint_ν01.const_mul (t * (1 - t))),
        integral_add (f := fun w ↦ (1 - t) * ‖w.1 - w.2.2‖ ^ 2)
          (hint_ν02.const_mul (1 - t)) (hint_ν12.const_mul t),
        integral_const_mul, integral_const_mul, integral_const_mul]
    have hI01_eq : ∫ w, ‖w.1 - w.2.1‖ ^ 2 ∂ν_t = I01 := by
      have h1 :
          ∫ w, ‖w.1 - w.2.1‖ ^ 2 ∂ν_t =
            ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(ν_t.map (fun w ↦ (w.1, w.2.1))) := by
        rw [integral_map (by fun_prop) (by fun_prop)]
      have h2 : I01 = ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ01 := by
        dsimp only [I01, γ01]
        rw [integral_map (by fun_prop) (by fun_prop)]
      rw [h1, hν_t_01, h2]
    have hcoup_0ν :
        TauCeti.IsCoupling (ν_t.map (fun w ↦ (w.1, w.2.2)))
          ((γ₀ : ProbabilityMeasure H) : Measure H)
          ((ν : ProbabilityMeasure H) : Measure H) := by
      refine ⟨?_, ?_⟩
      · rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop)]
        exact hν_t_m0
      · rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop)]
        exact hν_t_m2
    have hcoup_1ν :
        TauCeti.IsCoupling (ν_t.map (fun w ↦ (w.2.1, w.2.2)))
          ((γ₁ : ProbabilityMeasure H) : Measure H)
          ((ν : ProbabilityMeasure H) : Measure H) := by
      refine ⟨?_, ?_⟩
      · rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop)]
        exact hν_t_m1
      · rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop)]
        exact hν_t_m2
    have hle_0ν : dist γ₀ ν ^ 2 ≤ ∫ w, ‖w.1 - w.2.2‖ ^ 2 ∂ν_t := by
      have h1 := TauCeti.WassersteinSpace.dist_sq_le_integral (ν₀ := γ₀) (ν₁ := ν) hcoup_0ν
      rw [integral_map (by fun_prop) (by fun_prop)] at h1
      exact h1
    have hle_1ν : dist γ₁ ν ^ 2 ≤ ∫ w, ‖w.2.1 - w.2.2‖ ^ 2 ∂ν_t := by
      have h1 := TauCeti.WassersteinSpace.dist_sq_le_integral (ν₀ := γ₁) (ν₁ := ν) hcoup_1ν
      rw [integral_map (by fun_prop) (by fun_prop)] at h1
      exact h1
    have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
    rw [hopt_eq, haff_ν, hI01_eq]
    nlinarith
  -- Step 3: Integrate the lower bound over `σ` and combine with the basepoint inequality.
  have hint_dist (μ : TauCeti.WassersteinSpace 2 H) : Integrable (fun ν ↦ dist μ ν ^ 2) σ := by
    have hmeas : Measurable (fun ν : TauCeti.WassersteinSpace 2 H ↦ dist μ ν ^ 2) :=
      (TauCeti.WassersteinSpace.measurable_dist.comp
        (measurable_const.prodMk measurable_id)).pow_const 2
    refine ((integrable_const (2 * secondMomentSq μ)).add (hσ_mom.const_mul 2)).mono'
      hmeas.aestronglyMeasurable (.of_forall fun ν ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact dist_sq_le_two_mul_secondMomentSq_add μ ν
  have hint_lhs :
      Integrable (fun ν ↦ ((1 - t) * dist γ₀ ν ^ 2 + t * dist γ₁ ν ^ 2) - t * (1 - t) * I01) σ :=
    (((hint_dist γ₀).const_mul (1 - t)).add ((hint_dist γ₁).const_mul t)).sub
      (integrable_const _)
  have hint_mono :
      (1 - t) * ∫ ν, dist γ₀ ν ^ 2 ∂σ + t * ∫ ν, dist γ₁ ν ^ 2 ∂σ - α * (t * (1 - t) * I01) ≤
        ∫ ν, dist (γ_curve t) ν ^ 2 ∂σ := by
    have h1 :
        ∫ ν, (((1 - t) * dist γ₀ ν ^ 2 + t * dist γ₁ ν ^ 2) - t * (1 - t) * I01) ∂σ ≤
          ∫ ν, dist (γ_curve t) ν ^ 2 ∂σ :=
      integral_mono hint_lhs (hint_dist (γ_curve t)) htarget_bound
    rw [integral_sub (f := fun ν ↦ (1 - t) * dist γ₀ ν ^ 2 + t * dist γ₁ ν ^ 2)
        (((hint_dist γ₀).const_mul (1 - t)).add ((hint_dist γ₁).const_mul t))
        (integrable_const _),
      integral_add (f := fun ν ↦ (1 - t) * dist γ₀ ν ^ 2)
        ((hint_dist γ₀).const_mul (1 - t)) ((hint_dist γ₁).const_mul t),
      integral_const_mul, integral_const_mul, integral_const, smul_eq_mul, hσ_real] at h1
    exact h1
  -- Step 4: Bound `W₂²(γ₀, γ₁) ≤ I01`.
  have hdist01_le : dist γ₀ γ₁ ^ 2 ≤ I01 := by
    have hcoup01 :
        TauCeti.IsCoupling (γ.map (fun w ↦ (w.1, w.2.1)))
          ((γ₀ : ProbabilityMeasure H) : Measure H)
          ((γ₁ : ProbabilityMeasure H) : Measure H) := by
      refine ⟨?_, ?_⟩
      · rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop)]
        exact hm0
      · rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop)]
        exact hm1
    have h1 := TauCeti.WassersteinSpace.dist_sq_le_integral (ν₀ := γ₀) (ν₁ := γ₁) hcoup01
    rw [integral_map (by fun_prop) (by fun_prop)] at h1
    exact h1
  have ht01 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.2 ht.2)
  rw [onePositiveEnergy_def, onePositiveEnergy_def, onePositiveEnergy_def]
  nlinarith

end OnePositiveEnergyAndConvexity

section MinimizingSequenceAndUniqueness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]

/-- **Corollary 5.4** (`cauchy`): every minimizing sequence `(μ_i)_{i ∈ ℕ}` of
`onePositiveEnergy α ν₀ σ` is Cauchy in `(𝒫₂(H), W₂)`. -/
theorem cauchySeq_of_tendsto_iInf_onePositiveEnergy
    {α : ℝ} (hα : 0 ≤ α)
    {ν₀ : TauCeti.WassersteinSpace 2 H}
    {σ : Measure (TauCeti.WassersteinSpace 2 H)}
    (hσ_mass : σ Set.univ = ENNReal.ofReal α)
    (hσ_mom : Integrable secondMomentSq σ)
    {μ : ℕ → TauCeti.WassersteinSpace 2 H}
    (hmin : Filter.Tendsto (fun i ↦ onePositiveEnergy α ν₀ σ (μ i)) Filter.atTop
      (nhds (⨅ η, onePositiveEnergy α ν₀ σ η))) :
    CauchySeq μ := by
  have hbdd : BddBelow (Set.range (onePositiveEnergy α ν₀ σ)) :=
    bddBelow_range_onePositiveEnergy hα ν₀ hσ_mass hσ_mom
  rw [Metric.cauchySeq_iff']
  intro ε hε
  have hε2 : 0 < ε ^ 2 / 4 := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hmin (ε ^ 2 / 4) hε2
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨γ_curve, hγ⟩ := exists_generalizedGeodesicWithBasepoint ν₀ (μ n) (μ N)
  have hconv := onePositiveEnergy_one_convex hα hσ_mass hσ_mom hγ
    (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hinf_le :
      (⨅ η, onePositiveEnergy α ν₀ σ η) ≤ onePositiveEnergy α ν₀ σ (γ_curve (1 / 2)) :=
    ciInf_le hbdd (γ_curve (1 / 2))
  have hn_bound :
      onePositiveEnergy α ν₀ σ (μ n) - (⨅ η, onePositiveEnergy α ν₀ σ η) < ε ^ 2 / 4 := by
    have h1 := hN n hn
    rw [Real.dist_eq] at h1
    exact (abs_lt.1 h1).2
  have hN_bound :
      onePositiveEnergy α ν₀ σ (μ N) - (⨅ η, onePositiveEnergy α ν₀ σ η) < ε ^ 2 / 4 := by
    have h1 := hN N le_rfl
    rw [Real.dist_eq] at h1
    exact (abs_lt.1 h1).2
  have hdist_sq : dist (μ n) (μ N) ^ 2 < ε ^ 2 := by
    linarith
  nlinarith [dist_nonneg (x := μ n) (y := μ N)]

/-- **Section 5.2** (Existence and uniqueness for `onePositiveEnergy`): when `0 ≤ α`,
`σ Set.univ = ENNReal.ofReal α`, and `Integrable secondMomentSq σ`, there exists a unique global
minimizer `μ_bar ∈ 𝒫₂(H)` of `onePositiveEnergy α ν₀ σ`. -/
theorem existsUnique_minimizer_onePositiveEnergy
    {α : ℝ} (hα : 0 ≤ α)
    (ν₀ : TauCeti.WassersteinSpace 2 H)
    {σ : Measure (TauCeti.WassersteinSpace 2 H)}
    (hσ_mass : σ Set.univ = ENNReal.ofReal α)
    (hσ_mom : Integrable secondMomentSq σ) :
    ∃! μ_bar : TauCeti.WassersteinSpace 2 H,
      ∀ μ, onePositiveEnergy α ν₀ σ μ_bar ≤ onePositiveEnergy α ν₀ σ μ := by
  let E := onePositiveEnergy α ν₀ σ
  have hbdd : BddBelow (Set.range E) :=
    bddBelow_range_onePositiveEnergy hα ν₀ hσ_mass hσ_mom
  have : Nonempty (TauCeti.WassersteinSpace 2 H) := ⟨zeroDirac⟩
  have hex_seq :
      ∃ μ_seq : ℕ → TauCeti.WassersteinSpace 2 H,
        Filter.Tendsto (fun i ↦ E (μ_seq i)) Filter.atTop (nhds (⨅ η, E η)) := by
    have hstep (n : ℕ) : ∃ η, E η < (⨅ η', E η') + 1 / ((n : ℝ) + 1) :=
      exists_lt_of_ciInf_lt (lt_add_of_pos_right _ (by positivity))
    choose μ_seq hμ_seq using hstep
    refine ⟨μ_seq, ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n ↦ ciInf_le hbdd (μ_seq n)) (fun n ↦ le_of_lt (hμ_seq n))
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.add hinv
  obtain ⟨μ_seq, hμ_seq⟩ := hex_seq
  have hcauchy : CauchySeq μ_seq :=
    cauchySeq_of_tendsto_iInf_onePositiveEnergy hα hσ_mass hσ_mom hμ_seq
  obtain ⟨μ_bar, hlim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hfin : IsFiniteMeasure σ := ⟨by rw [hσ_mass]; exact ENNReal.ofReal_lt_top⟩
  have hcont : Continuous E := continuous_onePositiveEnergy α ν₀ hσ_mom
  have hE_lim : Filter.Tendsto (fun i ↦ E (μ_seq i)) Filter.atTop (nhds (E μ_bar)) :=
    (hcont.tendsto μ_bar).comp hlim
  have hE_eq : E μ_bar = ⨅ η, E η := tendsto_nhds_unique hE_lim hμ_seq
  refine ⟨μ_bar, fun μ ↦ ?_, fun η hη ↦ ?_⟩
  · change E μ_bar ≤ E μ
    rw [hE_eq]
    exact ciInf_le hbdd μ
  · obtain ⟨γ_curve, hγ⟩ := exists_generalizedGeodesicWithBasepoint ν₀ η μ_bar
    have hconv := onePositiveEnergy_one_convex hα hσ_mass hσ_mom hγ
      (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    have hquarter : (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4 := by norm_num
    rw [hquarter, hhalf] at hconv
    have h1 : E η ≤ E (γ_curve (1 / 2)) := hη (γ_curve (1 / 2))
    have h2 : E μ_bar ≤ E (γ_curve (1 / 2)) := by
      rw [hE_eq]
      exact ciInf_le hbdd (γ_curve (1 / 2))
    have hdist0 : dist η μ_bar ^ 2 ≤ 0 := by
      change E (γ_curve (1 / 2)) ≤ 1 / 2 * E η + 1 / 2 * E μ_bar - 1 / 4 * dist η μ_bar ^ 2
        at hconv
      linarith
    have hdist_eq : dist η μ_bar = 0 := by
      nlinarith [dist_nonneg (x := η) (y := μ_bar), sq_nonneg (dist η μ_bar)]
    exact dist_eq_zero.1 hdist_eq

/-- **Theorem 1.1-(ii)** (Existence and uniqueness of the generalized Wasserstein barycenter):
when `λ(𝒫₂(H)) = 1`, `M₂²(|λ|) < ∞`, and `λ⁺ = (1 + α) δ_{ν₀}` with `0 ≤ α`, there exists a
unique global minimizer `μ_bar ∈ 𝒫₂(H)` of `barycenterEnergy lam`. -/
theorem existsUnique_minimizer_barycenterEnergy_of_posPart_dirac
    {lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    (hmass : signedTotalMass lam = 1)
    (hlam : HasFiniteSignedSecondMoment lam)
    {α : ℝ} (hα : 0 ≤ α) {ν₀ : TauCeti.WassersteinSpace 2 H}
    (hpos : posPart lam = ENNReal.ofReal (1 + α) • Measure.dirac ν₀) :
    ∃! μ_bar : TauCeti.WassersteinSpace 2 H,
      ∀ μ, barycenterEnergy lam μ_bar ≤ barycenterEnergy lam μ := by
  have hneg_real : (negPart lam).real Set.univ = α := by
    rw [signedTotalMass_def, hpos, Measure.real, smul_apply, measure_univ, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_one, mul_one]
      at hmass
    linarith
  have hneg_mass : (negPart lam) Set.univ = ENNReal.ofReal α := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (negPart lam) Set.univ)]
    exact congrArg ENNReal.ofReal hneg_real
  simpa only [barycenterEnergy_eq_onePositiveEnergy_of_posPart_dirac hα hpos] using
    existsUnique_minimizer_onePositiveEnergy hα ν₀ hneg_mass hlam.integrable_negPart

/-- **Theorem 1.1-(ii)** (Support formulation): when `λ(𝒫₂(H)) = 1`, `M₂²(|λ|) < ∞`, and
`supp(λ⁺) = {ν₀}` is a single atom in `𝒫₂(H)`, there exists a unique global minimizer
`μ_bar ∈ 𝒫₂(H)` of `barycenterEnergy lam`. -/
theorem existsUnique_minimizer_barycenterEnergy_of_support_posPart_eq_singleton
    {lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    (hmass : signedTotalMass lam = 1)
    (hlam : HasFiniteSignedSecondMoment lam)
    {ν₀ : TauCeti.WassersteinSpace 2 H}
    (hsupp : (posPart lam).support = {ν₀}) :
    ∃! μ_bar : TauCeti.WassersteinSpace 2 H,
      ∀ μ, barycenterEnergy lam μ_bar ≤ barycenterEnergy lam μ := by
  have : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  have : SeparableSpace (TauCeti.WassersteinSpace 2 H) :=
    TauCeti.WassersteinSpace.separableSpace (by norm_num)
  have : SecondCountableTopology (TauCeti.WassersteinSpace 2 H) :=
    UniformSpace.secondCountable_of_separable _
  have hcompl : (posPart lam) {ν₀}ᶜ = 0 := by
    rw [← hsupp]
    exact Measure.measure_compl_support
  have hdirac_raw : posPart lam = (posPart lam) Set.univ • Measure.dirac ν₀ :=
    Measure.eq_smul_dirac_of_forall_notMem (posPart lam) ν₀ fun s _ hxs ↦
      measure_mono_null (Set.subset_compl_singleton_iff.2 hxs) hcompl
  set α : ℝ := (negPart lam).real Set.univ
  have hα : 0 ≤ α := measureReal_nonneg
  have hpos_real : (posPart lam).real Set.univ = 1 + α := by
    rw [signedTotalMass_def] at hmass
    dsimp [α]
    linarith
  have hpos_univ : (posPart lam) Set.univ = ENNReal.ofReal (1 + α) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact congrArg ENNReal.ofReal hpos_real
  rw [hpos_univ] at hdirac_raw
  exact existsUnique_minimizer_barycenterEnergy_of_posPart_dirac hmass hlam hα hdirac_raw

end MinimizingSequenceAndUniqueness

end Papers.arxiv_2411_06838
