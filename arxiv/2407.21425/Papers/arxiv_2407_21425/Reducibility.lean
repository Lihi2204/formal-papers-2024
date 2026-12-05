module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michał Barski, Rafał Łochowski, "On the reducibility of affine models with dependent Lévy
factors", arXiv:2407.21425 (v1), https://arxiv.org/abs/2407.21425. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Topology.Order.IntermediateValue
public import Papers.arxiv_2407_21425.SphericalApproximation

/-!
# Reducibility of Affine Models with Dependent Multivariate Lévy Factors

Formalization of the main theorems of Section 3.1 (`\label{sec Reducibility of equations with
multivariate noise}`) of `arXiv:2407.21425v1`:
1. **Theorem 3.1 (`\label{tw_sferyczne}`)**: when `G(0) = 0`, `G` is continuous on `[0, ∞)`, and
   `G(x)/‖G(x)‖ → G_0` as `x → 0+`, the driving jump measure `μ` on `(0, ∞)` is `α`-stable
   with `α ∈ (1, 2)` (`reducibility_alphaStable_mu`).
2. **Corollary 3.2 (`\label{cor_sferyczne}`)**: under the assumptions of Theorem 3.1, the
   Wiener coefficient vanishes (`c = 0`), so the Wiener part of `⟨G(x), Z(t)⟩` vanishes for all
   `x ≥ 0` (`wiener_part_vanishes_of_reducibility`).
3. **Corollary 3.3 (`\label{cor reducibility}`)**: full generator reducibility (`c = 0`,
   `ν_{G(0)}|_{(0, ∞)} = 0`, and `μ|_{(0, ∞)}` is `α`-stable with `α ∈ (1, 2)`), both under
   `G(0) = 0` (`generator_reducibility_of_spherical`) and under the infinite-variation alternative
   `\eqref{warunek na miare radialna b}`–`\eqref{infinite variation non-degenerated}`
   (`reducibility_of_spherical_infiniteVariation`).

## Main declarations

* `Papers.«arxiv-2407.21425».mu_Ioi_ne_zero_of_spherical`
* `Papers.«arxiv-2407.21425».reducibility_alphaStable_mu`
* `Papers.«arxiv-2407.21425».wiener_part_vanishes_of_reducibility`
* `Papers.«arxiv-2407.21425».generator_reducibility_of_spherical`
* `Papers.«arxiv-2407.21425».reducibility_of_spherical_infiniteVariation`

## Source correspondence

* `arXiv:2407.21425v1`, Section 3.1 (`\label{tw_sferyczne}`, `\label{cor_sferyczne}`,
  `\label{cor reducibility}`) and Section 3.3 (`\label{proof_of_tw_sf}`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2407_21425

section MainReducibility

private lemma projectedJumpMeasure_restrict_Ioi_eq_zero_of_eq_zero {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) {u : EuclideanSpace ℝ (Fin d)} (hu : u = 0) :
    (projectedJumpMeasure ν u).restrict (Set.Ioi 0) = 0 := by
  rw [hu, projectedJumpMeasure_def]
  ext A hA
  rw [Measure.restrict_apply hA, Measure.map_apply (by fun_prop) (hA.inter measurableSet_Ioi)]
  have hemp : (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪(0 : EuclideanSpace ℝ (Fin d)), y⟫) ⁻¹'
      (A ∩ Set.Ioi 0) = ∅ := by ext y; simp [inner_zero_left]
  rw [hemp, measure_empty]; simp

/-- Under a spherical decomposition `(λ, γ)` with `span(supp(λ)) = ℝ^d`, `G(0) = 0`, and unit
directional limit `G_0 = lim_{x → 0+} G(x)/‖G(x)‖` (`‖G_0‖ = 1`), the state-dependent radial jump
measure `μ` in `IsAffineGeneratingModel` automatically satisfies `μ (0, ∞) ≠ 0` (`main.tex` line
1295). -/
theorem mu_Ioi_ne_zero_of_spherical {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : IsLevyMartingaleMeasure ν)
    {F : ℝ → ℝ} {G : ℝ → EuclideanSpace ℝ (Fin d)} {a b c : ℝ} {μ : Measure ℝ}
    (hgen : IsAffineGeneratingModel Q ν F G a b c μ)
    {lam : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    {γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → Measure ℝ}
    (hsph : HasSphericalDecomposition ν lam γ)
    (hrad_supp : ∀ ξ ∈ lam.support, IsRadialLevyMeasure (γ ξ))
    (hspan : Submodule.span ℝ ((↑) '' lam.support : Set (EuclideanSpace ℝ (Fin d))) = ⊤)
    (hG0 : G 0 = 0)
    {G_0 : EuclideanSpace ℝ (Fin d)} (hG_0_norm : ‖G_0‖ = 1)
    (hG_dir_lim : Tendsto (fun x : ℝ ↦ ‖G x‖⁻¹ • G x) (𝓝[>] 0) (𝓝 G_0)) :
    μ (Set.Ioi 0) ≠ 0 := by
  have : IsFiniteMeasure lam := hsph.isFiniteMeasure
  intro hμ0
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.tendsto_nhdsWithin_nhds.mp hG_dir_lim (1 / 2) (by norm_num)
  let x₀ : ℝ := r₀ / 2
  have hx₀_pos : 0 < x₀ := half_pos hr₀_pos
  have hd_lt : dist (‖G x₀‖⁻¹ • G x₀) G_0 < 1 / 2 :=
    hr₀ hx₀_pos (by rw [Real.dist_eq, sub_zero, abs_of_pos hx₀_pos]; dsimp [x₀]; linarith)
  have hGx₀_ne : G x₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero, inv_zero, zero_smul, dist_zero_left, hG_0_norm] at hd_lt
    linarith
  have hG0_Ioi : (projectedJumpMeasure ν (G 0)).restrict (Set.Ioi 0) = 0 :=
    projectedJumpMeasure_restrict_Ioi_eq_zero_of_eq_zero ν hG0
  have hJ0 : jumpLaplaceExponent ν (G x₀) = 0 := by
    have h1 := jumpLaplaceExponent_smul_G_eq hν hgen hx₀_pos.le zero_le_one
    rw [one_smul, hG0_Ioi, radialLaplaceExponent_def, Measure.restrict_zero,
      integral_zero_measure, zero_add, radialLaplaceExponent_def,
      Measure.restrict_eq_zero.mpr hμ0, integral_zero_measure, mul_zero] at h1
    exact h1
  have hae_supp : ∀ᵐ (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∂lam,
      ξ ∈ lam.support := ae_iff.mp lam.measure_compl_support
  have hae_nonneg_or_zero := hsph.ae_nonneg_inner_or_radial_zero (hgen.2.2.2.2.2.1 x₀ hx₀_pos.le)
  have hae_Gx₀_nn : ∀ᵐ (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∂lam,
      0 ≤ ⟪G x₀, (ξ : EuclideanSpace ℝ (Fin d))⟫ := by
    filter_upwards [hae_nonneg_or_zero, hae_supp] with
      (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) hor hξ_supp
    exact hor.resolve_right fun hγ0 ↦ hsph.radial_Ioi_ne_zero hξ_supp hγ0
  have hlint := ofReal_jumpLaplaceExponent_eq_lintegral hν hsph hae_Gx₀_nn
  have hae_meas : AEMeasurable (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ENNReal.ofReal (radialLaplaceExponent (γ ξ)
        ⟪G x₀, (ξ : EuclideanSpace ℝ (Fin d))⟫)) lam := by
    have hmeas_fn : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (laplaceJumpKernel ⟪G x₀, y⟫)) :=
      (continuous_laplaceJumpKernel.comp
        (continuous_const.inner continuous_id)).measurable.ennreal_ofReal
    refine (hsph.measurable_lintegral _ hmeas_fn).aemeasurable.congr ?_
    filter_upwards [hae_Gx₀_nn, hae_supp] with ξ hξ_nn hξ_supp
    rw [radialLaplaceExponent_def,
      ofReal_integral_eq_lintegral_ofReal
        (integrableOn_laplaceJumpKernel_Ioi (hrad_supp ξ hξ_supp) hξ_nn)
        (Eventually.of_forall fun _ ↦ laplaceJumpKernel_nonneg _)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    rw [inner_smul_right, mul_comm]
  rw [hJ0, ENNReal.ofReal_zero, eq_comm, lintegral_eq_zero_iff' hae_meas] at hlint
  have hex_dir : ∃ ξ₁ ∈ lam.support, ⟪G x₀, (ξ₁ : EuclideanSpace ℝ (Fin d))⟫ ≠ 0 := by
    by_contra hall; push Not at hall
    let orth : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      { carrier := {y : EuclideanSpace ℝ (Fin d) | ⟪G x₀, y⟫ = 0}
        zero_mem' := inner_zero_right _
        add_mem' := fun {u v} (hu : ⟪G x₀, u⟫ = 0) (hv : ⟪G x₀, v⟫ = 0) ↦ by
          change ⟪G x₀, u + v⟫ = 0; rw [inner_add_right, hu, hv, add_zero]
        smul_mem' := fun r {u} (hu : ⟪G x₀, u⟫ = 0) ↦ by
          change ⟪G x₀, r • u⟫ = 0; rw [inner_smul_right, hu, mul_zero] }
    have hsub : Submodule.span ℝ
        ((↑) '' lam.support : Set (EuclideanSpace ℝ (Fin d))) ≤ orth := by
      refine Submodule.span_le.mpr ?_; rintro _ ⟨ξ, hξ, rfl⟩; exact hall ξ hξ
    rw [hspan, top_le_iff] at hsub
    have hmem : G x₀ ∈ orth := by rw [hsub]; trivial
    exact hGx₀_ne (inner_self_eq_zero.mp hmem)
  obtain ⟨ξ₁, hξ₁_supp, hξ₁_ne⟩ := hex_dir
  let U₁ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    {ξ | ⟪G x₀, (ξ : EuclideanSpace ℝ (Fin d))⟫ ≠ 0}
  have hU₁_open : IsOpen U₁ := isOpen_ne.preimage (continuous_const.inner continuous_subtype_val)
  have hU₁_pos : lam U₁ ≠ 0 := by
    intro hU0
    exact (MeasureTheory.Measure.mem_support_iff.mp hξ₁_supp)
      (Filter.eventually_smallSets.mpr
        ⟨U₁, hU₁_open.mem_nhds hξ₁_ne, fun u hu ↦
          not_lt_of_ge (le_of_eq (measure_mono_null hu hU0))⟩)
  have hneg_null : lam {ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
      ⟪G x₀, (ξ : EuclideanSpace ℝ (Fin d))⟫ < 0} = 0 := by
    have hae' := hae_Gx₀_nn; rw [ae_iff] at hae'; simpa [not_le] using hae'
  have hpos_ne : lam {ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
      0 < ⟪G x₀, (ξ : EuclideanSpace ℝ (Fin d))⟫} ≠ 0 := by
    intro hP0; apply hU₁_pos
    refine measure_mono_null ?_ (measure_union_null hP0 hneg_null)
    intro ξ (hξ : ⟪G x₀, (ξ : EuclideanSpace ℝ (Fin d))⟫ ≠ 0)
    rcases lt_trichotomy ⟪G x₀, (ξ : EuclideanSpace ℝ (Fin d))⟫ 0 with hlt | heq | hgt
    · exact Or.inr hlt
    · exact absurd heq hξ
    · exact Or.inl hgt
  have hex_good : ∃ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      0 < ⟪G x₀, (ξ : EuclideanSpace ℝ (Fin d))⟫ ∧ ξ ∈ lam.support ∧
      ENNReal.ofReal (radialLaplaceExponent (γ ξ)
        ⟪G x₀, (ξ : EuclideanSpace ℝ (Fin d))⟫) = 0 := by
    by_contra hall_bad; push Not at hall_bad; apply hpos_ne
    refine measure_mono_null (fun ξ (hξ : 0 < ⟪G x₀, _⟫) ↦ ?_)
      (measure_union_null hlint lam.measure_compl_support)
    by_cases hsupp : ξ ∈ lam.support
    · exact Or.inl (hall_bad ξ hξ hsupp)
    · exact Or.inr hsupp
  obtain ⟨ξ₂, hξ₂_pos, hξ₂_supp, hξ₂_zero⟩ := hex_good
  have hrad_pos := radialLaplaceExponent_pos (hrad_supp ξ₂ hξ₂_supp)
    (hsph.radial_Ioi_ne_zero hξ₂_supp) hξ₂_pos
  rw [ENNReal.ofReal_eq_zero] at hξ₂_zero
  linarith

/-- **Theorem 3.1 (`\label{tw_sferyczne}`)**: let `Z` be a multivariate Lévy martingale whose
Lévy measure `ν` admits a spherical decomposition `(λ, γ)` with `span(supp(λ)) = ℝ^d`,
`IsRadialLevyMeasure (γ ξ)` on `supp(λ)`, and uniform radial Laplace comparability. Suppose the
equation generates an affine model with `G(0) = 0`, `G` continuous on `[0, ∞)`, and unit
directional limit `G_0 = lim_{x → 0+} G(x)/‖G(x)‖` (`‖G_0‖ = 1`).
Then `μ|_{(0, ∞)}` is an `α`-stable radial Lévy measure with `α ∈ (1, 2)`. -/
theorem reducibility_alphaStable_mu {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : IsLevyMartingaleMeasure ν)
    {F : ℝ → ℝ} {G : ℝ → EuclideanSpace ℝ (Fin d)} {a b c : ℝ} {μ : Measure ℝ}
    (hgen : IsAffineGeneratingModel Q ν F G a b c μ)
    {lam : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    {γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → Measure ℝ}
    (hsph : HasSphericalDecomposition ν lam γ)
    (hrad_supp : ∀ ξ ∈ lam.support, IsRadialLevyMeasure (γ ξ))
    {K : ℝ} (hcomp : HasUniformRadialLaplaceComparability lam γ K)
    (hspan : Submodule.span ℝ ((↑) '' lam.support : Set (EuclideanSpace ℝ (Fin d))) = ⊤)
    (hG0 : G 0 = 0)
    (hG_cont : ContinuousOn G (Set.Ici 0))
    {G_0 : EuclideanSpace ℝ (Fin d)} (hG_0_norm : ‖G_0‖ = 1)
    (hG_dir_lim : Tendsto (fun x : ℝ ↦ ‖G x‖⁻¹ • G x) (𝓝[>] 0) (𝓝 G_0)) :
    ∃ α : ℝ, 1 < α ∧ α < 2 ∧ ∃ σ : ℝ, 0 < σ ∧
      μ.restrict (Set.Ioi 0) =
        (ProbabilityTheory.alphaStableLevyMeasure α σ).restrict (Set.Ioi 0) := by
  have : IsFiniteMeasure lam := hsph.isFiniteMeasure
  have hμ_ne : μ (Set.Ioi 0) ≠ 0 :=
    mu_Ioi_ne_zero_of_spherical hν hgen hsph hrad_supp hspan hG0 hG_0_norm hG_dir_lim
  have hcluster : G_0 ∈ closure ((fun x : ℝ ↦ ‖G x‖⁻¹ • G x) '' Set.Ioi 0) :=
    mem_closure_of_tendsto hG_dir_lim
      (eventually_of_mem self_mem_nhdsWithin fun _ hx ↦ ⟨_, hx, rfl⟩)
  have hG0_Ioi : (projectedJumpMeasure ν (G 0)).restrict (Set.Ioi 0) = 0 := by
    rw [hG0, projectedJumpMeasure_def]
    ext A hA
    rw [Measure.restrict_apply hA, Measure.map_apply (by fun_prop) (hA.inter measurableSet_Ioi)]
    have hemp : (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪(0 : EuclideanSpace ℝ (Fin d)), y⟫) ⁻¹'
        (A ∩ Set.Ioi 0) = ∅ := by
      ext y; simp [inner_zero_left]
    rw [hemp, measure_empty]; simp
  have hJ_formula : ∀ x ≥ 0, ∀ b' ≥ 0,
      jumpLaplaceExponent ν (b' • G x) = x * radialLaplaceExponent μ b' := by
    intro x hx b' hb'
    rw [jumpLaplaceExponent_smul_G_eq hν hgen hx hb', hG0_Ioi,
      radialLaplaceExponent_def, Measure.restrict_zero, integral_zero_measure, zero_add]
  have hμ_rad : IsRadialLevyMeasure μ := hgen.2.2.2.2.2.2.2.1
  have hae_supp : ∀ᵐ (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∂lam,
      ξ ∈ lam.support := ae_iff.mp lam.measure_compl_support
  have hJ_G0_pos : 0 < jumpLaplaceExponent ν G_0 := by
    have h1 := hJ_formula 1 zero_le_one 1 zero_le_one
    rw [one_smul, one_mul] at h1
    have hμ1_pos : 0 < radialLaplaceExponent μ 1 :=
      radialLaplaceExponent_pos hμ_rad hμ_ne zero_lt_one
    have hall_ne : ∀ ξ ∈ lam.support, γ ξ (Set.Ioi 0) ≠ 0 :=
      fun _ hξ ↦ hsph.radial_Ioi_ne_zero hξ
    by_contra hle
    have h0 : jumpLaplaceExponent ν G_0 = 0 :=
      le_antisymm (not_lt.mp hle) jumpLaplaceExponent_nonneg
    have hae_nonneg_or_zero :=
      hsph.ae_nonneg_inner_or_radial_zero (nu_inner_lt_zero_eq_zero_of_clusterPoint hgen hcluster)
    have hae_G0_nn : ∀ᵐ (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∂lam,
        0 ≤ ⟪G_0, (ξ : EuclideanSpace ℝ (Fin d))⟫ := by
      filter_upwards [hae_nonneg_or_zero, hae_supp] with
        (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) hor hξ_supp
      exact hor.resolve_right fun hγ0 ↦ hall_ne ξ hξ_supp hγ0
    have hlint := ofReal_jumpLaplaceExponent_eq_lintegral hν hsph hae_G0_nn
    have hae_meas : AEMeasurable (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ENNReal.ofReal (radialLaplaceExponent (γ ξ)
          ⟪G_0, (ξ : EuclideanSpace ℝ (Fin d))⟫)) lam := by
      have hmeas_fn : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (laplaceJumpKernel ⟪G_0, y⟫)) :=
        (continuous_laplaceJumpKernel.comp
          (continuous_const.inner continuous_id)).measurable.ennreal_ofReal
      refine (hsph.measurable_lintegral _ hmeas_fn).aemeasurable.congr ?_
      filter_upwards [hae_G0_nn, hae_supp] with ξ hξ_nn hξ_supp
      rw [radialLaplaceExponent_def,
        ofReal_integral_eq_lintegral_ofReal
          (integrableOn_laplaceJumpKernel_Ioi (hrad_supp ξ hξ_supp) hξ_nn)
          (Eventually.of_forall fun r ↦ laplaceJumpKernel_nonneg _)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      rw [inner_smul_right, mul_comm]
    rw [h0, ENNReal.ofReal_zero, eq_comm, lintegral_eq_zero_iff' hae_meas] at hlint
    have hex_dir : ∃ ξ₁ ∈ lam.support, ⟪G_0, (ξ₁ : EuclideanSpace ℝ (Fin d))⟫ ≠ 0 := by
      by_contra hall; push Not at hall
      let orth : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
        { carrier := {y : EuclideanSpace ℝ (Fin d) | ⟪G_0, y⟫ = 0}
          zero_mem' := inner_zero_right _
          add_mem' := fun {u v} (hu : ⟪G_0, u⟫ = 0) (hv : ⟪G_0, v⟫ = 0) ↦ by
            change ⟪G_0, u + v⟫ = 0; rw [inner_add_right, hu, hv, add_zero]
          smul_mem' := fun r {u} (hu : ⟪G_0, u⟫ = 0) ↦ by
            change ⟪G_0, r • u⟫ = 0; rw [inner_smul_right, hu, mul_zero] }
      have hsub : Submodule.span ℝ
          ((↑) '' lam.support : Set (EuclideanSpace ℝ (Fin d))) ≤ orth := by
        refine Submodule.span_le.mpr ?_; rintro _ ⟨ξ, hξ, rfl⟩; exact hall ξ hξ
      rw [hspan, top_le_iff] at hsub
      have hmem : G_0 ∈ orth := by rw [hsub]; trivial
      have : G_0 = 0 := inner_self_eq_zero.mp hmem
      simp [this] at hG_0_norm
    obtain ⟨ξ₁, hξ₁_supp, hξ₁_ne⟩ := hex_dir
    let U₁ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      {ξ | ⟪G_0, (ξ : EuclideanSpace ℝ (Fin d))⟫ ≠ 0}
    have hU₁_open : IsOpen U₁ := isOpen_ne.preimage (continuous_const.inner continuous_subtype_val)
    have hU₁_pos : lam U₁ ≠ 0 := by
      intro hU0
      exact (MeasureTheory.Measure.mem_support_iff.mp hξ₁_supp)
        (Filter.eventually_smallSets.mpr
          ⟨U₁, hU₁_open.mem_nhds hξ₁_ne, fun u hu ↦
            not_lt_of_ge (le_of_eq (measure_mono_null hu hU0))⟩)
    have hneg_null : lam {ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        ⟪G_0, (ξ : EuclideanSpace ℝ (Fin d))⟫ < 0} = 0 := by
      have hae' := hae_G0_nn; rw [ae_iff] at hae'; simpa [not_le] using hae'
    have hpos_ne : lam {ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        0 < ⟪G_0, (ξ : EuclideanSpace ℝ (Fin d))⟫} ≠ 0 := by
      intro hP0; apply hU₁_pos
      refine measure_mono_null ?_ (measure_union_null hP0 hneg_null)
      intro ξ (hξ : ⟪G_0, (ξ : EuclideanSpace ℝ (Fin d))⟫ ≠ 0)
      rcases lt_trichotomy ⟪G_0, (ξ : EuclideanSpace ℝ (Fin d))⟫ 0 with hlt | heq | hgt
      · exact Or.inr hlt
      · exact absurd heq hξ
      · exact Or.inl hgt
    have hex_good : ∃ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        0 < ⟪G_0, (ξ : EuclideanSpace ℝ (Fin d))⟫ ∧ ξ ∈ lam.support ∧
        ENNReal.ofReal (radialLaplaceExponent (γ ξ)
          ⟪G_0, (ξ : EuclideanSpace ℝ (Fin d))⟫) = 0 := by
      by_contra hall_bad; push Not at hall_bad; apply hpos_ne
      refine measure_mono_null (fun ξ (hξ : 0 < ⟪G_0, _⟫) ↦ ?_)
        (measure_union_null hlint lam.measure_compl_support)
      by_cases hsupp : ξ ∈ lam.support
      · exact Or.inl (hall_bad ξ hξ hsupp)
      · exact Or.inr hsupp
    obtain ⟨ξ₂, hξ₂_pos, hξ₂_supp, hξ₂_zero⟩ := hex_good
    have hrad_pos := radialLaplaceExponent_pos (hrad_supp ξ₂ hξ₂_supp)
      (hall_ne ξ₂ hξ₂_supp) hξ₂_pos
    rw [ENNReal.ofReal_eq_zero] at hξ₂_zero
    linarith
  -- Key scaling identity: for every `β > 1` and `b' > 0`,
  -- `J_μ(β * b') * J_μ(1) = J_μ(β) * J_μ(b')`
  have hscale_rel : ∀ {β : ℝ}, 1 < β → ∀ {b' : ℝ}, 0 < b' →
      radialLaplaceExponent μ (β * b') * radialLaplaceExponent μ 1 =
        radialLaplaceExponent μ β * radialLaplaceExponent μ b' := by
    intro β hβ b' hb'
    have hβ_pos : 0 < β := zero_lt_one.trans hβ
    have hε_bound : ∀ ε₀ ∈ Set.Ioo (0 : ℝ) (1 / 2),
        ((1 - ε₀) / (1 + ε₀)) ^ 2 *
            (radialLaplaceExponent μ (β * b') * radialLaplaceExponent μ 1) ≤
          radialLaplaceExponent μ β * radialLaplaceExponent μ b' ∧
        radialLaplaceExponent μ β * radialLaplaceExponent μ b' ≤
          ((1 + ε₀) / (1 - ε₀)) ^ 2 *
            (radialLaplaceExponent μ (β * b') * radialLaplaceExponent μ 1) := by
      intro ε₀ hε₀
      have hε₀_01 : ε₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε₀.1, by linarith [hε₀.2]⟩
      obtain ⟨δ, hδ_pos, happrox⟩ := exists_delta_jumpLaplaceExponent_approx
        hν hgen hsph hrad_supp hcomp hspan hG_0_norm hcluster ε₀ hε₀_01
      let δ' := min δ (1 / 2)
      have hδ'_pos : 0 < δ' := lt_min hδ_pos (by norm_num)
      have hev := Metric.tendsto_nhdsWithin_nhds.mp hG_dir_lim δ' hδ'_pos
      obtain ⟨r₀, hr₀_pos, hr₀⟩ := hev
      let x₂ : ℝ := r₀ / 2
      have hx₂_pos : 0 < x₂ := half_pos hr₀_pos
      have hx₂_mem : x₂ ∈ Set.Ioi (0 : ℝ) := hx₂_pos
      have hx₂_dist_zero : dist x₂ 0 < r₀ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hx₂_pos]; dsimp [x₂]; linarith
      have hx₂_dir : dist (‖G x₂‖⁻¹ • G x₂) G_0 < δ' := hr₀ hx₂_mem hx₂_dist_zero
      have hGx₂_ne : G x₂ ≠ 0 := by
        intro h0
        rw [h0, norm_zero, inv_zero, zero_smul, dist_zero_left, hG_0_norm] at hx₂_dir
        have : δ' ≤ 1 / 2 := min_le_right _ _
        linarith
      have hGx₂_norm : 0 < ‖G x₂‖ := norm_pos_iff.mpr hGx₂_ne
      -- By IVT on `[0, x₂]`, choose `x₁ ∈ [0, x₂]` with `‖G x₁‖ = ‖G x₂‖ / β`
      have hcont_norm : ContinuousOn (fun x : ℝ ↦ ‖G x‖) (Set.Icc 0 x₂) :=
        (hG_cont.mono (Set.Icc_subset_Ici_self)).norm
      have hivt_mem : ‖G x₂‖ / β ∈ Set.Icc (‖G 0‖) (‖G x₂‖) := by
        rw [hG0, norm_zero]
        refine ⟨by positivity, ?_⟩
        rw [div_le_iff₀ hβ_pos]
        exact le_mul_of_one_le_right hGx₂_norm.le hβ.le
      obtain ⟨x₁, hx₁_Icc, hx₁_norm_eq⟩ := intermediate_value_Icc hx₂_pos.le hcont_norm hivt_mem
      dsimp only at hx₁_norm_eq
      have hGx₁_norm : 0 < ‖G x₁‖ := by rw [hx₁_norm_eq]; positivity
      have hGx₁_ne : G x₁ ≠ 0 := norm_pos_iff.mp hGx₁_norm
      have hx₁_pos : 0 < x₁ := by
        refine lt_of_le_of_ne hx₁_Icc.1 fun h0 ↦ ?_
        rw [← h0, hG0, norm_zero] at hx₁_norm_eq
        linarith [show 0 < ‖G x₂‖ / β by positivity]
      have hx₁_dist_zero : dist x₁ 0 < r₀ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hx₁_pos]
        linarith [hx₁_Icc.2, show x₂ = r₀ / 2 from rfl]
      have hx₁_dir : dist (‖G x₁‖⁻¹ • G x₁) G_0 < δ' := hr₀ hx₁_pos hx₁_dist_zero
      have hnorm_rel : β * ‖G x₁‖ = ‖G x₂‖ := by
        rw [hx₁_norm_eq]; field_simp [hβ_pos.ne']
      -- Apply Proposition 3.12 for any `s > 0` at `(s, x₂)` and `(s * β, x₁)`
      have hpair : ∀ {s : ℝ}, 0 < s →
          ((1 - ε₀) / (1 + ε₀)) * (x₂ * radialLaplaceExponent μ s) ≤
            x₁ * radialLaplaceExponent μ (s * β) ∧
          x₁ * radialLaplaceExponent μ (s * β) ≤
            ((1 + ε₀) / (1 - ε₀)) * (x₂ * radialLaplaceExponent μ s) := by
        intro s hs
        have h2 := happrox s hs.le x₂ hx₂_pos hGx₂_ne
          ((dist_eq_norm _ _).symm.trans_le (hx₂_dir.le.trans (min_le_left _ _)))
        have h1 := happrox (s * β) (mul_nonneg hs.le hβ_pos.le) x₁ hx₁_pos hGx₁_ne
          ((dist_eq_norm _ _).symm.trans_le (hx₁_dir.le.trans (min_le_left _ _)))
        have harg_eq : s * β * ‖G x₁‖ = s * ‖G x₂‖ := by
          calc s * β * ‖G x₁‖ = s * (β * ‖G x₁‖) := by ring
            _ = s * ‖G x₂‖ := by rw [hnorm_rel]
        rw [harg_eq] at h1
        rw [hJ_formula x₂ hx₂_pos.le s hs.le] at h2
        rw [hJ_formula x₁ hx₁_pos.le (s * β) (mul_nonneg hs.le hβ_pos.le)] at h1
        have h1m_pos : 0 < 1 - ε₀ := sub_pos.mpr hε₀_01.2
        have h1p_pos : 0 < 1 + ε₀ := by linarith [hε₀.1]
        refine ⟨?_, ?_⟩
        · rw [div_mul_eq_mul_div, div_le_iff₀ h1p_pos]
          have ha : (1 - ε₀) * (x₂ * radialLaplaceExponent μ s) ≤
              (1 - ε₀) * ((1 + ε₀) * jumpLaplaceExponent ν ((s * ‖G x₂‖) • G_0)) :=
            mul_le_mul_of_nonneg_left h2.2 h1m_pos.le
          have hb : (1 + ε₀) * ((1 - ε₀) * jumpLaplaceExponent ν ((s * ‖G x₂‖) • G_0)) ≤
              (1 + ε₀) * (x₁ * radialLaplaceExponent μ (s * β)) :=
            mul_le_mul_of_nonneg_left h1.1 h1p_pos.le
          linarith [show (1 - ε₀) * ((1 + ε₀) * jumpLaplaceExponent ν ((s * ‖G x₂‖) • G_0)) =
            (1 + ε₀) * ((1 - ε₀) * jumpLaplaceExponent ν ((s * ‖G x₂‖) • G_0)) by ring]
        · rw [div_mul_eq_mul_div, le_div_iff₀ h1m_pos]
          have ha : (1 - ε₀) * (x₁ * radialLaplaceExponent μ (s * β)) ≤
              (1 - ε₀) * ((1 + ε₀) * jumpLaplaceExponent ν ((s * ‖G x₂‖) • G_0)) :=
            mul_le_mul_of_nonneg_left h1.2 h1m_pos.le
          have hb : (1 + ε₀) * ((1 - ε₀) * jumpLaplaceExponent ν ((s * ‖G x₂‖) • G_0)) ≤
              (1 + ε₀) * (x₂ * radialLaplaceExponent μ s) :=
            mul_le_mul_of_nonneg_left h2.1 h1p_pos.le
          linarith [show (1 - ε₀) * ((1 + ε₀) * jumpLaplaceExponent ν ((s * ‖G x₂‖) • G_0)) =
            (1 + ε₀) * ((1 - ε₀) * jumpLaplaceExponent ν ((s * ‖G x₂‖) • G_0)) by ring]
      obtain ⟨hb_lo, hb_hi⟩ := hpair hb'
      obtain ⟨h1_lo, h1_hi⟩ := hpair zero_lt_one
      rw [one_mul] at h1_lo h1_hi
      have h1m_pos : 0 < 1 - ε₀ := sub_pos.mpr hε₀_01.2
      have h1p_pos : 0 < 1 + ε₀ := by linarith [hε₀.1]
      have hr1_pos : 0 < (1 - ε₀) / (1 + ε₀) := div_pos h1m_pos h1p_pos
      have hr2_pos : 0 < (1 + ε₀) / (1 - ε₀) := div_pos h1p_pos h1m_pos
      have hJ_nn : ∀ r : ℝ, 0 ≤ radialLaplaceExponent μ r := radialLaplaceExponent_nonneg μ
      refine ⟨?_, ?_⟩
      · have hb_hi' : ((1 - ε₀) / (1 + ε₀)) * (x₁ * radialLaplaceExponent μ (b' * β)) ≤
            x₂ * radialLaplaceExponent μ b' := by
          calc ((1 - ε₀) / (1 + ε₀)) * (x₁ * radialLaplaceExponent μ (b' * β))
              ≤ ((1 - ε₀) / (1 + ε₀)) *
                  (((1 + ε₀) / (1 - ε₀)) * (x₂ * radialLaplaceExponent μ b')) :=
                mul_le_mul_of_nonneg_left hb_hi hr1_pos.le
            _ = x₂ * radialLaplaceExponent μ b' := by
                field_simp [h1m_pos.ne', h1p_pos.ne']
        have hcross : (x₁ * x₂) *
            (((1 - ε₀) / (1 + ε₀)) ^ 2 *
              (radialLaplaceExponent μ (b' * β) * radialLaplaceExponent μ 1)) ≤
            (x₁ * x₂) * (radialLaplaceExponent μ β * radialLaplaceExponent μ b') := by
          have hstep : (((1 - ε₀) / (1 + ε₀)) * (x₁ * radialLaplaceExponent μ (b' * β))) *
              (((1 - ε₀) / (1 + ε₀)) * (x₂ * radialLaplaceExponent μ 1)) ≤
              (x₂ * radialLaplaceExponent μ b') * (x₁ * radialLaplaceExponent μ β) :=
            mul_le_mul hb_hi' h1_lo (mul_nonneg hr1_pos.le (mul_nonneg hx₂_pos.le (hJ_nn 1)))
              (mul_nonneg hx₂_pos.le (hJ_nn b'))
          linarith [show (((1 - ε₀) / (1 + ε₀)) * (x₁ * radialLaplaceExponent μ (b' * β))) *
              (((1 - ε₀) / (1 + ε₀)) * (x₂ * radialLaplaceExponent μ 1)) =
            (x₁ * x₂) * (((1 - ε₀) / (1 + ε₀)) ^ 2 *
              (radialLaplaceExponent μ (b' * β) * radialLaplaceExponent μ 1)) by ring,
            show (x₂ * radialLaplaceExponent μ b') * (x₁ * radialLaplaceExponent μ β) =
            (x₁ * x₂) * (radialLaplaceExponent μ β * radialLaplaceExponent μ b') by ring]
        have hfinal := le_of_mul_le_mul_left hcross (mul_pos hx₁_pos hx₂_pos)
        rwa [mul_comm b' β] at hfinal
      · have hb_lo' : x₂ * radialLaplaceExponent μ b' ≤
            ((1 + ε₀) / (1 - ε₀)) * (x₁ * radialLaplaceExponent μ (b' * β)) := by
          calc x₂ * radialLaplaceExponent μ b'
              = ((1 + ε₀) / (1 - ε₀)) *
                  (((1 - ε₀) / (1 + ε₀)) * (x₂ * radialLaplaceExponent μ b')) := by
                field_simp [h1m_pos.ne', h1p_pos.ne']
            _ ≤ ((1 + ε₀) / (1 - ε₀)) * (x₁ * radialLaplaceExponent μ (b' * β)) :=
                mul_le_mul_of_nonneg_left hb_lo hr2_pos.le
        have hcross : (x₁ * x₂) * (radialLaplaceExponent μ β * radialLaplaceExponent μ b') ≤
            (x₁ * x₂) *
              (((1 + ε₀) / (1 - ε₀)) ^ 2 *
                (radialLaplaceExponent μ (b' * β) * radialLaplaceExponent μ 1)) := by
          have hstep : (x₂ * radialLaplaceExponent μ b') * (x₁ * radialLaplaceExponent μ β) ≤
              (((1 + ε₀) / (1 - ε₀)) * (x₁ * radialLaplaceExponent μ (b' * β))) *
                (((1 + ε₀) / (1 - ε₀)) * (x₂ * radialLaplaceExponent μ 1)) :=
            mul_le_mul hb_lo' h1_hi (mul_nonneg hx₁_pos.le (hJ_nn β))
              (mul_nonneg hr2_pos.le (mul_nonneg hx₁_pos.le (hJ_nn (b' * β))))
          linarith [show (((1 + ε₀) / (1 - ε₀)) * (x₁ * radialLaplaceExponent μ (b' * β))) *
              (((1 + ε₀) / (1 - ε₀)) * (x₂ * radialLaplaceExponent μ 1)) =
            (x₁ * x₂) * (((1 + ε₀) / (1 - ε₀)) ^ 2 *
              (radialLaplaceExponent μ (b' * β) * radialLaplaceExponent μ 1)) by ring,
            show (x₂ * radialLaplaceExponent μ b') * (x₁ * radialLaplaceExponent μ β) =
            (x₁ * x₂) * (radialLaplaceExponent μ β * radialLaplaceExponent μ b') by ring]
        have hfinal := le_of_mul_le_mul_left hcross (mul_pos hx₁_pos hx₂_pos)
        rwa [mul_comm b' β] at hfinal
    -- Pass to the limit `ε₀ → 0+`
    let A := radialLaplaceExponent μ (β * b') * radialLaplaceExponent μ 1
    let B := radialLaplaceExponent μ β * radialLaplaceExponent μ b'
    have hlim_lo : Tendsto (fun ε₀ : ℝ ↦ ((1 - ε₀) / (1 + ε₀)) ^ 2 * A) (𝓝[>] 0) (𝓝 A) := by
      have hc : ContinuousAt (fun ε₀ : ℝ ↦ ((1 - ε₀) / (1 + ε₀)) ^ 2 * A) 0 := by
        fun_prop (disch := norm_num)
      simpa using hc.continuousWithinAt.tendsto
    have hlim_hi : Tendsto (fun ε₀ : ℝ ↦ ((1 + ε₀) / (1 - ε₀)) ^ 2 * A) (𝓝[>] 0) (𝓝 A) := by
      have hc : ContinuousAt (fun ε₀ : ℝ ↦ ((1 + ε₀) / (1 - ε₀)) ^ 2 * A) 0 := by
        fun_prop (disch := norm_num)
      simpa using hc.continuousWithinAt.tendsto
    have hnhds : ∀ᶠ ε₀ in 𝓝[>] (0 : ℝ), ε₀ ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
      Ioo_mem_nhdsGT (by norm_num)
    have hge_B : A ≤ B := le_of_tendsto_of_tendsto hlim_lo tendsto_const_nhds
      (hnhds.mono fun ε₀ hε₀ ↦ (hε_bound ε₀ hε₀).1)
    have hle_B : B ≤ A := le_of_tendsto_of_tendsto tendsto_const_nhds hlim_hi
      (hnhds.mono fun ε₀ hε₀ ↦ (hε_bound ε₀ hε₀).2)
    exact le_antisymm hge_B hle_B
  -- Invoke Lemma 3.13 with `β = 2`, `γ = 3`
  have hJ1_pos : 0 < radialLaplaceExponent μ 1 :=
    radialLaplaceExponent_pos hμ_rad hμ_ne zero_lt_one
  have hmono_μ := strictMonoOn_radialLaplaceExponent hμ_rad hμ_ne
  let η₂ := radialLaplaceExponent μ 2 / radialLaplaceExponent μ 1
  let θ₃ := radialLaplaceExponent μ 3 / radialLaplaceExponent μ 1
  have hη₂_gt1 : 1 < η₂ :=
    (one_lt_div hJ1_pos).mpr (hmono_μ (Set.mem_Ici.mpr zero_le_one)
      (Set.mem_Ici.mpr (by norm_num)) (by norm_num))
  have hθ₃_gt1 : 1 < θ₃ :=
    (one_lt_div hJ1_pos).mpr (hmono_μ (Set.mem_Ici.mpr zero_le_one)
      (Set.mem_Ici.mpr (by norm_num)) (by norm_num))
  have hscale2 : ∀ b' ≥ 0, radialLaplaceExponent μ (2 * b') = η₂ * radialLaplaceExponent μ b' := by
    intro b' hb'
    rcases hb'.eq_or_lt with rfl | hb'_pos
    · simp
    · dsimp [η₂]
      rw [div_mul_eq_mul_div, eq_div_iff hJ1_pos.ne']
      exact hscale_rel (by norm_num) hb'_pos
  have hscale3 : ∀ b' ≥ 0, radialLaplaceExponent μ (3 * b') = θ₃ * radialLaplaceExponent μ b' := by
    intro b' hb'
    rcases hb'.eq_or_lt with rfl | hb'_pos
    · simp
    · dsimp [θ₃]
      rw [div_mul_eq_mul_div, eq_div_iff hJ1_pos.ne']
      exact hscale_rel (by norm_num) hb'_pos
  obtain ⟨C, hC_pos, α, hα_mem, hpow⟩ := power_law_of_two_incommensurable_scalings
    hμ_rad hμ_ne (by norm_num : (1 : ℝ) < 2) (by norm_num : (1 : ℝ) < 3)
    irrational_log_two_div_log_three hη₂_gt1 hθ₃_gt1 hscale2 hscale3
  have hμ_res_rad : IsRadialLevyMeasure (μ.restrict (Set.Ioi 0)) := by
    refine ⟨by rw [Measure.restrict_apply measurableSet_Iic, Set.Iic_inter_Ioi,
      Set.Ioc_eq_empty (lt_irrefl 0), measure_empty], ?_⟩
    rw [IntegrableOn, Measure.restrict_restrict_of_subset Subset.rfl]
    exact hμ_rad.2
  have hpow_res : ∀ b' ≥ 0, radialLaplaceExponent (μ.restrict (Set.Ioi 0)) b' = C * b' ^ α := by
    intro b' hb'
    rw [radialLaplaceExponent_def, Measure.restrict_restrict_of_subset Subset.rfl,
      ← radialLaplaceExponent_def, hpow b' hb']
  obtain ⟨σ, hσ_pos, hμ_eq⟩ := eq_alphaStableLevyMeasure_of_radialLaplaceExponent_eq
    hμ_res_rad hα_mem.1 hα_mem.2 hC_pos hpow_res
  have hstable_res : (ProbabilityTheory.alphaStableLevyMeasure α σ).restrict (Set.Ioi 0) =
      ProbabilityTheory.alphaStableLevyMeasure α σ := by
    have hsp := ProbabilityTheory.isSpectrallyPositiveLevyMeasure_alphaStableLevyMeasure
      (zero_lt_one.trans hα_mem.1) hα_mem.2 hσ_pos
    ext A hA
    rw [Measure.restrict_apply hA, ← measure_inter_add_sdiff A measurableSet_Ioi,
      Set.sdiff_eq_compl_inter, Set.compl_Ioi]
    · have hnull : ProbabilityTheory.alphaStableLevyMeasure α σ (Set.Iic 0 ∩ A) = 0 :=
        measure_mono_null Set.inter_subset_left hsp.2
      rw [hnull, add_zero]
  refine ⟨α, hα_mem.1, hα_mem.2, σ, hσ_pos, ?_⟩
  rw [hμ_eq, hstable_res]

/-- **Corollary 3.2 (`\label{cor_sferyczne}`)**: under the assumptions of Theorem 3.1, the
continuous (Wiener) diffusion coefficient vanishes (`c = 0`), so the Wiener part of
`⟨G(x), Z(t)⟩` vanishes for all `x ≥ 0`. -/
theorem wiener_part_vanishes_of_reducibility {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : IsLevyMartingaleMeasure ν)
    {F : ℝ → ℝ} {G : ℝ → EuclideanSpace ℝ (Fin d)} {a b c : ℝ} {μ : Measure ℝ}
    (hgen : IsAffineGeneratingModel Q ν F G a b c μ)
    {lam : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    {γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → Measure ℝ}
    (hsph : HasSphericalDecomposition ν lam γ)
    (hrad_supp : ∀ ξ ∈ lam.support, IsRadialLevyMeasure (γ ξ))
    {K : ℝ} (hcomp : HasUniformRadialLaplaceComparability lam γ K)
    (hspan : Submodule.span ℝ ((↑) '' lam.support : Set (EuclideanSpace ℝ (Fin d))) = ⊤)
    (hG0 : G 0 = 0)
    (hG_cont : ContinuousOn G (Set.Ici 0))
    {G_0 : EuclideanSpace ℝ (Fin d)} (hG_0_norm : ‖G_0‖ = 1)
    (hG_dir_lim : Tendsto (fun x : ℝ ↦ ‖G x‖⁻¹ • G x) (𝓝[>] 0) (𝓝 G_0)) :
    c = 0 := by
  obtain ⟨α, hα1, hα2, σ, hσ_pos, hμ_eq⟩ := reducibility_alphaStable_mu
    hν hgen hsph hrad_supp hcomp hspan hG0 hG_cont hG_0_norm hG_dir_lim
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hcos_neg : Real.cos (Real.pi * α / 2) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hkappa_pos : 0 < -(Real.cos (Real.pi * α / 2))⁻¹ := neg_pos.mpr (inv_lt_zero.mpr hcos_neg)
  have hsin_pos : 0 < Real.sin (Real.pi * α / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hΓ1 : 0 < Real.Gamma (1 + α) := Real.Gamma_pos_of_pos (by linarith)
  let c₀ := Real.pi / (2 * Real.Gamma (1 + α) * Real.sin (Real.pi * α / 2))
  have hc₀_pos : 0 < c₀ := by positivity
  let C : ℝ := σ * c₀ * -(Real.cos (Real.pi * α / 2))⁻¹
  have hC_pos : 0 < C := by positivity
  have hμ_exp : ∀ b' ≥ 0, radialLaplaceExponent μ b' = C * b' ^ α := by
    intro b' hb'
    rw [radialLaplaceExponent_def, hμ_eq, ← radialLaplaceExponent_def,
      ProbabilityTheory.alphaStableLevyMeasure_eq_smul_stableLevyMeasure hα0 hα2 hσ_pos,
      radialLaplaceExponent_def, Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul, ← radialLaplaceExponent_def,
      radialLaplaceExponent_stableLevyMeasure_one hα1 hα2 hb']
    dsimp [C, c₀]; ring
  have hG0_Ioi : (projectedJumpMeasure ν (G 0)).restrict (Set.Ioi 0) = 0 :=
    projectedJumpMeasure_restrict_Ioi_eq_zero_of_eq_zero ν hG0
  have hcluster : G_0 ∈ closure ((fun x : ℝ ↦ ‖G x‖⁻¹ • G x) '' Set.Ioi 0) :=
    mem_closure_of_tendsto hG_dir_lim
      (eventually_of_mem self_mem_nhdsWithin fun _ hx ↦ ⟨_, hx, rfl⟩)
  obtain ⟨δ, hδ_pos, happrox⟩ := exists_delta_jumpLaplaceExponent_approx
    hν hgen hsph hrad_supp hcomp hspan hG_0_norm hcluster (1 / 2) (by norm_num)
  let δ' := min δ (1 / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ_pos (by norm_num)
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.tendsto_nhdsWithin_nhds.mp hG_dir_lim δ' hδ'_pos
  have hae_G0_nn : ∀ᵐ y ∂ν, 0 ≤ ⟪G_0, y⟫ := by
    rw [ae_iff]; simpa [not_le] using nu_inner_lt_zero_eq_zero_of_clusterPoint hgen hcluster
  have hJ_G0_pos : 0 < jumpLaplaceExponent ν G_0 := by
    have h1 := jumpLaplaceExponent_smul_G_eq hν hgen (half_pos hr₀_pos).le zero_le_one
    rw [one_smul, hG0_Ioi, radialLaplaceExponent_def, Measure.restrict_zero,
      integral_zero_measure, zero_add, hμ_exp 1 zero_le_one, Real.one_rpow, mul_one] at h1
    by_contra hle
    have h0 : jumpLaplaceExponent ν G_0 = 0 :=
      le_antisymm (not_lt.mp hle) jumpLaplaceExponent_nonneg
    have hG_r0_ne : G (r₀ / 2) ≠ 0 := by
      intro hG_r0
      have hd := hr₀ (half_pos hr₀_pos)
        (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr₀_pos)]; linarith)
      rw [hG_r0, norm_zero, inv_zero, zero_smul, dist_zero_left, hG_0_norm] at hd
      have : δ' ≤ 1 / 2 := min_le_right _ _; linarith
    have h2 := happrox 1 zero_le_one (r₀ / 2) (half_pos hr₀_pos) hG_r0_ne
      ((dist_eq_norm _ _).symm.trans_le
        ((hr₀ (half_pos hr₀_pos)
          (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr₀_pos)]; linarith)).le.trans
          (min_le_left _ _)))
    have hae_smul_nn : ∀ᵐ y ∂ν, 0 ≤ ⟪‖G (r₀ / 2)‖ • G_0, y⟫ := by
      filter_upwards [hae_G0_nn] with y hy
      rw [real_inner_smul_left]; exact mul_nonneg (norm_nonneg _) hy
    have hsmul0 : jumpLaplaceExponent ν (‖G (r₀ / 2)‖ • G_0) = 0 := by
      refine le_antisymm ?_ jumpLaplaceExponent_nonneg
      rw [jumpLaplaceExponent_def]
      calc ∫ y, laplaceJumpKernel ⟪‖G (r₀ / 2)‖ • G_0, y⟫ ∂ν
          ≤ ∫ y, max 1 (‖G (r₀ / 2)‖ ^ 2) * laplaceJumpKernel ⟪G_0, y⟫ ∂ν := by
            refine integral_mono_ae (integrable_laplaceJumpKernel_inner hν hae_smul_nn)
              ((integrable_laplaceJumpKernel_inner hν hae_G0_nn).const_mul _) ?_
            filter_upwards [hae_G0_nn] with y hy
            rw [real_inner_smul_left]
            exact (laplaceJumpKernel_mul_bounds hy (norm_pos_iff.mpr hG_r0_ne)).2
        _ = max 1 (‖G (r₀ / 2)‖ ^ 2) * jumpLaplaceExponent ν G_0 := by
            rw [integral_const_mul, ← jumpLaplaceExponent_def]
        _ = 0 := by rw [h0, mul_zero]
    rw [one_mul, one_smul, hsmul0, h1] at h2
    nlinarith [half_pos hr₀_pos]
  have hnorm_asymp : ∀ᶠ x in 𝓝[>] (0 : ℝ),
      G x ≠ 0 ∧ ‖G x‖ ^ α ≤ (2 * C / jumpLaplaceExponent ν G_0) * x := by
    have hev_ball : ∀ᶠ x in 𝓝[>] (0 : ℝ), dist x 0 < r₀ :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hr₀_pos)
    filter_upwards [hev_ball, self_mem_nhdsWithin] with x hx_ball (hx_pos : 0 < x)
    have hd := hr₀ hx_pos hx_ball
    have hGx_ne : G x ≠ 0 := by
      intro h0
      rw [h0, norm_zero, inv_zero, zero_smul, dist_zero_left, hG_0_norm] at hd
      have : δ' ≤ 1 / 2 := min_le_right _ _; linarith
    have hGx_norm : 0 < ‖G x‖ := norm_pos_iff.mpr hGx_ne
    refine ⟨hGx_ne, ?_⟩
    have h1 := (happrox (‖G x‖⁻¹) (inv_nonneg.mpr hGx_norm.le) x hx_pos hGx_ne
      ((dist_eq_norm _ _).symm.trans_le (hd.le.trans (min_le_left _ _)))).1
    rw [inv_mul_cancel₀ hGx_norm.ne', one_smul,
      jumpLaplaceExponent_smul_G_eq hν hgen hx_pos.le (inv_nonneg.mpr hGx_norm.le),
      hG0_Ioi, radialLaplaceExponent_def, Measure.restrict_zero, integral_zero_measure,
      zero_add, hμ_exp (‖G x‖⁻¹) (inv_nonneg.mpr hGx_norm.le), Real.inv_rpow hGx_norm.le] at h1
    have h1' : (1 / 2) * jumpLaplaceExponent ν G_0 ≤ C * x / ‖G x‖ ^ α := by
      simp only [div_eq_mul_inv] at h1 ⊢
      linarith [show x * (C * (‖G x‖ ^ α)⁻¹) = C * x * (‖G x‖ ^ α)⁻¹ by ring]
    have hpow_pos : 0 < ‖G x‖ ^ α := Real.rpow_pos_of_pos hGx_norm α
    rw [le_div_iff₀ hpow_pos] at h1'
    rw [div_mul_eq_mul_div, le_div_iff₀ hJ_G0_pos]; linarith
  have hGx_tend0 : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    rw [← hG0]
    exact (hG_cont 0 (Set.mem_Ici.mpr le_rfl)).tendsto.mono_left
      (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
  have hnorm_tend0 : Tendsto (fun x : ℝ ↦ ‖G x‖) (𝓝[>] 0) (𝓝 0) := by simpa using hGx_tend0.norm
  have hrem_tend0 : Tendsto (fun x : ℝ ↦ ‖G x‖ ^ (2 - α)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ ‖G x‖ ^ (2 - α)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (2 - α))) :=
      (Real.continuous_rpow_const (by linarith : 0 ≤ 2 - α)).continuousAt.tendsto.comp hnorm_tend0
    rwa [Real.zero_rpow (by linarith : 2 - α ≠ 0)] at h0
  have hquad_bound : ∀ᶠ x in 𝓝[>] (0 : ℝ),
      c ≤ (1 / 2) * (∑ i : Fin d, ∑ j : Fin d, |Q i j|) *
        ((2 * C / jumpLaplaceExponent ν G_0) * ‖G x‖ ^ (2 - α)) := by
    filter_upwards [hnorm_asymp, self_mem_nhdsWithin] with x ⟨hGx_ne, hpow_le⟩ (hx_pos : 0 < x)
    have hGx_norm : 0 < ‖G x‖ := norm_pos_iff.mpr hGx_ne
    have hcx := hgen.2.2.2.2.1 x hx_pos.le
    have hsum_bd : ∑ i : Fin d, ∑ j : Fin d, G x i * Q i j * G x j ≤
        (∑ i : Fin d, ∑ j : Fin d, |Q i j|) * ‖G x‖ ^ 2 := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
      have hi : |G x i| ≤ ‖G x‖ := PiLp.norm_apply_le (G x) i
      have hj : |G x j| ≤ ‖G x‖ := PiLp.norm_apply_le (G x) j
      calc G x i * Q i j * G x j ≤ |G x i * Q i j * G x j| := le_abs_self _
        _ = |Q i j| * (|G x i| * |G x j|) := by rw [abs_mul, abs_mul]; ring
        _ ≤ |Q i j| * (‖G x‖ * ‖G x‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hi hj (abs_nonneg _) hGx_norm.le) (abs_nonneg _)
        _ = |Q i j| * ‖G x‖ ^ 2 := by ring
    have hpow2_eq : ‖G x‖ ^ 2 = ‖G x‖ ^ α * ‖G x‖ ^ (2 - α) := by
      rw [← Real.rpow_add hGx_norm, show α + (2 - α) = (2 : ℝ) by ring, Real.rpow_two]
    have hQ_nn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, |Q i j| :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    have hmul_x : c * x ≤ ((1 / 2) * (∑ i : Fin d, ∑ j : Fin d, |Q i j|) *
        ((2 * C / jumpLaplaceExponent ν G_0) * ‖G x‖ ^ (2 - α))) * x := by
      calc c * x = (1 / 2) * ∑ i : Fin d, ∑ j : Fin d, G x i * Q i j * G x j := hcx.symm
        _ ≤ (1 / 2) * ((∑ i : Fin d, ∑ j : Fin d, |Q i j|) * ‖G x‖ ^ 2) := by linarith
        _ = (1 / 2) * (∑ i : Fin d, ∑ j : Fin d, |Q i j|) *
              (‖G x‖ ^ α * ‖G x‖ ^ (2 - α)) := by rw [hpow2_eq]; ring
        _ ≤ (1 / 2) * (∑ i : Fin d, ∑ j : Fin d, |Q i j|) *
              (((2 * C / jumpLaplaceExponent ν G_0) * x) * ‖G x‖ ^ (2 - α)) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hGx_norm.le _)) (by positivity)
        _ = ((1 / 2) * (∑ i : Fin d, ∑ j : Fin d, |Q i j|) *
              ((2 * C / jumpLaplaceExponent ν G_0) * ‖G x‖ ^ (2 - α))) * x := by ring
    exact le_of_mul_le_mul_right hmul_x hx_pos
  have hrhs_tend0 :
      Tendsto (fun x : ℝ ↦ (1 / 2) * (∑ i : Fin d, ∑ j : Fin d, |Q i j|) *
        ((2 * C / jumpLaplaceExponent ν G_0) * ‖G x‖ ^ (2 - α))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul (tendsto_const_nhds.mul hrem_tend0))
  exact le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_tend0 hquad_bound) hgen.2.2.2.1

/-- **Corollary 3.3 (`\label{cor reducibility}`)**: under the assumptions of Theorem 3.1, the
affine generating model reduces completely to a one-dimensional `α`-stable affine generator:
`c = 0`, `(projectedJumpMeasure ν (G 0)).restrict (Set.Ioi 0) = 0`, and
`μ.restrict (Set.Ioi 0) = (ProbabilityTheory.alphaStableLevyMeasure α σ).restrict (Set.Ioi 0)`
with `α ∈ (1, 2)` and `σ > 0`. -/
theorem generator_reducibility_of_spherical {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : IsLevyMartingaleMeasure ν)
    {F : ℝ → ℝ} {G : ℝ → EuclideanSpace ℝ (Fin d)} {a b c : ℝ} {μ : Measure ℝ}
    (hgen : IsAffineGeneratingModel Q ν F G a b c μ)
    {lam : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    {γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → Measure ℝ}
    (hsph : HasSphericalDecomposition ν lam γ)
    (hrad_supp : ∀ ξ ∈ lam.support, IsRadialLevyMeasure (γ ξ))
    {K : ℝ} (hcomp : HasUniformRadialLaplaceComparability lam γ K)
    (hspan : Submodule.span ℝ ((↑) '' lam.support : Set (EuclideanSpace ℝ (Fin d))) = ⊤)
    (hG0 : G 0 = 0)
    (hG_cont : ContinuousOn G (Set.Ici 0))
    {G_0 : EuclideanSpace ℝ (Fin d)} (hG_0_norm : ‖G_0‖ = 1)
    (hG_dir_lim : Tendsto (fun x : ℝ ↦ ‖G x‖⁻¹ • G x) (𝓝[>] 0) (𝓝 G_0)) :
    c = 0 ∧
    (projectedJumpMeasure ν (G 0)).restrict (Set.Ioi 0) = 0 ∧
    ∃ α : ℝ, 1 < α ∧ α < 2 ∧ ∃ σ : ℝ, 0 < σ ∧
      μ.restrict (Set.Ioi 0) =
        (ProbabilityTheory.alphaStableLevyMeasure α σ).restrict (Set.Ioi 0) := by
  have hc0 := wiener_part_vanishes_of_reducibility
    hν hgen hsph hrad_supp hcomp hspan hG0 hG_cont hG_0_norm hG_dir_lim
  have hG0_Ioi : (projectedJumpMeasure ν (G 0)).restrict (Set.Ioi 0) = 0 :=
    projectedJumpMeasure_restrict_Ioi_eq_zero_of_eq_zero ν hG0
  exact ⟨hc0, hG0_Ioi, reducibility_alphaStable_mu
    hν hgen hsph hrad_supp hcomp hspan hG0 hG_cont hG_0_norm hG_dir_lim⟩

/-- **Theorem 3.1 + Corollary 3.3 (infinite-variation branch)**: when the infinite-variation
direction set `Γ_λ` (`\label{warunek na miare radialna b}`) spans `ℝ^d`
(`\label{infinite variation non-degenerated}`), uniform radial Laplace comparability implies
`Γ_λ = supp(λ)`, so both `G(0) = 0` and `span(supp(λ)) = ℝ^d` follow automatically, yielding full
`α`-stable reducibility (`α ∈ (1, 2)`). -/
theorem reducibility_of_spherical_infiniteVariation {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : IsLevyMartingaleMeasure ν)
    {F : ℝ → ℝ} {G : ℝ → EuclideanSpace ℝ (Fin d)} {a b c : ℝ} {μ : Measure ℝ}
    (hgen : IsAffineGeneratingModel Q ν F G a b c μ)
    {lam : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    {γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → Measure ℝ}
    (hsph : HasSphericalDecomposition ν lam γ)
    (hrad_supp : ∀ ξ ∈ lam.support, IsRadialLevyMeasure (γ ξ))
    {K : ℝ} (hcomp : HasUniformRadialLaplaceComparability lam γ K)
    (hspan_inf : Submodule.span ℝ
      ((↑) '' infiniteVariationDirections lam γ : Set (EuclideanSpace ℝ (Fin d))) = ⊤)
    (hG_cont : ContinuousOn G (Set.Ici 0))
    {G_0 : EuclideanSpace ℝ (Fin d)} (hG_0_norm : ‖G_0‖ = 1)
    (hG_dir_lim : Tendsto (fun x : ℝ ↦ ‖G x‖⁻¹ • G x) (𝓝[>] 0) (𝓝 G_0)) :
    c = 0 ∧
    (projectedJumpMeasure ν (G 0)).restrict (Set.Ioi 0) = 0 ∧
    ∃ α : ℝ, 1 < α ∧ α < 2 ∧ ∃ σ : ℝ, 0 < σ ∧
      μ.restrict (Set.Ioi 0) =
        (ProbabilityTheory.alphaStableLevyMeasure α σ).restrict (Set.Ioi 0) := by
  have hΓ_ne : (infiniteVariationDirections lam γ).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Set.image_empty, Submodule.span_empty] at hspan_inf
    have hG_mem : G_0 ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) := by
      rw [hspan_inf]; trivial
    rw [Submodule.mem_bot] at hG_mem
    simp [hG_mem] at hG_0_norm
  have hΓ_eq : infiniteVariationDirections lam γ = lam.support :=
    infiniteVariationDirections_eq_support_of_nonempty hrad_supp hcomp hΓ_ne
  have hres : lam.restrict lam.support = lam :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mp lam.measure_compl_support)
  have hsupp_sub : infiniteVariationDirections lam γ ⊆
      (lam.restrict (infiniteVariationDirections lam γ)).support := by
    rw [hΓ_eq, hres]
  exact generator_reducibility_of_spherical hν hgen hsph hrad_supp hcomp
    (span_support_eq_top_of_infiniteVariation hspan_inf)
    (G_zero_eq_zero_of_infiniteVariation hgen hsph hsupp_sub hspan_inf)
    hG_cont hG_0_norm hG_dir_lim

end MainReducibility

end Papers.arxiv_2407_21425
