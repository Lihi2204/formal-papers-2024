module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Padilla-Garza, Luke Peilen, Eric
   Thoma, "Emergence of a Poisson process in weakly interacting particle systems",
   arXiv:2405.02625, https://arxiv.org/abs/2405.02625. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_02625.FirstMarginal

/-!
# Particle Confinement Outside Compact Sets

Formalizes Section 2 and Section 6, Corollary 2.5 (`\label{eq:marginal}`, Part 2) of
Padilla-Garza, Peilen, and Thoma (`arXiv:2405.02625`):
- `Papers.«arxiv-2405.02625».integral_firstMarginalDensity_compl_le`: exponential decay of the
  first-marginal exterior probability `∫_{Kᶜ} ρ_N(x) dx` whenever
  `h^{μ_V}(x) + V(x)/2 - c_∞ ≥ δ > 0` outside `K`.
- `Papers.«arxiv-2405.02625».confinement_outside_compact`: stretched-exponential decay
  `((N + 1) : ℝ) * ∫_{Kᶜ} ρ_N(x) dx ≤ exp(-c N^γ)` under polynomial inverse-temperature scaling
  `c_0 N^γ ≤ N β_{N + 1}`.
-/

@[expose] public section

noncomputable section

open Bornology Filter InformationTheory MeasureTheory Metric Real Set Topology
open scoped BoundedContinuousFunction ENNReal Finset NNReal RealInnerProductSpace

namespace Papers.arxiv_2405_02625

section ConfinementCorollaries

variable {d : ℕ}

/-- **Corollary 2.5 (`\label{eq:marginal}`, Part 2a — exponential decay of single-particle
exterior probability)**: let `K ⊂ ℝ^d` be a compact set outside which the Euler–Lagrange functional
satisfies `h^{μ_V}(x) + V(x)/2 - c_∞ ≥ δ > 0`. When `N⁻¹ ≪ β_N ≪ N⁻¹/²`, the first-marginal
probability `∫_{Kᶜ} ρ_N(x) dx` decays exponentially in `N β_{N + 1}`. -/
theorem integral_firstMarginalDensity_compl_le
    {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀)
    (hent : boltzmannEntropy (equilibriumMeasure hg hV : Measure (Space d)) < ⊤)
    {β : ℕ → ℝ} (hβ_pos : ∀ N, 0 < β N)
    (hNβ_top : Tendsto (fun N : ℕ ↦ (N : ℝ) * β N) atTop atTop)
    (hNβ_half : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ) * β N) atTop (𝓝 0))
    {K : Set (Space d)} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ)
    (hEL_out : ∀ x ∈ Kᶜ,
      δ ≤ potentialField g (equilibriumMeasure hg hV : Measure (Space d)) x + V x / 2 -
        equilibriumConstant hg hV) :
    ∃ (C_conf c_conf : ℝ), 0 < C_conf ∧ 0 < c_conf ∧
      ∀ᶠ N : ℕ in atTop,
        (∫ x : Space d in Kᶜ, firstMarginalDensity g V N (β (N + 1)) x ∂volume) ≤
        C_conf * Real.exp (-c_conf * ((N : ℝ) * β (N + 1))) := by
  have hg0 : 0 < g 0 := hg.zero_pos
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  have hβ_zero : Tendsto (fun N : ℕ ↦ β (N + 1)) atTop (𝓝 0) := by
    have h_sqrt_inv : Tendsto (fun N : ℕ ↦ (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    have h_prod : Tendsto
        (fun N : ℕ ↦ (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹ *
          (Real.sqrt ((N + 1 : ℕ) : ℝ) * β (N + 1))) atTop (𝓝 0) := by
      simpa using h_sqrt_inv.mul (hNβ_half.comp (tendsto_add_atTop_nat 1))
    refine h_prod.congr fun N ↦ ?_
    have hne : Real.sqrt ((N + 1 : ℕ) : ℝ) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.succ_pos N))
    field_simp [hne]
  have hθ_top : Tendsto (fun N : ℕ ↦ (N : ℝ) * β (N + 1)) atTop atTop := by
    have hge : ∀ᶠ N : ℕ in atTop, (1 / 2 : ℝ) * (((N + 1 : ℕ) : ℝ) * β (N + 1)) ≤
        (N : ℝ) * β (N + 1) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have h1 : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
        have : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
        push_cast; linarith
      nlinarith [hβ_pos (N + 1)]
    exact tendsto_atTop_mono' atTop hge
      ((hNβ_top.comp (tendsto_add_atTop_nat 1)).const_mul_atTop (by norm_num))
  have hθ_half : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ) * β (N + 1)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hNβ_half.comp (tendsto_add_atTop_nat 1))
      (fun N ↦ by have := (hβ_pos (N + 1)).le; positivity) (fun N ↦ ?_)
    have hsq : Real.sqrt (N : ℝ) ≤ Real.sqrt ((N + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.le_succ N))
    exact mul_le_mul_of_nonneg_right hsq (hβ_pos (N + 1)).le
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hθ_top.eventually_ge_atTop (max (2 * α₀ + 1) 1))
  let θ_seq : ℕ → ℝ := fun r ↦ ((r + N₁ : ℕ) : ℝ) * β (r + N₁ + 1)
  have hθ_seq_ge : ∀ r, α₀ < θ_seq r := fun r ↦ by
    have := hN₁ (r + N₁) (Nat.le_add_left N₁ r)
    have := hV.alpha_pos
    linarith [le_max_left (2 * α₀ + 1) 1]
  have hθ_seq_top : Tendsto θ_seq atTop atTop := hθ_top.comp (tendsto_add_atTop_nat N₁)
  let θ_seq' : ℕ → ℝ := fun r ↦ ((r + N₁ + 1 : ℕ) : ℝ) * β (r + N₁ + 1)
  have hθ_seq'_ge : ∀ r, α₀ < θ_seq' r := fun r ↦ by
    have hle : θ_seq r ≤ θ_seq' r :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _))
        (hβ_pos (r + N₁ + 1)).le
    exact lt_of_lt_of_le (hθ_seq_ge r) hle
  have hθ_seq'_top : Tendsto θ_seq' atTop atTop :=
    tendsto_atTop_mono (fun r ↦ mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_succ _)) (hβ_pos (r + N₁ + 1)).le) hθ_seq_top
  have hpot_unif := tendsto_potentialField_thermal_uniform hg hV hent hθ_seq_ge hθ_seq_top
  have hL1_dens := tendsto_thermalDensity_L1 hg hV hent hθ_seq_ge hθ_seq_top
  have hL1_dens' := tendsto_thermalDensity_L1 hg hV hent hθ_seq'_ge hθ_seq'_top
  -- Compact support `U` of `μ_V` and positive-Lebesgue-measure Euler–Lagrange coincidence set `S`
  obtain ⟨R₀, hR₀_sub⟩ :=
    (isCompact_tsupport_equilibriumMeasure hg hV).isBounded.subset_closedBall 0
  let U : Set (Space d) := Metric.closedBall 0 (max R₀ 0)
  have hU_meas : MeasurableSet U := Metric.isClosed_closedBall.measurableSet
  have hU_comp : IsCompact U := isCompact_closedBall 0 (max R₀ 0)
  obtain ⟨M_V, hM_V⟩ := hV.bddAbove_compact U hU_comp
  have hM_V_nn : 0 ≤ M_V :=
    le_trans (hV.nonneg 0) (hM_V ⟨0, Metric.mem_closedBall_self (le_max_right _ _), rfl⟩)
  let S : Set (Space d) :=
    U ∩ {y : Space d |
      2 * potentialField g (equilibriumMeasure hg hV : Measure (Space d)) y + V y ≤
        2 * equilibriumConstant hg hV}
  have hS_meas : MeasurableSet S := by
    refine hU_meas.inter ?_
    have hcont : Continuous (fun y : Space d ↦
        potentialField g (equilibriumMeasure hg hV : Measure (Space d)) y) := by
      rw [continuous_iff_continuousAt]
      intro y
      refine Tendsto.congr (fun z ↦ (potentialField_def _ _ _).symm) ?_
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ g 0)
        (Eventually.of_forall fun _ ↦
          (hg.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (Eventually.of_forall fun _ ↦ ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hg.nonneg _)]; exact hg.le_zero _)
        (integrable_const _)
        (ae_of_all _ fun z ↦
          (hg.continuous.tendsto (y - z)).comp (tendsto_id.sub tendsto_const_nhds))
    exact ((measurable_const.mul hcont.measurable).add hV.lsc.measurable)
      measurableSet_Iic
  have hS_vol_pos : 0 < volume.real S := by
    have hsupp_U : (equilibriumMeasure hg hV : Measure (Space d)).support ⊆ U :=
      hR₀_sub.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
    have hcompl_zero : (equilibriumMeasure hg hV : Measure (Space d)) Uᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr hsupp_U)
        (equilibriumMeasure hg hV : Measure (Space d)).measure_compl_support
    have hU_one : (equilibriumMeasure hg hV : Measure (Space d)) U = 1 := by
      have htot := measure_add_measure_compl (μ := (equilibriumMeasure hg hV : Measure (Space d)))
        hU_meas
      rw [hcompl_zero, add_zero, measure_univ] at htot
      exact htot
    have hae_eq := equilibrium_euler_lagrange_ae_eq hg hV
    have hU_diff_S : (equilibriumMeasure hg hV : Measure (Space d)) (U \ S) = 0 := by
      refine measure_mono_null ?_ hae_eq
      intro y hy
      simp only [S, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, not_and, not_le] at hy
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
      have hgt := hy.2 hy.1
      linarith
    have hS_one : (equilibriumMeasure hg hV : Measure (Space d)) S = 1 := by
      have h_union : S ∪ (U \ S) = U := Set.union_sdiff_cancel Set.inter_subset_left
      have h_eq2 : (equilibriumMeasure hg hV : Measure (Space d)) U =
          (equilibriumMeasure hg hV : Measure (Space d)) S +
            (equilibriumMeasure hg hV : Measure (Space d)) (U \ S) := by
        rw [← measure_union disjoint_sdiff_self_right (hU_meas.diff hS_meas), h_union]
      rw [hU_one, hU_diff_S, add_zero] at h_eq2
      exact h_eq2.symm
    have hvol_ne : volume S ≠ 0 := by
      intro h0
      have hμ_ac : (equilibriumMeasure hg hV : Measure (Space d)) ≪ volume := by
        rw [equilibriumMeasure_eq_withDensity hg hV hent]
        exact withDensity_absolutelyContinuous _ _
      rw [hμ_ac h0] at hS_one
      exact zero_ne_one hS_one
    have hvol_lt : volume S < ⊤ :=
      lt_of_le_of_lt (measure_mono Set.inter_subset_left) hU_comp.measure_lt_top
    exact ENNReal.toReal_pos hvol_ne hvol_lt.ne
  let Z₀ : ℝ := ∫ x : Space d, Real.exp (-α₀ * V x) ∂volume
  have hZ₀_pos : 0 < Z₀ := by
    have hpos := refExpMeasure_univ_pos hV
    have hmeas : Measurable fun x : Space d ↦ Real.exp (-α₀ * V x) :=
      (measurable_const.mul hV.lsc.measurable).exp
    rw [refExpMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
        hmeas.aestronglyMeasurable] at hpos
    exact hpos
  let c_conf : ℝ := min (δ / 2) (4 * g 0)
  have hc_pos : 0 < c_conf := by positivity
  let C₀ : ℝ := Real.exp (α₀ * (2 * equilibriumConstant hg hV + δ / 2))
  have hC₀_pos : 0 < C₀ := Real.exp_pos _
  refine ⟨32 * Real.exp 1 * (Z₀ * (volume.real S)⁻¹ * C₀ + 1) * Real.exp (α₀ * δ),
    c_conf, by positivity, hc_pos, ?_⟩
  have hev_pot : ∀ᶠ N : ℕ in atTop,
      ∀ (hN1 : 1 ≤ N) (hθ : α₀ < (N : ℝ) * β (N + 1)) (x : Space d),
        |potentialField g
            (thermalEquilibriumMeasure hg
              (isAdmissiblePotential_tiltedPotential hV (Nat.succ_lt_succ hN1)) hθ :
              Measure (Space d)) x -
          potentialField g (equilibriumMeasure hg hV : Measure (Space d)) x| ≤ δ / 8 := by
    obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp hpot_unif (δ / 16) (by positivity)
    obtain ⟨R₂, hR₂⟩ := Metric.tendsto_atTop.mp hL1_dens (δ / (48 * g 0)) (by positivity)
    obtain ⟨R₃, hR₃⟩ := Metric.tendsto_atTop.mp hL1_dens' (δ / (48 * g 0)) (by positivity)
    have hev_tilt : ∀ᶠ N : ℕ in atTop,
        4 * Real.sqrt ((1 : ℝ) * β (N + 1) * g 0) ≤ δ / (48 * g 0) := by
      have ht : Tendsto (fun N : ℕ ↦ 4 * Real.sqrt ((1 : ℝ) * β (N + 1) * g 0))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun N : ℕ ↦ (1 : ℝ) * β (N + 1) * g 0) atTop (𝓝 0) := by
          simpa using (hβ_zero.const_mul 1).mul_const (g 0)
        simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp h1).const_mul 4
      exact ht.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < δ / (48 * g 0)))
    filter_upwards [eventually_ge_atTop (N₁ + max R₁ (max R₂ R₃)), hev_tilt] with
      N hN_base h_tilt hN1 hθ x
    have hN_R1 : R₁ ≤ N - N₁ := by omega
    have hN_R2 : R₂ ≤ N - N₁ := by omega
    have hN_R3 : R₃ ≤ N - N₁ := by omega
    have hr := hR₁ (N - N₁) hN_R1
    rw [Real.dist_eq, abs_lt] at hr
    have hsub : N - N₁ + N₁ = N := Nat.sub_add_cancel (by omega)
    have hθ_eq : θ_seq (N - N₁) = (N : ℝ) * β (N + 1) := by dsimp only [θ_seq]; rw [hsub]
    have hθ'_eq : θ_seq' (N - N₁) = ((N + 1 : ℕ) : ℝ) * β (N + 1) := by
      dsimp only [θ_seq']; rw [hsub]
    have hμ_eq : thermalEquilibriumMeasure hg hV hθ =
        thermalEquilibriumMeasure hg hV (hθ_seq_ge (N - N₁)) := by
      congr 1; exact hθ_eq.symm
    have hsup_le : sSup (Set.range fun y ↦
        |potentialField g
            (thermalEquilibriumMeasure hg hV (hθ_seq_ge (N - N₁)) : Measure (Space d)) y -
          potentialField g (equilibriumMeasure hg hV : Measure (Space d)) y|) ≤ δ / 16 := by
      linarith [hr.2]
    have h_bdd : BddAbove (Set.range fun y ↦
        |potentialField g
            (thermalEquilibriumMeasure hg hV (hθ_seq_ge (N - N₁)) : Measure (Space d)) y -
          potentialField g (equilibriumMeasure hg hV : Measure (Space d)) y|) := by
      refine ⟨2 * g 0, ?_⟩
      rintro _ ⟨y, rfl⟩
      have h1 : 0 ≤ potentialField g
          (thermalEquilibriumMeasure hg hV (hθ_seq_ge (N - N₁)) : Measure (Space d)) y :=
        integral_nonneg fun z ↦ hg.nonneg (y - z)
      have h2 : 0 ≤ potentialField g (equilibriumMeasure hg hV : Measure (Space d)) y :=
        integral_nonneg fun z ↦ hg.nonneg (y - z)
      have h3 : potentialField g
          (thermalEquilibriumMeasure hg hV (hθ_seq_ge (N - N₁)) : Measure (Space d)) y ≤ g 0 := by
        rw [potentialField_def]
        have hint : Integrable (fun z : Space d ↦ g (y - z))
            (thermalEquilibriumMeasure hg hV (hθ_seq_ge (N - N₁)) : Measure (Space d)) :=
          Integrable.of_bound
            (hg.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
            (g 0) (ae_of_all _ fun z ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (hg.nonneg _)]; exact hg.le_zero _)
        calc ∫ z : Space d, g (y - z)
              ∂(thermalEquilibriumMeasure hg hV (hθ_seq_ge (N - N₁)) : Measure (Space d))
            ≤ ∫ _ : Space d, g 0
              ∂(thermalEquilibriumMeasure hg hV (hθ_seq_ge (N - N₁)) : Measure (Space d)) :=
              integral_mono hint (integrable_const _) fun z ↦ hg.le_zero _
          _ = g 0 := by simp
      have h4 : potentialField g (equilibriumMeasure hg hV : Measure (Space d)) y ≤ g 0 := by
        rw [potentialField_def]
        have hint : Integrable (fun z : Space d ↦ g (y - z))
            (equilibriumMeasure hg hV : Measure (Space d)) :=
          Integrable.of_bound
            (hg.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
            (g 0) (ae_of_all _ fun z ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (hg.nonneg _)]; exact hg.le_zero _)
        calc ∫ z : Space d, g (y - z) ∂(equilibriumMeasure hg hV : Measure (Space d))
            ≤ ∫ _ : Space d, g 0 ∂(equilibriumMeasure hg hV : Measure (Space d)) :=
              integral_mono hint (integrable_const _) fun z ↦ hg.le_zero _
          _ = g 0 := by simp
      rw [abs_le]; constructor <;> linarith
    have h_term2 :
        |potentialField g (thermalEquilibriumMeasure hg hV hθ : Measure (Space d)) x -
          potentialField g (equilibriumMeasure hg hV : Measure (Space d)) x| ≤ δ / 16 := by
      rw [hμ_eq]
      exact (le_csSup h_bdd ⟨x, rfl⟩).trans hsup_le
    set V_tilde := tiltedPotential V (N + 1) 1
    have hV_tilde := isAdmissiblePotential_tiltedPotential hV (by omega : 1 < N + 1)
    have hθ_N1 : α₀ < ((N + 1 : ℕ) : ℝ) * β (N + 1) := by
      have h1 : (N : ℝ) * β (N + 1) ≤ ((N + 1 : ℕ) : ℝ) * β (N + 1) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ N)) (hβ_pos (N + 1)).le
      exact lt_of_lt_of_le hθ h1
    have h_l1 := thermalDensity_tilted_L1_sub_le hg hV (le_refl 1) (by omega : 1 < N + 1)
      (hβ_pos (N + 1)) (by simpa using hθ) hθ_N1
    have h_l1_N1 :
        (∫ y : Space d,
          |thermalDensity hg hV hθ_N1 y - equilibriumDensity hg hV y| ∂volume) ≤
        δ / (48 * g 0) := by
      have hr3 := hR₃ (N - N₁) hN_R3
      rw [Real.dist_eq, abs_lt] at hr3
      have hρ_eq' : thermalDensity hg hV hθ_N1 =
          thermalDensity hg hV (hθ_seq'_ge (N - N₁)) := by
        ext y; rw [thermalDensity_def, thermalDensity_def]; simp_rw [hθ'_eq]
      rw [hρ_eq']; linarith [hr3.2]
    have h_l1_N :
        (∫ y : Space d,
          |thermalDensity hg hV hθ y - equilibriumDensity hg hV y| ∂volume) ≤
        δ / (48 * g 0) := by
      have hr2 := hR₂ (N - N₁) hN_R2
      rw [Real.dist_eq, abs_lt] at hr2
      have hρ_eq : thermalDensity hg hV hθ =
          thermalDensity hg hV (hθ_seq_ge (N - N₁)) := by
        ext y; rw [thermalDensity_def, thermalDensity_def]; simp_rw [hθ_eq]
      rw [hρ_eq]; linarith [hr2.2]
    have h_l1_diff :
        (∫ y : Space d,
          |thermalDensity hg hV_tilde hθ y - thermalDensity hg hV hθ y| ∂volume) ≤
        δ / (16 * g 0) := by
      have h_int_3 : Integrable (fun y : Space d ↦
          |thermalDensity hg hV_tilde hθ y - thermalDensity hg hV hθ_N1 y| +
            (|thermalDensity hg hV hθ_N1 y - equilibriumDensity hg hV y| +
              |thermalDensity hg hV hθ y - equilibriumDensity hg hV y|)) volume :=
        (((integrable_thermalDensity hg hV_tilde hθ).sub
          (integrable_thermalDensity hg hV hθ_N1)).abs).add
          ((((integrable_thermalDensity hg hV hθ_N1).sub
            (integrable_equilibriumDensity hg hV)).abs).add
            (((integrable_thermalDensity hg hV hθ).sub
              (integrable_equilibriumDensity hg hV)).abs))
      calc (∫ y : Space d,
              |thermalDensity hg hV_tilde hθ y - thermalDensity hg hV hθ y| ∂volume)
          ≤ ∫ y : Space d,
              (|thermalDensity hg hV_tilde hθ y - thermalDensity hg hV hθ_N1 y| +
                (|thermalDensity hg hV hθ_N1 y - equilibriumDensity hg hV y| +
                  |thermalDensity hg hV hθ y - equilibriumDensity hg hV y|)) ∂volume := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) h_int_3
              (ae_of_all _ fun y ↦ ?_)
            have h1 := abs_sub_le (thermalDensity hg hV_tilde hθ y)
              (thermalDensity hg hV hθ_N1 y) (thermalDensity hg hV hθ y)
            have h2 := abs_sub_le (thermalDensity hg hV hθ_N1 y)
              (equilibriumDensity hg hV y) (thermalDensity hg hV hθ y)
            rw [abs_sub_comm (equilibriumDensity hg hV y) (thermalDensity hg hV hθ y)] at h2
            linarith
        _ = (∫ y : Space d,
              |thermalDensity hg hV_tilde hθ y - thermalDensity hg hV hθ_N1 y| ∂volume) +
            ((∫ y : Space d,
              |thermalDensity hg hV hθ_N1 y - equilibriumDensity hg hV y| ∂volume) +
              (∫ y : Space d,
                |thermalDensity hg hV hθ y - equilibriumDensity hg hV y| ∂volume)) := by
            have hi1 : Integrable (fun y : Space d ↦
                |thermalDensity hg hV_tilde hθ y - thermalDensity hg hV hθ_N1 y|) volume :=
              ((integrable_thermalDensity hg hV_tilde hθ).sub
                (integrable_thermalDensity hg hV hθ_N1)).abs
            have hi2 : Integrable (fun y : Space d ↦
                |thermalDensity hg hV hθ_N1 y - equilibriumDensity hg hV y|) volume :=
              ((integrable_thermalDensity hg hV hθ_N1).sub
                (integrable_equilibriumDensity hg hV)).abs
            have hi3 : Integrable (fun y : Space d ↦
                |thermalDensity hg hV hθ y - equilibriumDensity hg hV y|) volume :=
              ((integrable_thermalDensity hg hV hθ).sub
                (integrable_equilibriumDensity hg hV)).abs
            have hi23 : Integrable (fun y : Space d ↦
                |thermalDensity hg hV hθ_N1 y - equilibriumDensity hg hV y| +
                  |thermalDensity hg hV hθ y - equilibriumDensity hg hV y|) volume :=
              hi2.add hi3
            rw [integral_add hi1 hi23, integral_add hi2 hi3]
        _ ≤ δ / (48 * g 0) + (δ / (48 * g 0) + δ / (48 * g 0)) := by
            have h_l1' : (∫ y : Space d,
                |thermalDensity hg hV_tilde hθ y - thermalDensity hg hV hθ_N1 y| ∂volume) ≤
                δ / (48 * g 0) :=
              (h_l1.trans_eq (by norm_num)).trans h_tilt
            linarith
        _ = δ / (16 * g 0) := by ring
    have h_term1 :
        |potentialField g
            (thermalEquilibriumMeasure hg hV_tilde hθ : Measure (Space d)) x -
          potentialField g (thermalEquilibriumMeasure hg hV hθ : Measure (Space d)) x| ≤
        δ / 16 := by
      rw [potentialField_def, potentialField_def,
        thermalEquilibriumMeasure_eq_withDensity hg hV_tilde hθ,
        thermalEquilibriumMeasure_eq_withDensity hg hV hθ]
      let q1 : Space d → ℝ≥0 := fun y ↦
        ⟨thermalDensity hg hV_tilde hθ y, (thermalDensity_pos hg hV_tilde hθ y).le⟩
      let q2 : Space d → ℝ≥0 := fun y ↦
        ⟨thermalDensity hg hV hθ y, (thermalDensity_pos hg hV hθ y).le⟩
      have hq1_meas : Measurable q1 := (measurable_thermalDensity hg hV_tilde hθ).subtype_mk
      have hq2_meas : Measurable q2 := (measurable_thermalDensity hg hV hθ).subtype_mk
      have hwd1 : volume.withDensity (fun y ↦ ENNReal.ofReal (thermalDensity hg hV_tilde hθ y)) =
          volume.withDensity fun y ↦ (q1 y : ℝ≥0∞) := by
        congr 1 with y; exact ENNReal.ofReal_eq_coe_nnreal (q1 y).2
      have hwd2 : volume.withDensity (fun y ↦ ENNReal.ofReal (thermalDensity hg hV hθ y)) =
          volume.withDensity fun y ↦ (q2 y : ℝ≥0∞) := by
        congr 1 with y; exact ENNReal.ofReal_eq_coe_nnreal (q2 y).2
      have hg_meas : AEStronglyMeasurable (fun y : Space d ↦ g (x - y)) volume :=
        (hg.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      have hg_bdd : ∀ᵐ y : Space d ∂volume, ‖g (x - y)‖ ≤ g 0 :=
        ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hg.nonneg _)]; exact hg.le_zero _
      have hint1 : Integrable (fun y : Space d ↦ q1 y • g (x - y)) volume := by
        change Integrable (fun y : Space d ↦ thermalDensity hg hV_tilde hθ y * g (x - y)) volume
        exact ((integrable_thermalDensity hg hV_tilde hθ).bdd_mul hg_meas hg_bdd).congr
          (ae_of_all _ fun y ↦ mul_comm _ _)
      have hint2 : Integrable (fun y : Space d ↦ q2 y • g (x - y)) volume := by
        change Integrable (fun y : Space d ↦ thermalDensity hg hV hθ y * g (x - y)) volume
        exact ((integrable_thermalDensity hg hV hθ).bdd_mul hg_meas hg_bdd).congr
          (ae_of_all _ fun y ↦ mul_comm _ _)
      rw [hwd1, hwd2, integral_withDensity_eq_integral_smul hq1_meas,
        integral_withDensity_eq_integral_smul hq2_meas, ← integral_sub hint1 hint2]
      calc |∫ y : Space d, (q1 y • g (x - y) - q2 y • g (x - y)) ∂volume|
          ≤ ∫ y : Space d, |q1 y • g (x - y) - q2 y • g (x - y)| ∂volume :=
            abs_integral_le_integral_abs
        _ ≤ ∫ y : Space d,
              g 0 * |thermalDensity hg hV_tilde hθ y - thermalDensity hg hV hθ y| ∂volume := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
              (((integrable_thermalDensity hg hV_tilde hθ).sub
                (integrable_thermalDensity hg hV hθ)).abs.const_mul _)
              (ae_of_all _ fun y ↦ ?_)
            change |thermalDensity hg hV_tilde hθ y * g (x - y) -
                thermalDensity hg hV hθ y * g (x - y)| ≤
              g 0 * |thermalDensity hg hV_tilde hθ y - thermalDensity hg hV hθ y|
            rw [← sub_mul, abs_mul, abs_of_nonneg (hg.nonneg _), mul_comm]
            exact mul_le_mul_of_nonneg_right (hg.le_zero _) (abs_nonneg _)
        _ = g 0 * ∫ y : Space d,
              |thermalDensity hg hV_tilde hθ y - thermalDensity hg hV hθ y| ∂volume :=
            integral_const_mul _ _
        _ ≤ g 0 * (δ / (16 * g 0)) := mul_le_mul_of_nonneg_left h_l1_diff hg0.le
        _ = δ / 16 := by field_simp [hg0.ne']
    calc |potentialField g
            (thermalEquilibriumMeasure hg hV_tilde hθ : Measure (Space d)) x -
          potentialField g (equilibriumMeasure hg hV : Measure (Space d)) x|
        ≤ |potentialField g
              (thermalEquilibriumMeasure hg hV_tilde hθ : Measure (Space d)) x -
            potentialField g (thermalEquilibriumMeasure hg hV hθ : Measure (Space d)) x| +
          |potentialField g (thermalEquilibriumMeasure hg hV hθ : Measure (Space d)) x -
            potentialField g (equilibriumMeasure hg hV : Measure (Space d)) x| :=
          abs_sub_le _ _ _
      _ ≤ δ / 16 + δ / 16 := add_le_add h_term1 h_term2
      _ = δ / 8 := by ring
  have hev_MV : ∀ᶠ N : ℕ in atTop, (((N : ℝ))⁻¹) * M_V ≤ δ / 4 := by
    have ht : Tendsto (fun N : ℕ ↦ (((N : ℝ))⁻¹) * M_V) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const M_V
    exact ht.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < δ / 4))
  have hev_B : ∀ᶠ N : ℕ in atTop,
      4 * Real.sqrt 2 * Real.sqrt (N : ℝ) * β (N + 1) * g 0 ≤ 1 := by
    have ht : Tendsto (fun N : ℕ ↦ 4 * Real.sqrt 2 * Real.sqrt (N : ℝ) * β (N + 1) * g 0)
        atTop (𝓝 (0 : ℝ)) := by
      have hrew : (fun N : ℕ ↦ 4 * Real.sqrt 2 * Real.sqrt (N : ℝ) * β (N + 1) * g 0) =
          fun N : ℕ ↦ (4 * Real.sqrt 2 * g 0) * (Real.sqrt (N : ℝ) * β (N + 1)) := by ext N; ring
      rw [hrew]; simpa using hθ_half.const_mul (4 * Real.sqrt 2 * g 0)
    exact ht.eventually (Iic_mem_nhds zero_lt_one)
  have hev_ratio := partitionFunction_one_step_ratio_le hg hV hent hβ_pos hNβ_top hNβ_half
  filter_upwards [eventually_ge_atTop (max N₁ 1), hev_ratio, hev_pot, hev_MV, hev_B] with
    N hN_ge hratio_N hpot_bnd hMV_bnd hB_le1
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN_ge
  have hθ : α₀ < (N : ℝ) * β (N + 1) := by
    have := hN₁ N (le_trans (le_max_left _ _) hN_ge)
    have := hV.alpha_pos
    linarith [le_max_left (2 * α₀ + 1) 1]
  have hR_le16 := hratio_N hN1 hθ
  set V_tilde : Space d → ℝ := tiltedPotential V (N + 1) 1
  have hV_tilde : IsAdmissiblePotential V_tilde α₀ :=
    isAdmissiblePotential_tiltedPotential hV (by omega : 1 < N + 1)
  set θ : ℝ := (N : ℝ) * β (N + 1)
  have hθ_pos : 0 < θ := lt_trans hV.alpha_pos hθ
  set L_θ : ℝ := thermalNormalization hg hV_tilde hθ
  have hL_pos : 0 < L_θ := thermalNormalization_pos hg hV_tilde hθ
  set ρ_θ : Space d → ℝ := thermalDensity hg hV_tilde hθ
  set μ_θ : Measure (Space d) :=
    (thermalEquilibriumMeasure hg hV_tilde hθ : Measure (Space d))
  obtain ⟨M'', A'', hR_ratio_pos, hmarg_prop⟩ :=
    firstMarginalDensity_asymptotic hg hV hN1 (hβ_pos (N + 1)) hθ
  -- Lower bound on `L_θ` by restricting to the positive-measure coincidence set `S ⊆ U`
  have hL_inv : L_θ⁻¹ ≤ (volume.real S)⁻¹ *
      Real.exp (θ * (2 * equilibriumConstant hg hV + δ / 2)) := by
    have hpt_S : ∀ y ∈ S,
        Real.exp (-θ * (2 * equilibriumConstant hg hV + δ / 2)) ≤
        Real.exp (-θ * (2 * potentialField g μ_θ y + V_tilde y)) := by
      intro y hy
      refine Real.exp_le_exp.mpr ?_
      have hyU : y ∈ U := hy.1
      have hyEL : 2 * potentialField g (equilibriumMeasure hg hV : Measure (Space d)) y + V y ≤
          2 * equilibriumConstant hg hV := hy.2
      have hpot_hi : potentialField g μ_θ y ≤
          potentialField g (equilibriumMeasure hg hV : Measure (Space d)) y + δ / 8 := by
        have := (abs_le.mp (hpot_bnd hN1 hθ y)).2
        linarith
      have hV_diff : V_tilde y - V y ≤ δ / 4 := by
        have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hVy_le : V y ≤ M_V := hM_V ⟨y, hyU, rfl⟩
        have h_eq : V_tilde y - V y = (((N : ℝ))⁻¹) * V y := by
          dsimp only [V_tilde]
          rw [tiltedPotential_def]
          simp only [Nat.add_sub_cancel]
          push_cast
          field_simp [hN_ne]
          ring
        rw [h_eq]
        exact (mul_le_mul_of_nonneg_left hVy_le (by positivity)).trans hMV_bnd
      nlinarith [hθ_pos.le]
    have h_int_exp_pos : Integrable (fun y : Space d ↦
        Real.exp (-θ * (2 * potentialField g μ_θ y + V_tilde y))) volume := by
      have h_eq : (fun y : Space d ↦
          Real.exp (-θ * (2 * potentialField g μ_θ y + V_tilde y))) =
          fun y : Space d ↦ L_θ * ρ_θ y := by
        ext y; dsimp only [ρ_θ, L_θ]; rw [thermalDensity_def]
        rw [← mul_assoc, mul_inv_cancel₀ hL_pos.ne', one_mul]
      rw [h_eq]
      exact (integrable_thermalDensity hg hV_tilde hθ).const_mul _
    have hL_ge : (volume.real S) * Real.exp (-θ * (2 * equilibriumConstant hg hV + δ / 2)) ≤
        L_θ := by
      have h_set : (∫ _ in S, Real.exp (-θ * (2 * equilibriumConstant hg hV + δ / 2)) ∂volume) ≤
          ∫ y in S, Real.exp (-θ * (2 * potentialField g μ_θ y + V_tilde y)) ∂volume :=
        setIntegral_mono_on (integrableOn_const (hs :=
            (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hU_comp.measure_lt_top).ne))
          h_int_exp_pos.integrableOn hS_meas hpt_S
      rw [setIntegral_const, smul_eq_mul] at h_set
      calc (volume.real S) * Real.exp (-θ * (2 * equilibriumConstant hg hV + δ / 2))
          ≤ ∫ y in S, Real.exp (-θ * (2 * potentialField g μ_θ y + V_tilde y)) ∂volume := h_set
        _ ≤ ∫ y : Space d, Real.exp (-θ * (2 * potentialField g μ_θ y + V_tilde y)) ∂volume :=
            setIntegral_le_integral h_int_exp_pos (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
        _ = L_θ := rfl
    calc L_θ⁻¹ ≤ ((volume.real S) *
            Real.exp (-θ * (2 * equilibriumConstant hg hV + δ / 2)))⁻¹ :=
          inv_anti₀ (mul_pos hS_vol_pos (Real.exp_pos _)) hL_ge
      _ = (volume.real S)⁻¹ * Real.exp (θ * (2 * equilibriumConstant hg hV + δ / 2)) := by
          rw [mul_inv, ← Real.exp_neg, neg_mul, neg_neg]
  -- Pointwise bound on `ρ_θ(x)` for `x ∈ Kᶜ`:
  -- `ρ_θ(x) ≤ (volume.real S)⁻¹ * C₀ * exp(-(θ - α₀) * δ) * exp(-α₀ * V x)`
  have hρθ_out : ∀ x ∈ Kᶜ,
      ρ_θ x ≤ (volume.real S)⁻¹ * C₀ * Real.exp (-(θ - α₀) * δ) * Real.exp (-α₀ * V x) := by
    intro x hx
    dsimp only [ρ_θ, C₀]
    rw [thermalDensity_def]
    have hL_eq : thermalNormalization hg hV_tilde hθ = L_θ := rfl
    rw [hL_eq]
    have hpot_diff := hpot_bnd hN1 hθ x
    have hpot_lo : potentialField g (equilibriumMeasure hg hV : Measure (Space d)) x - δ / 8 ≤
        potentialField g μ_θ x := by linarith [(abs_le.mp hpot_diff).1]
    have hEL_x := hEL_out x hx
    have hV_ge : V x ≤ V_tilde x := by
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
      dsimp only [V_tilde]
      rw [tiltedPotential_def]
      simp only [Nat.add_sub_cancel]
      have h_le1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) / (N : ℝ) := by
        rw [le_div_iff₀ hN_pos]
        push_cast; linarith
      exact le_mul_of_one_le_left (hV.nonneg x) h_le1
    have h_exc :
        δ ≤ 2 * potentialField g μ_θ x + V_tilde x - (2 * equilibriumConstant hg hV + δ / 2) := by
      linarith
    have hpot_nn : 0 ≤ potentialField g μ_θ x := integral_nonneg fun y ↦ hg.nonneg (x - y)
    have hVtilde_nn : 0 ≤ V_tilde x := hV_tilde.nonneg x
    calc L_θ⁻¹ * Real.exp (-θ * (2 * potentialField g μ_θ x + V_tilde x))
        ≤ ((volume.real S)⁻¹ * Real.exp (θ * (2 * equilibriumConstant hg hV + δ / 2))) *
            Real.exp (-θ * (2 * potentialField g μ_θ x + V_tilde x)) :=
          mul_le_mul_of_nonneg_right hL_inv (Real.exp_pos _).le
      _ = (volume.real S)⁻¹ * Real.exp (-θ * (2 * potentialField g μ_θ x + V_tilde x -
            (2 * equilibriumConstant hg hV + δ / 2))) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ (volume.real S)⁻¹ * Real.exp (α₀ * (2 * equilibriumConstant hg hV + δ / 2) +
            (-(θ - α₀) * δ + -α₀ * V_tilde x)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (inv_nonneg.mpr hS_vol_pos.le)
          have ha_pos : 0 < α₀ := hV.alpha_pos
          nlinarith
      _ = (volume.real S)⁻¹ * Real.exp (α₀ * (2 * equilibriumConstant hg hV + δ / 2)) *
            Real.exp (-(θ - α₀) * δ) * Real.exp (-α₀ * V_tilde x) := by
          rw [Real.exp_add, Real.exp_add]; ring
      _ ≤ (volume.real S)⁻¹ * Real.exp (α₀ * (2 * equilibriumConstant hg hV + δ / 2)) *
            Real.exp (-(θ - α₀) * δ) * Real.exp (-α₀ * V x) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          nlinarith [hV.alpha_pos]
  -- Pointwise bound on `firstMarginalDensity g V N (β (N + 1)) x` for `x ∈ Kᶜ`
  have hmarg_out : ∀ x ∈ Kᶜ,
      firstMarginalDensity g V N (β (N + 1)) x ≤
      16 * Real.exp 1 * ((volume.real S)⁻¹ * C₀) * Real.exp (α₀ * δ) *
          Real.exp (-c_conf * θ) * Real.exp (-α₀ * V x) +
        32 * Real.exp 1 * Real.exp (-c_conf * θ) * ρ_θ x := by
    intro x hx
    obtain ⟨hMx_pos, hmarg_x, hMx_log_up, _, hAx_bnd⟩ := hmarg_prop x
    have hMx_le : M'' x ≤ 16 * Real.exp 1 := by
      have hlog_le : Real.log (M'' x) ≤ Real.log 16 + 1 := by
        have hR_log : Real.log ((partitionFunction g V_tilde N (β (N + 1)) /
            partitionFunction g V (N + 1) (β (N + 1))) * L_θ) ≤ Real.log 16 :=
          Real.log_le_log hR_ratio_pos hR_le16
        linarith
      calc M'' x = Real.exp (Real.log (M'' x)) := (Real.exp_log hMx_pos).symm
        _ ≤ Real.exp (Real.log 16 + 1) := Real.exp_le_exp.mpr hlog_le
        _ = 16 * Real.exp 1 := by rw [Real.exp_add, Real.exp_log (by norm_num)]
    have hAx_le : A'' x ≤ 32 * Real.exp 1 * Real.exp (-c_conf * θ) * ρ_θ x := by
      have h1 := (abs_le.mp hAx_bnd).2
      have hB_exp : 1 + Real.exp (4 * Real.sqrt 2 * Real.sqrt (N : ℝ) * β (N + 1) * g 0) ≤
          2 * Real.exp 1 := by
        have : Real.exp (4 * Real.sqrt 2 * Real.sqrt (N : ℝ) * β (N + 1) * g 0) ≤ Real.exp 1 :=
          Real.exp_le_exp.mpr hB_le1
        have : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
        linarith
      have h_c_le : -5 * θ * g 0 ≤ -c_conf * θ := by
        have hc1 : c_conf ≤ 4 * g 0 := min_le_right _ _
        nlinarith [hg.zero_pos]
      have h_exp_c : Real.exp (-(5 * (N : ℝ) * β (N + 1) * g 0)) ≤ Real.exp (-c_conf * θ) :=
        Real.exp_le_exp.mpr (by dsimp only [θ]; linarith)
      have hρθ_nn : 0 ≤ ρ_θ x := (thermalDensity_pos hg hV_tilde hθ x).le
      calc A'' x ≤ ((partitionFunction g V_tilde N (β (N + 1)) /
              partitionFunction g V (N + 1) (β (N + 1))) * L_θ) *
            Real.exp (-(5 * (N : ℝ) * β (N + 1) * g 0)) *
            (1 + Real.exp (4 * Real.sqrt 2 * Real.sqrt (N : ℝ) * β (N + 1) * g 0)) * ρ_θ x := h1
        _ ≤ 16 * Real.exp (-c_conf * θ) * (2 * Real.exp 1) * ρ_θ x := by
            have hstep1 : ((partitionFunction g V_tilde N (β (N + 1)) /
                partitionFunction g V (N + 1) (β (N + 1))) * L_θ) *
                Real.exp (-(5 * (N : ℝ) * β (N + 1) * g 0)) ≤ 16 * Real.exp (-c_conf * θ) :=
              mul_le_mul hR_le16 h_exp_c (Real.exp_pos _).le (by norm_num)
            have hstep2 : ((partitionFunction g V_tilde N (β (N + 1)) /
                partitionFunction g V (N + 1) (β (N + 1))) * L_θ) *
                Real.exp (-(5 * (N : ℝ) * β (N + 1) * g 0)) *
                (1 + Real.exp (4 * Real.sqrt 2 * Real.sqrt (N : ℝ) * β (N + 1) * g 0)) ≤
                16 * Real.exp (-c_conf * θ) * (2 * Real.exp 1) :=
              mul_le_mul hstep1 hB_exp (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right hstep2 hρθ_nn
        _ = 32 * Real.exp 1 * Real.exp (-c_conf * θ) * ρ_θ x := by ring
    have h_c_le2 : -(θ - α₀) * δ ≤ α₀ * δ - c_conf * θ := by
      have hc2 : c_conf ≤ δ / 2 := min_le_left _ _
      nlinarith
    have hρθ_step : M'' x * ρ_θ x ≤
        16 * Real.exp 1 * ((volume.real S)⁻¹ * C₀) * Real.exp (α₀ * δ) *
          Real.exp (-c_conf * θ) * Real.exp (-α₀ * V x) := by
      have hC₀_pos : 0 < (volume.real S)⁻¹ * C₀ := by positivity
      calc M'' x * ρ_θ x ≤
            (16 * Real.exp 1) *
              (((volume.real S)⁻¹ * C₀) * Real.exp (-(θ - α₀) * δ) * Real.exp (-α₀ * V x)) :=
          mul_le_mul hMx_le (hρθ_out x hx) (thermalDensity_pos hg hV_tilde hθ x).le (by positivity)
        _ ≤ (16 * Real.exp 1) *
              (((volume.real S)⁻¹ * C₀) * Real.exp (α₀ * δ - c_conf * θ) *
                Real.exp (-α₀ * V x)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h_c_le2) hC₀_pos.le)
              (Real.exp_pos _).le)
            (by positivity)
        _ = 16 * Real.exp 1 * ((volume.real S)⁻¹ * C₀) * Real.exp (α₀ * δ) *
              Real.exp (-c_conf * θ) * Real.exp (-α₀ * V x) := by
            rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
            calc 16 * Real.exp 1 * (((volume.real S)⁻¹ * C₀) *
                  (Real.exp (α₀ * δ) * Real.exp (-(c_conf * θ))) * Real.exp (-α₀ * V x))
                = 16 * Real.exp 1 * ((volume.real S)⁻¹ * C₀) * Real.exp (α₀ * δ) *
                    Real.exp (-(c_conf * θ)) * Real.exp (-α₀ * V x) := by ring
              _ = 16 * Real.exp 1 * ((volume.real S)⁻¹ * C₀) * Real.exp (α₀ * δ) *
                    Real.exp (-c_conf * θ) * Real.exp (-α₀ * V x) := by
                  have h_neg : -(c_conf * θ) = -c_conf * θ := by ring
                  rw [h_neg]
    linarith
  -- Integrate over `Kᶜ`
  have h_int_V : (∫ x in Kᶜ, Real.exp (-α₀ * V x) ∂volume) ≤ Z₀ :=
    setIntegral_le_integral hV.exp_integrable (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
  have h_int_ρ : (∫ x in Kᶜ, ρ_θ x ∂volume) ≤ 1 := by
    calc (∫ x in Kᶜ, ρ_θ x ∂volume) ≤ ∫ x : Space d, ρ_θ x ∂volume :=
          setIntegral_le_integral (integrable_thermalDensity hg hV_tilde hθ)
            (ae_of_all _ fun x ↦ (thermalDensity_pos hg hV_tilde hθ x).le)
      _ = 1 := integral_thermalDensity hg hV_tilde hθ
  have h_lhs_int : IntegrableOn (fun x : Space d ↦ firstMarginalDensity g V N (β (N + 1)) x)
      Kᶜ volume := by
    have h_rhs_int : IntegrableOn (fun x : Space d ↦
        16 * Real.exp 1 * ((volume.real S)⁻¹ * C₀) * Real.exp (α₀ * δ) *
            Real.exp (-c_conf * θ) * Real.exp (-α₀ * V x) +
          32 * Real.exp 1 * Real.exp (-c_conf * θ) * ρ_θ x) Kᶜ volume :=
      ((hV.exp_integrable.integrableOn).const_mul _).add
        ((integrable_thermalDensity hg hV_tilde hθ).integrableOn.const_mul _)
    refine h_rhs_int.mono' ?_ (ae_restrict_of_forall_mem hK_meas.compl fun x hx ↦ ?_)
    · rw [funext (firstMarginalDensity_def g V N (β (N + 1)))]
      have hθ_N1 : α₀ ≤ ((N + 1 : ℕ) : ℝ) * β (N + 1) := by
        have h1 : (N : ℝ) * β (N + 1) ≤ ((N + 1 : ℕ) : ℝ) * β (N + 1) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ N)) (hβ_pos (N + 1)).le
        exact hθ.le.trans h1
      have hjoint : Measurable (fun p : Space d × (Fin N → Space d) ↦
          Real.exp (-(β (N + 1)) * hamiltonian g V (Fin.cons p.1 p.2))) := by
        refine Measurable.exp
          (measurable_const.mul ((measurable_hamiltonian hg hV (N + 1)).comp ?_))
        rw [measurable_pi_iff]
        intro i; refine Fin.cases ?_ ?_ i
        · exact measurable_fst
        · intro j; exact (measurable_pi_apply j).comp measurable_snd
      exact (measurable_const.mul (StronglyMeasurable.integral_prod_right'
        hjoint.stronglyMeasurable).measurable).aestronglyMeasurable
    · have hnn : 0 ≤ firstMarginalDensity g V N (β (N + 1)) x := by
        rw [firstMarginalDensity_def]
        have hθ_N1 : α₀ ≤ ((N + 1 : ℕ) : ℝ) * β (N + 1) := by
          have h1 : (N : ℝ) * β (N + 1) ≤ ((N + 1 : ℕ) : ℝ) * β (N + 1) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ N)) (hβ_pos (N + 1)).le
          exact hθ.le.trans h1
        exact mul_nonneg (inv_nonneg.mpr (partitionFunction_pos hg hV (hβ_pos (N + 1)) hθ_N1).le)
          (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact hmarg_out x hx
  have h_rhs_int : IntegrableOn (fun x : Space d ↦
      16 * Real.exp 1 * ((volume.real S)⁻¹ * C₀) * Real.exp (α₀ * δ) *
          Real.exp (-c_conf * θ) * Real.exp (-α₀ * V x) +
        32 * Real.exp 1 * Real.exp (-c_conf * θ) * ρ_θ x) Kᶜ volume :=
    ((hV.exp_integrable.integrableOn).const_mul _).add
      ((integrable_thermalDensity hg hV_tilde hθ).integrableOn.const_mul _)
  have hmono := setIntegral_mono_on h_lhs_int h_rhs_int hK_meas.compl hmarg_out
  rw [integral_add ((hV.exp_integrable.integrableOn).const_mul _)
      ((integrable_thermalDensity hg hV_tilde hθ).integrableOn.const_mul _),
    integral_const_mul, integral_const_mul] at hmono
  have hpre1_nn : 0 ≤ 16 * Real.exp 1 * ((volume.real S)⁻¹ * C₀) * Real.exp (α₀ * δ) *
      Real.exp (-c_conf * θ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le)
      (mul_nonneg (inv_nonneg.mpr hS_vol_pos.le) hC₀_pos.le)) (Real.exp_pos _).le)
      (Real.exp_pos _).le
  have hpre2_nn : 0 ≤ 32 * Real.exp 1 * Real.exp (-c_conf * θ) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) (Real.exp_pos _).le
  have h1_le : (16 * Real.exp 1 * ((volume.real S)⁻¹ * C₀) * Real.exp (α₀ * δ) *
      Real.exp (-c_conf * θ)) * ∫ x in Kᶜ, Real.exp (-α₀ * V x) ∂volume ≤
      (16 * Real.exp 1 * ((volume.real S)⁻¹ * C₀) * Real.exp (α₀ * δ) *
        Real.exp (-c_conf * θ)) * Z₀ :=
    mul_le_mul_of_nonneg_left h_int_V hpre1_nn
  have h2_le : (32 * Real.exp 1 * Real.exp (-c_conf * θ)) * ∫ x in Kᶜ, ρ_θ x ∂volume ≤
      (32 * Real.exp 1 * Real.exp (-c_conf * θ)) * 1 :=
    mul_le_mul_of_nonneg_left h_int_ρ hpre2_nn
  have h_exp_ge1 : 1 ≤ Real.exp (α₀ * δ) :=
    Real.one_le_exp (mul_nonneg hV.alpha_pos.le hδ.le)
  have h_term1_le :
      (16 * Real.exp 1 * ((volume.real S)⁻¹ * C₀) * Real.exp (α₀ * δ) *
        Real.exp (-c_conf * θ)) * Z₀ ≤
      (32 * Real.exp 1 * ((volume.real S)⁻¹ * C₀) * Real.exp (α₀ * δ) *
        Real.exp (-c_conf * θ)) * Z₀ := by
    have hnn : 0 ≤ Real.exp 1 * ((volume.real S)⁻¹ * C₀) * Real.exp (α₀ * δ) *
        Real.exp (-c_conf * θ) * Z₀ :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (inv_nonneg.mpr hS_vol_pos.le) hC₀_pos.le)) (Real.exp_pos _).le)
        (Real.exp_pos _).le) hZ₀_pos.le
    calc (16 * Real.exp 1 * ((volume.real S)⁻¹ * C₀) * Real.exp (α₀ * δ) *
            Real.exp (-c_conf * θ)) * Z₀
        = 16 * (Real.exp 1 * ((volume.real S)⁻¹ * C₀) * Real.exp (α₀ * δ) *
            Real.exp (-c_conf * θ) * Z₀) := by ring
      _ ≤ 32 * (Real.exp 1 * ((volume.real S)⁻¹ * C₀) * Real.exp (α₀ * δ) *
            Real.exp (-c_conf * θ) * Z₀) :=
          mul_le_mul_of_nonneg_right (by norm_num) hnn
      _ = (32 * Real.exp 1 * ((volume.real S)⁻¹ * C₀) * Real.exp (α₀ * δ) *
            Real.exp (-c_conf * θ)) * Z₀ := by ring
  have h_term2_le :
      (32 * Real.exp 1 * Real.exp (-c_conf * θ)) * 1 ≤
      (32 * Real.exp 1 * Real.exp (α₀ * δ) * Real.exp (-c_conf * θ)) * 1 := by
    calc (32 * Real.exp 1 * Real.exp (-c_conf * θ)) * 1
        = (32 * Real.exp 1 * Real.exp (-c_conf * θ)) * 1 := rfl
      _ ≤ (32 * Real.exp 1 * Real.exp (-c_conf * θ)) * Real.exp (α₀ * δ) :=
          mul_le_mul_of_nonneg_left h_exp_ge1 hpre2_nn
      _ = (32 * Real.exp 1 * Real.exp (α₀ * δ) * Real.exp (-c_conf * θ)) * 1 := by ring
  have h_alg :
      (32 * Real.exp 1 * ((volume.real S)⁻¹ * C₀) * Real.exp (α₀ * δ) *
          Real.exp (-c_conf * θ)) * Z₀ +
        (32 * Real.exp 1 * Real.exp (α₀ * δ) * Real.exp (-c_conf * θ)) * 1 =
      (32 * Real.exp 1 * (Z₀ * (volume.real S)⁻¹ * C₀ + 1) * Real.exp (α₀ * δ)) *
        Real.exp (-c_conf * θ) := by
    ring
  linarith

/-- **Corollary 2.5 (`\label{eq:marginal}`, Part 2b — stretched-exponential confinement of the
expected exterior particle count)**: when in addition `c_0 N^γ ≤ N β_{N + 1}` for some
`c_0, γ > 0` (such as `β_N = N^{-s}` with `s ∈ (1/2, 1)` and `γ = 1 - s`), the expected number of
particles outside `K`, `((N + 1) : ℝ) * ∫_{Kᶜ} ρ_N(x) dx`, is bounded by `exp(-c N^γ)` for all
sufficiently large `N`. -/
theorem confinement_outside_compact
    {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀)
    (hent : boltzmannEntropy (equilibriumMeasure hg hV : Measure (Space d)) < ⊤)
    {β : ℕ → ℝ} (hβ_pos : ∀ N, 0 < β N)
    (hNβ_top : Tendsto (fun N : ℕ ↦ (N : ℝ) * β N) atTop atTop)
    (hNβ_half : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ) * β N) atTop (𝓝 0))
    {c₀ γ : ℝ} (hc₀ : 0 < c₀) (hγ : 0 < γ)
    (hNβ_poly : ∀ᶠ N : ℕ in atTop, c₀ * (N : ℝ) ^ γ ≤ (N : ℝ) * β (N + 1))
    {K : Set (Space d)} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ)
    (hEL_out : ∀ x ∈ Kᶜ,
      δ ≤ potentialField g (equilibriumMeasure hg hV : Measure (Space d)) x + V x / 2 -
        equilibriumConstant hg hV) :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ N : ℕ in atTop,
        ((N + 1 : ℕ) : ℝ) *
          ∫ x : Space d in Kᶜ, firstMarginalDensity g V N (β (N + 1)) x ∂volume ≤
        Real.exp (-c * (N : ℝ) ^ γ) := by
  obtain ⟨C_conf, c_conf, hC_pos, hc_pos, hev_int⟩ :=
    integral_firstMarginalDensity_compl_le hg hV hent hβ_pos hNβ_top hNβ_half hK hδ hEL_out
  let c : ℝ := (c_conf * c₀) / 2
  have hc : 0 < c := by positivity
  refine ⟨c, hc, ?_⟩
  have h_log_tend : Tendsto (fun N : ℕ ↦ Real.log (C_conf * ((N + 1 : ℕ) : ℝ)) / (N : ℝ) ^ γ)
      atTop (𝓝 0) := by
    obtain ⟨M₀, hM₀⟩ := exists_nat_ge C_conf⁻¹
    have h_small : ∀ᶠ N : ℕ in atTop,
        0 ≤ Real.log (C_conf * ((N + 1 : ℕ) : ℝ)) / (N : ℝ) ^ γ ∧
        Real.log (C_conf * ((N + 1 : ℕ) : ℝ)) / (N : ℝ) ^ γ ≤
          ((2 * C_conf) ^ (γ / 2) / (γ / 2)) * (N : ℝ) ^ (-(γ / 2)) := by
      filter_upwards [eventually_ge_atTop (max M₀ 1)] with N hN
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (le_trans (le_max_right _ _) hN)
      have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have harg_pos : 0 < C_conf * ((N + 1 : ℕ) : ℝ) := mul_pos hC_pos hN1_pos
      have hpow_pos : 0 < (N : ℝ) ^ γ := Real.rpow_pos_of_pos (by linarith) γ
      have harg_ge1 : 1 ≤ C_conf * ((N + 1 : ℕ) : ℝ) := by
        have hM_le : C_conf⁻¹ ≤ (N : ℝ) :=
          hM₀.trans (Nat.cast_le.mpr (le_trans (le_max_left _ _) hN))
        have hN_le : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
        calc (1 : ℝ) = C_conf * C_conf⁻¹ := (mul_inv_cancel₀ hC_pos.ne').symm
          _ ≤ C_conf * (N : ℝ) := mul_le_mul_of_nonneg_left hM_le hC_pos.le
          _ ≤ C_conf * ((N + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hN_le hC_pos.le
      have hlog_rpow : Real.log (C_conf * ((N + 1 : ℕ) : ℝ)) ≤
          (C_conf * ((N + 1 : ℕ) : ℝ)) ^ (γ / 2) / (γ / 2) := by
        have h1 : Real.log ((C_conf * ((N + 1 : ℕ) : ℝ)) ^ (γ / 2)) ≤
            (C_conf * ((N + 1 : ℕ) : ℝ)) ^ (γ / 2) - 1 :=
          Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos harg_pos _)
        rw [Real.log_rpow harg_pos] at h1
        rw [le_div_iff₀ (by positivity)]
        linarith
      have harg_le_2N : C_conf * ((N + 1 : ℕ) : ℝ) ≤ (2 * C_conf) * (N : ℝ) := by
        have hN2 : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by push_cast; linarith
        calc C_conf * ((N + 1 : ℕ) : ℝ) ≤ C_conf * (2 * (N : ℝ)) :=
              mul_le_mul_of_nonneg_left hN2 hC_pos.le
          _ = (2 * C_conf) * (N : ℝ) := by ring
      have hrpow_le : (C_conf * ((N + 1 : ℕ) : ℝ)) ^ (γ / 2) ≤
          (2 * C_conf) ^ (γ / 2) * (N : ℝ) ^ (γ / 2) := by
        calc (C_conf * ((N + 1 : ℕ) : ℝ)) ^ (γ / 2)
            ≤ ((2 * C_conf) * (N : ℝ)) ^ (γ / 2) :=
              Real.rpow_le_rpow harg_pos.le harg_le_2N (by positivity)
          _ = (2 * C_conf) ^ (γ / 2) * (N : ℝ) ^ (γ / 2) :=
              Real.mul_rpow (by positivity) (by linarith)
      refine ⟨div_nonneg (Real.log_nonneg harg_ge1) hpow_pos.le, ?_⟩
      calc Real.log (C_conf * ((N + 1 : ℕ) : ℝ)) / (N : ℝ) ^ γ
          ≤ ((C_conf * ((N + 1 : ℕ) : ℝ)) ^ (γ / 2) / (γ / 2)) / (N : ℝ) ^ γ :=
            div_le_div_of_nonneg_right hlog_rpow hpow_pos.le
        _ ≤ (((2 * C_conf) ^ (γ / 2) * (N : ℝ) ^ (γ / 2)) / (γ / 2)) / (N : ℝ) ^ γ :=
            div_le_div_of_nonneg_right
              (div_le_div_of_nonneg_right hrpow_le (by positivity)) hpow_pos.le
        _ = ((2 * C_conf) ^ (γ / 2) / (γ / 2)) * ((N : ℝ) ^ (γ / 2) * ((N : ℝ) ^ γ)⁻¹) := by
            ring
        _ = ((2 * C_conf) ^ (γ / 2) / (γ / 2)) * (N : ℝ) ^ (-(γ / 2)) := by
            congr 1
            rw [← Real.rpow_neg (by linarith), ← Real.rpow_add (by linarith)]
            congr 1; ring
    have hupper_tend : Tendsto
        (fun N : ℕ ↦ ((2 * C_conf) ^ (γ / 2) / (γ / 2)) * (N : ℝ) ^ (-(γ / 2))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by positivity : 0 < γ / 2)).comp
        tendsto_natCast_atTop_atTop).const_mul ((2 * C_conf) ^ (γ / 2) / (γ / 2))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tend
      (h_small.mono fun _ h ↦ h.1) (h_small.mono fun _ h ↦ h.2)
  have hev_log := h_log_tend.eventually (gt_mem_nhds hc)
  filter_upwards [hev_int, hNβ_poly, hev_log, eventually_ge_atTop 1] with N hint hpoly hlog hN1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hpow_pos : 0 < (N : ℝ) ^ γ := Real.rpow_pos_of_pos hN_pos γ
  have hlog_le : Real.log (C_conf * ((N + 1 : ℕ) : ℝ)) ≤ c * (N : ℝ) ^ γ :=
    (div_lt_iff₀ hpow_pos).mp hlog |>.le
  have hpref : ((N + 1 : ℕ) : ℝ) * C_conf ≤ Real.exp (c * (N : ℝ) ^ γ) := by
    calc ((N + 1 : ℕ) : ℝ) * C_conf = C_conf * ((N + 1 : ℕ) : ℝ) := by ring
      _ = Real.exp (Real.log (C_conf * ((N + 1 : ℕ) : ℝ))) :=
          (Real.exp_log (mul_pos hC_pos hN1_pos)).symm
      _ ≤ Real.exp (c * (N : ℝ) ^ γ) := Real.exp_le_exp.mpr hlog_le
  have hexp_decay : Real.exp (-c_conf * ((N : ℝ) * β (N + 1))) ≤
      Real.exp (-2 * c * (N : ℝ) ^ γ) := by
    refine Real.exp_le_exp.mpr ?_
    dsimp only [c]
    nlinarith
  calc ((N + 1 : ℕ) : ℝ) *
        ∫ x : Space d in Kᶜ, firstMarginalDensity g V N (β (N + 1)) x ∂volume
      ≤ ((N + 1 : ℕ) : ℝ) * (C_conf * Real.exp (-c_conf * ((N : ℝ) * β (N + 1)))) :=
        mul_le_mul_of_nonneg_left hint hN1_pos.le
    _ = (((N + 1 : ℕ) : ℝ) * C_conf) * Real.exp (-c_conf * ((N : ℝ) * β (N + 1))) := by ring
    _ ≤ Real.exp (c * (N : ℝ) ^ γ) * Real.exp (-2 * c * (N : ℝ) ^ γ) :=
        mul_le_mul hpref hexp_decay (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp (-c * (N : ℝ) ^ γ) := by
        rw [← Real.exp_add]; congr 1; ring

end ConfinementCorollaries

end Papers.arxiv_2405_02625
