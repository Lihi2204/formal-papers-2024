module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Padilla-Garza, Luke Peilen, Eric
   Thoma, "Emergence of a Poisson process in weakly interacting particle systems",
   arXiv:2405.02625, https://arxiv.org/abs/2405.02625. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_02625.ThermalConvergence

import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# L^1 and L^∞ Zero-Temperature Convergence of Thermal Equilibrium Densities

Formalizes Section 3, Lemma 3.6 (`\label{lem:convergence}`, `\label{eq:convent}`) of
Padilla-Garza, Peilen, and Thoma (`arXiv:2405.02625`):
- `Papers.«arxiv-2405.02625».tendsto_thermalDensity_L1`: `L^1(ℝ^d)` convergence of `μ_{θ_n}` to
  `μ_V` via Pinsker's inequality against exponentially tilted approximations `μ_V^ε`.
- `Papers.«arxiv-2405.02625».tendsto_potentialField_thermal_uniform`: uniform (`L^∞`) convergence
  of `h^{μ_{θ_n}}` to `h^{μ_V}`.
-/

@[expose] public section

noncomputable section

open Bornology Filter InformationTheory MeasureTheory Metric Real Set Topology
open scoped BoundedContinuousFunction ENNReal Finset NNReal RealInnerProductSpace

namespace Papers.arxiv_2405_02625

section DensityConvergence

variable {d : ℕ}

private noncomputable def prodProbSeq (μ : ProbabilityMeasure (Space d)) :
    ProbabilityMeasure (Space d × Space d) :=
  ⟨(μ : Measure (Space d)).prod (μ : Measure (Space d)), inferInstance⟩

private lemma tendsto_prodProbSeq {μs : ℕ → ProbabilityMeasure (Space d)}
    {μ : ProbabilityMeasure (Space d)} (h : Tendsto μs atTop (𝓝 μ)) :
    Tendsto (fun n ↦ prodProbSeq (μs n)) atTop (𝓝 (prodProbSeq μ)) := by
  have hchar1 : ∀ u : Space d,
      Tendsto (fun n ↦ charFun (μs n : Measure (Space d)) u) atTop
        (𝓝 (charFun (μ : Measure (Space d)) u)) := by
    intro u
    let phi : Space d →ᵇ ℂ :=
      ⟨⟨fun x ↦ Complex.exp (⟪x, u⟫ * Complex.I), by fun_prop⟩,
        ⟨2, fun x y ↦ by
          have hx : ‖Complex.exp (⟪x, u⟫ * Complex.I)‖ = 1 := by simp [mul_comm]
          have hy : ‖Complex.exp (⟪y, u⟫ * Complex.I)‖ = 1 := by simp [mul_comm]
          calc dist (Complex.exp (⟪x, u⟫ * Complex.I)) (Complex.exp (⟪y, u⟫ * Complex.I))
              ≤ ‖Complex.exp (⟪x, u⟫ * Complex.I)‖ + ‖Complex.exp (⟪y, u⟫ * Complex.I)‖ :=
                dist_le_norm_add_norm _ _
            _ = 2 := by linarith⟩⟩
    simpa [charFun_apply, phi] using
      (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp h phi
  have hlp : Tendsto (fun n ↦ (prodProbSeq (μs n)).map (WithLp.toLp 2)) atTop
      (𝓝 ((prodProbSeq μ).map (WithLp.toLp 2))) := by
    refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦ ?_
    change Tendsto
      (fun n ↦ charFun (((μs n : Measure (Space d)).prod (μs n)).map (WithLp.toLp 2)) t)
      atTop (𝓝 (charFun (((μ : Measure (Space d)).prod μ).map (WithLp.toLp 2)) t))
    simp only [charFun_prod]
    exact (hchar1 (WithLp.ofLp t).1).mul (hchar1 (WithLp.ofLp t).2)
  have hcont_ofLp : Continuous (WithLp.ofLp : WithLp 2 (Space d × Space d) → Space d × Space d) :=
    by fun_prop
  have hcont_toLp : Continuous (WithLp.toLp 2 : Space d × Space d → WithLp 2 (Space d × Space d)) :=
    by fun_prop
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlp hcont_ofLp
  have hid : ∀ ν : ProbabilityMeasure (Space d),
      ((prodProbSeq ν).map (WithLp.toLp 2)).map WithLp.ofLp = prodProbSeq ν := by
    intro ν
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map hcont_ofLp.measurable hcont_toLp.measurable]
    have hcomp : (WithLp.ofLp ∘ WithLp.toLp 2 : Space d × Space d → Space d × Space d) = id :=
      rfl
    rw [hcomp, Measure.map_id]
  simpa only [hid] using hmap

private lemma tendsto_interactionEnergy_seq {g : Space d → ℝ} (hg : IsWeaklyInteracting g)
    {μs : ℕ → ProbabilityMeasure (Space d)} {μ : ProbabilityMeasure (Space d)}
    (h : Tendsto μs atTop (𝓝 μ)) :
    Tendsto (fun n ↦ interactionEnergy g (μs n)) atTop (𝓝 (interactionEnergy g μ)) := by
  let G : Space d × Space d →ᵇ ℝ :=
    ⟨⟨fun p ↦ g (p.1 - p.2), hg.continuous.comp (continuous_fst.sub continuous_snd)⟩,
      ⟨2 * g 0, fun p q ↦ by
        have hp0 : 0 ≤ g (p.1 - p.2) := hg.nonneg _
        have hq0 : 0 ≤ g (q.1 - q.2) := hg.nonneg _
        have hp1 : g (p.1 - p.2) ≤ g 0 := hg.le_zero _
        have hq1 : g (q.1 - q.2) ≤ g 0 := hg.le_zero _
        rw [Real.dist_eq, abs_sub_le_iff]
        constructor <;> linarith⟩⟩
  simpa [interactionEnergy_def, prodProbSeq, G] using
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      (tendsto_prodProbSeq h)) G

/-- **Lemma 3.6, Step 2b (`L^1` convergence of densities).**
Assume `g` is weakly interacting, `V` is admissible, and `ent[μ_V] < ∞`. Then along any
sequence `θ_n → ∞` (`α₀ < θ_n`), `∫ |μ_{θ_n}(x) - μ_V(x)| dx → 0`. -/
theorem tendsto_thermalDensity_L1 {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀)
    (hent : boltzmannEntropy (equilibriumMeasure hg hV : Measure (Space d)) < ⊤)
    {θ : ℕ → ℝ} (hθ : ∀ n, α₀ < θ n) (hθ_top : Tendsto θ atTop atTop) :
    Tendsto (fun n ↦
        ∫ x : Space d, |thermalDensity hg hV (hθ n) x - equilibriumDensity hg hV x| ∂volume)
      atTop (𝓝 0) := by
  set μV := equilibriumMeasure hg hV
  have hVμV := integrable_potential_equilibriumMeasure hg hV
  set π₀ : Measure (Space d) := refExpMeasure V α₀
  have _ : IsFiniteMeasure π₀ := isFiniteMeasure_refExpMeasure hV
  let μs : ℕ → ProbabilityMeasure (Space d) := fun n ↦ thermalEquilibriumMeasure hg hV (hθ n)
  have hweak := tendsto_thermalEquilibriumMeasure hg hV hent hθ hθ_top
  have hent_tend := tendsto_boltzmannEntropy_thermal hg hV hent hθ hθ_top
  set ρV : Space d → ℝ := equilibriumDensity hg hV
  have hρV_meas : Measurable ρV := measurable_equilibriumDensity hg hV
  have hρV_nn : ∀ x, 0 ≤ ρV x := equilibriumDensity_nonneg hg hV
  have hρV_int : Integrable ρV volume := integrable_equilibriumDensity hg hV
  have hρV_prob : ∫ x : Space d, ρV x ∂volume = 1 := integral_equilibriumDensity hg hV hent
  have hμV_dens : (μV : Measure (Space d)) = volume.withDensity fun x ↦ ENNReal.ofReal (ρV x) :=
    equilibriumMeasure_eq_withDensity hg hV hent
  have hρV_log : Integrable (fun x : Space d ↦ ρV x * Real.log (ρV x)) volume :=
    ((boltzmannEntropy_lt_top_iff _).mp hent).2
  have hV_ρV_int : Integrable (fun x : Space d ↦ V x * ρV x) volume := by
    have h1 := hVμV
    rw [hμV_dens, integrable_withDensity_iff hρV_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h1
    refine h1.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hρV_nn x)]
  have h_approx : ∀ δ : ℝ, 0 < δ → ∃ (u : Space d → ℝ),
      Continuous u ∧ HasCompactSupport u ∧ (∀ x, 0 ≤ u x) ∧
      Integrable u volume ∧ ∫ x : Space d, |ρV x - u x| ∂volume ≤ δ := by
    intro δ hδ
    obtain ⟨u₀, hu₀_cs, hu₀_close, hu₀_cont, hu₀_int⟩ :=
      hρV_int.exists_hasCompactSupport_integral_sub_le (half_pos hδ)
    refine ⟨fun x ↦ max (u₀ x) 0, hu₀_cont.max continuous_const, ?_, fun x ↦ le_max_right _ _,
      hu₀_int.sup (integrable_zero _ _ _), ?_⟩
    · refine hu₀_cs.mono fun x hx ↦ ?_
      simp only [Function.mem_support, ne_eq] at hx ⊢
      intro h0
      apply hx
      simp [h0]
    · refine (integral_mono ((hρV_int.sub (hu₀_int.sup (integrable_zero _ _ _))).abs)
        (hρV_int.sub hu₀_int).abs fun x ↦ ?_).trans
        (hu₀_close.trans (half_le_self hδ.le))
      dsimp only [Pi.sub_apply, Pi.sup_apply, Pi.zero_apply]
      by_cases hx : 0 ≤ u₀ x
      · simp [max_eq_left hx]
      · push Not at hx
        rw [max_eq_right hx.le, sub_zero, abs_of_nonneg (hρV_nn x),
          abs_of_nonneg (by linarith [hρV_nn x])]
        linarith
  have hent_n_lt : ∀ n, boltzmannEntropy (μs n : Measure (Space d)) < ⊤ := by
    intro n
    have hle := boltzmannEntropy_thermalEquilibriumMeasure_le hg hV (hθ n) hent
    rw [lt_top_iff_ne_top]
    intro htop
    rw [htop, boltzmannEntropy_eq_integral_of_lt_top hent] at hle
    exact not_le_of_gt (EReal.coe_lt_top _) hle
  have hV_tend : Tendsto (fun n ↦ ∫ x : Space d, V x ∂(μs n : Measure (Space d))) atTop
      (𝓝 (∫ x : Space d, V x ∂(μV : Measure (Space d)))) := by
    have hinter_tend := tendsto_interactionEnergy_seq hg hweak
    have hEV_lower : ∀ n, meanFieldEnergy g V (μV : Measure (Space d)) ≤
        meanFieldEnergy g V (μs n : Measure (Space d)) := fun n ↦
      isMin_meanFieldEnergy_equilibriumMeasure hg hV
        (thermalEquilibriumMeasure_integrable_potential hg hV (hθ n))
    set entV : ℝ := ∫ x : Space d, ((μV : Measure (Space d)).rnDeriv volume x).toReal *
      Real.log ((μV : Measure (Space d)).rnDeriv volume x).toReal
    set C_ent : ℝ := 3 * (max entV 0 + α₀ * (meanFieldEnergy g V (μV : Measure (Space d)) +
      α₀⁻¹ * max entV 0) + ((π₀ Set.univ).toReal + 1))
    have hEV_upper : ∀ᶠ n in atTop, meanFieldEnergy g V (μs n : Measure (Space d)) ≤
        meanFieldEnergy g V (μV : Measure (Space d)) + (θ n)⁻¹ * C_ent := by
      filter_upwards [hθ_top.eventually_ge_atTop (2 * α₀)] with n h2α
      have hθpos : 0 < θ n := lt_trans hV.alpha_pos (hθ n)
      have hmin := thermalEquilibriumMeasure_isMin hg hV (hθ n) μV hVμV
      rw [thermalEnergy_def, thermalEnergy_def] at hmin
      rw [boltzmannEntropy_eq_integral_of_lt_top (hent_n_lt n),
        boltzmannEntropy_eq_integral_of_lt_top hent,
        ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hmin
      set ent_n : ℝ := ∫ x : Space d, ((μs n : Measure (Space d)).rnDeriv volume x).toReal *
        Real.log ((μs n : Measure (Space d)).rnDeriv volume x).toReal
      change meanFieldEnergy g V (μs n : Measure (Space d)) + (θ n)⁻¹ * ent_n ≤
        meanFieldEnergy g V (μV : Measure (Space d)) + (θ n)⁻¹ * entV at hmin
      have hkl_nn : 0 ≤ (klDiv (μs n : Measure (Space d)) π₀).toReal := ENNReal.toReal_nonneg
      have hkl_eq := thermalEnergy_eq_klDiv (g := g) hV (hθ n).le (μs n)
        (thermalEquilibriumMeasure_integrable_potential hg hV (hθ n))
      have hkl_ne : klDiv (μs n : Measure (Space d)) π₀ ≠ ⊤ :=
        (klDiv_refExpMeasure_ne_top_iff hV (μs n)
          (thermalEquilibriumMeasure_integrable_potential hg hV (hθ n))).mpr (hent_n_lt n).ne
      rw [thermalEnergy_def, boltzmannEntropy_eq_integral_of_lt_top (hent_n_lt n), ← EReal.coe_mul,
        ← EReal.coe_add] at hkl_eq
      rw [← ENNReal.ofReal_toReal hkl_ne, EReal.coe_ennreal_ofReal,
        max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_mul, ← EReal.coe_add,
        EReal.coe_eq_coe_iff] at hkl_eq
      change meanFieldEnergy g V (μs n : Measure (Space d)) + (θ n)⁻¹ * ent_n = _ at hkl_eq
      have hVle : ∫ x, V x ∂(μs n : Measure (Space d)) ≤
          meanFieldEnergy g V (μs n : Measure (Space d)) := by
        rw [meanFieldEnergy_def]
        linarith [interactionEnergy_nonneg hg (μs n : Measure (Space d))]
      have hinv_le : (θ n)⁻¹ ≤ α₀⁻¹ := inv_anti₀ hV.alpha_pos (hθ n).le
      have hhalf : (θ n)⁻¹ * α₀ ≤ 1 / 2 := by rw [inv_mul_le_iff₀ hθpos]; linarith
      have hpi_nn : 0 ≤ (π₀ Set.univ).toReal := ENNReal.toReal_nonneg
      have hEV_nn : 0 ≤ meanFieldEnergy g V (μs n : Measure (Space d)) := by
        rw [meanFieldEnergy_def]
        linarith [interactionEnergy_nonneg hg (μs n : Measure (Space d)),
          integral_nonneg (μ := (μs n : Measure (Space d))) (f := V) hV.nonneg]
      have hent_lo : -(α₀ * meanFieldEnergy g V (μs n : Measure (Space d)) +
          ((π₀ Set.univ).toReal + 1)) ≤ ent_n := by
        have hmul := congrArg (fun z : ℝ ↦ θ n * z) hkl_eq
        have hθne : θ n ≠ 0 := hθpos.ne'
        field_simp [hθne] at hmul
        rw [meanFieldEnergy_def] at hmul ⊢
        have hinter_nn := interactionEnergy_nonneg hg (μs n : Measure (Space d))
        have hV_nn := integral_nonneg (μ := (μs n : Measure (Space d))) (f := V) hV.nonneg
        nlinarith [hV.alpha_pos]
      have hdiff_le : entV - ent_n ≤
          max entV 0 + α₀ * meanFieldEnergy g V (μs n : Measure (Space d)) +
            ((π₀ Set.univ).toReal + 1) := by
        linarith [le_max_left entV 0]
      have h1 : (θ n)⁻¹ * (entV - ent_n) ≤
          (θ n)⁻¹ * max entV 0 + ((θ n)⁻¹ * α₀) * meanFieldEnergy g V (μs n : Measure (Space d)) +
            (θ n)⁻¹ * ((π₀ Set.univ).toReal + 1) := by
        have hm := mul_le_mul_of_nonneg_left hdiff_le (inv_nonneg.mpr hθpos.le)
        linarith
      have h2 : (θ n)⁻¹ * max entV 0 ≤ α₀⁻¹ * max entV 0 :=
        mul_le_mul_of_nonneg_right hinv_le (le_max_right entV 0)
      have h3 : ((θ n)⁻¹ * α₀) * meanFieldEnergy g V (μs n : Measure (Space d)) ≤
          (1 / 2) * meanFieldEnergy g V (μs n : Measure (Space d)) :=
        mul_le_mul_of_nonneg_right hhalf hEV_nn
      have h4 : (θ n)⁻¹ * ((π₀ Set.univ).toReal + 1) ≤ α₀⁻¹ * ((π₀ Set.univ).toReal + 1) :=
        mul_le_mul_of_nonneg_right hinv_le (by linarith)
      have hEV_coarse : meanFieldEnergy g V (μs n : Measure (Space d)) ≤
          2 * (meanFieldEnergy g V (μV : Measure (Space d)) + α₀⁻¹ * max entV 0 +
            α₀⁻¹ * ((π₀ Set.univ).toReal + 1)) := by
        linarith
      have hsub_ent : entV - ent_n ≤ C_ent := by
        dsimp only [C_ent]
        have hEV_muV_nn : 0 ≤ meanFieldEnergy g V (μV : Measure (Space d)) := by
          rw [meanFieldEnergy_def]
          linarith [interactionEnergy_nonneg hg (μV : Measure (Space d)),
            integral_nonneg (μ := (μV : Measure (Space d))) (f := V) hV.nonneg]
        have h0 : 0 ≤ α₀ * (meanFieldEnergy g V (μV : Measure (Space d)) + α₀⁻¹ * max entV 0) :=
          mul_nonneg hV.alpha_pos.le (add_nonneg hEV_muV_nn
            (mul_nonneg (inv_nonneg.mpr hV.alpha_pos.le) (le_max_right entV 0)))
        have h5 : α₀ * meanFieldEnergy g V (μs n : Measure (Space d)) ≤
            2 * (α₀ * (meanFieldEnergy g V (μV : Measure (Space d)) + α₀⁻¹ * max entV 0) +
              ((π₀ Set.univ).toReal + 1)) := by
          have ha := mul_le_mul_of_nonneg_left hEV_coarse hV.alpha_pos.le
          have hcancel : α₀ * α₀⁻¹ = 1 := mul_inv_cancel₀ hV.alpha_pos.ne'
          calc α₀ * meanFieldEnergy g V (μs n : Measure (Space d))
              ≤ α₀ * (2 * (meanFieldEnergy g V (μV : Measure (Space d)) + α₀⁻¹ * max entV 0 +
                  α₀⁻¹ * ((π₀ Set.univ).toReal + 1))) := ha
            _ = 2 * (α₀ * (meanFieldEnergy g V (μV : Measure (Space d)) + α₀⁻¹ * max entV 0) +
                  (α₀ * α₀⁻¹) * ((π₀ Set.univ).toReal + 1)) := by ring
            _ = 2 * (α₀ * (meanFieldEnergy g V (μV : Measure (Space d)) + α₀⁻¹ * max entV 0) +
                  ((π₀ Set.univ).toReal + 1)) := by rw [hcancel, one_mul]
        linarith [le_max_right entV 0]
      have hmul_sub : (θ n)⁻¹ * (entV - ent_n) ≤ (θ n)⁻¹ * C_ent :=
        mul_le_mul_of_nonneg_left hsub_ent (inv_nonneg.mpr hθpos.le)
      linarith
    have hEV_tend : Tendsto (fun n ↦ meanFieldEnergy g V (μs n : Measure (Space d))) atTop
        (𝓝 (meanFieldEnergy g V (μV : Measure (Space d)))) := by
      have h_ub_tend : Tendsto (fun n ↦ meanFieldEnergy g V (μV : Measure (Space d)) +
          (θ n)⁻¹ * C_ent) atTop (𝓝 (meanFieldEnergy g V (μV : Measure (Space d)))) := by
        simpa using tendsto_const_nhds.add ((tendsto_inv_atTop_zero.comp hθ_top).mul_const C_ent)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_ub_tend
        (Eventually.of_forall hEV_lower) hEV_upper
    have hrew : (fun n ↦ ∫ x : Space d, V x ∂(μs n : Measure (Space d))) =
        fun n ↦ meanFieldEnergy g V (μs n : Measure (Space d)) -
          interactionEnergy g (μs n : Measure (Space d)) := by
      ext n; rw [meanFieldEnergy_def]; ring
    rw [hrew, show ∫ x : Space d, V x ∂(μV : Measure (Space d)) =
      meanFieldEnergy g V (μV : Measure (Space d)) - interactionEnergy g (μV : Measure (Space d))
      from by rw [meanFieldEnergy_def]; ring]
    exact hEV_tend.sub hinter_tend
  -- Tilt approximation via `p_{δ,M}(x) = (u(x) + δ) exp(-α₀ V(x)) / Z`,
  -- so that `log p_{δ,M} + α₀ V` is bounded continuous!
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  have h_tilt_vanish : ∀ η : ℝ, 0 < η → ∃ (u : Space d → ℝ) (δ_val Z_δ : ℝ),
      Continuous u ∧ (∀ x, 0 ≤ u x) ∧ (∃ B : ℝ, ∀ x, u x ≤ B) ∧
      0 < δ_val ∧ 0 < Z_δ ∧
      (∫ x : Space d, (u x + δ_val) * Real.exp (-α₀ * V x) ∂volume = Z_δ) ∧
      let p_δ : Space d → ℝ := fun x ↦ (u x + δ_val) * Real.exp (-α₀ * V x) / Z_δ
      Integrable p_δ volume ∧ (∫ x : Space d, p_δ x ∂volume = 1) ∧
      (∫ x : Space d, |ρV x - p_δ x| ∂volume) +
        4 * Real.sqrt (2 * (klDiv (μV : Measure (Space d))
          (volume.withDensity fun x ↦ ENNReal.ofReal (p_δ x))).toReal) < η := by
    intro η hη
    let rV : Space d → ℝ := fun x ↦ Real.exp (α₀ * V x) * ρV x
    have hrV_nn : ∀ x, 0 ≤ rV x := fun x ↦ mul_nonneg (Real.exp_pos _).le (hρV_nn x)
    have hrV_int : Integrable rV π₀ := by
      dsimp only [π₀]
      rw [refExpMeasure_def, integrable_withDensity_iff
        ((hV.lsc.measurable.const_mul (-α₀)).exp.ennreal_ofReal)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine hρV_int.congr (ae_of_all _ fun x ↦ ?_)
      dsimp only [rV]
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm (Real.exp (α₀ * V x) * ρV x),
        ← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
    have hrV_log_int : Integrable (fun x : Space d ↦ rV x * Real.log (rV x)) π₀ := by
      dsimp only [π₀]
      rw [refExpMeasure_def, integrable_withDensity_iff
        ((hV.lsc.measurable.const_mul (-α₀)).exp.ennreal_ofReal)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      have hrew : (fun x : Space d ↦
          (rV x * Real.log (rV x)) * (ENNReal.ofReal (Real.exp (-α₀ * V x))).toReal) =
          fun x : Space d ↦ ρV x * Real.log (ρV x) + α₀ * (V x * ρV x) := by
        ext x
        rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm]
        dsimp only [rV]
        have hexp : Real.exp (-α₀ * V x) * Real.exp (α₀ * V x) = 1 := by
          rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
        rcases eq_or_lt_of_le (hρV_nn x) with h0 | hpos
        · simp [← h0]
        · rw [Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp]
          calc Real.exp (-α₀ * V x) * (Real.exp (α₀ * V x) * ρV x * (α₀ * V x + Real.log (ρV x)))
              = (Real.exp (-α₀ * V x) * Real.exp (α₀ * V x)) *
                  (ρV x * Real.log (ρV x) + α₀ * (V x * ρV x)) := by ring
            _ = ρV x * Real.log (ρV x) + α₀ * (V x * ρV x) := by rw [hexp, one_mul]
      rw [hrew]
      exact hρV_log.add (hV_ρV_int.const_mul α₀)
    let M_seq : ℕ → ℝ := fun m ↦ Real.exp (m + 1 : ℝ)
    let δ_seq : ℕ → ℝ := fun m ↦ Real.exp (-(m + 1 : ℝ))
    have hex_seq : ∀ m : ℕ, ∃ (u : Space d → ℝ),
        Continuous u ∧ (∀ x, 0 ≤ u x) ∧ (∀ x, u x ≤ M_seq m) ∧
        ∫ x : Space d, |min (rV x) (M_seq m) - u x| ∂π₀ ≤ Real.exp (-3 * (m + 1 : ℝ)) := by
      intro m
      let q : Space d → ℝ := fun x ↦ min (rV x) (M_seq m)
      have hq_int : Integrable q π₀ := by
        refine Integrable.mono' (integrable_const (M_seq m)) ?_ ?_
        · exact (((hV.lsc.measurable.const_mul α₀).exp.mul hρV_meas).min
            measurable_const).aestronglyMeasurable
        · filter_upwards with x
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hrV_nn x) (Real.exp_pos _).le)]
          exact min_le_right _ _
      obtain ⟨u₀, _, hu₀_close, hu₀_cont, hu₀_int⟩ :=
        hq_int.exists_hasCompactSupport_integral_sub_le (Real.exp_pos (-3 * (m + 1 : ℝ)))
      refine ⟨fun x ↦ max 0 (min (u₀ x) (M_seq m)),
        continuous_const.max (hu₀_cont.min continuous_const),
        fun _ ↦ le_max_left _ _,
        fun x ↦ max_le (Real.exp_pos _).le (min_le_right _ _), ?_⟩
      refine (integral_mono
        ((hq_int.sub ((integrable_const 0).sup (hu₀_int.inf (integrable_const _)))).abs)
        (hq_int.sub hu₀_int).abs fun x ↦ ?_).trans hu₀_close
      dsimp only [q]
      have hq_lo : 0 ≤ min (rV x) (M_seq m) := le_min (hrV_nn x) (Real.exp_pos _).le
      have hq_hi : min (rV x) (M_seq m) ≤ M_seq m := min_le_right _ _
      set c : ℝ := max 0 (min (u₀ x) (M_seq m))
      change |min (rV x) (M_seq m) - c| ≤ |min (rV x) (M_seq m) - u₀ x|
      have hc_lo : 0 ≤ c := le_max_left _ _
      have hc_hi : c ≤ M_seq m := max_le (Real.exp_pos _).le (min_le_right _ _)
      rw [abs_le]
      constructor
      · by_cases h1 : u₀ x ≤ 0
        · have hc0 : c = 0 := max_eq_left (min_le_of_left_le h1)
          linarith [abs_nonneg (min (rV x) (M_seq m) - u₀ x)]
        · push Not at h1
          have hc_min : c = min (u₀ x) (M_seq m) :=
            max_eq_right (le_min h1.le (Real.exp_pos _).le)
          by_cases h2 : u₀ x ≤ M_seq m
          · have hcu : c = u₀ x := hc_min.trans (min_eq_left h2)
            linarith [neg_abs_le (min (rV x) (M_seq m) - u₀ x)]
          · push Not at h2
            have hcm : c = M_seq m := hc_min.trans (min_eq_right h2.le)
            linarith [neg_abs_le (min (rV x) (M_seq m) - u₀ x)]
      · by_cases h1 : u₀ x ≤ 0
        · have hc0 : c = 0 := max_eq_left (min_le_of_left_le h1)
          linarith [le_abs_self (min (rV x) (M_seq m) - u₀ x)]
        · push Not at h1
          have hc_min : c = min (u₀ x) (M_seq m) :=
            max_eq_right (le_min h1.le (Real.exp_pos _).le)
          by_cases h2 : u₀ x ≤ M_seq m
          · have hcu : c = u₀ x := hc_min.trans (min_eq_left h2)
            linarith [le_abs_self (min (rV x) (M_seq m) - u₀ x)]
          · push Not at h2
            have hcm : c = M_seq m := hc_min.trans (min_eq_right h2.le)
            linarith [abs_nonneg (min (rV x) (M_seq m) - u₀ x)]
    choose u_seq hu_cont hu_nn hu_le hu_close using hex_seq
    let Z_seq : ℕ → ℝ := fun m ↦ ∫ x : Space d, (u_seq m x + δ_seq m) * Real.exp (-α₀ * V x) ∂volume
    have hZ_eq : ∀ m, Z_seq m = ∫ x : Space d, (u_seq m x + δ_seq m) ∂π₀ := by
      intro m
      dsimp only [Z_seq, π₀]
      symm
      have hcoe : (fun x : Space d ↦ ENNReal.ofReal (Real.exp (-α₀ * V x))) =
          fun x : Space d ↦ (((Real.exp (-α₀ * V x)).toNNReal : ℝ≥0) : ℝ≥0∞) :=
        funext fun _ ↦ (ENNReal.coe_toNNReal ENNReal.ofReal_ne_top).symm
      rw [refExpMeasure_def, hcoe, integral_withDensity_eq_integral_smul
        ((hV.lsc.measurable.const_mul (-α₀)).exp.real_toNNReal)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [NNReal.smul_def, Real.coe_toNNReal _ (Real.exp_pos _).le, smul_eq_mul, mul_comm]
    have hZ_pos : ∀ m, 0 < Z_seq m := by
      intro m
      rw [hZ_eq m]
      have hint_m : Integrable (fun x : Space d ↦ u_seq m x + δ_seq m) π₀ :=
        Integrable.of_bound (((hu_cont m).measurable.add measurable_const).aestronglyMeasurable)
          (M_seq m + δ_seq m) (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (hu_nn m x) (Real.exp_pos _).le)]
            linarith [hu_le m x])
      have hle := integral_mono (integrable_const (δ_seq m)) hint_m
        (fun x ↦ le_add_of_nonneg_left (hu_nn m x))
      rw [integral_const, smul_eq_mul, mul_comm] at hle
      exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) (refExpMeasure_univ_pos hV)) hle
    have hM_top : Tendsto M_seq atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hδ_zero : Tendsto δ_seq atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hL1_pi : Tendsto (fun m ↦ ∫ x : Space d, |rV x - (u_seq m x + δ_seq m)| ∂π₀)
        atTop (𝓝 0) := by
      have htrunc : Tendsto (fun m ↦ ∫ x : Space d, |rV x - min (rV x) (M_seq m)| ∂π₀)
          atTop (𝓝 0) := by
        have hdom := tendsto_integral_of_dominated_convergence rV
          (F := fun m x ↦ |rV x - min (rV x) (M_seq m)|) (f := fun _ ↦ (0 : ℝ))
          (fun m ↦ (hrV_int.sub (hrV_int.inf (integrable_const _))).abs.aestronglyMeasurable)
          hrV_int (fun m ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
        · simpa using hdom
        · rw [Real.norm_eq_abs, abs_abs, abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
          linarith [le_min (hrV_nn x) (Real.exp_pos ((m : ℝ) + 1)).le]
        · have hev : ∀ᶠ m in atTop, |rV x - min (rV x) (M_seq m)| = 0 := by
            filter_upwards [hM_top.eventually_ge_atTop (rV x)] with m hm
            simp [min_eq_left hm]
          exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
      have htail : Tendsto (fun m : ℕ ↦
          Real.exp (-(3 * ((m : ℝ) + 1))) + δ_seq m * (π₀ Set.univ).toReal) atTop (𝓝 0) := by
        have h1 : Tendsto (fun m : ℕ ↦ Real.exp (-(3 * ((m : ℝ) + 1)))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
            (Filter.Tendsto.const_mul_atTop (by norm_num)
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
        simpa using h1.add (hδ_zero.mul_const ((π₀ Set.univ).toReal))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using htrunc.add htail)
        (fun m ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun m ↦ ?_)
      have hint_m : Integrable (fun x : Space d ↦ u_seq m x + δ_seq m) π₀ :=
        Integrable.of_bound (((hu_cont m).measurable.add measurable_const).aestronglyMeasurable)
          (M_seq m + δ_seq m) (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (hu_nn m x) (Real.exp_pos _).le)]
            linarith [hu_le m x])
      have hpt : ∀ x, |rV x - (u_seq m x + δ_seq m)| ≤
          |rV x - min (rV x) (M_seq m)| + |min (rV x) (M_seq m) - u_seq m x| + δ_seq m := by
        intro x
        calc |rV x - (u_seq m x + δ_seq m)|
            = |(rV x - min (rV x) (M_seq m)) + (min (rV x) (M_seq m) - u_seq m x) +
                (-δ_seq m)| := by ring_nf
          _ ≤ |(rV x - min (rV x) (M_seq m)) + (min (rV x) (M_seq m) - u_seq m x)| +
                |-δ_seq m| := abs_add_le _ _
          _ ≤ |rV x - min (rV x) (M_seq m)| + |min (rV x) (M_seq m) - u_seq m x| +
                δ_seq m := by
              rw [abs_neg, abs_of_pos (Real.exp_pos _)]
              gcongr
              exact abs_add_le _ _
      have hint_q : Integrable (fun x : Space d ↦ min (rV x) (M_seq m)) π₀ :=
        hrV_int.inf (integrable_const _)
      have hint_u : Integrable (u_seq m) π₀ :=
        Integrable.of_bound (hu_cont m).aestronglyMeasurable (M_seq m) (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hu_nn m x)]; exact hu_le m x)
      have hi1 : Integrable (fun x : Space d ↦ |rV x - min (rV x) (M_seq m)|) π₀ :=
        (hrV_int.sub hint_q).abs
      have hi2 : Integrable (fun x : Space d ↦ |min (rV x) (M_seq m) - u_seq m x|) π₀ :=
        (hint_q.sub hint_u).abs
      have hi3 : Integrable (fun _ : Space d ↦ δ_seq m) π₀ := integrable_const _
      have h12 : Integrable (fun x : Space d ↦
          |rV x - min (rV x) (M_seq m)| + |min (rV x) (M_seq m) - u_seq m x|) π₀ := hi1.add hi2
      calc ∫ x : Space d, |rV x - (u_seq m x + δ_seq m)| ∂π₀
          ≤ ∫ x : Space d, (|rV x - min (rV x) (M_seq m)| +
              |min (rV x) (M_seq m) - u_seq m x| + δ_seq m) ∂π₀ :=
            integral_mono (hrV_int.sub hint_m).abs (h12.add hi3) hpt
        _ = (∫ x : Space d, |rV x - min (rV x) (M_seq m)| ∂π₀) +
              (∫ x : Space d, |min (rV x) (M_seq m) - u_seq m x| ∂π₀) +
              δ_seq m * (π₀ Set.univ).toReal := by
            rw [integral_add h12 hi3, integral_add hi1 hi2,
              integral_const, smul_eq_mul, mul_comm]
            rfl
        _ ≤ (∫ x : Space d, |rV x - min (rV x) (M_seq m)| ∂π₀) +
              (Real.exp (-(3 * ((m : ℝ) + 1))) + δ_seq m * (π₀ Set.univ).toReal) := by
            have hcl := hu_close m
            rw [neg_mul] at hcl
            linarith
    have hZ_tend : Tendsto Z_seq atTop (𝓝 1) := by
      have hrV_one : ∫ x : Space d, rV x ∂π₀ = 1 := by
        dsimp only [π₀]
        have hcoe : (fun x : Space d ↦ ENNReal.ofReal (Real.exp (-α₀ * V x))) =
            fun x : Space d ↦ (((Real.exp (-α₀ * V x)).toNNReal : ℝ≥0) : ℝ≥0∞) :=
          funext fun _ ↦ (ENNReal.coe_toNNReal ENNReal.ofReal_ne_top).symm
        rw [refExpMeasure_def, hcoe, integral_withDensity_eq_integral_smul
          ((hV.lsc.measurable.const_mul (-α₀)).exp.real_toNNReal)]
        have hrew : (fun x : Space d ↦ (Real.exp (-α₀ * V x)).toNNReal • rV x) = ρV := by
          ext x
          rw [NNReal.smul_def, Real.coe_toNNReal _ (Real.exp_pos _).le, smul_eq_mul]
          dsimp only [rV]
          rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
        rw [hrew, hρV_prob]
      refine Metric.tendsto_atTop.mpr fun ε₁ hε₁ ↦ ?_
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hL1_pi ε₁ hε₁
      refine ⟨M, fun m hm ↦ ?_⟩
      rw [Real.dist_eq, hZ_eq m, ← hrV_one]
      have hint_m : Integrable (fun x : Space d ↦ u_seq m x + δ_seq m) π₀ :=
        Integrable.of_bound (((hu_cont m).measurable.add measurable_const).aestronglyMeasurable)
          (M_seq m + δ_seq m) (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (hu_nn m x) (Real.exp_pos _).le)]
            linarith [hu_le m x])
      calc |∫ x, (u_seq m x + δ_seq m) ∂π₀ - ∫ x, rV x ∂π₀|
          = |∫ x, (rV x - (u_seq m x + δ_seq m)) ∂π₀| := by
            rw [abs_sub_comm, ← integral_sub hrV_int hint_m]
        _ ≤ ∫ x, |rV x - (u_seq m x + δ_seq m)| ∂π₀ := abs_integral_le_integral_abs
        _ < ε₁ := by
            have hm0 := hM m hm
            rw [Real.dist_eq, sub_zero,
              abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hm0
            exact hm0
    let p_seq : ℕ → Space d → ℝ :=
      fun m x ↦ (u_seq m x + δ_seq m) * Real.exp (-α₀ * V x) / Z_seq m
    have hp_int : ∀ m, Integrable (p_seq m) volume := by
      intro m
      refine (hV.exp_integrable.const_mul ((M_seq m + δ_seq m) / Z_seq m)).mono' ?_ ?_
      · exact ((((hu_cont m).measurable.add measurable_const).mul
          (hV.lsc.measurable.const_mul (-α₀)).exp).div_const _).aestronglyMeasurable
      · filter_upwards with x
        have hp_nn : 0 ≤ p_seq m x :=
          div_nonneg (mul_nonneg (add_nonneg (hu_nn m x) (Real.exp_pos _).le)
            (Real.exp_pos _).le) (hZ_pos m).le
        rw [Real.norm_eq_abs, abs_of_nonneg hp_nn]
        dsimp only [p_seq]
        calc (u_seq m x + δ_seq m) * Real.exp (-α₀ * V x) / Z_seq m
            = (u_seq m x + δ_seq m) * (Z_seq m)⁻¹ * Real.exp (-α₀ * V x) := by
              rw [div_eq_mul_inv]; ring
          _ ≤ (M_seq m + δ_seq m) / Z_seq m * Real.exp (-α₀ * V x) := by
              rw [div_eq_mul_inv]
              gcongr
              · exact inv_nonneg.mpr (hZ_pos m).le
              · exact hu_le m x
    have hp_prob : ∀ m, ∫ x : Space d, p_seq m x ∂volume = 1 := by
      intro m
      dsimp only [p_seq]
      rw [integral_div, div_self (hZ_pos m).ne']
    have hL1_vol : Tendsto (fun m ↦ ∫ x : Space d, |ρV x - p_seq m x| ∂volume) atTop (𝓝 0) := by
      have hrew : ∀ m, ∫ x : Space d, |ρV x - p_seq m x| ∂volume =
          (Z_seq m)⁻¹ * ∫ x : Space d, |Z_seq m * rV x - (u_seq m x + δ_seq m)| ∂π₀ := by
        intro m
        dsimp only [π₀]
        have hcoe : (fun x : Space d ↦ ENNReal.ofReal (Real.exp (-α₀ * V x))) =
            fun x : Space d ↦ (((Real.exp (-α₀ * V x)).toNNReal : ℝ≥0) : ℝ≥0∞) :=
          funext fun _ ↦ (ENNReal.coe_toNNReal ENNReal.ofReal_ne_top).symm
        rw [refExpMeasure_def, hcoe, integral_withDensity_eq_integral_smul
          ((hV.lsc.measurable.const_mul (-α₀)).exp.real_toNNReal), ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [NNReal.smul_def, Real.coe_toNNReal _ (Real.exp_pos _).le, smul_eq_mul]
        have hexp : Real.exp (-α₀ * V x) * Real.exp (α₀ * V x) = 1 := by
          rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
        have h1 : |ρV x - p_seq m x| =
            (Z_seq m)⁻¹ * (Real.exp (-α₀ * V x) * |Z_seq m * rV x - (u_seq m x + δ_seq m)|) := by
          rw [← abs_of_pos (Real.exp_pos (-α₀ * V x)), ← abs_mul,
            ← abs_of_pos (inv_pos.mpr (hZ_pos m)), ← abs_mul]
          congr 1
          dsimp only [p_seq, rV]
          have hZne : Z_seq m ≠ 0 := (hZ_pos m).ne'
          calc ρV x - (u_seq m x + δ_seq m) * Real.exp (-α₀ * V x) / Z_seq m
              = (Z_seq m)⁻¹ * (Real.exp (-α₀ * V x) * (Z_seq m * (Real.exp (α₀ * V x) * ρV x) -
                  (u_seq m x + δ_seq m))) +
                (1 - Real.exp (-α₀ * V x) * Real.exp (α₀ * V x)) * ρV x := by
                  field_simp [hZne]; ring
            _ = (Z_seq m)⁻¹ * (Real.exp (-α₀ * V x) * (Z_seq m * (Real.exp (α₀ * V x) * ρV x) -
                  (u_seq m x + δ_seq m))) := by rw [hexp, sub_self, zero_mul, add_zero]
        exact h1
      simp_rw [hrew]
      have hdiff_zero : Tendsto (fun m ↦ ∫ x : Space d,
          |Z_seq m * rV x - (u_seq m x + δ_seq m)| ∂π₀) atTop (𝓝 0) := by
        have h_rhs_diff : Tendsto (fun m ↦
            |Z_seq m - 1| * (∫ x : Space d, rV x ∂π₀) +
              ∫ x : Space d, |rV x - (u_seq m x + δ_seq m)| ∂π₀) atTop (𝓝 0) := by
          simpa using
            (((tendsto_id.sub (tendsto_const_nhds (x := (1 : ℝ)))).comp hZ_tend).abs.mul_const
              (∫ x : Space d, rV x ∂π₀)).add hL1_pi
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_rhs_diff
          (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun m ↦ ?_)
        have hpt : ∀ x, |Z_seq m * rV x - (u_seq m x + δ_seq m)| ≤
            |Z_seq m - 1| * rV x + |rV x - (u_seq m x + δ_seq m)| := by
          intro x
          calc |Z_seq m * rV x - (u_seq m x + δ_seq m)|
              = |(Z_seq m - 1) * rV x + (rV x - (u_seq m x + δ_seq m))| := by ring_nf
            _ ≤ |(Z_seq m - 1) * rV x| + |rV x - (u_seq m x + δ_seq m)| := abs_add_le _ _
            _ = |Z_seq m - 1| * rV x + |rV x - (u_seq m x + δ_seq m)| := by
                rw [abs_mul, abs_of_nonneg (hrV_nn x)]
        have hint_m : Integrable (fun x : Space d ↦ u_seq m x + δ_seq m) π₀ :=
          Integrable.of_bound (((hu_cont m).measurable.add measurable_const).aestronglyMeasurable)
            (M_seq m + δ_seq m) (ae_of_all _ fun x ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (hu_nn m x) (Real.exp_pos _).le)]
              linarith [hu_le m x])
        have h1 : Integrable (fun x : Space d ↦ |Z_seq m - 1| * rV x) π₀ :=
          hrV_int.const_mul _
        have h2 : Integrable (fun x : Space d ↦ |rV x - (u_seq m x + δ_seq m)|) π₀ :=
          (hrV_int.sub hint_m).abs
        calc ∫ x, |Z_seq m * rV x - (u_seq m x + δ_seq m)| ∂π₀
            ≤ ∫ x, (|Z_seq m - 1| * rV x + |rV x - (u_seq m x + δ_seq m)|) ∂π₀ :=
              integral_mono ((hrV_int.const_mul _).sub hint_m).abs (h1.add h2) hpt
          _ = |Z_seq m - 1| * (∫ x, rV x ∂π₀) +
                ∫ x, |rV x - (u_seq m x + δ_seq m)| ∂π₀ := by
              rw [integral_add h1 h2, integral_const_mul]
      have hinv1 : Tendsto (fun m ↦ (Z_seq m)⁻¹) atTop (𝓝 1) := by
        simpa using hZ_tend.inv₀ one_ne_zero
      simpa using hinv1.mul hdiff_zero
    -- KL(μ_V ‖ μ_m) → 0 as m → ∞ via `rV log(rV / (u_m + δ_m)) ≤ (M_m / δ_m) |min rV M_m - u_m|`
    let μ_seq : ℕ → Measure (Space d) :=
      fun m ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p_seq m x)
    have hkl_tend : Tendsto (fun m ↦ (klDiv (μV : Measure (Space d)) (μ_seq m)).toReal)
        atTop (𝓝 0) := by
      have hkl_le : ∀ m, (klDiv (μV : Measure (Space d)) (μ_seq m)).toReal ≤
          Real.log (Z_seq m) +
            (∫ x in {x : Space d | M_seq m < rV x}, rV x * (Real.log (rV x) + (m + 1 : ℝ)) ∂π₀) +
            Real.exp (-(m + 1 : ℝ)) := by
        intro m
        have hp_meas : Measurable (p_seq m) :=
          (((hu_cont m).measurable.add measurable_const).mul
            (hV.lsc.measurable.const_mul (-α₀)).exp).div_const _
        have hp_pos : ∀ x, 0 < p_seq m x := fun x ↦
          div_pos (mul_pos (by linarith [hu_nn m x, Real.exp_pos (-(m + 1 : ℝ))])
            (Real.exp_pos _)) (hZ_pos m)
        have h_ac : (μV : Measure (Space d)) ≪ μ_seq m := by
          rw [hμV_dens]
          refine Measure.AbsolutelyContinuous.mk fun s hs hms ↦ ?_
          rw [withDensity_apply _ hs, lintegral_eq_zero_iff hp_meas.ennreal_ofReal] at hms
          have hnull : volume s = 0 := by
            have hae : ∀ᵐ x ∂volume.restrict s, False := by
              filter_upwards [hms] with x hx
              exact (ENNReal.ofReal_pos.mpr (hp_pos x)).ne' hx
            rwa [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hae
          rw [withDensity_apply _ hs, Measure.restrict_eq_zero.mpr hnull, lintegral_zero_measure]
        have hllr : llr (μV : Measure (Space d)) (μ_seq m) =ᵐ[(μV : Measure (Space d))]
            fun x ↦ Real.log (ρV x) - Real.log (p_seq m x) := by
          have hrnV : (μV : Measure (Space d)).rnDeriv volume =ᵐ[volume]
              fun x ↦ ENNReal.ofReal (ρV x) := by
            rw [hμV_dens]
            exact Measure.rnDeriv_withDensity₀ volume hρV_meas.ennreal_ofReal.aemeasurable
          have hrnm : (μ_seq m).rnDeriv volume =ᵐ[volume]
              fun x ↦ ENNReal.ofReal (p_seq m x) :=
            Measure.rnDeriv_withDensity₀ volume hp_meas.ennreal_ofReal.aemeasurable
          have hchain : (μV : Measure (Space d)).rnDeriv volume =ᵐ[volume]
              (μV : Measure (Space d)).rnDeriv (μ_seq m) * (μ_seq m).rnDeriv volume :=
            (Measure.rnDeriv_mul_rnDeriv h_ac).symm
          have hlt_top : ∀ᵐ x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (ρV x)),
              (μV : Measure (Space d)).rnDeriv (μ_seq m) x < ⊤ := by
            rw [← hμV_dens]
            exact h_ac.ae_le (Measure.rnDeriv_lt_top (μV : Measure (Space d)) (μ_seq m))
          rw [hμV_dens]
          change ∀ᵐ x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (ρV x)),
            llr (volume.withDensity fun x ↦ ENNReal.ofReal (ρV x)) (μ_seq m) x =
              Real.log (ρV x) - Real.log (p_seq m x)
          rw [ae_withDensity_iff hρV_meas.ennreal_ofReal] at hlt_top ⊢
          filter_upwards [hlt_top, hchain, hrnV, hrnm] with x hlt hc hv hm hpos_enn
          have hne0 : (μV : Measure (Space d)).rnDeriv (μ_seq m) x ≠ 0 := by
            intro h0
            rw [hv, Pi.mul_apply, h0, zero_mul] at hc
            exact hpos_enn hc
          have hq_pos : 0 < ((μV : Measure (Space d)).rnDeriv (μ_seq m) x).toReal :=
            ENNReal.toReal_pos hne0 (hlt hpos_enn).ne
          have hprod :
              ρV x = ((μV : Measure (Space d)).rnDeriv (μ_seq m) x).toReal * p_seq m x := by
            have := congrArg ENNReal.toReal hc
            rw [hv, Pi.mul_apply, hm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hρV_nn x),
              ENNReal.toReal_ofReal (hp_pos x).le] at this
            exact this
          rw [llr_def, ← hμV_dens, hprod, Real.log_mul hq_pos.ne' (hp_pos x).ne']
          ring
        have hllr_int :
            Integrable (llr (μV : Measure (Space d)) (μ_seq m)) (μV : Measure (Space d)) := by
          rw [integrable_congr hllr, hμV_dens,
            integrable_withDensity_iff hρV_meas.ennreal_ofReal
              (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
          have hrew2 : (fun x : Space d ↦
              (Real.log (ρV x) - Real.log (p_seq m x)) * (ENNReal.ofReal (ρV x)).toReal) =
              fun x : Space d ↦ ρV x * Real.log (ρV x) + α₀ * (V x * ρV x) -
                ρV x * (Real.log (u_seq m x + δ_seq m) - Real.log (Z_seq m)) := by
            ext x
            rw [ENNReal.toReal_ofReal (hρV_nn x), mul_comm]
            rcases eq_or_lt_of_le (hρV_nn x) with h0 | hpos
            · simp [← h0]
            · dsimp only [p_seq]
              have hu_pos : 0 < u_seq m x + δ_seq m := by
                linarith [hu_nn m x, Real.exp_pos (-(m + 1 : ℝ))]
              rw [Real.log_div (mul_pos hu_pos (Real.exp_pos _)).ne' (hZ_pos m).ne',
                Real.log_mul hu_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
              ring
          rw [hrew2]
          refine (hρV_log.add (hV_ρV_int.const_mul α₀)).sub ?_
          refine (hρV_int.bdd_mul
            (c := |Real.log (M_seq m + δ_seq m)| + |Real.log (Z_seq m)| + (m + 1 : ℝ))
            ?_ (ae_of_all _ fun x ↦ ?_)).congr (ae_of_all _ fun x ↦ mul_comm _ _)
          · exact ((Measurable.log ((hu_cont m).measurable.add measurable_const)).sub
              measurable_const).aestronglyMeasurable
          · rw [Real.norm_eq_abs]
            have h1 : -(m + 1 : ℝ) ≤ Real.log (u_seq m x + δ_seq m) := by
              have hle_d : δ_seq m ≤ u_seq m x + δ_seq m := le_add_of_nonneg_left (hu_nn m x)
              have hlog := Real.log_le_log (Real.exp_pos _) hle_d
              rwa [Real.log_exp] at hlog
            have h2 : Real.log (u_seq m x + δ_seq m) ≤ Real.log (M_seq m + δ_seq m) :=
              Real.log_le_log (by linarith [hu_nn m x, Real.exp_pos (-(m + 1 : ℝ))])
                (by linarith [hu_le m x])
            have hnn1 : 0 ≤ |Real.log (M_seq m + δ_seq m)| := abs_nonneg _
            have hnn2 : 0 ≤ (m + 1 : ℝ) := by positivity
            rw [abs_le]
            constructor <;>
              linarith [le_abs_self (Real.log (M_seq m + δ_seq m)),
                neg_abs_le (Real.log (Z_seq m)), le_abs_self (Real.log (Z_seq m))]
        have h_prob_m : IsProbabilityMeasure (μ_seq m) := ⟨by
          dsimp only [μ_seq]
          rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
            ← ofReal_integral_eq_lintegral_ofReal (hp_int m) (ae_of_all _ fun x ↦ (hp_pos x).le),
            hp_prob m, ENNReal.ofReal_one]⟩
        have hcoeV : (fun x : Space d ↦ ENNReal.ofReal (ρV x)) =
            fun x : Space d ↦ (((ρV x).toNNReal : ℝ≥0) : ℝ≥0∞) :=
          funext fun _ ↦ (ENNReal.coe_toNNReal ENNReal.ofReal_ne_top).symm
        rw [toReal_klDiv h_ac hllr_int, probReal_univ, probReal_univ, add_sub_cancel_right,
          integral_congr_ae hllr, hμV_dens, hcoeV,
          integral_withDensity_eq_integral_smul hρV_meas.real_toNNReal]
        have hrew_pi : (∫ x : Space d,
            (ρV x).toNNReal • (Real.log (ρV x) - Real.log (p_seq m x)) ∂volume) =
            ∫ x : Space d, (rV x * Real.log (Z_seq m) +
              rV x * (Real.log (rV x) - Real.log (u_seq m x + δ_seq m))) ∂π₀ := by
          dsimp only [π₀]
          have hcoe_pi : (fun x : Space d ↦ ENNReal.ofReal (Real.exp (-α₀ * V x))) =
              fun x : Space d ↦ (((Real.exp (-α₀ * V x)).toNNReal : ℝ≥0) : ℝ≥0∞) :=
            funext fun _ ↦ (ENNReal.coe_toNNReal ENNReal.ofReal_ne_top).symm
          rw [refExpMeasure_def, hcoe_pi, integral_withDensity_eq_integral_smul
            ((hV.lsc.measurable.const_mul (-α₀)).exp.real_toNNReal)]
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only
          rw [NNReal.smul_def, NNReal.smul_def, Real.coe_toNNReal _ (hρV_nn x),
            Real.coe_toNNReal _ (Real.exp_pos _).le, smul_eq_mul, smul_eq_mul]
          rcases eq_or_lt_of_le (hρV_nn x) with h0 | hpos
          · simp [rV, ← h0]
          · have hr_pos : 0 < rV x := mul_pos (Real.exp_pos _) hpos
            have hprod : Real.exp (-α₀ * V x) * rV x = ρV x := by
              dsimp only [rV]
              rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
            have hlog_eq : Real.log (ρV x) - Real.log (p_seq m x) =
                Real.log (Z_seq m) + (Real.log (rV x) - Real.log (u_seq m x + δ_seq m)) := by
              have hu_pos : 0 < u_seq m x + δ_seq m :=
                by linarith [hu_nn m x, Real.exp_pos (-(m + 1 : ℝ))]
              dsimp only [p_seq, rV]
              rw [Real.log_div (mul_pos hu_pos (Real.exp_pos _)).ne' (hZ_pos m).ne',
                Real.log_mul hu_pos.ne' (Real.exp_pos _).ne',
                Real.log_mul (Real.exp_pos _).ne' hpos.ne']
              simp only [Real.log_exp]
              ring
            calc ρV x * (Real.log (ρV x) - Real.log (p_seq m x))
                = (Real.exp (-α₀ * V x) * rV x) *
                    (Real.log (Z_seq m) + (Real.log (rV x) - Real.log (u_seq m x + δ_seq m))) := by
                  rw [hprod, hlog_eq]
              _ = Real.exp (-α₀ * V x) * (rV x * Real.log (Z_seq m) +
                    rV x * (Real.log (rV x) - Real.log (u_seq m x + δ_seq m))) := by ring
        have hrV_one' : ∫ x : Space d, rV x ∂π₀ = 1 := by
          dsimp only [π₀]
          have hcoe_pi : (fun x : Space d ↦ ENNReal.ofReal (Real.exp (-α₀ * V x))) =
              fun x : Space d ↦ (((Real.exp (-α₀ * V x)).toNNReal : ℝ≥0) : ℝ≥0∞) :=
            funext fun _ ↦ (ENNReal.coe_toNNReal ENNReal.ofReal_ne_top).symm
          rw [refExpMeasure_def, hcoe_pi, integral_withDensity_eq_integral_smul
            ((hV.lsc.measurable.const_mul (-α₀)).exp.real_toNNReal)]
          have hrew : (fun x : Space d ↦
              (Real.exp (-α₀ * V x)).toNNReal • rV x) = ρV := by
            ext x
            rw [NNReal.smul_def, Real.coe_toNNReal _ (Real.exp_pos _).le, smul_eq_mul]
            dsimp only [rV]
            rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
          rw [hrew, hρV_prob]
        have hint_diff : Integrable
            (fun x : Space d ↦ rV x * (Real.log (rV x) - Real.log (u_seq m x + δ_seq m))) π₀ := by
          have hrew3 : (fun x : Space d ↦
              rV x * (Real.log (rV x) - Real.log (u_seq m x + δ_seq m))) =
              fun x : Space d ↦ rV x * Real.log (rV x) -
                rV x * Real.log (u_seq m x + δ_seq m) := by ext x; ring
          rw [hrew3]
          refine hrV_log_int.sub ((hrV_int.bdd_mul
            (c := |Real.log (M_seq m + δ_seq m)| + (m + 1 : ℝ))
            (((hu_cont m).measurable.add measurable_const).log.aestronglyMeasurable)
            (ae_of_all _ fun x ↦ ?_)).congr (ae_of_all _ fun x ↦ mul_comm _ _))
          rw [Real.norm_eq_abs]
          change |Real.log (u_seq m x + δ_seq m)| ≤ |Real.log (M_seq m + δ_seq m)| + (m + 1 : ℝ)
          rw [abs_le]
          have h1 : -(m + 1 : ℝ) ≤ Real.log (u_seq m x + δ_seq m) := by
            have hle_d : δ_seq m ≤ u_seq m x + δ_seq m := le_add_of_nonneg_left (hu_nn m x)
            have hlog := Real.log_le_log (Real.exp_pos _) hle_d
            rwa [Real.log_exp] at hlog
          have h2 : Real.log (u_seq m x + δ_seq m) ≤ Real.log (M_seq m + δ_seq m) :=
            Real.log_le_log (by linarith [hu_nn m x, Real.exp_pos (-(m + 1 : ℝ))])
              (by linarith [hu_le m x])
          have hnn1 : 0 ≤ |Real.log (M_seq m + δ_seq m)| := abs_nonneg _
          have hnn2 : 0 ≤ (m + 1 : ℝ) := by positivity
          constructor <;> linarith [le_abs_self (Real.log (M_seq m + δ_seq m))]
        rw [hrew_pi, integral_add (hrV_int.mul_const _) hint_diff, integral_mul_const, hrV_one',
          one_mul]
        set S : Set (Space d) := {x : Space d | rV x ≤ M_seq m}
        have hS_meas : MeasurableSet S :=
          measurableSet_le ((hV.lsc.measurable.const_mul α₀).exp.mul hρV_meas)
            measurable_const
        have hcompl : Sᶜ = {x : Space d | M_seq m < rV x} := by
          ext x; simp [S, not_le]
        rw [← integral_add_compl hS_meas hint_diff, hcompl]
        have h_small : (∫ x in S, rV x * (Real.log (rV x) - Real.log (u_seq m x + δ_seq m)) ∂π₀) ≤
            Real.exp (-(m + 1 : ℝ)) := by
          have hint_q : Integrable (fun x : Space d ↦ min (rV x) (M_seq m)) π₀ :=
            hrV_int.inf (integrable_const _)
          have hint_u : Integrable (u_seq m) π₀ :=
            Integrable.of_bound (hu_cont m).aestronglyMeasurable (M_seq m) (ae_of_all _ fun x ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (hu_nn m x)]; exact hu_le m x)
          have hdom_int : Integrable
              (fun x : Space d ↦ (M_seq m / δ_seq m) * |min (rV x) (M_seq m) - u_seq m x|) π₀ :=
            (hint_q.sub hint_u).abs.const_mul _
          have hstep1 :
              (∫ x in S, rV x * (Real.log (rV x) - Real.log (u_seq m x + δ_seq m)) ∂π₀) ≤
                ∫ x in S, (M_seq m / δ_seq m) * |min (rV x) (M_seq m) - u_seq m x| ∂π₀ := by
            refine setIntegral_mono_on hint_diff.integrableOn hdom_int.integrableOn hS_meas
              fun x hx ↦ ?_
            have hxM : rV x ≤ M_seq m := hx
            have hu_pos : 0 < u_seq m x + δ_seq m :=
              by linarith [hu_nn m x, Real.exp_pos (-(m + 1 : ℝ))]
            rcases eq_or_lt_of_le (hrV_nn x) with h0 | hpos
            · rw [← h0, zero_mul]
              exact mul_nonneg (div_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (abs_nonneg _)
            · have hlog : Real.log (rV x) - Real.log (u_seq m x + δ_seq m) ≤
                  rV x / (u_seq m x + δ_seq m) - 1 := by
                rw [← Real.log_div hpos.ne' hu_pos.ne']
                exact Real.log_le_sub_one_of_pos (div_pos hpos hu_pos)
              have hmul : rV x * (Real.log (rV x) - Real.log (u_seq m x + δ_seq m)) ≤
                  (rV x / (u_seq m x + δ_seq m)) * (rV x - (u_seq m x + δ_seq m)) := by
                calc rV x * (Real.log (rV x) - Real.log (u_seq m x + δ_seq m))
                    ≤ rV x * (rV x / (u_seq m x + δ_seq m) - 1) :=
                      mul_le_mul_of_nonneg_left hlog hpos.le
                  _ = (rV x / (u_seq m x + δ_seq m)) * (rV x - (u_seq m x + δ_seq m)) := by
                      field_simp [hu_pos.ne']
              have hratio : rV x / (u_seq m x + δ_seq m) ≤ M_seq m / δ_seq m :=
                div_le_div₀ (Real.exp_pos _).le hxM (Real.exp_pos _)
                  (le_add_of_nonneg_left (hu_nn m x))
              have hdiff : rV x - (u_seq m x + δ_seq m) ≤ |min (rV x) (M_seq m) - u_seq m x| := by
                rw [min_eq_left hxM]
                linarith [le_abs_self (rV x - u_seq m x), Real.exp_pos (-(m + 1 : ℝ))]
              calc rV x * (Real.log (rV x) - Real.log (u_seq m x + δ_seq m))
                  ≤ (rV x / (u_seq m x + δ_seq m)) * (rV x - (u_seq m x + δ_seq m)) := hmul
                _ ≤ (rV x / (u_seq m x + δ_seq m)) * |min (rV x) (M_seq m) - u_seq m x| :=
                    mul_le_mul_of_nonneg_left hdiff (div_nonneg hpos.le hu_pos.le)
                _ ≤ (M_seq m / δ_seq m) * |min (rV x) (M_seq m) - u_seq m x| :=
                    mul_le_mul_of_nonneg_right hratio (abs_nonneg _)
          calc (∫ x in S, rV x * (Real.log (rV x) - Real.log (u_seq m x + δ_seq m)) ∂π₀)
              ≤ ∫ x in S, (M_seq m / δ_seq m) * |min (rV x) (M_seq m) - u_seq m x| ∂π₀ := hstep1
            _ ≤ ∫ x : Space d, (M_seq m / δ_seq m) * |min (rV x) (M_seq m) - u_seq m x| ∂π₀ :=
                setIntegral_le_integral hdom_int (ae_of_all _ fun _ ↦
                  mul_nonneg (div_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (abs_nonneg _))
            _ = (M_seq m / δ_seq m) * ∫ x : Space d, |min (rV x) (M_seq m) - u_seq m x| ∂π₀ :=
                integral_const_mul _ _
            _ ≤ (M_seq m / δ_seq m) * Real.exp (-3 * (m + 1 : ℝ)) :=
                mul_le_mul_of_nonneg_left (hu_close m)
                  (div_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
            _ = Real.exp (-(m + 1 : ℝ)) := by
                dsimp only [M_seq, δ_seq]
                rw [← Real.exp_sub, ← Real.exp_add]
                congr 1; ring
        have h_large :
            (∫ x in {x : Space d | M_seq m < rV x},
              rV x * (Real.log (rV x) - Real.log (u_seq m x + δ_seq m)) ∂π₀) ≤
            ∫ x in {x : Space d | M_seq m < rV x},
              rV x * (Real.log (rV x) + (m + 1 : ℝ)) ∂π₀ := by
          have h_rhs_int : IntegrableOn
              (fun x : Space d ↦ rV x * (Real.log (rV x) + (m + 1 : ℝ)))
              {x : Space d | M_seq m < rV x} π₀ := by
            have hrew4 : (fun x : Space d ↦ rV x * (Real.log (rV x) + (m + 1 : ℝ))) =
                fun x : Space d ↦ rV x * Real.log (rV x) + (m + 1 : ℝ) * rV x := by ext x; ring
            rw [hrew4]
            exact (hrV_log_int.add (hrV_int.const_mul _)).integrableOn
          refine setIntegral_mono_on hint_diff.integrableOn h_rhs_int
            (measurableSet_lt measurable_const
              ((hV.lsc.measurable.const_mul α₀).exp.mul hρV_meas)) fun x hx ↦ ?_
          have h1 : -(m + 1 : ℝ) ≤ Real.log (u_seq m x + δ_seq m) := by
            have hle_d : δ_seq m ≤ u_seq m x + δ_seq m := le_add_of_nonneg_left (hu_nn m x)
            have hlog := Real.log_le_log (Real.exp_pos _) hle_d
            rwa [Real.log_exp] at hlog
          refine mul_le_mul_of_nonneg_left ?_ (hrV_nn x)
          linarith
        linarith
      have hlogZ_tend : Tendsto (fun m ↦ Real.log (Z_seq m)) atTop (𝓝 0) := by
        have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hZ_tend
        rwa [Real.log_one] at h
      have htail_int_tend : Tendsto (fun m ↦
          ∫ x in {x : Space d | M_seq m < rV x}, rV x * (Real.log (rV x) + (m + 1 : ℝ)) ∂π₀)
          atTop (𝓝 0) := by
        have hrV_meas : Measurable rV := (hV.lsc.measurable.const_mul α₀).exp.mul hρV_meas
        have hrew_ind : ∀ m,
            (∫ x in {x : Space d | M_seq m < rV x},
              rV x * (Real.log (rV x) + (m + 1 : ℝ)) ∂π₀) =
            ∫ x : Space d, Set.indicator {x : Space d | M_seq m < rV x}
              (fun x ↦ rV x * (Real.log (rV x) + (m + 1 : ℝ))) x ∂π₀ := by
          intro m
          rw [integral_indicator (measurableSet_lt measurable_const hrV_meas)]
        simp_rw [hrew_ind]
        have hdom := tendsto_integral_of_dominated_convergence
          (fun x : Space d ↦ 2 * |rV x * Real.log (rV x)|)
          (F := fun m x ↦ Set.indicator {x : Space d | M_seq m < rV x}
            (fun x ↦ rV x * (Real.log (rV x) + (m + 1 : ℝ))) x)
          (f := fun _ ↦ (0 : ℝ))
          (fun m ↦ ?_) (hrV_log_int.abs.const_mul 2)
          (fun m ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
        · simpa using hdom
        · exact (hrV_meas.mul (hrV_meas.log.add measurable_const)).indicator
            (measurableSet_lt measurable_const hrV_meas) |>.aestronglyMeasurable
        · by_cases hx : M_seq m < rV x
          · rw [Set.indicator_of_mem hx, Real.norm_eq_abs]
            have hm1 : (1 : ℝ) ≤ M_seq m := Real.one_le_exp (by positivity)
            have hr1 : 1 < rV x := lt_of_le_of_lt hm1 hx
            have hlog_gt : (m + 1 : ℝ) < Real.log (rV x) := by
              have h := Real.log_lt_log (Real.exp_pos _) hx
              rwa [Real.log_exp] at h
            have hlog_pos : 0 < Real.log (rV x) := by linarith
            rw [abs_of_nonneg (mul_nonneg (hrV_nn x) (by linarith)),
              abs_of_nonneg (mul_nonneg (hrV_nn x) hlog_pos.le)]
            nlinarith [hrV_nn x]
          · rw [Set.indicator_of_notMem hx, norm_zero]; positivity
        · have hev : ∀ᶠ m in atTop, Set.indicator {x : Space d | M_seq m < rV x}
              (fun y ↦ rV y * (Real.log (rV y) + (m + 1 : ℝ))) x = 0 := by
            filter_upwards [hM_top.eventually_ge_atTop (rV x)] with m hm
            simp [not_lt.mpr hm]
          exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
      have h_rhs_tend : Tendsto (fun m ↦
          Real.log (Z_seq m) +
            (∫ x in {x : Space d | M_seq m < rV x}, rV x * (Real.log (rV x) + (m + 1 : ℝ)) ∂π₀) +
            δ_seq m) atTop (𝓝 0) := by
        simpa using (hlogZ_tend.add htail_int_tend).add hδ_zero
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_rhs_tend
        (fun _ ↦ ENNReal.toReal_nonneg) hkl_le
    have hsum_tend : Tendsto (fun m ↦
        (∫ x : Space d, |ρV x - p_seq m x| ∂volume) +
          4 * Real.sqrt (2 * (klDiv (μV : Measure (Space d)) (μ_seq m)).toReal))
        atTop (𝓝 0) := by
      have h2 : Tendsto (fun m ↦ 2 * (klDiv (μV : Measure (Space d)) (μ_seq m)).toReal)
          atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul hkl_tend
      have hsqrt : Tendsto (fun m ↦
          4 * Real.sqrt (2 * (klDiv (μV : Measure (Space d)) (μ_seq m)).toReal)) atTop (𝓝 0) := by
        simpa using ((Real.continuous_sqrt.tendsto 0).comp h2).const_mul 4
      simpa using hL1_vol.add hsqrt
    obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp hsum_tend η hη
    have hm_nonneg : 0 ≤ (∫ x : Space d, |ρV x - p_seq m x| ∂volume) +
        4 * Real.sqrt (2 * (klDiv (μV : Measure (Space d)) (μ_seq m)).toReal) :=
      add_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (by positivity)
    refine ⟨u_seq m, δ_seq m, Z_seq m, hu_cont m, hu_nn m, ⟨M_seq m, hu_le m⟩,
      Real.exp_pos _, hZ_pos m, rfl, hp_int m, hp_prob m, ?_⟩
    have hm0 := hm m le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hm_nonneg] at hm0
    exact hm0
  obtain ⟨u, δ_val, Z_δ, hu_cont, hu_nn, ⟨B, hu_le⟩, hδ_pos, hZ_pos, _, hp_int, hp_prob, hη_lt⟩ :=
    h_tilt_vanish (ε / 2) (half_pos hε)
  let p_δ : Space d → ℝ := fun x ↦ (u x + δ_val) * Real.exp (-α₀ * V x) / Z_δ
  let μ_δ : Measure (Space d) := volume.withDensity fun x ↦ ENNReal.ofReal (p_δ x)
  have hp_meas : Measurable p_δ :=
    (((hu_cont.measurable.add measurable_const).mul
      (hV.lsc.measurable.const_mul (-α₀)).exp).div_const _)
  have hp_pos : ∀ x, 0 < p_δ x := fun x ↦
    div_pos (mul_pos (add_pos_of_nonneg_of_pos (hu_nn x) hδ_pos) (Real.exp_pos _)) hZ_pos
  have h_prob_δ : IsProbabilityMeasure μ_δ := ⟨by
    dsimp only [μ_δ]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hp_int (ae_of_all _ fun x ↦ (hp_pos x).le),
      hp_prob, ENNReal.ofReal_one]⟩
  -- For any `n`, `klDiv μ_{θ_n} μ_δ = ent[μ_{θ_n}] - ∫ log(p_δ) dμ_{θ_n}`
  -- Since `log p_δ(x) + α₀ V(x) = log(u x + δ_val) - log Z_δ` is bounded continuous,
  -- `∫ log(p_δ) dμ_{θ_n} → ∫ log(p_δ) dμ_V`!
  have hlog_p_rew : ∀ x : Space d,
      Real.log (p_δ x) = (Real.log (u x + δ_val) - Real.log Z_δ) - α₀ * V x := by
    intro x
    have hu_pos : 0 < u x + δ_val := add_pos_of_nonneg_of_pos (hu_nn x) hδ_pos
    dsimp only [p_δ]
    rw [Real.log_div (mul_pos hu_pos (Real.exp_pos _)).ne' hZ_pos.ne',
      Real.log_mul hu_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  let g_bcf : Space d →ᵇ ℝ :=
    { toFun := fun x ↦ Real.log (u x + δ_val) - Real.log Z_δ
      continuous_toFun :=
        ((hu_cont.add continuous_const).log fun x ↦
          (add_pos_of_nonneg_of_pos (hu_nn x) hδ_pos).ne').sub continuous_const
      map_bounded' := by
        refine ⟨|Real.log δ_val| + |Real.log (B + δ_val)| + 2 * |Real.log Z_δ| +
          (|Real.log δ_val| + |Real.log (B + δ_val)| + 2 * |Real.log Z_δ|),
          fun x y ↦ ?_⟩
        have hb : ∀ z : Space d,
            |Real.log (u z + δ_val) - Real.log Z_δ| ≤
              |Real.log δ_val| + |Real.log (B + δ_val)| + |Real.log Z_δ| := by
          intro z
          have h1 : Real.log δ_val ≤ Real.log (u z + δ_val) :=
            Real.log_le_log hδ_pos (le_add_of_nonneg_left (hu_nn z))
          have h2 : Real.log (u z + δ_val) ≤ Real.log (B + δ_val) :=
            Real.log_le_log (add_pos_of_nonneg_of_pos (hu_nn z) hδ_pos)
              (by linarith [hu_le z])
          rw [abs_le]
          have hnn1 : 0 ≤ |Real.log δ_val| := abs_nonneg _
          have hnn2 : 0 ≤ |Real.log (B + δ_val)| := abs_nonneg _
          constructor <;>
            linarith [neg_abs_le (Real.log δ_val), le_abs_self (Real.log (B + δ_val)),
              neg_abs_le (Real.log Z_δ), le_abs_self (Real.log Z_δ)]
        rw [Real.dist_eq]
        calc |Real.log (u x + δ_val) - Real.log Z_δ - (Real.log (u y + δ_val) - Real.log Z_δ)|
            ≤ |Real.log (u x + δ_val) - Real.log Z_δ| +
                |Real.log (u y + δ_val) - Real.log Z_δ| := abs_sub _ _
          _ ≤ (|Real.log δ_val| + |Real.log (B + δ_val)| + |Real.log Z_δ|) +
                (|Real.log δ_val| + |Real.log (B + δ_val)| + |Real.log Z_δ|) :=
              add_le_add (hb x) (hb y)
          _ ≤ _ := by linarith [abs_nonneg (Real.log Z_δ)] }
  let μθ : ℕ → ProbabilityMeasure (Space d) := μs
  let ρθ : ℕ → Space d → ℝ := fun n ↦ thermalDensity hg hV (hθ n)
  have hθ_pos : ∀ n, α₀ < θ n := hθ
  have hV_int_n : ∀ n, Integrable V (μθ n : Measure (Space d)) := fun n ↦
    thermalEquilibriumMeasure_integrable_potential hg hV (hθ n)
  have hρθ_meas : ∀ n, Measurable (ρθ n) := fun n ↦ measurable_thermalDensity hg hV (hθ n)
  have hρθ_int : ∀ n, Integrable (ρθ n) volume := fun n ↦ integrable_thermalDensity hg hV (hθ n)
  have hρθ_prob : ∀ n, ∫ x : Space d, ρθ n x ∂volume = 1 := fun n ↦
    integral_thermalDensity hg hV (hθ n)
  have hρθ_log_int : ∀ n, Integrable (fun x : Space d ↦ ρθ n x * Real.log (ρθ n x)) volume := by
    intro n
    have hrnn : (μθ n : Measure (Space d)).rnDeriv volume =ᵐ[volume]
        fun x ↦ ENNReal.ofReal (ρθ n x) := by
      rw [thermalEquilibriumMeasure_eq_withDensity hg hV (hθ_pos n)]
      exact Measure.rnDeriv_withDensity₀ volume (hρθ_meas n).ennreal_ofReal.aemeasurable
    refine ((boltzmannEntropy_lt_top_iff _).mp (hent_n_lt n)).2.congr ?_
    filter_upwards [hrnn] with x hx
    rw [hx, ENNReal.toReal_ofReal (thermalDensity_pos hg hV (hθ_pos n) x).le]
  have hlog_tend : Tendsto (fun n ↦ ∫ x : Space d, Real.log (p_δ x) ∂(μθ n : Measure (Space d)))
      atTop (𝓝 (∫ x : Space d, Real.log (p_δ x) ∂(μV : Measure (Space d)))) := by
    have heq_n : ∀ n, ∫ x : Space d, Real.log (p_δ x) ∂(μθ n : Measure (Space d)) =
        (∫ x : Space d, g_bcf x ∂(μθ n : Measure (Space d))) -
          α₀ * ∫ x : Space d, V x ∂(μθ n : Measure (Space d)) := by
      intro n
      have hrew_g : (fun x : Space d ↦ Real.log (p_δ x)) = fun x ↦ g_bcf x - α₀ * V x :=
        funext hlog_p_rew
      rw [hrew_g, integral_sub (g_bcf.integrable _) ((hV_int_n n).const_mul α₀), integral_const_mul]
    have heq_V : ∫ x : Space d, Real.log (p_δ x) ∂(μV : Measure (Space d)) =
        (∫ x : Space d, g_bcf x ∂(μV : Measure (Space d))) -
          α₀ * ∫ x : Space d, V x ∂(μV : Measure (Space d)) := by
      have hrew_g : (fun x : Space d ↦ Real.log (p_δ x)) = fun x ↦ g_bcf x - α₀ * V x :=
        funext hlog_p_rew
      rw [hrew_g, integral_sub (g_bcf.integrable _)
        ((integrable_potential_equilibriumMeasure hg hV).const_mul α₀), integral_const_mul]
    simp_rw [heq_n, heq_V]
    exact ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak g_bcf)).sub
      (hV_tend.const_mul α₀)
  have h_ac_n : ∀ n, (μθ n : Measure (Space d)) ≪ μ_δ := by
    intro n
    rw [thermalEquilibriumMeasure_eq_withDensity hg hV (hθ_pos n)]
    refine Measure.AbsolutelyContinuous.mk fun s hs hms ↦ ?_
    rw [withDensity_apply _ hs, lintegral_eq_zero_iff hp_meas.ennreal_ofReal] at hms
    have hnull : volume s = 0 := by
      have hae : ∀ᵐ x ∂volume.restrict s, False := by
        filter_upwards [hms] with x hx
        exact (ENNReal.ofReal_pos.mpr (hp_pos x)).ne' hx
      rwa [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hae
    rw [withDensity_apply _ hs, Measure.restrict_eq_zero.mpr hnull, lintegral_zero_measure]
  have hllr_n : ∀ n, llr (μθ n : Measure (Space d)) μ_δ =ᵐ[(μθ n : Measure (Space d))]
      fun x ↦ Real.log (ρθ n x) - Real.log (p_δ x) := by
    intro n
    have hrnn : (μθ n : Measure (Space d)).rnDeriv volume =ᵐ[volume]
        fun x ↦ ENNReal.ofReal (ρθ n x) := by
      rw [thermalEquilibriumMeasure_eq_withDensity hg hV (hθ_pos n)]
      exact Measure.rnDeriv_withDensity₀ volume (hρθ_meas n).ennreal_ofReal.aemeasurable
    have hrnδ : μ_δ.rnDeriv volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (p_δ x) :=
      Measure.rnDeriv_withDensity₀ volume hp_meas.ennreal_ofReal.aemeasurable
    have hchain : (μθ n : Measure (Space d)).rnDeriv volume =ᵐ[volume]
        (μθ n : Measure (Space d)).rnDeriv μ_δ * μ_δ.rnDeriv volume :=
      (Measure.rnDeriv_mul_rnDeriv (h_ac_n n)).symm
    filter_upwards [(h_ac_n n).ae_le (Measure.rnDeriv_lt_top (μθ n : Measure (Space d)) μ_δ),
      ((boltzmannEntropy_lt_top_iff _).mp (hent_n_lt n)).1.ae_le hchain,
      ((boltzmannEntropy_lt_top_iff _).mp (hent_n_lt n)).1.ae_le hrnn,
      ((boltzmannEntropy_lt_top_iff _).mp (hent_n_lt n)).1.ae_le hrnδ] with x hlt hc hv hm
    have hne0 : (μθ n : Measure (Space d)).rnDeriv μ_δ x ≠ 0 := by
      intro h0
      rw [hv, Pi.mul_apply, h0, zero_mul] at hc
      exact (ENNReal.ofReal_pos.mpr (thermalDensity_pos hg hV (hθ_pos n) x)).ne' hc
    have hq_pos : 0 < ((μθ n : Measure (Space d)).rnDeriv μ_δ x).toReal :=
      ENNReal.toReal_pos hne0 hlt.ne
    have hprod : ρθ n x = ((μθ n : Measure (Space d)).rnDeriv μ_δ x).toReal * p_δ x := by
      have := congrArg ENNReal.toReal hc
      rw [hv, Pi.mul_apply, hm, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (thermalDensity_pos hg hV (hθ_pos n) x).le,
        ENNReal.toReal_ofReal (hp_pos x).le] at this
      exact this
    rw [llr_def, hprod, Real.log_mul hq_pos.ne' (hp_pos x).ne']
    ring
  have hlog_int_n : ∀ n,
      Integrable (fun x : Space d ↦ Real.log (p_δ x)) (μθ n : Measure (Space d)) := by
    intro n
    simp_rw [hlog_p_rew]
    exact (g_bcf.integrable _).sub ((hV_int_n n).const_mul α₀)
  have hllr_n_int : ∀ n,
      Integrable (llr (μθ n : Measure (Space d)) μ_δ) (μθ n : Measure (Space d)) := by
    intro n
    rw [integrable_congr (hllr_n n)]
    have h1 : Integrable (fun x : Space d ↦ Real.log (ρθ n x)) (μθ n : Measure (Space d)) := by
      rw [thermalEquilibriumMeasure_eq_withDensity hg hV (hθ_pos n),
        integrable_withDensity_iff (hρθ_meas n).ennreal_ofReal
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      have hrew : (fun x : Space d ↦ Real.log (ρθ n x) * (ENNReal.ofReal (ρθ n x)).toReal) =
          fun x : Space d ↦ ρθ n x * Real.log (ρθ n x) := by
        ext x
        rw [ENNReal.toReal_ofReal (thermalDensity_pos hg hV (hθ_pos n) x).le, mul_comm]
      rw [hrew]
      exact hρθ_log_int n
    exact h1.sub (hlog_int_n n)
  have hkl_n_tend : Tendsto (fun n ↦ (klDiv (μθ n : Measure (Space d)) μ_δ).toReal)
      atTop (𝓝 ((klDiv (μV : Measure (Space d)) μ_δ).toReal)) := by
    have hkl_n_eq : ∀ n, (klDiv (μθ n : Measure (Space d)) μ_δ).toReal =
        (boltzmannEntropy (μθ n : Measure (Space d))).toReal -
          ∫ x : Space d, Real.log (p_δ x) ∂(μθ n : Measure (Space d)) := by
      intro n
      rw [toReal_klDiv (h_ac_n n) (hllr_n_int n), probReal_univ, probReal_univ,
        add_sub_cancel_right, integral_congr_ae (hllr_n n),
        integral_sub (by
          rw [thermalEquilibriumMeasure_eq_withDensity hg hV (hθ_pos n),
            integrable_withDensity_iff (hρθ_meas n).ennreal_ofReal
              (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
          have hrew : (fun x : Space d ↦ Real.log (ρθ n x) * (ENNReal.ofReal (ρθ n x)).toReal) =
              fun x : Space d ↦ ρθ n x * Real.log (ρθ n x) := by
            ext x
            rw [ENNReal.toReal_ofReal (thermalDensity_pos hg hV (hθ_pos n) x).le, mul_comm]
          rw [hrew]
          exact hρθ_log_int n) (hlog_int_n n),
        boltzmannEntropy_eq_integral_of_lt_top (hent_n_lt n), EReal.toReal_coe]
      congr 1
      have hrnn : (μθ n : Measure (Space d)).rnDeriv volume =ᵐ[volume]
          fun x ↦ ENNReal.ofReal (ρθ n x) := by
        rw [thermalEquilibriumMeasure_eq_withDensity hg hV (hθ_pos n)]
        exact Measure.rnDeriv_withDensity₀ volume (hρθ_meas n).ennreal_ofReal.aemeasurable
      have hcoe : (fun x : Space d ↦ ENNReal.ofReal (ρθ n x)) =
          fun x : Space d ↦ (((ρθ n x).toNNReal : ℝ≥0) : ℝ≥0∞) :=
        funext fun _ ↦ (ENNReal.coe_toNNReal ENNReal.ofReal_ne_top).symm
      conv_lhs =>
        rw [thermalEquilibriumMeasure_eq_withDensity hg hV (hθ_pos n), hcoe,
          integral_withDensity_eq_integral_smul (hρθ_meas n).real_toNNReal]
      refine integral_congr_ae ?_
      filter_upwards [hrnn] with x hx
      rw [hx, NNReal.smul_def, Real.coe_toNNReal _ (thermalDensity_pos hg hV (hθ_pos n) x).le,
        ENNReal.toReal_ofReal (thermalDensity_pos hg hV (hθ_pos n) x).le, smul_eq_mul]
    have hkl_V_eq : (klDiv (μV : Measure (Space d)) μ_δ).toReal =
        (boltzmannEntropy (μV : Measure (Space d))).toReal -
          ∫ x : Space d, Real.log (p_δ x) ∂(μV : Measure (Space d)) := by
      have h_ac_V : (μV : Measure (Space d)) ≪ μ_δ := by
        rw [hμV_dens]
        refine Measure.AbsolutelyContinuous.mk fun s hs hms ↦ ?_
        rw [withDensity_apply _ hs, lintegral_eq_zero_iff hp_meas.ennreal_ofReal] at hms
        have hnull : volume s = 0 := by
          have hae : ∀ᵐ x ∂volume.restrict s, False := by
            filter_upwards [hms] with x hx
            exact (ENNReal.ofReal_pos.mpr (hp_pos x)).ne' hx
          rwa [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hae
        rw [withDensity_apply _ hs, Measure.restrict_eq_zero.mpr hnull, lintegral_zero_measure]
      have hrnV : (μV : Measure (Space d)).rnDeriv volume =ᵐ[volume]
          fun x ↦ ENNReal.ofReal (ρV x) := by
        rw [hμV_dens]
        exact Measure.rnDeriv_withDensity₀ volume hρV_meas.ennreal_ofReal.aemeasurable
      have hllr_V : llr (μV : Measure (Space d)) μ_δ =ᵐ[(μV : Measure (Space d))]
          fun x ↦ Real.log (ρV x) - Real.log (p_δ x) := by
        have hrnδ : μ_δ.rnDeriv volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (p_δ x) :=
          Measure.rnDeriv_withDensity₀ volume hp_meas.ennreal_ofReal.aemeasurable
        have hchain : (μV : Measure (Space d)).rnDeriv volume =ᵐ[volume]
            (μV : Measure (Space d)).rnDeriv μ_δ * μ_δ.rnDeriv volume :=
          (Measure.rnDeriv_mul_rnDeriv h_ac_V).symm
        have hlt_top : ∀ᵐ x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (ρV x)),
            (μV : Measure (Space d)).rnDeriv μ_δ x < ⊤ := by
          rw [← hμV_dens]
          exact h_ac_V.ae_le (Measure.rnDeriv_lt_top (μV : Measure (Space d)) μ_δ)
        rw [hμV_dens]
        change ∀ᵐ x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (ρV x)),
          llr (volume.withDensity fun x ↦ ENNReal.ofReal (ρV x)) μ_δ x =
            Real.log (ρV x) - Real.log (p_δ x)
        rw [ae_withDensity_iff hρV_meas.ennreal_ofReal] at hlt_top ⊢
        filter_upwards [hlt_top, hchain, hrnV, hrnδ] with x hlt hc hv hm hpos_enn
        have hne0 : (μV : Measure (Space d)).rnDeriv μ_δ x ≠ 0 := by
          intro h0
          rw [hv, Pi.mul_apply, h0, zero_mul] at hc
          exact hpos_enn hc
        have hq_pos : 0 < ((μV : Measure (Space d)).rnDeriv μ_δ x).toReal :=
          ENNReal.toReal_pos hne0 (hlt hpos_enn).ne
        have hprod : ρV x = ((μV : Measure (Space d)).rnDeriv μ_δ x).toReal * p_δ x := by
          have := congrArg ENNReal.toReal hc
          rw [hv, Pi.mul_apply, hm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hρV_nn x),
            ENNReal.toReal_ofReal (hp_pos x).le] at this
          exact this
        rw [llr_def, ← hμV_dens, hprod, Real.log_mul hq_pos.ne' (hp_pos x).ne']
        ring
      have hlog_int_V :
          Integrable (fun x : Space d ↦ Real.log (p_δ x)) (μV : Measure (Space d)) := by
        simp_rw [hlog_p_rew]
        exact (g_bcf.integrable _).sub
          ((integrable_potential_equilibriumMeasure hg hV).const_mul α₀)
      have hllr_V_int : Integrable (llr (μV : Measure (Space d)) μ_δ) (μV : Measure (Space d)) := by
        rw [integrable_congr hllr_V]
        have h1 : Integrable (fun x : Space d ↦ Real.log (ρV x)) (μV : Measure (Space d)) := by
          rw [hμV_dens, integrable_withDensity_iff hρV_meas.ennreal_ofReal
            (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
          have hrew : (fun x : Space d ↦ Real.log (ρV x) * (ENNReal.ofReal (ρV x)).toReal) =
              fun x : Space d ↦ ρV x * Real.log (ρV x) := by
            ext x; rw [ENNReal.toReal_ofReal (hρV_nn x), mul_comm]
          rw [hrew]
          exact hρV_log
        exact h1.sub hlog_int_V
      rw [toReal_klDiv h_ac_V hllr_V_int, probReal_univ, probReal_univ, add_sub_cancel_right,
        integral_congr_ae hllr_V,
        integral_sub (by
          rw [hμV_dens, integrable_withDensity_iff hρV_meas.ennreal_ofReal
            (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
          have hrew : (fun x : Space d ↦ Real.log (ρV x) * (ENNReal.ofReal (ρV x)).toReal) =
              fun x : Space d ↦ ρV x * Real.log (ρV x) := by
            ext x; rw [ENNReal.toReal_ofReal (hρV_nn x), mul_comm]
          rw [hrew]
          exact hρV_log) hlog_int_V,
        boltzmannEntropy_eq_integral_of_lt_top hent, EReal.toReal_coe]
      congr 1
      have hcoe : (fun x : Space d ↦ ENNReal.ofReal (ρV x)) =
          fun x : Space d ↦ (((ρV x).toNNReal : ℝ≥0) : ℝ≥0∞) :=
        funext fun _ ↦ (ENNReal.coe_toNNReal ENNReal.ofReal_ne_top).symm
      conv_lhs =>
        rw [hμV_dens, hcoe, integral_withDensity_eq_integral_smul hρV_meas.real_toNNReal]
      refine integral_congr_ae ?_
      filter_upwards [hrnV] with x hx
      rw [hx, NNReal.smul_def, Real.coe_toNNReal _ (hρV_nn x), ENNReal.toReal_ofReal (hρV_nn x),
        smul_eq_mul]
    simp_rw [hkl_n_eq, hkl_V_eq]
    exact hent_tend.sub hlog_tend
  -- Pinsker's inequality: `‖ρθ n - p_δ‖_{L^1} ≤ 2 * etvDist(μ_{θ_n}, μ_δ).toReal`
  have hpinsker : ∀ n, (∫ x : Space d, |ρθ n x - p_δ x| ∂volume) ≤
      2 * Real.sqrt (2 * (klDiv (μθ n : Measure (Space d)) μ_δ).toReal) := by
    intro n
    have h_etv_l1 : (∫ x : Space d, |ρθ n x - p_δ x| ∂volume) ≤
        2 * (etvDist (μθ n : Measure (Space d)) μ_δ).toReal := by
      rw [thermalEquilibriumMeasure_eq_withDensity hg hV (hθ_pos n)]
      exact l1_diff_le_two_mul_etvDist (hρθ_meas n)
        (fun x ↦ (thermalDensity_pos hg hV (hθ_pos n) x).le) (hρθ_int n)
        hp_meas (fun x ↦ (hp_pos x).le) hp_int
    have h_etv_kl : (etvDist (μθ n : Measure (Space d)) μ_δ).toReal ≤
        Real.sqrt (2 * (klDiv (μθ n : Measure (Space d)) μ_δ).toReal) := by
      have hp : etvDist (μθ n : Measure (Space d)) μ_δ ^ 2 ≤
          2 * klDiv (μθ n : Measure (Space d)) μ_δ := TauCeti.etvDist_sq_le_two_mul_klDiv
      have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num)
        (ne_top_of_lt (by
          rw [← ENNReal.ofReal_toReal (klDiv_ne_top_iff.mpr ⟨h_ac_n n, hllr_n_int n⟩)]
          exact ENNReal.ofReal_lt_top))) hp
      rw [ENNReal.toReal_pow, ENNReal.toReal_mul] at hreal
      norm_num at hreal
      exact Real.le_sqrt_of_sq_le hreal
    linarith
  have h_rhs_tend : Tendsto (fun n ↦
      (∫ x : Space d, |ρV x - p_δ x| ∂volume) +
        2 * Real.sqrt (2 * (klDiv (μθ n : Measure (Space d)) μ_δ).toReal))
      atTop (𝓝 ((∫ x : Space d, |ρV x - p_δ x| ∂volume) +
        2 * Real.sqrt (2 * (klDiv (μV : Measure (Space d)) μ_δ).toReal))) := by
    exact tendsto_const_nhds.add
      (((Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.mul hkl_n_tend)).const_mul 2)
  have hlim_lt : (∫ x : Space d, |ρV x - p_δ x| ∂volume) +
      2 * Real.sqrt (2 * (klDiv (μV : Measure (Space d)) μ_δ).toReal) < ε := by
    have hsqrt_nn : 0 ≤ Real.sqrt (2 * (klDiv (μV : Measure (Space d)) μ_δ).toReal) :=
      Real.sqrt_nonneg _
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h_rhs_tend.eventually_lt_const hlim_lt)
  refine ⟨N, fun n hn' ↦ ?_⟩
  have hn := hN n hn'
  have htri : (∫ x : Space d, |ρθ n x - ρV x| ∂volume) ≤
      (∫ x : Space d, |ρθ n x - p_δ x| ∂volume) + ∫ x : Space d, |ρV x - p_δ x| ∂volume := by
    calc ∫ x : Space d, |ρθ n x - ρV x| ∂volume
        ≤ ∫ x : Space d, (|ρθ n x - p_δ x| + |ρV x - p_δ x|) ∂volume :=
          integral_mono ((hρθ_int n).sub hρV_int).abs
            (((hρθ_int n).sub hp_int).abs.add (hρV_int.sub hp_int).abs) fun x ↦ by
            simpa [abs_sub_comm (ρV x) (p_δ x)] using abs_sub_le (ρθ n x) (p_δ x) (ρV x)
      _ = (∫ x : Space d, |ρθ n x - p_δ x| ∂volume) + ∫ x : Space d, |ρV x - p_δ x| ∂volume :=
          integral_add ((hρθ_int n).sub hp_int).abs (hρV_int.sub hp_int).abs
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  linarith [hpinsker n]

/-- **Lemma 3.6 (`\label{lem:convergence}`, `L^∞` convergence of potential fields)**:
under `ent[μ_V] < ∞`, `h^{μ_{θ_n}} → h^{μ_V}` uniformly on `ℝ^d` as `θ_n → ∞`. -/
theorem tendsto_potentialField_thermal_uniform {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀)
    (hent : boltzmannEntropy (equilibriumMeasure hg hV : Measure (Space d)) < ⊤)
    {θ : ℕ → ℝ} (hθ : ∀ n, α₀ < θ n) (hθ_top : Tendsto θ atTop atTop) :
    Tendsto
      (fun n ↦
        sSup
          (Set.range fun x : Space d ↦
            |potentialField g (thermalEquilibriumMeasure hg hV (hθ n)) x -
              potentialField g (equilibriumMeasure hg hV) x|))
      atTop (𝓝 0) := by
  let μV := equilibriumMeasure hg hV
  let μθ : ℕ → ProbabilityMeasure (Space d) := fun n ↦ thermalEquilibriumMeasure hg hV (hθ n)
  let ρV : Space d → ℝ := equilibriumDensity hg hV
  let ρθ : ℕ → Space d → ℝ := fun n ↦ thermalDensity hg hV (hθ n)
  have hμV_dens : (μV : Measure (Space d)) = volume.withDensity fun x ↦ ENNReal.ofReal (ρV x) :=
    equilibriumMeasure_eq_withDensity hg hV hent
  have hρV_meas : Measurable ρV := measurable_equilibriumDensity hg hV
  have hρV_nn : ∀ x, 0 ≤ ρV x := equilibriumDensity_nonneg hg hV
  have hρV_int : Integrable ρV volume := integrable_equilibriumDensity hg hV
  have hρθ_meas : ∀ n, Measurable (ρθ n) := fun n ↦ measurable_thermalDensity hg hV (hθ n)
  have hρθ_int : ∀ n, Integrable (ρθ n) volume := fun n ↦ integrable_thermalDensity hg hV (hθ n)
  have hL1 := tendsto_thermalDensity_L1 hg hV hent hθ hθ_top
  have h_pt_bound : ∀ n (x : Space d),
      |potentialField g (μθ n) x - potentialField g μV x| ≤
        g 0 * ∫ y : Space d, |ρθ n y - ρV y| ∂volume := by
    intro n x
    dsimp only [μθ, ρθ]
    have hcoe1 : (fun y : Space d ↦ ENNReal.ofReal (thermalDensity hg hV (hθ n) y)) =
        fun y : Space d ↦ (((thermalDensity hg hV (hθ n) y).toNNReal : ℝ≥0) : ℝ≥0∞) :=
      funext fun _ ↦ (ENNReal.coe_toNNReal ENNReal.ofReal_ne_top).symm
    have hcoe2 : (fun y : Space d ↦ ENNReal.ofReal (ρV y)) =
        fun y : Space d ↦ (((ρV y).toNNReal : ℝ≥0) : ℝ≥0∞) :=
      funext fun _ ↦ (ENNReal.coe_toNNReal ENNReal.ofReal_ne_top).symm
    rw [potentialField_def, potentialField_def,
      thermalEquilibriumMeasure_eq_withDensity hg hV (hθ n), hμV_dens, hcoe1, hcoe2,
      integral_withDensity_eq_integral_smul (measurable_thermalDensity hg hV (hθ n)).real_toNNReal,
      integral_withDensity_eq_integral_smul hρV_meas.real_toNNReal]
    have hrew1 : (fun y : Space d ↦
        (thermalDensity hg hV (hθ n) y).toNNReal • g (x - y)) =
        fun y : Space d ↦ g (x - y) * thermalDensity hg hV (hθ n) y := by
      ext y
      rw [NNReal.smul_def, Real.coe_toNNReal _ (thermalDensity_pos hg hV (hθ n) y).le,
        smul_eq_mul, mul_comm]
    have hrew2 : (fun y : Space d ↦ (ρV y).toNNReal • g (x - y)) =
        fun y : Space d ↦ g (x - y) * ρV y := by
      ext y
      rw [NNReal.smul_def, Real.coe_toNNReal _ (hρV_nn y), smul_eq_mul, mul_comm]
    have hg_cont : Continuous (fun y : Space d ↦ g (x - y)) :=
      hg.continuous.comp (continuous_const.sub continuous_id)
    have hint1 : Integrable (fun y : Space d ↦ g (x - y) * ρθ n y) volume :=
      (hρθ_int n).bdd_mul hg_cont.aestronglyMeasurable
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hg.nonneg _)]; exact hg.le_zero _)
    have hint2 : Integrable (fun y : Space d ↦ g (x - y) * ρV y) volume :=
      hρV_int.bdd_mul hg_cont.aestronglyMeasurable
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hg.nonneg _)]; exact hg.le_zero _)
    rw [hrew1, hrew2, ← integral_sub hint1 hint2]
    have hsub_eq : (fun y : Space d ↦ g (x - y) * ρθ n y - g (x - y) * ρV y) =
        fun y : Space d ↦ g (x - y) * (ρθ n y - ρV y) := by ext y; ring
    rw [hsub_eq, ← Real.norm_eq_abs]
    calc ‖∫ y : Space d, g (x - y) * (ρθ n y - ρV y) ∂volume‖
        ≤ ∫ y : Space d, ‖g (x - y) * (ρθ n y - ρV y)‖ ∂volume := norm_integral_le_integral_norm _
      _ ≤ ∫ y : Space d, g 0 * |ρθ n y - ρV y| ∂volume := by
          refine integral_mono
            ((hint1.sub hint2).congr (ae_of_all _ fun y ↦ by dsimp only [Pi.sub_apply]; ring)).norm
            (((hρθ_int n).sub hρV_int).abs.const_mul (g 0)) fun y ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg.nonneg (x - y))]
          exact mul_le_mul_of_nonneg_right (hg.le_zero (x - y)) (abs_nonneg _)
      _ = g 0 * ∫ y : Space d, |ρθ n y - ρV y| ∂volume := integral_const_mul _ _
  have h_unif_le : ∀ n,
      sSup
        (Set.range fun x : Space d ↦
          |potentialField g (μθ n) x - potentialField g μV x|) ≤
      g 0 * ∫ y : Space d, |ρθ n y - ρV y| ∂volume := by
    intro n
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    exact h_pt_bound n x
  have hnonneg : ∀ n, 0 ≤ sSup
      (Set.range fun x : Space d ↦ |potentialField g (μθ n) x - potentialField g μV x|) := by
    intro n
    refine le_csSup_of_le ⟨g 0 * ∫ y : Space d, |ρθ n y - ρV y| ∂volume, ?_⟩ ⟨0, rfl⟩ (abs_nonneg _)
    rintro _ ⟨x, rfl⟩
    exact h_pt_bound n x
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hnonneg h_unif_le
  simpa using hL1.const_mul (g 0)


end DensityConvergence

end Papers.arxiv_2405_02625
