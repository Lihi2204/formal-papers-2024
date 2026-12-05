module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Chaudhary, Ujjwal Koley, Emil
   Wiedemann, "Dissipative measure-valued solutions and weak-strong uniqueness for the Euler
   alignment system", arXiv:2412.09590, https://arxiv.org/abs/2412.09590, DOI:
   https://doi.org/10.1007/s00028-025-01150-1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.09590/README.md.
-/

public import Papers.arxiv_2412_09590.MomentumLimitPassage

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Tight Weak DMV Convergence and the Remark 3.1 Vacuum-Escape Counterexample

This module formalizes the sharpness analysis of `Remark 3.1` in Section 3 of `arXiv:2412.09590`
under standard Lean axioms:

1. **Repaired `Remark 3.1` (`exists_weakDissipativeMeasureValuedSol_of_tight`)**: if a sequence of
   viscous dissipative weak solutions with $\varepsilon_k > 0$, $\varepsilon_k \to 0$, and bounded
   initial mechanical energy is tight on $(0, T) \times \mathbb{T}^d$ as $U$-valued state maps
   (`IsTightMapSeq`), then a subsequence generates a weak dissipative measure-valued solution
   (`IsWeakDissipativeMeasureValuedSol`, i.e., Definition 2.3 without `\eqref{compatibility second}`
   and `\eqref{supp1}`–`\eqref{supp2}`).
2. **Counterexample to `Remark 3.1` (`erratum_remark_3_1_vacuum_escape_false`)**: on vacuum
   ($\varrho_k \equiv 0$, $\mathbf{u}_k \equiv (k + 1)\mathbf{e}_0$, $m \ge 1$), every iterate
   satisfies `IsViscousDissipativeWeakSol` with zero energy ($E_0 = 0$), yet velocities escape to
   infinity so no subsequence generates any probability Young measure $\nu$ on
   $(0, T) \times \mathbb{T}^d$.

## Source correspondence

- `arXiv:2412.09590` (`main.tex`), Section 2 (`\label{DD1}`) and
  Section 3 (`Remark 3.1`, lines 802–803).

## Formalization notes

- In `arXiv:2412.09590` (`main.tex`), Section 3, `Remark 3.1` asserts
  that `\eqref{Energy estimate}` alone suffices to obtain a dissipative measure-valued solution
  except for `\eqref{compatibility second}` and `\eqref{supp1}`–`\eqref{supp2}`. Without tightness
  where density vanishes, $\varrho_k \equiv 0$, $\mathbf{u}_k \equiv (k + 1)\mathbf{e}_0$
  ($m \ge 1$) refutes Young-measure compactness (`erratum_remark_3_1_vacuum_escape_false`), while
  imposing `IsTightMapSeq` yields `exists_weakDissipativeMeasureValuedSol_of_tight`.
-/

public section

namespace Papers.arxiv_2412_09590

open Filter Function MeasureTheory Set Topology
open scoped CompactlySupported ContDiff ENNReal NNReal RealInnerProductSpace ZeroAtInfty

/-! ### 1. Repaired Remark 3.1: Tight convergence to `IsWeakDissipativeMeasureValuedSol` -/

/-- **Repaired `Remark 3.1`**: If a sequence of viscous dissipative weak solutions with
$\varepsilon_k > 0$, $\varepsilon_k \to 0$, and initial energy bounded by
$\int_{\mathbb{T}^d} \langle (\nu_0)_x; e_\gamma \rangle\,dx$ is tight on
$(0, T) \times \mathbb{T}^d$ as $U$-valued state maps (`IsTightMapSeq`), then a subsequence
generates a weak dissipative measure-valued solution (`IsWeakDissipativeMeasureValuedSol`). -/
theorem exists_weakDissipativeMeasureValuedSol_of_tight {d : ℕ} [NeZero d]
    {T lam γ : ℝ} {m : ℕ}
    {ε : ℕ → ℝ} {ρ₀ε : ℕ → PeriodicTorus d → ℝ}
    {u₀ε : ℕ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    {ρ : ℕ → ℝ → PeriodicTorus d → ℝ}
    {u : ℕ → ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    {ν₀ : PeriodicTorus d → Measure (StateSpace d)}
    (hT : 0 < T) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hγ : 2 ≤ γ)
    (hε_pos : ∀ k, 0 < ε k) (hε_zero : Tendsto ε atTop (𝓝 0))
    (hν₀ : IsYoungMeasure ν₀)
    (hν₀_energy : (∀ᵐ x ∂volume, Integrable (energyIntegrand γ) (ν₀ x)) ∧
      Integrable (fun x : PeriodicTorus d ↦ youngPairing (ν₀ x) (energyIntegrand γ)) volume)
    (hinit_le : ∀ k, ∫ x : PeriodicTorus d,
      ((1 / 2 : ℝ) * ρ₀ε k x * ‖u₀ε k x‖ ^ 2 + pressurePotential γ (ρ₀ε k x)) ≤
        ∫ x : PeriodicTorus d, youngPairing (ν₀ x) (energyIntegrand γ))
    (hinit_ρ : ∀ ψ : C(PeriodicTorus d, ℝ),
      Tendsto (fun k ↦ ∫ x, ρ₀ε k x * ψ x) atTop (𝓝 (∫ x, youngDensity (ν₀ x) * ψ x)))
    (hinit_m : ∀ φ : C(PeriodicTorus d, EuclideanSpace ℝ (Fin d)),
      Tendsto (fun k ↦ ∫ x, ρ₀ε k x * ⟪u₀ε k x, φ x⟫) atTop
        (𝓝 (∫ x, ⟪youngMomentum (ν₀ x), φ x⟫)))
    (hsol : ∀ k, IsViscousDissipativeWeakSol T lam γ (ε k) m (ρ₀ε k) (u₀ε k) (ρ k) (u k))
    (htight : IsTightMapSeq ((volume.restrict (Ioo 0 T)).prod volume)
      (fun k p ↦ mkState (ρ k p.1 p.2) (u k p.1 p.2))) :
    ∃ (φ : ℕ → ℕ) (G : ℕ → Set ℝ)
      (ν : ℝ × PeriodicTorus d → Measure (StateSpace d)) (D : ℝ → ℝ),
      StrictMono φ ∧
      ViscousYoungCWeakLimit T γ
        (∫ x : PeriodicTorus d, youngPairing (ν₀ x) (energyIntegrand γ))
        (fun k ↦ ρ (φ k)) (fun k ↦ u (φ k)) G ν ∧
      IsWeakDissipativeMeasureValuedSol T lam γ ν₀ ν D := by
  let E₀ : ℝ := ∫ x : PeriodicTorus d, youngPairing (ν₀ x) (energyIntegrand γ)
  have hE₀ : 0 ≤ E₀ := integral_nonneg fun x ↦ by
    rw [youngPairing_apply]; exact integral_nonneg (energyIntegrand_nonneg (by linarith))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp hε_zero).2 1 zero_lt_one)
  let ψ₀ : ℕ → ℕ := fun k ↦ k + N₀
  have hψ₀ : StrictMono ψ₀ := fun _ _ hab ↦ Nat.add_lt_add_right hab N₀
  have hε₀_pos : ∀ k, 0 < ε (ψ₀ k) := fun k ↦ hε_pos (ψ₀ k)
  have hε₀_le : ∀ k, ε (ψ₀ k) ≤ 1 := fun k ↦ (hN₀ (ψ₀ k) (Nat.le_add_left N₀ k)).le
  obtain ⟨φ₁, G₁, ν, hφ₁, hlim₁⟩ := exists_subseq_young_cweak_limit hT hlam0 hlam1 hγ hE₀
    hε₀_pos hε₀_le (fun k ↦ hinit_le (ψ₀ k)) (fun k ↦ hsol (ψ₀ k)) (htight.subseq ψ₀)
  let ψ₁ : ℕ → ℕ := fun k ↦ ψ₀ (φ₁ k)
  have hψ₁ : StrictMono ψ₁ := hψ₀.comp hφ₁
  have hnl_int₁ : ∀ k, IntegrableOn (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
      ρ (ψ₁ k) q.1 q.2.1 * ρ (ψ₁ k) q.1 q.2.2 *
        ‖u (ψ₁ k) q.1 q.2.1 - u (ψ₁ k) q.1 q.2.2‖ ^ 2 *
        periodicFracKernel lam (q.2.1 - q.2.2)) (Ioo 0 T ×ˢ univ) volume :=
    fun k ↦ (hsol (ψ₁ k)).nonlocal_diss_integrable
  have hnl_bd₁ : ∀ k, (1 / 2 : ℝ) *
      ∫ q : ℝ × PeriodicTorus d × PeriodicTorus d in Ioo 0 T ×ˢ univ,
        ρ (ψ₁ k) q.1 q.2.1 * ρ (ψ₁ k) q.1 q.2.2 *
          ‖u (ψ₁ k) q.1 q.2.1 - u (ψ₁ k) q.1 q.2.2‖ ^ 2 *
          periodicFracKernel lam (q.2.1 - q.2.2) ≤ E₀ := fun k ↦ by
    obtain ⟨_, _, _, _, _, _, hbd, _, _⟩ := viscous_apriori_bounds hT hγ (hε_pos (ψ₁ k)) hE₀
      (hinit_le (ψ₁ k)) (hsol (ψ₁ k))
    exact hbd
  obtain ⟨φ₂, d_E, D_nl, D, rM, hφ₂, hdef⟩ := exists_extracted_defect_subseq hT hlam0 hlam1 hγ
    hE₀ hlim₁ hnl_int₁ hnl_bd₁
  let φ_tot : ℕ → ℕ := fun k ↦ ψ₁ (φ₂ k)
  have hφ_tot : StrictMono φ_tot := hψ₁.comp hφ₂
  obtain ⟨_, hν₀_m⟩ := integrable_youngDensity_youngMomentum_of_energy hγ hν₀ hν₀_energy
  obtain ⟨hnl_lim_on, _⟩ := nonlocal_dissipation_limit_integrable hT hlam0 hlam1 hγ hE₀ hlim₁
    hnl_int₁ hnl_bd₁
  refine ⟨φ_tot, fun k ↦ G₁ (φ₂ k), ν, D, hφ_tot, hlim₁.subseq hφ₂, ?_⟩
  refine
    { young_ν := hlim₁.young_ν
      young_ν₀ := hν₀
      init_energy_integrable := hν₀_energy
      energy_bdd := ?_
      D_meas := hdef.D_meas
      D_nonneg := Eventually.of_forall hdef.D_nonneg
      D_bdd := ⟨3 * E₀, by positivity, hdef.D_bdd⟩
      continuity_defect := ?_
      momentum_defect := ?_
      nonlocal_diss_integrable := hnl_lim_on
      energy_ineq := ?_ }
  · -- `energy_bdd` (`\eqref{boundedness}`)
    let C_e : ℝ := max (γ - 1) 2
    refine ⟨C_e * E₀, by positivity, ?_⟩
    filter_upwards [hlim₁.energy_bdd_slice] with t ⟨ht_z, ht_x, ht_le⟩
    have hz_int : ∀ᵐ x ∂volume, Integrable
        (fun z : StateSpace d ↦ stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2)
        (ν (t, x)) := by
      filter_upwards [ht_z] with x hxE
      refine (hxE.const_mul C_e).mono'
        (((continuous_stateDensity d).rpow_const fun _ ↦ Or.inr (by linarith)).add
          ((continuous_stateDensity d).mul
            ((continuous_stateVel d).norm.pow 2))).aestronglyMeasurable
        (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (add_nonneg (Real.rpow_nonneg (stateDensity_nonneg z) γ)
        (mul_nonneg (stateDensity_nonneg z) (sq_nonneg _)))]
      exact stateDensity_rpow_add_vel_sq_le_energyIntegrand hγ z
    have hsm_x : StronglyMeasurable (fun x : PeriodicTorus d ↦ youngPairing (ν (t, x))
        (fun z ↦ stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2)) := by
      have hyt : IsYoungMeasure (fun x : PeriodicTorus d ↦ ν (t, x)) :=
        hlim₁.young_ν.comp_measurable (measurable_const.prodMk measurable_id)
      exact hyt.stronglyMeasurable_youngPairing
        (((continuous_stateDensity d).rpow_const fun _ ↦ Or.inr (by linarith)).add
          ((continuous_stateDensity d).mul
            ((continuous_stateVel d).norm.pow 2))).stronglyMeasurable
    have hx_bd : ∀ᵐ x ∂volume,
        youngPairing (ν (t, x))
          (fun z ↦ stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2) ≤
        C_e * youngPairing (ν (t, x)) (energyIntegrand γ) := by
      filter_upwards [ht_z, hz_int] with x hxE hx_i
      rw [← youngPairing_const_mul]
      exact youngPairing_mono_ae hx_i (hxE.const_mul C_e)
        (Eventually.of_forall fun z ↦ stateDensity_rpow_add_vel_sq_le_energyIntegrand hγ z)
    have hx_int : Integrable (fun x : PeriodicTorus d ↦ youngPairing (ν (t, x))
        (fun z ↦ stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2)) volume := by
      refine (ht_x.const_mul C_e).mono' hsm_x.aestronglyMeasurable ?_
      filter_upwards [hx_bd] with x hx
      rw [Real.norm_of_nonneg (by
        rw [youngPairing_apply]
        exact integral_nonneg fun z ↦ add_nonneg (Real.rpow_nonneg (stateDensity_nonneg z) γ)
          (mul_nonneg (stateDensity_nonneg z) (sq_nonneg _)))]
      exact hx
    refine ⟨hz_int, hx_int, ?_⟩
    calc ∫ x : PeriodicTorus d, youngPairing (ν (t, x))
          (fun z ↦ stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2)
        ≤ ∫ x : PeriodicTorus d, C_e * youngPairing (ν (t, x)) (energyIntegrand γ) :=
          integral_mono_ae hx_int (ht_x.const_mul C_e) hx_bd
      _ = C_e * ∫ x : PeriodicTorus d, youngPairing (ν (t, x)) (energyIntegrand γ) :=
          integral_const_mul _ _
      _ ≤ C_e * E₀ := mul_le_mul_of_nonneg_left ht_le (by positivity)
  · -- `continuity_defect` (`rC = 0`, `χ = 0`)
    refine ⟨0, 0, integrableOn_zero, Eventually.of_forall fun _ ↦ le_rfl, fun ψ hψ ↦ ?_⟩
    refine ⟨by simp, Eventually.of_forall fun _ ↦ by simp, ?_⟩
    have hc := continuity_equation_passage hT hγ hE₀
      (fun f ↦ (hinit_ρ f).comp hψ₁.tendsto_atTop) (fun k ↦ hsol (ψ₁ k)) hlim₁ hψ
    filter_upwards [hc] with τ hτ
    simp [hτ]
  · -- `momentum_defect` (`rM`, `ξ = d^2 * (γ + 3)`)
    let ξ : ℝ → ℝ := fun _ ↦ (d : ℝ) ^ 2 * (γ + 3)
    refine ⟨rM, ξ, integrableOn_const (by simp : volume (Ioo 0 T) < ⊤).ne,
      Eventually.of_forall fun _ ↦ by positivity, fun φ hφ ↦ ?_⟩
    refine ⟨(hdef.reynolds_limit φ hφ).1, (hdef.reynolds_limit φ hφ).2.1, ?_⟩
    exact momentum_equation_passage hT hlam0 hlam1 hγ hE₀
      (fun k ↦ hε_pos (ψ₁ k)) (hε_zero.comp hψ₁.tendsto_atTop)
      (fun k ↦ hinit_le (ψ₁ k)) (fun f ↦ (hinit_m f).comp hψ₁.tendsto_atTop)
      (fun k ↦ hsol (ψ₁ k)) hlim₁ hnl_int₁ hnl_bd₁ hφ₂ hdef hν₀_m hφ
  · -- `energy_ineq` (`\eqref{dmvEI}`)
    let μ_T : Measure ℝ := volume.restrict (Ioo 0 T)
    have : IsFiniteMeasure μ_T :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    let NL_lim : ℝ → ℝ := fun t ↦ ∫ p : PeriodicTorus d × PeriodicTorus d,
      youngPairing (binaryTensorYoungMeasure ν (t, p))
        (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
        periodicFracKernel lam (p.1 - p.2)
    have hNL_lim_P : Integrable (uncurry fun t (p : PeriodicTorus d × PeriodicTorus d) ↦
        youngPairing (binaryTensorYoungMeasure ν (t, p))
          (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
          periodicFracKernel lam (p.1 - p.2)) (μ_T.prod volume) := by
      have hi := hnl_lim_on; rwa [IntegrableOn, volume_restrict_Ioo_prod_univ] at hi
    have hNL_cum_int : Integrable (fun τ ↦ ∫ t in Ioo 0 τ, NL_lim t) μ_T :=
      (integrableOn_cumul_and_fubini hT hNL_lim_P.integral_prod_left).1
    have hD_int : Integrable D μ_T :=
      (integrable_const (3 * E₀)).mono' hdef.D_meas
        (hdef.D_bdd.mono fun τ hτ ↦ by rw [Real.norm_of_nonneg (hdef.D_nonneg τ)]; exact hτ)
    have hdE_int : Integrable d_E μ_T :=
      (integrable_const (2 * E₀)).mono' hdef.d_E_meas.aestronglyMeasurable
        ((ae_restrict_of_ae hdef.d_E_bdd).mono fun τ hτ ↦ by
          rw [Real.norm_of_nonneg (hdef.d_E_nonneg τ)]; exact hτ)
    have hDnl_int : Integrable D_nl μ_T :=
      (integrable_const E₀).mono' hdef.D_nl_meas.aestronglyMeasurable
        (Eventually.of_forall fun τ ↦ by
          rw [Real.norm_of_nonneg (hdef.D_nl_nonneg τ)]; exact hdef.D_nl_bdd τ)
    let A_lim : ℝ → ℝ := fun τ ↦
      (∫ x : PeriodicTorus d, youngPairing (ν (τ, x)) (energyIntegrand γ)) + d_E τ
    let B_lim : ℝ → ℝ := fun τ ↦ (1 / 2 : ℝ) * (∫ t in Ioo 0 τ, NL_lim t) + D_nl τ
    have hA_int : Integrable A_lim μ_T :=
      int_add_fn hlim₁.energy_integrable_prod.integral_prod_left hdE_int
    have hB_int : Integrable B_lim μ_T :=
      int_add_fn (hNL_cum_int.const_mul (1 / 2 : ℝ)) hDnl_int
    let g₁ : ℝ → ℝ := fun τ ↦
      (∫ x : PeriodicTorus d, youngPairing (ν (τ, x)) (energyIntegrand γ)) +
        (1 / 2 : ℝ) * (∫ t in Ioo 0 τ, NL_lim t) + D τ
    have hg₁_eq : ∀ τ, g₁ τ = A_lim τ + B_lim τ := fun τ ↦ by
      dsimp only [g₁, A_lim, B_lim]; rw [hdef.D_eq τ]; ring
    have hg₁_nn : 0 ≤ᵐ[μ_T] g₁ := Eventually.of_forall fun τ ↦ by
      have h1 : 0 ≤ ∫ x : PeriodicTorus d, youngPairing (ν (τ, x)) (energyIntegrand γ) :=
        integral_nonneg fun x ↦ by
          rw [youngPairing_apply]; exact integral_nonneg (energyIntegrand_nonneg (by linarith))
      have h2 : 0 ≤ (1 / 2 : ℝ) * ∫ t in Ioo 0 τ, NL_lim t :=
        mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun t _ ↦
          integral_nonneg fun p ↦ mul_nonneg (by
            rw [youngPairing_apply]
            exact integral_nonneg fun w ↦ mul_nonneg
              (mul_nonneg (stateDensity_nonneg w.1) (stateDensity_nonneg w.2)) (sq_nonneg _))
            (periodicFracKernel_nonneg lam _))
      exact add_nonneg (add_nonneg h1 h2) (hdef.D_nonneg τ)
    have hg₁_int : Integrable g₁ μ_T :=
      (int_add_fn hA_int hB_int).congr (Eventually.of_forall fun τ ↦ (hg₁_eq τ).symm)
    refine ae_le_of_forall_compactlySupported_integral_le hg₁_nn
      (Eventually.of_forall fun _ ↦ hE₀) hg₁_int (integrable_const E₀) fun f hf_nn ↦ ?_
    let Bf : ℝ := ‖f.toBoundedContinuousFunction‖
    have hf_bd : ∀ τ, ‖f τ‖ ≤ Bf :=
      fun τ ↦ BoundedContinuousFunction.norm_coe_le_norm f.toBoundedContinuousFunction τ
    let A_k : ℕ → ℝ → ℝ := fun k τ ↦ ∫ x : PeriodicTorus d,
      ((1 / 2 : ℝ) * ρ (φ_tot k) τ x * ‖u (φ_tot k) τ x‖ ^ 2 +
        pressurePotential γ (ρ (φ_tot k) τ x))
    let B_k : ℕ → ℝ → ℝ := fun k τ ↦ (1 / 2 : ℝ) *
      ∫ t in Ioo 0 τ, ∫ p : PeriodicTorus d × PeriodicTorus d,
        ρ (φ_tot k) t p.1 * ρ (φ_tot k) t p.2 *
          ‖u (φ_tot k) t p.1 - u (φ_tot k) t p.2‖ ^ 2 * periodicFracKernel lam (p.1 - p.2)
    have hBk_nn : ∀ k, ∀ᵐ τ ∂μ_T, 0 ≤ B_k k τ := fun k ↦
      (ae_restrict_mem measurableSet_Ioo).mono fun τ hτ ↦
        mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun t ht ↦
          integral_nonneg fun p ↦ by
            have ht_cc : t ∈ Icc 0 T := ⟨ht.1.le, (ht.2.trans hτ.2).le⟩
            exact mul_nonneg (mul_nonneg (mul_nonneg ((hsol (φ_tot k)).ρ_nonneg t ht_cc p.1)
              ((hsol (φ_tot k)).ρ_nonneg t ht_cc p.2)) (sq_nonneg _))
              (periodicFracKernel_nonneg lam _))
    have hBk_int : ∀ k, Integrable (B_k k) μ_T := fun k ↦ by
      have hi : Integrable (uncurry fun t (p : PeriodicTorus d × PeriodicTorus d) ↦
          ρ (φ_tot k) t p.1 * ρ (φ_tot k) t p.2 *
            ‖u (φ_tot k) t p.1 - u (φ_tot k) t p.2‖ ^ 2 *
            periodicFracKernel lam (p.1 - p.2)) (μ_T.prod volume) := by
        have h0 := hnl_int₁ (φ₂ k); rwa [IntegrableOn, volume_restrict_Ioo_prod_univ] at h0
      exact (integrableOn_cumul_and_fubini hT hi.integral_prod_left).1.const_mul (1 / 2 : ℝ)
    have hAkBk_le : ∀ k, ∀ᵐ τ ∂μ_T, A_k k τ + B_k k τ ≤ E₀ := fun k ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, (hsol (φ_tot k)).energy_ineq]
        with τ _ hτ_ineq
      have hlap_nn : 0 ≤ ε (φ_tot k) * ∫ t in Ioo 0 τ, ∫ x : PeriodicTorus d,
          ‖weakIteratedLaplacian m (u (φ_tot k) t) x‖ ^ 2 :=
        mul_nonneg (hε_pos (φ_tot k)).le (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
          integral_nonneg fun _ ↦ sq_nonneg _)
      have hinit_k := hinit_le (φ_tot k)
      dsimp only [A_k, B_k]; linarith
    have hAk_int : ∀ k, Integrable (A_k k) μ_T := fun k ↦ by
      have hρ_m : AEStronglyMeasurable (uncurry (ρ (φ_tot k))) (μ_T.prod volume) := by
        rw [← volume_restrict_Ioo_prod_univ]; exact (hsol (φ_tot k)).ρ_meas
      have hu_m : AEStronglyMeasurable (uncurry (u (φ_tot k))) (μ_T.prod volume) := by
        rw [← volume_restrict_Ioo_prod_univ]; exact (hsol (φ_tot k)).u_meas
      have hp_cont : Continuous (fun s : ℝ ↦ pressurePotential γ s) := by
        have h : (fun s : ℝ ↦ pressurePotential γ s) = fun s ↦ pressure γ s / (γ - 1) :=
          funext fun s ↦ pressurePotential_eq_pressure_div γ s
        rw [h]; exact (continuous_pressure (by linarith : 0 ≤ γ)).div_const (γ - 1)
      have hE_m : AEStronglyMeasurable (uncurry fun τ (x : PeriodicTorus d) ↦
          (1 / 2 : ℝ) * ρ (φ_tot k) τ x * ‖u (φ_tot k) τ x‖ ^ 2 +
            pressurePotential γ (ρ (φ_tot k) τ x)) (μ_T.prod volume) :=
        ((hρ_m.const_mul (1 / 2 : ℝ)).mul (hu_m.norm.pow 2)).add
          (hp_cont.comp_aestronglyMeasurable hρ_m)
      refine (integrable_const E₀).mono' hE_m.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hBk_nn k, hAkBk_le k]
        with τ hτ hB_nn hle_τ
      have hA_nn : 0 ≤ A_k k τ := integral_nonneg fun x ↦
        add_nonneg (mul_nonneg (mul_nonneg (by positivity)
          ((hsol (φ_tot k)).ρ_nonneg τ (Ioo_subset_Icc_self hτ) x)) (sq_nonneg _))
          (pressurePotential_nonneg (by linarith : 1 < γ) _)
      rw [Real.norm_of_nonneg hA_nn]; linarith
    have hfBk_le : ∀ k, ∫ τ, f τ * B_k k τ ∂μ_T ≤
        (∫ τ, f τ * E₀ ∂μ_T) - ∫ τ, f τ * A_k k τ ∂μ_T := fun k ↦ by
      have hiA : Integrable (fun τ ↦ f τ * A_k k τ) μ_T :=
        (hAk_int k).bdd_mul f.continuous.aestronglyMeasurable (Eventually.of_forall hf_bd)
      have hiB : Integrable (fun τ ↦ f τ * B_k k τ) μ_T :=
        (hBk_int k).bdd_mul f.continuous.aestronglyMeasurable (Eventually.of_forall hf_bd)
      have hiE : Integrable (fun τ ↦ f τ * E₀) μ_T :=
        (integrable_const E₀).bdd_mul f.continuous.aestronglyMeasurable
          (Eventually.of_forall hf_bd)
      have hsum : (∫ τ, f τ * A_k k τ ∂μ_T) + ∫ τ, f τ * B_k k τ ∂μ_T ≤
          ∫ τ, f τ * E₀ ∂μ_T := by
        rw [← integral_add_fn' hiA hiB]
        refine integral_mono_ae (int_add_fn hiA hiB) hiE ((hAkBk_le k).mono fun τ hle_τ ↦ ?_)
        dsimp only; rw [← mul_add]
        exact mul_le_mul_of_nonneg_left hle_τ (hf_nn τ)
      linarith
    let U_rhs : ℕ → ℝ := fun k ↦ (∫ τ, f τ * E₀ ∂μ_T) - ∫ τ, f τ * A_k k τ ∂μ_T
    let L_rhs : ℝ := (∫ τ, f τ * E₀ ∂μ_T) - ∫ τ, f τ * A_lim τ ∂μ_T
    have htend_U : Tendsto U_rhs atTop (𝓝 L_rhs) :=
      tendsto_const_nhds.sub (hdef.energy_time_tendsto f)
    have hL_nn : 0 ≤ L_rhs := ge_of_tendsto htend_U (Eventually.of_forall fun k ↦
      (integral_nonneg_of_ae ((hBk_nn k).mono fun τ hB ↦ mul_nonneg (hf_nn τ) hB)).trans
        (hfBk_le k))
    have hfB_int : Integrable (fun τ ↦ f τ * B_lim τ) μ_T :=
      hB_int.bdd_mul f.continuous.aestronglyMeasurable (Eventually.of_forall hf_bd)
    have hfB_nn : ∀ τ, 0 ≤ f τ * B_lim τ := fun τ ↦
      mul_nonneg (hf_nn τ) (add_nonneg (mul_nonneg (by positivity)
        (setIntegral_nonneg measurableSet_Ioo fun t _ ↦ integral_nonneg fun p ↦
          mul_nonneg (by
            rw [youngPairing_apply]
            exact integral_nonneg fun w ↦ mul_nonneg
              (mul_nonneg (stateDensity_nonneg w.1) (stateDensity_nonneg w.2)) (sq_nonneg _))
            (periodicFracKernel_nonneg lam _))) (hdef.D_nl_nonneg τ))
    have hB_enn : ENNReal.ofReal (∫ τ, f τ * B_lim τ ∂μ_T) ≤ ENNReal.ofReal L_rhs := by
      rw [ofReal_integral_eq_lintegral_ofReal hfB_int (Eventually.of_forall hfB_nn)]
      have hae_liminf : ∀ᵐ τ ∂μ_T, ENNReal.ofReal (f τ * B_lim τ) ≤
          Filter.liminf (fun k ↦ ENNReal.ofReal (f τ * B_k k τ)) atTop := by
        filter_upwards [hdef.nonlocal_cumul_liminf] with τ hτ_lsc
        rw [ENNReal.ofReal_mul (hf_nn τ)]
        set c := ENNReal.ofReal (f τ)
        calc c * ENNReal.ofReal (B_lim τ)
            ≤ c * Filter.liminf (fun k ↦ ENNReal.ofReal (B_k k τ)) atTop :=
              mul_le_mul_of_nonneg_left hτ_lsc zero_le
          _ = c * ⨆ n : ℕ, ⨅ k ≥ n, ENNReal.ofReal (B_k k τ) := by
              rw [Filter.liminf_eq_iSup_iInf_of_nat]
          _ = ⨆ n : ℕ, c * (⨅ k ≥ n, ENNReal.ofReal (B_k k τ)) := ENNReal.mul_iSup _ _
          _ ≤ ⨆ n : ℕ, ⨅ k ≥ n, (c * ENNReal.ofReal (B_k k τ)) :=
              iSup_mono fun n ↦ le_iInf fun k ↦ le_iInf fun hk ↦
                mul_le_mul_of_nonneg_left (iInf_le_of_le k (iInf_le _ hk)) zero_le
          _ = ⨆ n : ℕ, ⨅ k ≥ n, ENNReal.ofReal (f τ * B_k k τ) :=
              iSup_congr fun _ ↦ iInf_congr fun _ ↦ iInf_congr fun _ ↦
                (ENNReal.ofReal_mul (hf_nn τ)).symm
          _ = Filter.liminf (fun k ↦ ENNReal.ofReal (f τ * B_k k τ)) atTop :=
              (Filter.liminf_eq_iSup_iInf_of_nat).symm
      have hfatou : ∫⁻ τ, Filter.liminf (fun k ↦ ENNReal.ofReal (f τ * B_k k τ)) atTop ∂μ_T ≤
          Filter.liminf (fun k ↦ ∫⁻ τ, ENNReal.ofReal (f τ * B_k k τ) ∂μ_T) atTop :=
        lintegral_liminf_le' fun k ↦
          ((hBk_int k).bdd_mul f.continuous.aestronglyMeasurable
            (Eventually.of_forall hf_bd)).aemeasurable.ennreal_ofReal
      have hlim_le : Filter.liminf (fun k ↦ ∫⁻ τ, ENNReal.ofReal (f τ * B_k k τ) ∂μ_T) atTop ≤
          ENNReal.ofReal L_rhs := by
        have ht_enn : Tendsto (fun k ↦ ENNReal.ofReal (U_rhs k)) atTop
            (𝓝 (ENNReal.ofReal L_rhs)) :=
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_U
        rw [← ht_enn.liminf_eq]
        refine Filter.liminf_le_liminf (Eventually.of_forall fun k ↦ ?_)
        have hiB : Integrable (fun τ ↦ f τ * B_k k τ) μ_T :=
          (hBk_int k).bdd_mul f.continuous.aestronglyMeasurable (Eventually.of_forall hf_bd)
        rw [← ofReal_integral_eq_lintegral_ofReal hiB
          ((hBk_nn k).mono fun τ hB ↦ mul_nonneg (hf_nn τ) hB)]
        exact ENNReal.ofReal_le_ofReal (hfBk_le k)
      exact (lintegral_mono_ae hae_liminf).trans (hfatou.trans hlim_le)
    have hfB_le : ∫ τ, f τ * B_lim τ ∂μ_T ≤ L_rhs :=
      (ENNReal.ofReal_le_ofReal_iff hL_nn).mp hB_enn
    have hiA_lim : Integrable (fun τ ↦ f τ * A_lim τ) μ_T :=
      hA_int.bdd_mul f.continuous.aestronglyMeasurable (Eventually.of_forall hf_bd)
    have hsplit_g1 : ∫ τ, f τ * g₁ τ ∂μ_T =
        (∫ τ, f τ * A_lim τ ∂μ_T) + ∫ τ, f τ * B_lim τ ∂μ_T := by
      rw [← integral_add_fn' hiA_lim hfB_int]
      exact integral_congr_ae (Eventually.of_forall fun τ ↦ by
        dsimp only; rw [hg₁_eq τ, mul_add])
    rw [hsplit_g1]; dsimp only [L_rhs] at hfB_le; linarith

/-! ### 2. Counterexample to Remark 3.1: Vacuum velocity escape (`E₀ = 0`, `1 ≤ m`) -/

private lemma weakIteratedLaplacian_const_eq_zero {d : ℕ} {m : ℕ} (hm : 1 ≤ m)
    (c : EuclideanSpace ℝ (Fin d)) :
    weakIteratedLaplacian m (fun _ : PeriodicTorus d ↦ c) = 0 := by
  have hpd_const : ∀ (v : EuclideanSpace ℝ (Fin d)) (j : Fin d) (x : PeriodicTorus d),
      torusPartDeriv j (fun _ : PeriodicTorus d ↦ v) x = 0 := fun v j x ↦ by
    have hl : torusLift (fun _ : PeriodicTorus d ↦ v) = fun _ : EuclideanSpace ℝ (Fin d) ↦ v :=
      funext fun y ↦ torusLift_def _ y
    rw [torusPartDeriv_def, hl, (hasFDerivAt_const v (torusCenteredRep x)).fderiv, zero_apply]
  have hlap_const : ∀ v : EuclideanSpace ℝ (Fin d),
      torusLaplacian (fun _ : PeriodicTorus d ↦ v) = 0 := fun v ↦ by
    ext x i
    rw [torusLaplacian_apply]
    have hsum :
        (∑ j : Fin d, torusPartDeriv j (torusPartDeriv j (fun _ : PeriodicTorus d ↦ v)) x) =
        0 := Finset.sum_eq_zero fun j _ ↦ by
      have h1 : torusPartDeriv j (fun _ : PeriodicTorus d ↦ v) = fun _ ↦ 0 :=
        funext (hpd_const v j)
      rw [h1, hpd_const 0 j x]
    rw [hsum]; rfl
  have hit_zero : ∀ n : ℕ,
      iteratedTorusLaplacian n (0 : PeriodicTorus d → EuclideanSpace ℝ (Fin d)) = 0 := by
    intro n
    induction n with
    | zero => exact iteratedTorusLaplacian_zero 0
    | succ n ih => rw [iteratedTorusLaplacian_succ, ih]; exact hlap_const 0
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_one.mpr hm
  rw [(isSmoothTorus_const c).weakIteratedLaplacian_eq (m' + 1), iteratedTorusLaplacian_succ,
    ← iteratedTorusLaplacian_torusLaplacian_comm m', hlap_const c, hit_zero m']

/-- **Counterexample to `Remark 3.1` (`arXiv:2412.09590`, Section 3)**: For $d \ge 1$, $T > 0$,
$\lambda \in (0, 1)$, $\gamma \ge 2$, hyperviscosity order $m \ge 1$, and any viscosity sequence
$\varepsilon_k \ge 0$, there exists a sequence $(\varrho_k, \mathbf{u}_k)$ of viscous dissipative
weak solutions (`IsViscousDissipativeWeakSol`) with zero initial data $(\varrho_0, \mathbf{u}_0) =
(0, 0)$ and zero initial energy ($E_0 = 0$) such that **no** subsequence generates **any**
probability Young measure $\nu$ on $(0, T) \times \mathbb{T}^d$, refuting the claim in Remark 3.1
that `\eqref{Energy estimate}` alone yields a weak dissipative measure-valued solution without a
tightness hypothesis. -/
theorem erratum_remark_3_1_vacuum_escape_false {d : ℕ} [NeZero d] {T lam γ : ℝ} {m : ℕ}
    (hT : 0 < T) (_hlam0 : 0 < lam) (_hlam1 : lam < 1) (hγ : 2 ≤ γ) (hm : 1 ≤ m)
    (ε : ℕ → ℝ) (_hε_nn : ∀ k, 0 ≤ ε k) :
    ∃ (ρ : ℕ → ℝ → PeriodicTorus d → ℝ)
      (u : ℕ → ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)),
      (∀ k, IsViscousDissipativeWeakSol T lam γ (ε k) m
        (fun _ ↦ 0) (fun _ ↦ 0) (ρ k) (u k)) ∧
      (∫ _x : PeriodicTorus d,
        ((1 / 2 : ℝ) * (0 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2 +
          pressurePotential γ 0) = 0) ∧
      ¬ ∃ (φ : ℕ → ℕ) (ν : ℝ × PeriodicTorus d → Measure (StateSpace d)),
        StrictMono φ ∧ IsYoungMeasure ν ∧
        ∀ (f : C₀(StateSpace d, ℝ)) (h : ℝ × PeriodicTorus d → ℝ),
          Integrable h ((volume.restrict (Ioo 0 T)).prod volume) →
          Tendsto (fun k ↦ ∫ p, h p * f (mkState (ρ (φ k) p.1 p.2) (u (φ k) p.1 p.2))
            ∂((volume.restrict (Ioo 0 T)).prod volume))
            atTop (𝓝 (∫ p, h p * youngPairing (ν p) f
              ∂((volume.restrict (Ioo 0 T)).prod volume))) := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  let ρ_vac : ℕ → ℝ → PeriodicTorus d → ℝ := fun _ _ _ ↦ 0
  let u_vac : ℕ → ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d) :=
    fun k _ _ ↦ ((k : ℝ) + 1) • e₀
  have hγ_ne : γ ≠ 0 := by linarith
  have hp0 : pressurePotential γ 0 = 0 := by
    rw [pressurePotential_eq_pressure_div, pressure_zero hγ_ne, zero_div]
  refine ⟨ρ_vac, u_vac, fun k ↦ ?_, by simp [hp0], ?_⟩
  · -- Each `(ρ_vac k, u_vac k)` is an `IsViscousDissipativeWeakSol` with `E₀ = 0`
    have hlap0 : ∀ t : ℝ, weakIteratedLaplacian m (u_vac k t) = 0 :=
      fun _ ↦ weakIteratedLaplacian_const_eq_zero hm (((k : ℝ) + 1) • e₀)
    refine
      { ρ_meas := aestronglyMeasurable_const
        u_meas := aestronglyMeasurable_const
        ρ_nonneg := fun _ _ _ ↦ le_rfl
        ρ₀ε_nonneg := fun _ ↦ le_rfl
        init_energy_integrable :=
          (integrable_const (0 : ℝ)).congr (Eventually.of_forall fun _ ↦ by simp [hp0])
        ρ_bdd := ⟨0, le_rfl, fun _ _ ↦ ⟨(integrable_const (0 : ℝ)).congr
            (Eventually.of_forall fun _ ↦ by simp [ρ_vac, Real.zero_rpow hγ_ne]),
          by simp [ρ_vac, Real.zero_rpow hγ_ne]⟩⟩
        u_h2m := Eventually.of_forall fun _ ↦ (isSmoothTorus_const _).memTorusH2m m
        lap_meas := by
          have h : (uncurry fun t x ↦ weakIteratedLaplacian m (u_vac k t) x) = fun _ ↦ 0 := by
            ext ⟨t, x⟩; simp [hlap0 t]
          rw [h]; exact aestronglyMeasurable_const
        lap_L2 := by
          have h : (uncurry fun t x ↦ ‖weakIteratedLaplacian m (u_vac k t) x‖ ^ 2) = fun _ ↦ 0 := by
            ext ⟨t, x⟩; simp [hlap0 t]
          rw [h]; exact integrableOn_zero
        nonlocal_diss_integrable := by
          have h : (uncurry fun t (p : PeriodicTorus d × PeriodicTorus d) ↦
              ρ_vac k t p.1 * ρ_vac k t p.2 *
                ‖u_vac k t p.1 - u_vac k t p.2‖ ^ 2 *
                periodicFracKernel lam (p.1 - p.2)) = fun _ ↦ 0 := by
            ext ⟨t, p⟩; simp [ρ_vac]
          rw [h]; exact integrableOn_zero
        energy_integrable := Eventually.of_forall fun _ ↦
          (integrable_const (0 : ℝ)).congr (Eventually.of_forall fun _ ↦ by simp [ρ_vac, hp0])
        continuity_eq := fun _ _ _ _ ↦ by simp [ρ_vac]
        momentum_eq := fun _ _ _ _ ↦ by simp [ρ_vac, hlap0, pressure_zero hγ_ne]
        energy_ineq := Eventually.of_forall fun _ ↦ by
          simp [ρ_vac, hlap0, hp0] }
  · -- No subsequence generates any probability Young measure on `μ_Q`
    rintro ⟨φ, ν, hφ, hν, hgen⟩
    let μ_T : Measure ℝ := volume.restrict (Ioo 0 T)
    let μ_Q : Measure (ℝ × PeriodicTorus d) := μ_T.prod volume
    have : IsFiniteMeasure μ_T :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    have : IsFiniteMeasure μ_Q := inferInstance
    let g_raw : StateSpace d → ℝ := fun z ↦ (1 + dist z 0)⁻¹
    have hg_pos : ∀ z : StateSpace d, 0 < g_raw z :=
      fun _ ↦ inv_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one dist_nonneg)
    have hg_le1 : ∀ z : StateSpace d, g_raw z ≤ 1 :=
      fun _ ↦ inv_le_one_of_one_le₀ (le_add_of_nonneg_right dist_nonneg)
    have hg_cont : Continuous g_raw :=
      (continuous_const.add (continuous_id.dist continuous_const)).inv₀ fun z ↦
        (add_pos_of_pos_of_nonneg zero_lt_one (dist_nonneg (x := z) (y := 0))).ne'
    have hg_cocomp : Tendsto g_raw (cocompact (StateSpace d)) (𝓝 0) := by
      have hd_top : Tendsto (fun z : StateSpace d ↦ 1 + dist z 0)
          (cocompact (StateSpace d)) atTop := by
        rw [Filter.tendsto_atTop]
        intro R
        rw [Filter.eventually_iff_exists_mem]
        refine ⟨(Metric.closedBall (0 : StateSpace d) R)ᶜ,
          Filter.mem_cocompact.mpr ⟨Metric.closedBall 0 R, isCompact_closedBall 0 R, Subset.rfl⟩,
          fun z hz ↦ ?_⟩
        rw [mem_compl_iff, Metric.mem_closedBall, not_le] at hz
        linarith
      exact tendsto_inv_atTop_zero.comp hd_top
    let f₀ : C₀(StateSpace d, ℝ) := ⟨⟨g_raw, hg_cont⟩, hg_cocomp⟩
    have hf₀_apply : ∀ z : StateSpace d, f₀ z = g_raw z := fun _ ↦ rfl
    have hzk_zero : Tendsto (fun k ↦ f₀ (mkState (ρ_vac (φ k) 0 0) (u_vac (φ k) 0 0)))
        atTop (𝓝 0) := by
      have ht_add : Tendsto (fun k : ℕ ↦ 1 + ((φ k : ℝ) + 1)) atTop atTop :=
        tendsto_atTop_add_const_left atTop 1
          (tendsto_atTop_add_const_right atTop 1
            (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop))
      refine squeeze_zero (fun _ ↦ (hg_pos _).le) (fun k ↦ ?_)
        (tendsto_inv_atTop_zero.comp ht_add)
      rw [hf₀_apply]
      dsimp only [g_raw, ρ_vac, u_vac]
      have he₀ : (1 : ℝ) ≤ ‖e₀‖ := by simp [e₀]
      have hn : (φ k : ℝ) + 1 ≤ ‖((φ k : ℝ) + 1) • e₀‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        calc (φ k : ℝ) + 1 = ((φ k : ℝ) + 1) * 1 := (mul_one _).symm
          _ ≤ ((φ k : ℝ) + 1) * ‖e₀‖ := mul_le_mul_of_nonneg_left he₀ (by positivity)
      have hd_ge : (φ k : ℝ) + 1 ≤ dist (mkState 0 (((φ k : ℝ) + 1) • e₀)) 0 := by
        calc (φ k : ℝ) + 1 ≤ ‖((φ k : ℝ) + 1) • e₀‖ := hn
          _ = dist (((φ k : ℝ) + 1) • e₀) 0 := (dist_zero_right _).symm
          _ ≤ max (dist (Real.toNNReal 0) 0) (dist (((φ k : ℝ) + 1) • e₀) 0) := le_max_right _ _
          _ = dist (mkState 0 (((φ k : ℝ) + 1) • e₀)) 0 := by
              rw [mkState_def, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero]
      exact inv_anti₀ (by positivity) (by linarith)
    have hint_lim : ∫ p, youngPairing (ν p) f₀ ∂μ_Q = 0 := by
      have h1 := hgen f₀ (fun _ ↦ 1) (integrable_const 1)
      simp only [one_mul] at h1
      have hconst : (fun k ↦ ∫ p, f₀ (mkState (ρ_vac (φ k) p.1 p.2) (u_vac (φ k) p.1 p.2)) ∂μ_Q) =
          fun k ↦ (μ_Q.real univ) * f₀ (mkState (ρ_vac (φ k) 0 0) (u_vac (φ k) 0 0)) := by
        ext k; dsimp only [ρ_vac, u_vac]; rw [integral_const, smul_eq_mul]
      rw [hconst] at h1
      have h2 : Tendsto (fun k ↦ (μ_Q.real univ) *
          f₀ (mkState (ρ_vac (φ k) 0 0) (u_vac (φ k) 0 0))) atTop (𝓝 0) := by
        simpa using hzk_zero.const_mul (μ_Q.real univ)
      exact tendsto_nhds_unique h1 h2
    have hyp_pos : ∀ p : ℝ × PeriodicTorus d, 0 < youngPairing (ν p) f₀ := fun p ↦ by
      have := hν.isProbabilityMeasure p
      have hf_int : Integrable (fun z ↦ f₀ z) (ν p) :=
        (integrable_const (1 : ℝ)).mono' f₀.continuous.aestronglyMeasurable
          (Eventually.of_forall fun z ↦ by
            rw [hf₀_apply z, Real.norm_of_nonneg (hg_pos z).le]; exact hg_le1 z)
      have hnn : 0 ≤ youngPairing (ν p) f₀ := by
        rw [youngPairing_apply]; exact integral_nonneg fun z ↦ (hg_pos z).le
      rcases hnn.lt_or_eq with hpos | heq0
      · exact hpos
      · exfalso
        rw [youngPairing_apply] at heq0
        have hae0 : ∀ᵐ z ∂(ν p), f₀ z = 0 := (integral_eq_zero_iff_of_nonneg_ae
          (Eventually.of_forall fun z ↦ (hg_pos z).le) hf_int).mp heq0.symm
        rw [ae_iff] at hae0
        have hset : {z : StateSpace d | ¬ f₀ z = 0} = univ :=
          eq_univ_of_forall fun z ↦ by
            change ¬ f₀ z = 0; rw [hf₀_apply z]; exact (hg_pos z).ne'
        rw [hset] at hae0
        exact one_ne_zero ((IsProbabilityMeasure.measure_univ (μ := ν p)).symm.trans hae0)
    have hyp_int_Q : Integrable (fun p ↦ youngPairing (ν p) f₀) μ_Q :=
      (integrable_const (1 : ℝ)).mono'
        (hν.stronglyMeasurable_youngPairing f₀.continuous.stronglyMeasurable).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ by
          have := hν.isProbabilityMeasure p
          have hf_int : Integrable (fun z ↦ f₀ z) (ν p) :=
            (integrable_const (1 : ℝ)).mono' f₀.continuous.aestronglyMeasurable
              (Eventually.of_forall fun z ↦ by
                rw [hf₀_apply z, Real.norm_of_nonneg (hg_pos z).le]; exact hg_le1 z)
          rw [Real.norm_of_nonneg (hyp_pos p).le, youngPairing_apply]
          calc ∫ z, f₀ z ∂(ν p) ≤ ∫ _z, (1 : ℝ) ∂(ν p) :=
                integral_mono hf_int (integrable_const 1) hg_le1
            _ = 1 := by simp)
    have hae_Q0 : ∀ᵐ p ∂μ_Q, youngPairing (ν p) f₀ = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun p ↦ (hyp_pos p).le) hyp_int_Q).mp hint_lim
    rw [ae_iff] at hae_Q0
    have hset : {p : ℝ × PeriodicTorus d | ¬ youngPairing (ν p) f₀ = 0} = univ :=
      eq_univ_of_forall fun p ↦ (hyp_pos p).ne'
    rw [hset] at hae_Q0
    have hμQ_pos : 0 < μ_Q univ := by
      dsimp only [μ_Q, μ_T]
      rw [← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Real.volume_Ioo,
        sub_zero, volume_periodicTorus_univ]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hT).ne'
        (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    exact hμQ_pos.ne' hae_Q0

end Papers.arxiv_2412_09590
