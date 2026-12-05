module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Chaudhary, Ujjwal Koley, Emil
   Wiedemann, "Dissipative measure-valued solutions and weak-strong uniqueness for the Euler
   alignment system", arXiv:2412.09590 (v1), https://arxiv.org/abs/2412.09590, DOI:
   https://doi.org/10.1007/s00028-025-01150-1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.09590/README.md.
-/

public import Papers.arxiv_2412_09590.DefectExtraction

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# Time Disintegration of Concentration and Dissipation Defect Measures

This module completes the time disintegration of the concentration-defect measures in Section 3
("Dissipation defect", `main.tex:790-801`) of `arXiv:2412.09590 (v1)`:
- disintegrates the dominated space-time defect measures in time via `Measure.condKernel` and
  `Measure.rnDeriv` to construct the Reynolds stress tensor $r^M(t)_{i,j}$ and scalar dissipation
  defect $\mathcal{D}(\tau) = d_E(\tau) + \mu_{\mathrm{nl}}((-\infty, \tau])$;
- proves the contraction bound $|\langle r^M(t); \nabla\varphi(t)\rangle| \le \xi(t) \mathcal{D}(t)
  \|\varphi(t)\|_{C^1}$ (`\eqref{concentrate defect 2}`) and time-weighted limit passage for total
  mechanical energy, cumulative nonlocal dissipation, and convective-pressure pairings, all under
  standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2412.09590».ExtractedDefectPackage`: bundled time-disintegrated energy, nonlocal,
  and Reynolds defect package along a vanishing-viscosity subsequence.
- `Papers.«arxiv-2412.09590».exists_extracted_defect_subseq`: simultaneous subsequence extraction
  and disintegration of $\mathcal{D}$ and $r^M$.

## Source correspondence

- `arXiv:2412.09590 (v1)` (`main.tex`), Section 3
  (`\eqref{today9}`, `\eqref{today13}`, lines 790–801).
-/

public section

namespace Papers.arxiv_2412_09590

open CompactlySupportedContinuousMap Filter Function MeasureTheory Metric ProbabilityTheory Set
  Topology
open scoped BoundedContinuousFunction CompactlySupported ENNReal NNReal RealInnerProductSpace

/-- Bundled time-disintegrated energy, nonlocal, and Reynolds concentration defects along an
extracted subsequence `φ`. -/
structure ExtractedDefectPackage {d : ℕ} (T lam γ E₀ : ℝ)
    (ρ : ℕ → ℝ → PeriodicTorus d → ℝ)
    (u : ℕ → ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d))
    (ν : ℝ × PeriodicTorus d → Measure (StateSpace d))
    (φ : ℕ → ℕ) (d_E D_nl D : ℝ → ℝ)
    (rM : ℝ → Fin d → Fin d → SignedMeasure (PeriodicTorus d)) : Prop where
  /-- Decomposition `D τ = d_E τ + D_nl τ`. -/
  D_eq : ∀ τ, D τ = d_E τ + D_nl τ
  /-- Measurability of `d_E`. -/
  d_E_meas : Measurable d_E
  /-- Nonnegativity of `d_E`. -/
  d_E_nonneg : ∀ τ, 0 ≤ d_E τ
  /-- Almost-everywhere `2 * E₀` bound on `d_E`. -/
  d_E_bdd : ∀ᵐ τ ∂volume, d_E τ ≤ 2 * E₀
  /-- Measurability of `D_nl`. -/
  D_nl_meas : Measurable D_nl
  /-- Nonnegativity of `D_nl`. -/
  D_nl_nonneg : ∀ τ, 0 ≤ D_nl τ
  /-- Uniform `E₀` bound on `D_nl`. -/
  D_nl_bdd : ∀ τ, D_nl τ ≤ E₀
  /-- Measurability of `D`. -/
  D_meas : AEStronglyMeasurable D (volume.restrict (Ioo 0 T))
  /-- Nonnegativity of `D`. -/
  D_nonneg : ∀ τ, 0 ≤ D τ
  /-- Almost-everywhere `3 * E₀` bound on `D`. -/
  D_bdd : ∀ᵐ τ ∂volume.restrict (Ioo 0 T), D τ ≤ 3 * E₀
  /-- Time-weighted limit of total viscous mechanical energy. -/
  energy_time_tendsto : ∀ f : C_c(ℝ, ℝ),
    Tendsto (fun k ↦ ∫ t in Ioo 0 T, f t * ∫ x : PeriodicTorus d,
        ((1 / 2 : ℝ) * ρ (φ k) t x * ‖u (φ k) t x‖ ^ 2 + pressurePotential γ (ρ (φ k) t x)))
      atTop
      (𝓝 (∫ t in Ioo 0 T, f t *
        ((∫ x : PeriodicTorus d, youngPairing (ν (t, x)) (energyIntegrand γ)) + d_E t)))
  /-- Almost-everywhere lower semicontinuity of cumulative nonlocal alignment dissipation plus
  defect `D_nl`. -/
  nonlocal_cumul_liminf : ∀ᵐ τ ∂volume.restrict (Ioo 0 T),
    ENNReal.ofReal ((1 / 2 : ℝ) * (∫ t in Ioo 0 τ, ∫ p : PeriodicTorus d × PeriodicTorus d,
        youngPairing (binaryTensorYoungMeasure ν (t, p))
          (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
          periodicFracKernel lam (p.1 - p.2)) + D_nl τ) ≤
      Filter.liminf (fun k ↦ ENNReal.ofReal ((1 / 2 : ℝ) *
        ∫ t in Ioo 0 τ, ∫ p : PeriodicTorus d × PeriodicTorus d,
          ρ (φ k) t p.1 * ρ (φ k) t p.2 * ‖u (φ k) t p.1 - u (φ k) t p.2‖ ^ 2 *
            periodicFracKernel lam (p.1 - p.2))) atTop
  /-- Integrability, contraction bound, and time-weighted limit for `rM`. -/
  reynolds_limit : ∀ (φ_test : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)),
    IsC1SpaceTime T φ_test →
    IntegrableOn (fun t ↦ momentumDefectPairing (rM t) (φ_test t)) (Ioo 0 T) volume ∧
    (∀ᵐ t ∂volume.restrict (Ioo 0 T),
      |momentumDefectPairing (rM t) (φ_test t)| ≤
        ((d : ℝ) ^ 2 * (γ + 3)) * D t * torusC1Norm (φ_test t)) ∧
    ∀ g : C_c(ℝ, ℝ),
      Tendsto (fun k ↦ ∫ t in Ioo 0 T, g t * ∫ x : PeriodicTorus d,
          (ρ (φ k) t x * ⟪torusConvDeriv (φ_test t) x (u (φ k) t x), u (φ k) t x⟫ +
            pressure γ (ρ (φ k) t x) * torusDiv (φ_test t) x))
        atTop
        (𝓝 ((∫ t in Ioo 0 T, g t * ∫ x : PeriodicTorus d,
          (youngPairing (ν (t, x))
            (fun z ↦ stateDensity z * ⟪torusConvDeriv (φ_test t) x (stateVel z), stateVel z⟫) +
            youngPairing (ν (t, x)) (fun z ↦ pressure γ (stateDensity z)) *
              torusDiv (φ_test t) x)) +
          ∫ t in Ioo 0 T, g t * momentumDefectPairing (rM t) (φ_test t)))

/-- Extracts a common subsequence `φ` and constructs the disintegrated dissipation defect `D` and
Reynolds stress tensor `rM` satisfying `ExtractedDefectPackage`. -/
theorem exists_extracted_defect_subseq {d : ℕ} [NeZero d] {T lam γ E₀ : ℝ}
    {ρ : ℕ → ℝ → PeriodicTorus d → ℝ}
    {u : ℕ → ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    {G : ℕ → Set ℝ} {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)}
    (hT : 0 < T) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hγ : 2 ≤ γ) (hE₀ : 0 ≤ E₀)
    (hlim : ViscousYoungCWeakLimit T γ E₀ ρ u G ν)
    (hnl_int : ∀ k, IntegrableOn (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
      ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * ‖u k q.1 q.2.1 - u k q.1 q.2.2‖ ^ 2 *
        periodicFracKernel lam (q.2.1 - q.2.2)) (Ioo 0 T ×ˢ univ) volume)
    (hnl_bd : ∀ k, (1 / 2 : ℝ) * ∫ q : ℝ × PeriodicTorus d × PeriodicTorus d in Ioo 0 T ×ˢ univ,
      ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * ‖u k q.1 q.2.1 - u k q.1 q.2.2‖ ^ 2 *
        periodicFracKernel lam (q.2.1 - q.2.2) ≤ E₀) :
    ∃ (φ : ℕ → ℕ) (d_E D_nl D : ℝ → ℝ)
      (rM : ℝ → Fin d → Fin d → SignedMeasure (PeriodicTorus d)),
      StrictMono φ ∧
      ExtractedDefectPackage T lam γ E₀ ρ u ν φ d_E D_nl D rM := by
  let μ_T : Measure ℝ := volume.restrict (Ioo 0 T)
  let μ_Q : Measure (ℝ × PeriodicTorus d) := μ_T.prod volume
  have : IsFiniteMeasure μ_T :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure μ_Q := inferInstance
  obtain ⟨φ, z_mk, σ_E, σ_obs, μ_nl_tot, μ_nl, hφ, hraw⟩ :=
    exists_raw_defect_measures hT hlam0 hlam1 hγ hE₀ hlim hnl_int hnl_bd
  have : IsFiniteMeasure σ_E := hraw.σ_E_fin
  have hfin_obs : ∀ idx : DefectIdx d, IsFiniteMeasure (σ_obs idx) := hraw.σ_obs_fin
  have : IsFiniteMeasure μ_nl_tot := hraw.μ_nl_tot_fin
  have : IsFiniteMeasure μ_nl := hraw.μ_nl_fin
  let Diss_lim : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) *
    ∫ p : PeriodicTorus d × PeriodicTorus d,
      youngPairing (binaryTensorYoungMeasure ν (t, p))
        (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
        periodicFracKernel lam (p.1 - p.2)
  have hDlim_nn : ∀ t, 0 ≤ Diss_lim t := fun _ ↦
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦
      mul_nonneg (integral_nonneg fun w ↦
        mul_nonneg (mul_nonneg (stateDensity_nonneg w.1) (stateDensity_nonneg w.2)) (sq_nonneg _))
        (periodicFracKernel_nonneg lam _))
  let d_E : ℝ → ℝ := fun t ↦ (σ_E.fst.rnDeriv volume t).toReal
  let D_nl : ℝ → ℝ := fun t ↦ μ_nl.real (Iic t)
  let D : ℝ → ℝ := fun t ↦ d_E t + D_nl t
  let w_obs : DefectIdx d → ℝ → ℝ :=
    fun idx t ↦ ((σ_obs idx).fst.rnDeriv volume t).toReal
  let ν_obs : DefectIdx d → ℝ → Measure (PeriodicTorus d) :=
    fun idx t ↦ ENNReal.ofReal (w_obs idx t) • ((σ_obs idx).condKernel t)
  have hfin_ν_obs : ∀ (idx : DefectIdx d) (t : ℝ), IsFiniteMeasure (ν_obs idx t) := fun idx t ↦ by
    have := IsMarkovKernel.isProbabilityMeasure (κ := (σ_obs idx).condKernel) t
    dsimp only [ν_obs]; exact ⟨by simp⟩
  let rM : ℝ → Fin d → Fin d → SignedMeasure (PeriodicTorus d) := fun t i j ↦
    if i = j then
      (ν_obs (some (true, i, j)) t + ν_obs none t).toSignedMeasure -
        (ν_obs (some (false, i, j)) t).toSignedMeasure
    else
      (ν_obs (some (true, i, j)) t).toSignedMeasure -
        (ν_obs (some (false, i, j)) t).toSignedMeasure
  have hd_E_meas : Measurable d_E := (σ_E.fst.measurable_rnDeriv volume).ennreal_toReal
  have hd_E_nn : ∀ τ, 0 ≤ d_E τ := fun _ ↦ ENNReal.toReal_nonneg
  have hd_E_bdd : ∀ᵐ τ ∂(volume : Measure ℝ), d_E τ ≤ 2 * E₀ := by
    have hrn_le : σ_E.fst.rnDeriv volume ≤ᵐ[volume]
        fun _ ↦ ENNReal.ofReal (2 * E₀) := by
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite
        (σ_E.fst.measurable_rnDeriv volume) fun s _ _ ↦ ?_
      calc ∫⁻ t in s, σ_E.fst.rnDeriv volume t ∂volume
          ≤ σ_E.fst s := Measure.setLIntegral_rnDeriv_le s
        _ ≤ ENNReal.ofReal (2 * E₀) * volume s := by
            simpa [_root_.smul_apply] using hraw.σ_E_vol_le s
        _ = ∫⁻ _t in s, ENNReal.ofReal (2 * E₀) ∂volume := (setLIntegral_const s _).symm
    filter_upwards [hrn_le] with τ hτ
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hτ).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hD_nl_mono : Monotone D_nl := fun _ _ hab ↦ measureReal_mono (Iic_subset_Iic.mpr hab)
  have hD_nl_meas : Measurable D_nl := hD_nl_mono.measurable
  have hD_nl_nn : ∀ τ, 0 ≤ D_nl τ := fun _ ↦ measureReal_nonneg
  have hD_nl_bdd : ∀ τ, D_nl τ ≤ E₀ := fun τ ↦
    (measureReal_mono (subset_univ _)).trans
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hraw.μ_nl_univ_le).trans_eq
        (ENNReal.toReal_ofReal hE₀))
  have hD_meas : Measurable D := hd_E_meas.add hD_nl_meas
  have hD_nn : ∀ τ, 0 ≤ D τ := fun τ ↦ add_nonneg (hd_E_nn τ) (hD_nl_nn τ)
  have hD_bdd : ∀ᵐ τ ∂μ_T, D τ ≤ 3 * E₀ :=
    (ae_restrict_of_ae hd_E_bdd).mono fun τ hτ ↦ by dsimp only [D]; linarith [hD_nl_bdd τ]
  -- Time-weighted energy limit
  have hE_dis := disintegrate_dominated_measure (T := T) zero_le_one
    (by simp : σ_E ≤ ENNReal.ofReal 1 • σ_E) hraw.σ_E_supp hraw.σ_E_ac
  have henergy_time : ∀ f : C_c(ℝ, ℝ),
      Tendsto (fun k ↦ ∫ t in Ioo 0 T, f t * ∫ x : PeriodicTorus d,
          ((1 / 2 : ℝ) * ρ (φ k) t x * ‖u (φ k) t x‖ ^ 2 + pressurePotential γ (ρ (φ k) t x)))
        atTop
        (𝓝 (∫ t in Ioo 0 T, f t *
          ((∫ x : PeriodicTorus d, youngPairing (ν (t, x)) (energyIntegrand γ)) + d_E t))) := by
    intro f
    let F := mkProdCc (d := d) f (fun _ ↦ 1) continuous_const
    have hF_bd : ∀ q : ℝ × PeriodicTorus d, ‖F q‖ ≤ ‖f.toBoundedContinuousFunction‖ := fun q ↦ by
      simp only [F, mkProdCc_apply, mul_one]
      exact BoundedContinuousFunction.norm_coe_le_norm f.toBoundedContinuousFunction q.1
    have htend0 := hraw.E_tend F
    have hlhs_eq : ∀ k, ∫ q, F q * energyIntegrand γ (z_mk (φ k) q) ∂μ_Q =
        ∫ t in Ioo 0 T, f t * ∫ x : PeriodicTorus d,
          ((1 / 2 : ℝ) * ρ (φ k) t x * ‖u (φ k) t x‖ ^ 2 +
            pressurePotential γ (ρ (φ k) t x)) := fun k ↦ by
      let n := φ k
      have hint_n : Integrable (fun q ↦ F q * energyIntegrand γ (z_mk n q)) μ_Q :=
        (hraw.e_k_int n).bdd_mul F.continuous.aestronglyMeasurable (Eventually.of_forall hF_bd)
      rw [integral_prod _ hint_n]
      refine integral_congr_ae ((Measure.ae_ae_of_ae_prod (hraw.e_k_eq n)).mono fun t ht_eq ↦ ?_)
      have hpull : (fun x ↦ F (t, x) * energyIntegrand γ (z_mk n (t, x))) =ᵐ[volume]
          fun x ↦ f t * ((1 / 2 : ℝ) * ρ n t x * ‖u n t x‖ ^ 2 +
            pressurePotential γ (ρ n t x)) :=
        ht_eq.mono fun x hx ↦ by dsimp only at hx ⊢; simp only [F, mkProdCc_apply, mul_one]; rw [hx]
      dsimp only
      rw [integral_congr_ae hpull, integral_const_mul]
    have hσE_part : ∫ q, F q ∂σ_E = ∫ t in Ioo 0 T, f t * d_E t := by
      rw [(hE_dis.2.2.2.2.2 (fun _ ↦ 1) continuous_const).2.2 f]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only
      have := IsMarkovKernel.isProbabilityMeasure (κ := σ_E.condKernel) t
      rw [integral_smul_measure, integral_const, probReal_univ, one_smul, smul_eq_mul, mul_one,
        ENNReal.toReal_ofReal (hd_E_nn t)]
    have hreg_i : Integrable (fun q ↦ F q * youngPairing (ν q) (energyIntegrand γ)) μ_Q :=
      hlim.energy_integrable_prod.bdd_mul F.continuous.aestronglyMeasurable
        (Eventually.of_forall hF_bd)
    have hreg_part : ∫ q, F q * youngPairing (ν q) (energyIntegrand γ) ∂μ_Q =
        ∫ t in Ioo 0 T, f t * ∫ x, youngPairing (ν (t, x)) (energyIntegrand γ) := by
      rw [integral_prod _ hreg_i]
      exact integral_congr_ae (Eventually.of_forall fun t ↦ by
        simp only [F, mkProdCc_apply, mul_one]; exact integral_const_mul _ _)
    have hd_E_i_T : Integrable (fun t ↦ f t * d_E t) μ_T := by
      have hd_i : Integrable d_E μ_T := Integrable.of_bound hd_E_meas.aestronglyMeasurable
        (2 * E₀) ((ae_restrict_of_ae hd_E_bdd).mono fun t ht ↦ by
          rw [Real.norm_of_nonneg (hd_E_nn t)]; exact ht)
      exact hd_i.bdd_mul f.continuous.aestronglyMeasurable (Eventually.of_forall fun t ↦
        BoundedContinuousFunction.norm_coe_le_norm f.toBoundedContinuousFunction t)
    have hsum_rhs : (∫ q, F q * youngPairing (ν q) (energyIntegrand γ) ∂μ_Q) + ∫ q, F q ∂σ_E =
        ∫ t in Ioo 0 T, f t *
          ((∫ x, youngPairing (ν (t, x)) (energyIntegrand γ)) + d_E t) := by
      have hf_reg_i : Integrable (fun t ↦ f t *
          ∫ x, youngPairing (ν (t, x)) (energyIntegrand γ)) μ_T :=
        hreg_i.integral_prod_left.congr (Eventually.of_forall fun t ↦ by
          simp only [F, mkProdCc_apply, mul_one]; exact integral_const_mul _ _)
      rw [hreg_part, hσE_part, ← integral_add_fn' hf_reg_i hd_E_i_T]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
    rw [← hsum_rhs]
    exact htend0.congr fun k ↦ hlhs_eq k
  -- Cumulative nonlocal alignment lower semicontinuity
  have hnl_liminf : ∀ᵐ τ ∂μ_T,
      ENNReal.ofReal ((1 / 2 : ℝ) * (∫ t in Ioo 0 τ, ∫ p : PeriodicTorus d × PeriodicTorus d,
          youngPairing (binaryTensorYoungMeasure ν (t, p))
            (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
            periodicFracKernel lam (p.1 - p.2)) + D_nl τ) ≤
        Filter.liminf (fun k ↦ ENNReal.ofReal ((1 / 2 : ℝ) *
          ∫ t in Ioo 0 τ, ∫ p : PeriodicTorus d × PeriodicTorus d,
            ρ (φ k) t p.1 * ρ (φ k) t p.2 * ‖u (φ k) t p.1 - u (φ k) t p.2‖ ^ 2 *
              periodicFracKernel lam (p.1 - p.2))) atTop := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (ae_measure_singleton_eq_zero μ_nl_tot)] with τ hτ hsing0
    have hμnl_sing0 : μ_nl {τ} = 0 := nonpos_iff_eq_zero.mp <|
      (show μ_nl ≤ μ_nl_tot from fun s ↦ by
        rw [hraw.μ_nl_decomp, _root_.add_apply]; exact le_add_self) {τ} |>.trans_eq hsing0
    have hIio_eq : μ_nl_tot (Iio τ) =
        ENNReal.ofReal ((1 / 2 : ℝ) * (∫ t in Ioo 0 τ, ∫ p : PeriodicTorus d × PeriodicTorus d,
          youngPairing (binaryTensorYoungMeasure ν (t, p))
            (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
            periodicFracKernel lam (p.1 - p.2)) + D_nl τ) := by
      have hreg_Iio : (μ_T.withDensity (fun t ↦ ENNReal.ofReal (Diss_lim t))) (Iio τ) =
          ENNReal.ofReal (∫ t in Ioo 0 τ, Diss_lim t) := by
        have hinter : Ioo 0 T ∩ Iio τ = Ioo 0 τ := by
          ext t; simp only [mem_inter_iff, mem_Ioo, mem_Iio]
          exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hτ.2⟩, h2⟩⟩
        have hsub_i : Integrable Diss_lim (volume.restrict (Ioo 0 τ)) :=
          IntegrableOn.mono_set hraw.Diss_lim_int (Ioo_subset_Ioo_right hτ.2.le)
        rw [withDensity_apply _ measurableSet_Iio,
          Measure.restrict_restrict measurableSet_Iio, inter_comm, hinter,
          ← ofReal_integral_eq_lintegral_ofReal hsub_i (Eventually.of_forall hDlim_nn)]
      have hdef_Iio : μ_nl (Iio τ) = ENNReal.ofReal (D_nl τ) := by
        have hunion : Iic τ = Iio τ ∪ {τ} := Iio_union_right.symm
        have hmeas_eq : μ_nl (Iic τ) = μ_nl (Iio τ) := by
          rw [hunion, measure_union (disjoint_singleton_right.mpr (lt_irrefl τ))
            (measurableSet_singleton τ), hμnl_sing0, add_zero]
        dsimp only [D_nl, Measure.real]
        rw [← hmeas_eq, ENNReal.ofReal_toReal (measure_ne_top μ_nl (Iic τ))]
      have h1_nn : 0 ≤ ∫ t in Ioo 0 τ, Diss_lim t :=
        integral_nonneg_of_ae (Eventually.of_forall hDlim_nn)
      have hpull_half : ∫ t in Ioo 0 τ, Diss_lim t =
          (1 / 2 : ℝ) * ∫ t in Ioo 0 τ, ∫ p : PeriodicTorus d × PeriodicTorus d,
            youngPairing (binaryTensorYoungMeasure ν (t, p))
              (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
              periodicFracKernel lam (p.1 - p.2) := by
        dsimp only [Diss_lim]; exact integral_const_mul (1 / 2 : ℝ) _
      conv_lhs => rw [hraw.μ_nl_decomp]
      rw [_root_.add_apply, hreg_Iio, hdef_Iio, ← ENNReal.ofReal_add h1_nn (hD_nl_nn τ),
        hpull_half]
    rw [← hIio_eq]
    exact hraw.sand_liminf τ hτ
  -- Reynolds stress bounds and time-weighted limit
  have hobs_dis : ∀ idx : DefectIdx d,
      Measurable (w_obs idx) ∧
      (∀ t, 0 ≤ w_obs idx t) ∧
      (∀ t, IsFiniteMeasure (ν_obs idx t)) ∧
      (∀ᵐ t ∂(volume : Measure ℝ), w_obs idx t ≤ defectDomConst γ idx * d_E t) ∧
      (∀ᵐ t ∂(volume : Measure ℝ), t ∉ Ioo 0 T → w_obs idx t = 0) ∧
      (∀ (H : ℝ × PeriodicTorus d → ℝ) (hH : Continuous H),
        StronglyMeasurable (fun t : ℝ ↦ ∫ x, H (t, x) ∂(ν_obs idx t)) ∧
        (∀ (t : ℝ) {M : ℝ}, 0 ≤ M → (∀ x, |H (t, x)| ≤ M) →
          |∫ x, H (t, x) ∂(ν_obs idx t)| ≤ w_obs idx t * M) ∧
        ∀ g : C_c(ℝ, ℝ),
          ∫ q, mkProdCc g H hH q ∂(σ_obs idx) =
            ∫ t in Ioo 0 T, g t * ∫ x, H (t, x) ∂(ν_obs idx t)) :=
    fun idx ↦ disintegrate_dominated_measure (defectDomConst_nonneg hγ idx)
      (hraw.σ_obs_dom idx) hraw.σ_E_supp hraw.σ_E_ac
  have hreynolds : ∀ (φ_test : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)),
      IsC1SpaceTime T φ_test →
      IntegrableOn (fun t ↦ momentumDefectPairing (rM t) (φ_test t)) (Ioo 0 T) volume ∧
      (∀ᵐ t ∂μ_T, |momentumDefectPairing (rM t) (φ_test t)| ≤
        ((d : ℝ) ^ 2 * (γ + 3)) * D t * torusC1Norm (φ_test t)) ∧
      ∀ g : C_c(ℝ, ℝ),
        Tendsto (fun k ↦ ∫ t in Ioo 0 T, g t * ∫ x : PeriodicTorus d,
            (ρ (φ k) t x * ⟪torusConvDeriv (φ_test t) x (u (φ k) t x), u (φ k) t x⟫ +
              pressure γ (ρ (φ k) t x) * torusDiv (φ_test t) x))
          atTop
          (𝓝 ((∫ t in Ioo 0 T, g t * ∫ x : PeriodicTorus d,
            (youngPairing (ν (t, x))
              (fun z ↦ stateDensity z * ⟪torusConvDeriv (φ_test t) x (stateVel z), stateVel z⟫) +
              youngPairing (ν (t, x)) (fun z ↦ pressure γ (stateDensity z)) *
                torusDiv (φ_test t) x)) +
            ∫ t in Ioo 0 T, g t * momentumDefectPairing (rM t) (φ_test t))) := by
    intro φ_test hφ_test
    obtain ⟨M_φ, _, hMφ⟩ := hφ_test.torusC1Norm_bdd hT.le
    let H_ij : Fin d → Fin d → ℝ × PeriodicTorus d → ℝ :=
      fun i j q ↦ torusPartDeriv j (φ_test (clampT T q.1)) q.2 i
    have hH_cont : ∀ i j, Continuous (H_ij i j) := fun i j ↦
      ((EuclideanSpace.proj i).continuous.comp_continuousOn
        (hφ_test.continuousOn_torusPartDeriv j)).comp_continuous
        (((continuous_clampT T).comp continuous_fst).prodMk continuous_snd)
        fun q ↦ ⟨clampT_mem_Icc hT.le q.1, mem_univ q.2⟩
    have hH_eq : ∀ {t : ℝ}, t ∈ Icc 0 T → ∀ i j x,
        H_ij i j (t, x) = torusPartDeriv j (φ_test t) x i := fun {_} ht i j _ ↦ by
      dsimp only [H_ij]; rw [clampT_of_mem_Icc ht]
    have hH_bd : ∀ {t : ℝ}, t ∈ Icc 0 T → ∀ i j x,
        |H_ij i j (t, x)| ≤ torusC1Norm (φ_test t) := fun {t} ht i j x ↦ by
      rw [hH_eq ht]
      exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (torusPartDeriv j (φ_test t) x) i).trans
        (norm_torusPartDeriv_le_torusC1Norm (hφ_test.isC1Torus ht) j x)
    have hrM_ij_eq : ∀ {t : ℝ}, t ∈ Icc 0 T → ∀ i j,
        signedIntegral (rM t i j) (fun x ↦ torusPartDeriv j (φ_test t) x i) =
          (∫ x, H_ij i j (t, x) ∂(ν_obs (some (true, i, j)) t)) -
          (∫ x, H_ij i j (t, x) ∂(ν_obs (some (false, i, j)) t)) +
          if i = j then ∫ x, H_ij i j (t, x) ∂(ν_obs none t) else 0 := fun {t} ht i j ↦ by
      have hf_cont : Continuous (fun x ↦ torusPartDeriv j (φ_test t) x i) :=
        (EuclideanSpace.proj i).continuous.comp
          ((hφ_test.isC1Torus ht).continuous_torusPartDeriv j)
      have hfun : (fun x ↦ torusPartDeriv j (φ_test t) x i) = fun x ↦ H_ij i j (t, x) :=
        funext fun x ↦ (hH_eq ht i j x).symm
      dsimp only [rM]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        rw [signedIntegral_sub_toSignedMeasure _ _ hf_cont, hfun]
        have hi1 : Integrable (fun x ↦ H_ij i i (t, x)) (ν_obs (some (true, i, i)) t) :=
          (hf_cont.congr fun x ↦ (hH_eq ht i i x).symm).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hi2 : Integrable (fun x ↦ H_ij i i (t, x)) (ν_obs none t) :=
          (hf_cont.congr fun x ↦ (hH_eq ht i i x).symm).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [integral_add_measure hi1 hi2]; ring
      · simp only [hij, ↓reduceIte, add_zero]
        rw [signedIntegral_sub_toSignedMeasure _ _ hf_cont, hfun]
    let S_fn : ℝ → ℝ := fun t ↦ ∑ i : Fin d, ∑ j : Fin d,
      ((∫ x, H_ij i j (t, x) ∂(ν_obs (some (true, i, j)) t)) -
        (∫ x, H_ij i j (t, x) ∂(ν_obs (some (false, i, j)) t)) +
        if i = j then ∫ x, H_ij i j (t, x) ∂(ν_obs none t) else 0)
    have hS_sm : StronglyMeasurable S_fn := by
      have hS_eq : S_fn = ∑ i : Fin d, ∑ j : Fin d, fun t : ℝ ↦
          ((∫ x, H_ij i j (t, x) ∂(ν_obs (some (true, i, j)) t)) -
            (∫ x, H_ij i j (t, x) ∂(ν_obs (some (false, i, j)) t)) +
            if i = j then ∫ x, H_ij i j (t, x) ∂(ν_obs none t) else 0) := by
        ext t; simp [S_fn]
      rw [hS_eq]
      refine Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦
        Finset.stronglyMeasurable_sum Finset.univ fun j _ ↦ ?_
      have h1 := ((hobs_dis (some (true, i, j))).2.2.2.2.2 (H_ij i j) (hH_cont i j)).1
      have h2 := ((hobs_dis (some (false, i, j))).2.2.2.2.2 (H_ij i j) (hH_cont i j)).1
      have h3 : StronglyMeasurable (fun t : ℝ ↦
          if i = j then ∫ x, H_ij i j (t, x) ∂(ν_obs none t) else 0) := by
        by_cases hij : i = j
        · simp only [hij, ↓reduceIte]
          exact ((hobs_dis none).2.2.2.2.2 (H_ij j j) (hH_cont j j)).1
        · simp only [hij, ↓reduceIte]; exact stronglyMeasurable_const
      exact (h1.sub h2).add h3
    have hrM_eq_S : (fun t ↦ momentumDefectPairing (rM t) (φ_test t)) =ᵐ[μ_T] S_fn :=
      (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
        dsimp only
        rw [momentumDefectPairing_def]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          hrM_ij_eq (Ioo_subset_Icc_self ht) i j
    have hw_all_ae : ∀ᵐ t ∂μ_T, ∀ idx : DefectIdx d,
        w_obs idx t ≤ defectDomConst γ idx * d_E t :=
      ae_all_iff.mpr fun idx ↦ ae_restrict_of_ae (hobs_dis idx).2.2.2.1
    have hcontr_ae : ∀ᵐ t ∂μ_T,
        |momentumDefectPairing (rM t) (φ_test t)| ≤
          ((d : ℝ) ^ 2 * (γ + 3)) * D t * torusC1Norm (φ_test t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hrM_eq_S, hw_all_ae] with t ht hS_t hwt
      have ht_cc := Ioo_subset_Icc_self ht
      have hC1_nn : 0 ≤ torusC1Norm (φ_test t) := torusC1Norm_nonneg (hφ_test.isC1Torus ht_cc)
      rw [hS_t]
      have hij_bd : ∀ i j : Fin d,
          |(∫ x, H_ij i j (t, x) ∂(ν_obs (some (true, i, j)) t)) -
            (∫ x, H_ij i j (t, x) ∂(ν_obs (some (false, i, j)) t)) +
            if i = j then ∫ x, H_ij i j (t, x) ∂(ν_obs none t) else 0| ≤
          (γ + 3) * D t * torusC1Norm (φ_test t) := fun i j ↦ by
        have hb1 := ((hobs_dis (some (true, i, j))).2.2.2.2.2 (H_ij i j) (hH_cont i j)).2.1
          t hC1_nn (hH_bd ht_cc i j)
        have hb2 := ((hobs_dis (some (false, i, j))).2.2.2.2.2 (H_ij i j) (hH_cont i j)).2.1
          t hC1_nn (hH_bd ht_cc i j)
        have hb3 : |if i = j then ∫ x, H_ij i j (t, x) ∂(ν_obs none t) else 0| ≤
            (γ - 1) * d_E t * torusC1Norm (φ_test t) := by
          by_cases hij : i = j
          · simp only [hij, ↓reduceIte]
            exact (((hobs_dis none).2.2.2.2.2 (H_ij j j) (hH_cont j j)).2.1
              t hC1_nn (hH_bd ht_cc j j)).trans
              (mul_le_mul_of_nonneg_right (hwt none) hC1_nn)
          · simp only [hij, ↓reduceIte, abs_zero]
            exact mul_nonneg (mul_nonneg (by linarith) (hd_E_nn t)) hC1_nn
        have hb1' : |∫ x, H_ij i j (t, x) ∂(ν_obs (some (true, i, j)) t)| ≤
            2 * d_E t * torusC1Norm (φ_test t) :=
          hb1.trans (mul_le_mul_of_nonneg_right (hwt (some (true, i, j))) hC1_nn)
        have hb2' : |∫ x, H_ij i j (t, x) ∂(ν_obs (some (false, i, j)) t)| ≤
            2 * d_E t * torusC1Norm (φ_test t) :=
          hb2.trans (mul_le_mul_of_nonneg_right (hwt (some (false, i, j))) hC1_nn)
        have htri1 := abs_add_le
          ((∫ x, H_ij i j (t, x) ∂(ν_obs (some (true, i, j)) t)) -
            ∫ x, H_ij i j (t, x) ∂(ν_obs (some (false, i, j)) t))
          (if i = j then ∫ x, H_ij i j (t, x) ∂(ν_obs none t) else 0)
        have htri2 := abs_sub
          (∫ x, H_ij i j (t, x) ∂(ν_obs (some (true, i, j)) t))
          (∫ x, H_ij i j (t, x) ∂(ν_obs (some (false, i, j)) t))
        have hd_le_D : d_E t ≤ D t := by dsimp only [D]; linarith [hD_nl_nn t]
        have hsum_le : (2 + 2 + (γ - 1)) * d_E t * torusC1Norm (φ_test t) ≤
            (γ + 3) * D t * torusC1Norm (φ_test t) := by
          have h := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hd_le_D (by linarith : 0 ≤ γ + 3)) hC1_nn
          linarith
        linarith
      calc |S_fn t|
          ≤ ∑ i : Fin d, ∑ j : Fin d,
              |(∫ x, H_ij i j (t, x) ∂(ν_obs (some (true, i, j)) t)) -
                (∫ x, H_ij i j (t, x) ∂(ν_obs (some (false, i, j)) t)) +
                if i = j then ∫ x, H_ij i j (t, x) ∂(ν_obs none t) else 0| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, ((γ + 3) * D t * torusC1Norm (φ_test t)) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hij_bd i j
        _ = ((d : ℝ) ^ 2 * (γ + 3)) * D t * torusC1Norm (φ_test t) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hrM_intOn : IntegrableOn
        (fun t ↦ momentumDefectPairing (rM t) (φ_test t)) (Ioo 0 T) volume := by
      refine Integrable.of_bound (hS_sm.aestronglyMeasurable.congr hrM_eq_S.symm)
        (((d : ℝ) ^ 2 * (γ + 3)) * (3 * E₀) * M_φ) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hcontr_ae, hD_bdd] with t ht hc hDb
      rw [Real.norm_eq_abs]
      exact hc.trans (mul_le_mul
        (mul_le_mul_of_nonneg_left hDb (by positivity))
        (hMφ t (Ioo_subset_Icc_self ht))
        (torusC1Norm_nonneg (hφ_test.isC1Torus (Ioo_subset_Icc_self ht))) (by positivity))
    refine ⟨hrM_intOn, hcontr_ae, fun g ↦ ?_⟩
    have hΦ_int_Q : ∀ idx : DefectIdx d,
        Integrable (fun q ↦ youngPairing (ν q) (defectObs γ idx)) μ_Q := fun idx ↦ by
      set C := defectDomConst γ idx
      have hsm : StronglyMeasurable (fun q ↦ youngPairing (ν q) (defectObs γ idx)) :=
        hlim.young_ν.stronglyMeasurable_youngPairing
          (continuous_defectObs hγ idx).stronglyMeasurable
      refine (hlim.energy_integrable_prod.const_mul C).mono' hsm.aestronglyMeasurable ?_
      filter_upwards [hraw.ae_e_ν] with q hqe
      have := hlim.young_ν.isProbabilityMeasure q
      have hqΦ : Integrable (defectObs γ idx) (ν q) :=
        (hqe.const_mul C).mono' (continuous_defectObs hγ idx).aestronglyMeasurable
          (Eventually.of_forall fun z ↦ by
            rw [Real.norm_of_nonneg (defectObs_nonneg idx z)]
            exact defectObs_le_energyIntegrand hγ idx z)
      rw [youngPairing_apply, Real.norm_of_nonneg (integral_nonneg (defectObs_nonneg idx)),
        ← youngPairing_apply, ← youngPairing_const_mul]
      exact youngPairing_mono_ae hqΦ (hqe.const_mul C)
        (Eventually.of_forall (defectObs_le_energyIntegrand hγ idx))
    have hΦ_k_int_Q : ∀ (idx : DefectIdx d) (n : ℕ),
        Integrable (fun q ↦ defectObs γ idx (z_mk n q)) μ_Q := fun idx n ↦
      ((hraw.e_k_int n).const_mul (defectDomConst γ idx)).mono'
        ((continuous_defectObs hγ idx).measurable.comp (hraw.z_meas n)).aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ by
          rw [Real.norm_of_nonneg (defectObs_nonneg idx _)]
          exact defectObs_le_energyIntegrand hγ idx _)
    have hterm_tend : ∀ i j : Fin d,
        Tendsto (fun k ↦ ∫ q, mkProdCc g (H_ij i j) (hH_cont i j) q *
            (defectObs γ (some (true, i, j)) (z_mk (φ k) q) -
              defectObs γ (some (false, i, j)) (z_mk (φ k) q) +
              if i = j then defectObs γ none (z_mk (φ k) q) else 0) ∂μ_Q)
          atTop
          (𝓝 ((∫ q, mkProdCc g (H_ij i j) (hH_cont i j) q *
              (youngPairing (ν q) (defectObs γ (some (true, i, j))) -
                youngPairing (ν q) (defectObs γ (some (false, i, j))) +
                if i = j then youngPairing (ν q) (defectObs γ none) else 0) ∂μ_Q) +
            ∫ t in Ioo 0 T, g t *
              ((∫ x, H_ij i j (t, x) ∂(ν_obs (some (true, i, j)) t)) -
                (∫ x, H_ij i j (t, x) ∂(ν_obs (some (false, i, j)) t)) +
                if i = j then ∫ x, H_ij i j (t, x) ∂(ν_obs none t) else 0))) := by
      intro i j
      let F_ij := mkProdCc g (H_ij i j) (hH_cont i j)
      have hF_bd : ∀ q, ‖F_ij q‖ ≤ ‖F_ij.toBoundedContinuousFunction‖ := fun q ↦
        BoundedContinuousFunction.norm_coe_le_norm F_ij.toBoundedContinuousFunction q
      have ht1 := hraw.obs_tend (some (true, i, j)) F_ij
      have ht2 := hraw.obs_tend (some (false, i, j)) F_ij
      have hd1 := ((hobs_dis (some (true, i, j))).2.2.2.2.2 (H_ij i j) (hH_cont i j)).2.2 g
      have hd2 := ((hobs_dis (some (false, i, j))).2.2.2.2.2 (H_ij i j) (hH_cont i j)).2.2 g
      have hg_int : ∀ idx : DefectIdx d,
          Integrable (fun t ↦ g t * ∫ x, H_ij i j (t, x) ∂(ν_obs idx t)) μ_T := fun idx ↦ by
        have hsm := ((hobs_dis idx).2.2.2.2.2 (H_ij i j) (hH_cont i j)).1
        have hw_i : Integrable (w_obs idx) μ_T :=
          Integrable.of_bound (hobs_dis idx).1.aestronglyMeasurable
            (defectDomConst γ idx * (2 * E₀))
            ((ae_restrict_of_ae ((hobs_dis idx).2.2.2.1.and hd_E_bdd)).mono fun t ⟨h1, h2⟩ ↦ by
              rw [Real.norm_of_nonneg ((hobs_dis idx).2.1 t)]
              exact h1.trans (mul_le_mul_of_nonneg_left h2 (defectDomConst_nonneg hγ idx)))
        have hslice_i : Integrable (fun t ↦ ∫ x, H_ij i j (t, x) ∂(ν_obs idx t)) μ_T :=
          (hw_i.mul_const M_φ).mono' hsm.aestronglyMeasurable
            ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
              have ht_cc := Ioo_subset_Icc_self ht
              rw [Real.norm_eq_abs]
              exact (((hobs_dis idx).2.2.2.2.2 (H_ij i j) (hH_cont i j)).2.1 t
                (torusC1Norm_nonneg (hφ_test.isC1Torus ht_cc)) (hH_bd ht_cc i j)).trans
                (mul_le_mul_of_nonneg_left (hMφ t ht_cc) ((hobs_dis idx).2.1 t)))
        exact hslice_i.bdd_mul g.continuous.aestronglyMeasurable (Eventually.of_forall fun t ↦
          BoundedContinuousFunction.norm_coe_le_norm g.toBoundedContinuousFunction t)
      by_cases hij : i = j
      · subst hij
        have ht3 := hraw.obs_tend none F_ij
        have hd3 := ((hobs_dis none).2.2.2.2.2 (H_ij i i) (hH_cont i i)).2.2 g
        simp only [↓reduceIte]
        have hcomb := (ht1.sub ht2).add ht3
        have hrhs_eq :
            (((∫ q, F_ij q * youngPairing (ν q) (defectObs γ (some (true, i, i))) ∂μ_Q) +
                ∫ q, F_ij q ∂(σ_obs (some (true, i, i)))) -
              ((∫ q, F_ij q * youngPairing (ν q) (defectObs γ (some (false, i, i))) ∂μ_Q) +
                ∫ q, F_ij q ∂(σ_obs (some (false, i, i)))) +
              ((∫ q, F_ij q * youngPairing (ν q) (defectObs γ none) ∂μ_Q) +
                ∫ q, F_ij q ∂(σ_obs none))) =
            (∫ q, F_ij q * (youngPairing (ν q) (defectObs γ (some (true, i, i))) -
                youngPairing (ν q) (defectObs γ (some (false, i, i))) +
                youngPairing (ν q) (defectObs γ none)) ∂μ_Q) +
              ∫ t in Ioo 0 T, g t * ((∫ x, H_ij i i (t, x) ∂(ν_obs (some (true, i, i)) t)) -
                (∫ x, H_ij i i (t, x) ∂(ν_obs (some (false, i, i)) t)) +
                ∫ x, H_ij i i (t, x) ∂(ν_obs none t)) := by
          have hi1 := (hΦ_int_Q (some (true, i, i))).bdd_mul
            (Continuous.aestronglyMeasurable (map_continuous F_ij)) (Eventually.of_forall hF_bd)
          have hi2 := (hΦ_int_Q (some (false, i, i))).bdd_mul
            (Continuous.aestronglyMeasurable (map_continuous F_ij)) (Eventually.of_forall hF_bd)
          have hi3 := (hΦ_int_Q none).bdd_mul
            (Continuous.aestronglyMeasurable (map_continuous F_ij)) (Eventually.of_forall hF_bd)
          have hq_eq : ∫ q, F_ij q * (youngPairing (ν q) (defectObs γ (some (true, i, i))) -
              youngPairing (ν q) (defectObs γ (some (false, i, i))) +
              youngPairing (ν q) (defectObs γ none)) ∂μ_Q =
              (∫ q, F_ij q * youngPairing (ν q) (defectObs γ (some (true, i, i))) ∂μ_Q) -
              (∫ q, F_ij q * youngPairing (ν q) (defectObs γ (some (false, i, i))) ∂μ_Q) +
              ∫ q, F_ij q * youngPairing (ν q) (defectObs γ none) ∂μ_Q := by
            rw [← integral_sub_fn' hi1 hi2, ← integral_add_fn' (int_sub_fn hi1 hi2) hi3]
            exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
          have ht_eq : ∫ t in Ioo 0 T, g t *
              ((∫ x, H_ij i i (t, x) ∂(ν_obs (some (true, i, i)) t)) -
                (∫ x, H_ij i i (t, x) ∂(ν_obs (some (false, i, i)) t)) +
                ∫ x, H_ij i i (t, x) ∂(ν_obs none t)) =
              (∫ t in Ioo 0 T, g t * ∫ x, H_ij i i (t, x) ∂(ν_obs (some (true, i, i)) t)) -
              (∫ t in Ioo 0 T, g t * ∫ x, H_ij i i (t, x) ∂(ν_obs (some (false, i, i)) t)) +
              ∫ t in Ioo 0 T, g t * ∫ x, H_ij i i (t, x) ∂(ν_obs none t) := by
            rw [← integral_sub_fn' (hg_int _) (hg_int _),
              ← integral_add_fn' (int_sub_fn (hg_int _) (hg_int _)) (hg_int _)]
            exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
          rw [hq_eq, ht_eq, hd1, hd2, hd3]; ring
        rw [← hrhs_eq]
        refine hcomb.congr fun k ↦ ?_
        have hk1 := (hΦ_k_int_Q (some (true, i, i)) (φ k)).bdd_mul
          (Continuous.aestronglyMeasurable (map_continuous F_ij)) (Eventually.of_forall hF_bd)
        have hk2 := (hΦ_k_int_Q (some (false, i, i)) (φ k)).bdd_mul
          (Continuous.aestronglyMeasurable (map_continuous F_ij)) (Eventually.of_forall hF_bd)
        have hk3 := (hΦ_k_int_Q none (φ k)).bdd_mul
          (Continuous.aestronglyMeasurable (map_continuous F_ij)) (Eventually.of_forall hF_bd)
        change (∫ q, F_ij q * defectObs γ (some (true, i, i)) (z_mk (φ k) q) ∂μ_Q) -
            (∫ q, F_ij q * defectObs γ (some (false, i, i)) (z_mk (φ k) q) ∂μ_Q) +
            (∫ q, F_ij q * defectObs γ none (z_mk (φ k) q) ∂μ_Q) =
          ∫ q, F_ij q * (defectObs γ (some (true, i, i)) (z_mk (φ k) q) -
            defectObs γ (some (false, i, i)) (z_mk (φ k) q) +
            defectObs γ none (z_mk (φ k) q)) ∂μ_Q
        rw [← integral_sub_fn' hk1 hk2, ← integral_add_fn' (int_sub_fn hk1 hk2) hk3]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
      · simp only [hij, ↓reduceIte, add_zero]
        have hcomb := ht1.sub ht2
        have hrhs_eq :
            (((∫ q, F_ij q * youngPairing (ν q) (defectObs γ (some (true, i, j))) ∂μ_Q) +
                ∫ q, F_ij q ∂(σ_obs (some (true, i, j)))) -
              ((∫ q, F_ij q * youngPairing (ν q) (defectObs γ (some (false, i, j))) ∂μ_Q) +
                ∫ q, F_ij q ∂(σ_obs (some (false, i, j))))) =
            (∫ q, F_ij q * (youngPairing (ν q) (defectObs γ (some (true, i, j))) -
                youngPairing (ν q) (defectObs γ (some (false, i, j)))) ∂μ_Q) +
              ∫ t in Ioo 0 T, g t * ((∫ x, H_ij i j (t, x) ∂(ν_obs (some (true, i, j)) t)) -
                (∫ x, H_ij i j (t, x) ∂(ν_obs (some (false, i, j)) t))) := by
          have hi1 := (hΦ_int_Q (some (true, i, j))).bdd_mul
            (Continuous.aestronglyMeasurable (map_continuous F_ij)) (Eventually.of_forall hF_bd)
          have hi2 := (hΦ_int_Q (some (false, i, j))).bdd_mul
            (Continuous.aestronglyMeasurable (map_continuous F_ij)) (Eventually.of_forall hF_bd)
          have hq_eq : ∫ q, F_ij q * (youngPairing (ν q) (defectObs γ (some (true, i, j))) -
              youngPairing (ν q) (defectObs γ (some (false, i, j)))) ∂μ_Q =
              (∫ q, F_ij q * youngPairing (ν q) (defectObs γ (some (true, i, j))) ∂μ_Q) -
              ∫ q, F_ij q * youngPairing (ν q) (defectObs γ (some (false, i, j))) ∂μ_Q := by
            rw [← integral_sub_fn' hi1 hi2]
            exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
          have ht_eq : ∫ t in Ioo 0 T, g t *
              ((∫ x, H_ij i j (t, x) ∂(ν_obs (some (true, i, j)) t)) -
                ∫ x, H_ij i j (t, x) ∂(ν_obs (some (false, i, j)) t)) =
              (∫ t in Ioo 0 T, g t * ∫ x, H_ij i j (t, x) ∂(ν_obs (some (true, i, j)) t)) -
              ∫ t in Ioo 0 T, g t * ∫ x, H_ij i j (t, x) ∂(ν_obs (some (false, i, j)) t) := by
            rw [← integral_sub_fn' (hg_int _) (hg_int _)]
            exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
          rw [hq_eq, ht_eq, hd1, hd2]; ring
        rw [← hrhs_eq]
        refine hcomb.congr fun k ↦ ?_
        have hk1 := (hΦ_k_int_Q (some (true, i, j)) (φ k)).bdd_mul
          (Continuous.aestronglyMeasurable (map_continuous F_ij)) (Eventually.of_forall hF_bd)
        have hk2 := (hΦ_k_int_Q (some (false, i, j)) (φ k)).bdd_mul
          (Continuous.aestronglyMeasurable (map_continuous F_ij)) (Eventually.of_forall hF_bd)
        change (∫ q, F_ij q * defectObs γ (some (true, i, j)) (z_mk (φ k) q) ∂μ_Q) -
            (∫ q, F_ij q * defectObs γ (some (false, i, j)) (z_mk (φ k) q) ∂μ_Q) =
          ∫ q, F_ij q * (defectObs γ (some (true, i, j)) (z_mk (φ k) q) -
            defectObs γ (some (false, i, j)) (z_mk (φ k) q)) ∂μ_Q
        rw [← integral_sub_fn' hk1 hk2]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
    let term_k : (Fin d × Fin d) → ℕ → ℝ := fun p k ↦
      ∫ q, mkProdCc g (H_ij p.1 p.2) (hH_cont p.1 p.2) q *
        (defectObs γ (some (true, p.1, p.2)) (z_mk (φ k) q) -
          defectObs γ (some (false, p.1, p.2)) (z_mk (φ k) q) +
          if p.1 = p.2 then defectObs γ none (z_mk (φ k) q) else 0) ∂μ_Q
    let term_reg : (Fin d × Fin d) → ℝ := fun p ↦
      ∫ q, mkProdCc g (H_ij p.1 p.2) (hH_cont p.1 p.2) q *
        (youngPairing (ν q) (defectObs γ (some (true, p.1, p.2))) -
          youngPairing (ν q) (defectObs γ (some (false, p.1, p.2))) +
          if p.1 = p.2 then youngPairing (ν q) (defectObs γ none) else 0) ∂μ_Q
    let term_def : (Fin d × Fin d) → ℝ := fun p ↦
      ∫ t in Ioo 0 T, g t *
        ((∫ x, H_ij p.1 p.2 (t, x) ∂(ν_obs (some (true, p.1, p.2)) t)) -
          (∫ x, H_ij p.1 p.2 (t, x) ∂(ν_obs (some (false, p.1, p.2)) t)) +
          if p.1 = p.2 then ∫ x, H_ij p.1 p.2 (t, x) ∂(ν_obs none t) else 0)
    have hsum_tend := tendsto_sum_finset (Finset.univ : Finset (Fin d × Fin d))
      (f := term_k) (a := fun p ↦ term_reg p + term_def p)
      (fun p _ ↦ hterm_tend p.1 p.2)
    have hsum_int : ∀ {α' : Type} [MeasurableSpace α'] {μ' : Measure α'}
        (S : Finset (Fin d × Fin d)) (fn : (Fin d × Fin d) → α' → ℝ),
        (∀ p ∈ S, Integrable (fn p) μ') →
        Integrable (fun x ↦ ∑ p ∈ S, fn p x) μ' ∧
          ∫ x, (∑ p ∈ S, fn p x) ∂μ' = ∑ p ∈ S, ∫ x, fn p x ∂μ' := by
      intro α' _ μ' S fn hfn
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
          obtain ⟨hi_S, heq_S⟩ := ih fun p hp ↦ hfn p (Finset.mem_insert_of_mem hp)
          have hi_a := hfn a (Finset.mem_insert_self a S)
          simp_rw [Finset.sum_insert ha]
          exact ⟨int_add_fn hi_a hi_S, (integral_add_fn' hi_a hi_S).trans (by rw [heq_S])⟩
    have hlhs_sum : ∀ k, ∑ p : Fin d × Fin d, term_k p k =
        ∫ t in Ioo 0 T, g t * ∫ x : PeriodicTorus d,
          (ρ (φ k) t x * ⟪torusConvDeriv (φ_test t) x (u (φ k) t x), u (φ k) t x⟫ +
            pressure γ (ρ (φ k) t x) * torusDiv (φ_test t) x) := fun k ↦ by
      let n := φ k
      let fn_q : (Fin d × Fin d) → ℝ × PeriodicTorus d → ℝ := fun p q ↦
        mkProdCc g (H_ij p.1 p.2) (hH_cont p.1 p.2) q *
          (defectObs γ (some (true, p.1, p.2)) (z_mk n q) -
            defectObs γ (some (false, p.1, p.2)) (z_mk n q) +
            if p.1 = p.2 then defectObs γ none (z_mk n q) else 0)
      have hfn_i : ∀ p ∈ (Finset.univ : Finset (Fin d × Fin d)), Integrable (fn_q p) μ_Q :=
        fun p _ ↦ by
          let F_p := mkProdCc g (H_ij p.1 p.2) (hH_cont p.1 p.2)
          have hF_bd : ∀ q, ‖F_p q‖ ≤ ‖F_p.toBoundedContinuousFunction‖ := fun q ↦
            BoundedContinuousFunction.norm_coe_le_norm F_p.toBoundedContinuousFunction q
          have h1 := (hΦ_k_int_Q (some (true, p.1, p.2)) n).bdd_mul
            (Continuous.aestronglyMeasurable (map_continuous F_p)) (Eventually.of_forall hF_bd)
          have h2 := (hΦ_k_int_Q (some (false, p.1, p.2)) n).bdd_mul
            (Continuous.aestronglyMeasurable (map_continuous F_p)) (Eventually.of_forall hF_bd)
          have h3 : Integrable (fun q ↦ F_p q *
              if p.1 = p.2 then defectObs γ none (z_mk n q) else 0) μ_Q := by
            by_cases hp : p.1 = p.2
            · simp only [hp, ↓reduceIte]
              exact (hΦ_k_int_Q none n).bdd_mul
                (Continuous.aestronglyMeasurable (map_continuous F_p))
                (Eventually.of_forall hF_bd)
            · simp only [hp, ↓reduceIte, mul_zero]; exact integrable_zero _ _ _
          exact (int_add_fn (int_sub_fn h1 h2) h3).congr (Eventually.of_forall fun _ ↦ by
            dsimp only [fn_q, F_p]; ring)
      obtain ⟨htot_i, htot_eq⟩ := hsum_int Finset.univ fn_q hfn_i
      rw [show (∑ p : Fin d × Fin d, term_k p k) = ∫ q, (∑ p : Fin d × Fin d, fn_q p q) ∂μ_Q
        from htot_eq.symm, integral_prod _ htot_i]
      have hae_q : (fun q ↦ ∑ p : Fin d × Fin d, fn_q p q) =ᵐ[μ_Q]
          fun q ↦ g q.1 * (ρ n q.1 q.2 *
            ⟪torusConvDeriv (φ_test q.1) q.2 (u n q.1 q.2), u n q.1 q.2⟫ +
            pressure γ (ρ n q.1 q.2) * torusDiv (φ_test q.1) q.2) := by
        filter_upwards [(hraw.z_ae n).symm,
          Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)] with q hq hqt
        have ht_cc := Ioo_subset_Icc_self hqt
        have hnn := hlim.ρ_nonneg n q.1 ht_cc q.2
        have hpol := convective_pressure_polarization (γ := γ) (φ_test q.1) q.2 (z_mk n q)
        rw [hq, stateDensity_mkState_of_nonneg hnn, stateVel_mkState] at hpol
        rw [hpol, Finset.mul_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [fn_q, mkProdCc_apply]
        rw [hH_eq ht_cc i j q.2, hq]; ring
      refine integral_congr_ae ((Measure.ae_ae_of_ae_prod hae_q).mono fun t ht_eq ↦ ?_)
      dsimp only
      rw [integral_congr_ae ht_eq]
      exact integral_const_mul (g t) _
    have hrhs_reg_sum : ∑ p : Fin d × Fin d, term_reg p =
        ∫ t in Ioo 0 T, g t * ∫ x : PeriodicTorus d,
          (youngPairing (ν (t, x))
            (fun z ↦ stateDensity z * ⟪torusConvDeriv (φ_test t) x (stateVel z), stateVel z⟫) +
            youngPairing (ν (t, x)) (fun z ↦ pressure γ (stateDensity z)) *
              torusDiv (φ_test t) x) := by
      let fn_q : (Fin d × Fin d) → ℝ × PeriodicTorus d → ℝ := fun p q ↦
        mkProdCc g (H_ij p.1 p.2) (hH_cont p.1 p.2) q *
          (youngPairing (ν q) (defectObs γ (some (true, p.1, p.2))) -
            youngPairing (ν q) (defectObs γ (some (false, p.1, p.2))) +
            if p.1 = p.2 then youngPairing (ν q) (defectObs γ none) else 0)
      have hfn_i : ∀ p ∈ (Finset.univ : Finset (Fin d × Fin d)), Integrable (fn_q p) μ_Q :=
        fun p _ ↦ by
          let F_p := mkProdCc g (H_ij p.1 p.2) (hH_cont p.1 p.2)
          have hF_bd : ∀ q, ‖F_p q‖ ≤ ‖F_p.toBoundedContinuousFunction‖ := fun q ↦
            BoundedContinuousFunction.norm_coe_le_norm F_p.toBoundedContinuousFunction q
          have h1 := (hΦ_int_Q (some (true, p.1, p.2))).bdd_mul
            (Continuous.aestronglyMeasurable (map_continuous F_p)) (Eventually.of_forall hF_bd)
          have h2 := (hΦ_int_Q (some (false, p.1, p.2))).bdd_mul
            (Continuous.aestronglyMeasurable (map_continuous F_p)) (Eventually.of_forall hF_bd)
          have h3 : Integrable (fun q ↦ F_p q *
              if p.1 = p.2 then youngPairing (ν q) (defectObs γ none) else 0) μ_Q := by
            by_cases hp : p.1 = p.2
            · simp only [hp, ↓reduceIte]
              exact (hΦ_int_Q none).bdd_mul
                (Continuous.aestronglyMeasurable (map_continuous F_p))
                (Eventually.of_forall hF_bd)
            · simp only [hp, ↓reduceIte, mul_zero]; exact integrable_zero _ _ _
          exact (int_add_fn (int_sub_fn h1 h2) h3).congr (Eventually.of_forall fun _ ↦ by
            dsimp only [fn_q, F_p]; ring)
      obtain ⟨htot_i, htot_eq⟩ := hsum_int Finset.univ fn_q hfn_i
      rw [show (∑ p : Fin d × Fin d, term_reg p) = ∫ q, (∑ p : Fin d × Fin d, fn_q p q) ∂μ_Q
        from htot_eq.symm, integral_prod _ htot_i]
      have hae_q : (fun q ↦ ∑ p : Fin d × Fin d, fn_q p q) =ᵐ[μ_Q]
          fun q ↦ g q.1 *
            (youngPairing (ν q)
              (fun z ↦ stateDensity z *
                ⟪torusConvDeriv (φ_test q.1) q.2 (stateVel z), stateVel z⟫) +
              youngPairing (ν q) (fun z ↦ pressure γ (stateDensity z)) *
                torusDiv (φ_test q.1) q.2) := by
        filter_upwards [hraw.ae_e_ν,
          Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)] with q hqe hqt
        have ht_cc := Ioo_subset_Icc_self hqt
        have := hlim.young_ν.isProbabilityMeasure q
        have hobs_q : ∀ idx : DefectIdx d, Integrable (defectObs γ idx) (ν q) := fun idx ↦
          (hqe.const_mul (defectDomConst γ idx)).mono'
            (continuous_defectObs hγ idx).aestronglyMeasurable
            (Eventually.of_forall fun z ↦ by
              rw [Real.norm_of_nonneg (defectObs_nonneg idx z)]
              exact defectObs_le_energyIntegrand hγ idx z)
        have hsum_z_int : ∀ s : Finset (Fin d × Fin d),
            Integrable (fun z ↦ ∑ p ∈ s,
              (defectObs γ (some (true, p.1, p.2)) z -
                defectObs γ (some (false, p.1, p.2)) z +
                if p.1 = p.2 then defectObs γ none z else 0) *
                torusPartDeriv p.2 (φ_test q.1) q.2 p.1) (ν q) ∧
            youngPairing (ν q) (fun z ↦ ∑ p ∈ s,
              (defectObs γ (some (true, p.1, p.2)) z -
                defectObs γ (some (false, p.1, p.2)) z +
                if p.1 = p.2 then defectObs γ none z else 0) *
                torusPartDeriv p.2 (φ_test q.1) q.2 p.1) =
            ∑ p ∈ s, (youngPairing (ν q) (defectObs γ (some (true, p.1, p.2))) -
              youngPairing (ν q) (defectObs γ (some (false, p.1, p.2))) +
              if p.1 = p.2 then youngPairing (ν q) (defectObs γ none) else 0) *
              torusPartDeriv p.2 (φ_test q.1) q.2 p.1 := fun s ↦ by
          have hp_i : ∀ p ∈ s, Integrable (fun z ↦
              (defectObs γ (some (true, p.1, p.2)) z -
                defectObs γ (some (false, p.1, p.2)) z +
                if p.1 = p.2 then defectObs γ none z else 0) *
                torusPartDeriv p.2 (φ_test q.1) q.2 p.1) (ν q) := fun p _ ↦ by
            have h3 : Integrable (fun z ↦ if p.1 = p.2 then defectObs γ none z else 0) (ν q) := by
              by_cases hp : p.1 = p.2 <;> simp [hp, hobs_q none]
            exact (int_add_fn (int_sub_fn (hobs_q _) (hobs_q _)) h3).mul_const _
          obtain ⟨hi_s, heq_s⟩ := hsum_int s _ hp_i
          refine ⟨hi_s, ?_⟩
          rw [youngPairing_apply, heq_s]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [integral_mul_const]
          congr 1
          by_cases hp : p.1 = p.2
          · simp only [hp, ↓reduceIte]
            rw [← youngPairing_apply, youngPairing_add (int_sub_fn (hobs_q _) (hobs_q _))
              (hobs_q none), youngPairing_sub (hobs_q _) (hobs_q _)]
          · simp only [hp, ↓reduceIte, add_zero]
            rw [← youngPairing_apply, youngPairing_sub (hobs_q _) (hobs_q _)]
        have hconv_q : Integrable
            (fun z ↦ stateDensity z *
              ⟪torusConvDeriv (φ_test q.1) q.2 (stateVel z), stateVel z⟫) (ν q) :=
          (int_sub_fn (hsum_z_int Finset.univ).1
            ((hobs_q none).mul_const (torusDiv (φ_test q.1) q.2))).congr
            (Eventually.of_forall fun z ↦ by
              dsimp only
              rw [Fintype.sum_prod_type, ← convective_pressure_polarization (γ := γ)]
              exact add_sub_cancel_right _ _)
        have hyp_pol : youngPairing (ν q)
              (fun z ↦ stateDensity z *
                ⟪torusConvDeriv (φ_test q.1) q.2 (stateVel z), stateVel z⟫) +
            youngPairing (ν q) (fun z ↦ pressure γ (stateDensity z)) *
              torusDiv (φ_test q.1) q.2 =
            ∑ p : Fin d × Fin d, (youngPairing (ν q) (defectObs γ (some (true, p.1, p.2))) -
              youngPairing (ν q) (defectObs γ (some (false, p.1, p.2))) +
              if p.1 = p.2 then youngPairing (ν q) (defectObs γ none) else 0) *
              torusPartDeriv p.2 (φ_test q.1) q.2 p.1 := by
          have hp_mul : youngPairing (ν q) (fun z ↦ pressure γ (stateDensity z)) *
              torusDiv (φ_test q.1) q.2 =
              youngPairing (ν q)
                (fun z ↦ pressure γ (stateDensity z) * torusDiv (φ_test q.1) q.2) := by
            rw [youngPairing_apply, youngPairing_apply, integral_mul_const]
          have hp_q : Integrable
              (fun z ↦ pressure γ (stateDensity z) * torusDiv (φ_test q.1) q.2) (ν q) :=
            (hobs_q none).mul_const _
          rw [hp_mul, ← youngPairing_add hconv_q hp_q]
          have hcongr : (fun z ↦ stateDensity z *
                ⟪torusConvDeriv (φ_test q.1) q.2 (stateVel z), stateVel z⟫ +
              pressure γ (stateDensity z) * torusDiv (φ_test q.1) q.2) =
              fun z ↦ ∑ p : Fin d × Fin d,
                (defectObs γ (some (true, p.1, p.2)) z -
                  defectObs γ (some (false, p.1, p.2)) z +
                  if p.1 = p.2 then defectObs γ none z else 0) *
                  torusPartDeriv p.2 (φ_test q.1) q.2 p.1 := funext fun z ↦ by
            rw [convective_pressure_polarization (γ := γ), Fintype.sum_prod_type]
          rw [hcongr, (hsum_z_int Finset.univ).2]
        rw [hyp_pol, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [fn_q, mkProdCc_apply]
        rw [hH_eq ht_cc p.1 p.2 q.2]; ring
      refine integral_congr_ae ((Measure.ae_ae_of_ae_prod hae_q).mono fun t ht_eq ↦ ?_)
      dsimp only
      rw [integral_congr_ae ht_eq]
      exact integral_const_mul (g t) _
    have hrhs_def_sum : ∑ p : Fin d × Fin d, term_def p =
        ∫ t in Ioo 0 T, g t * momentumDefectPairing (rM t) (φ_test t) := by
      let fn_t : (Fin d × Fin d) → ℝ → ℝ := fun p t ↦ g t *
        ((∫ x, H_ij p.1 p.2 (t, x) ∂(ν_obs (some (true, p.1, p.2)) t)) -
          (∫ x, H_ij p.1 p.2 (t, x) ∂(ν_obs (some (false, p.1, p.2)) t)) +
          if p.1 = p.2 then ∫ x, H_ij p.1 p.2 (t, x) ∂(ν_obs none t) else 0)
      have hfn_t_i : ∀ p ∈ (Finset.univ : Finset (Fin d × Fin d)), Integrable (fn_t p) μ_T :=
        fun p _ ↦ by
          have hg_i : ∀ idx : DefectIdx d,
              Integrable (fun t ↦ g t * ∫ x, H_ij p.1 p.2 (t, x) ∂(ν_obs idx t)) μ_T :=
            fun idx ↦ by
              have hsm := ((hobs_dis idx).2.2.2.2.2 (H_ij p.1 p.2) (hH_cont p.1 p.2)).1
              have hw_i : Integrable (w_obs idx) μ_T :=
                Integrable.of_bound (hobs_dis idx).1.aestronglyMeasurable
                  (defectDomConst γ idx * (2 * E₀))
                  ((ae_restrict_of_ae ((hobs_dis idx).2.2.2.1.and hd_E_bdd)).mono
                    fun t ⟨h1, h2⟩ ↦ by
                      rw [Real.norm_of_nonneg ((hobs_dis idx).2.1 t)]
                      exact h1.trans (mul_le_mul_of_nonneg_left h2 (defectDomConst_nonneg hγ idx)))
              have hslice_i : Integrable (fun t ↦ ∫ x, H_ij p.1 p.2 (t, x) ∂(ν_obs idx t)) μ_T :=
                (hw_i.mul_const M_φ).mono' hsm.aestronglyMeasurable
                  ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
                    have ht_cc := Ioo_subset_Icc_self ht
                    rw [Real.norm_eq_abs]
                    exact (((hobs_dis idx).2.2.2.2.2 (H_ij p.1 p.2) (hH_cont p.1 p.2)).2.1 t
                      (torusC1Norm_nonneg (hφ_test.isC1Torus ht_cc))
                      (hH_bd ht_cc p.1 p.2)).trans
                      (mul_le_mul_of_nonneg_left (hMφ t ht_cc) ((hobs_dis idx).2.1 t)))
              exact hslice_i.bdd_mul g.continuous.aestronglyMeasurable (Eventually.of_forall fun t ↦
                BoundedContinuousFunction.norm_coe_le_norm g.toBoundedContinuousFunction t)
          have h3 : Integrable (fun t ↦ g t *
              if p.1 = p.2 then ∫ x, H_ij p.1 p.2 (t, x) ∂(ν_obs none t) else 0) μ_T := by
            by_cases hp : p.1 = p.2
            · exact (hg_i none).congr (Eventually.of_forall fun t ↦ by
                dsimp only; split_ifs; rfl)
            · exact (integrable_zero _ _ _).congr (Eventually.of_forall fun t ↦ by
                dsimp only; split_ifs; simp)
          exact (int_add_fn
            (int_sub_fn (hg_i (some (true, p.1, p.2))) (hg_i (some (false, p.1, p.2)))) h3).congr
            (Eventually.of_forall fun _ ↦ by dsimp only [fn_t]; ring)
      obtain ⟨_, htot_eq⟩ := hsum_int Finset.univ fn_t hfn_t_i
      rw [show (∑ p : Fin d × Fin d, term_def p) = ∫ t, (∑ p : Fin d × Fin d, fn_t p t) ∂μ_T
        from htot_eq.symm]
      refine integral_congr_ae (hrM_eq_S.symm.mono fun t ht ↦ ?_)
      dsimp only [fn_t, S_fn] at ht ⊢
      rw [← ht, Fintype.sum_prod_type, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    have hsum_split : (∑ p : Fin d × Fin d, (term_reg p + term_def p)) =
        (∑ p : Fin d × Fin d, term_reg p) + ∑ p : Fin d × Fin d, term_def p :=
      Finset.sum_add_distrib
    rw [hsum_split, hrhs_reg_sum, hrhs_def_sum] at hsum_tend
    exact hsum_tend.congr hlhs_sum
  refine ⟨φ, d_E, D_nl, D, rM, hφ, ?_⟩
  exact
    { D_eq := fun _ ↦ rfl
      d_E_meas := hd_E_meas
      d_E_nonneg := hd_E_nn
      d_E_bdd := hd_E_bdd
      D_nl_meas := hD_nl_meas
      D_nl_nonneg := hD_nl_nn
      D_nl_bdd := hD_nl_bdd
      D_meas := hD_meas.aestronglyMeasurable
      D_nonneg := hD_nn
      D_bdd := hD_bdd
      energy_time_tendsto := henergy_time
      nonlocal_cumul_liminf := hnl_liminf
      reynolds_limit := hreynolds }

end Papers.arxiv_2412_09590
