module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baoquan Zhou, Hao Wang, Tianxu Wang, Daqing
   Jiang, "Stochastic generalized Kolmogorov systems with small diffusion: II. Explicit
   approximations for periodic solutions in distribution", arXiv:2407.09901,
   https://arxiv.org/abs/2407.09901. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2407_09901.PeriodicCovariance
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Finance.SimpleStrategy.Basic
import TauCeti.Probability.Process.TimeMeasure

/-!
# Linear Periodic SDE Solutions, Gaussian Laws, and Densities

This module formalizes the stochastic linear periodic SDE solution theory of Section 3 and
Section 4 of `arXiv:2407.09901` under standard Lean axioms, building on `PeriodicCovariance`:

1. Vector Itô integral `itoIntegralVec` and explicit variation-of-constants solution
   `linearPeriodicSDESol` (`(3.6)`), together with the almost-sure inner-integral identity
   `linearPeriodicSDESol_eq_ae_itoIntegral_inner`.
2. Joint characteristic function and initial-state independence
   (`charFun_initial_add_itoIntegralVec`, `hasLaw_itoIntegralVec`,
   `indepFun_initial_itoIntegralVec`).
3. Multivariate Gaussian distribution of the linear periodic SDE solution and its affine shifts
   around deterministic trajectories (`hasLaw_linearPeriodicSDESol`,
   `hasLaw_const_add_linearPeriodicSDESol`, `(3.7)`), periodicity in distribution
   (`hasLaw_linearPeriodicSDESol_add_period`, `(3.8)`--`(3.10)`), and positive-definite Lebesgue
   density formulas (`hasPDF_linearPeriodicSDESol`, `pdf_linearPeriodicSDESol_eq`).

## Source correspondence

- `SPSD_approximation_II.tex`:
  - Eq. `(3.6)`: `itoIntegralVec`, `linearPeriodicSDESol`,
    `linearPeriodicSDESol_eq_ae_itoIntegral_inner`.
  - Eq. `(3.7)`: `charFun_initial_add_itoIntegralVec`, `hasLaw_itoIntegralVec`,
    `indepFun_initial_itoIntegralVec`, `hasLaw_linearPeriodicSDESol`,
    `hasLaw_const_add_linearPeriodicSDESol`, `hasPDF_linearPeriodicSDESol`,
    `pdf_linearPeriodicSDESol_eq`.
  - Eqs. `(3.8)`--`(3.10)`: `hasLaw_linearPeriodicSDESol_add_period`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped Matrix NNReal ENNReal InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2407_09901

/-! ### Linear Periodic SDE Solution `(3.6)`, Gaussian Law `(3.7)`, and Initial Independence -/

section LinearPeriodicSDESolution

open scoped Matrix.Norms.L2Operator

variable {n N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : Fin N → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Vector-valued Itô stochastic integral
`\int_0^t \Phi_C^{-1}(s) \Gamma(s) \, d\mathbf{W}(s)` in `ℝ^n`. -/
def itoIntegralVec (hW : IsFilteredIndepPreBrownian ℱ W P)
    (C : ℝ → Matrix (Fin n) (Fin n) ℝ) (Γ : ℝ → Matrix (Fin n) (Fin N) ℝ)
    (t : ℝ) (ω : Ω) (r : Fin n) : ℝ :=
  ∑ j : Fin N, (hW.coord_isFilteredPreBrownianReal j).itoIntegral
    (fun s _ ↦ (fundamentalMatrixInv C (s : ℝ) * Γ (s : ℝ)) r j) t.toNNReal ω

theorem itoIntegralVec_def (hW : IsFilteredIndepPreBrownian ℱ W P)
    (C : ℝ → Matrix (Fin n) (Fin n) ℝ) (Γ : ℝ → Matrix (Fin n) (Fin N) ℝ)
    (t : ℝ) (ω : Ω) (r : Fin n) :
    itoIntegralVec hW C Γ t ω r =
      ∑ j : Fin N, (hW.coord_isFilteredPreBrownianReal j).itoIntegral
        (fun s _ ↦ (fundamentalMatrixInv C (s : ℝ) * Γ (s : ℝ)) r j) t.toNNReal ω := by rfl

@[simp, grind =]
theorem itoIntegralVec_apply (hW : IsFilteredIndepPreBrownian ℱ W P)
    (C : ℝ → Matrix (Fin n) (Fin n) ℝ) (Γ : ℝ → Matrix (Fin n) (Fin N) ℝ)
    (t : ℝ) (ω : Ω) (r : Fin n) :
    itoIntegralVec hW C Γ t ω r =
      ∑ j : Fin N, (hW.coord_isFilteredPreBrownianReal j).itoIntegral
        (fun s _ ↦ (fundamentalMatrixInv C (s : ℝ) * Γ (s : ℝ)) r j) t.toNNReal ω := by rfl

/-- Explicit variation-of-constants solution `\mathbf{Z}_\epsilon(t)` of the linear periodic SDE
`d\mathbf{Z}_\epsilon(t) = C(t)\mathbf{Z}_\epsilon(t)\,dt
+ \sqrt{\epsilon}\Gamma(t)\,d\mathbf{W}(t)`, given by
`\Phi_C(t)(\mathbf{Z}_0 + \sqrt{\epsilon}\int_0^t \Phi_C^{-1}(s)\Gamma(s)\,d\mathbf{W}(s))`. -/
def linearPeriodicSDESol (hW : IsFilteredIndepPreBrownian ℱ W P)
    (C : ℝ → Matrix (Fin n) (Fin n) ℝ) (Γ : ℝ → Matrix (Fin n) (Fin N) ℝ)
    (Z₀ : Ω → Fin n → ℝ) (ε t : ℝ) (ω : Ω) : Fin n → ℝ :=
  fundamentalMatrix C t *ᵥ (Z₀ ω + Real.sqrt ε • itoIntegralVec hW C Γ t ω)

theorem linearPeriodicSDESol_def (hW : IsFilteredIndepPreBrownian ℱ W P)
    (C : ℝ → Matrix (Fin n) (Fin n) ℝ) (Γ : ℝ → Matrix (Fin n) (Fin N) ℝ)
    (Z₀ : Ω → Fin n → ℝ) (ε t : ℝ) (ω : Ω) :
    linearPeriodicSDESol hW C Γ Z₀ ε t ω =
      fundamentalMatrix C t *ᵥ (Z₀ ω + Real.sqrt ε • itoIntegralVec hW C Γ t ω) := by rfl

@[simp, grind =]
theorem linearPeriodicSDESol_apply (hW : IsFilteredIndepPreBrownian ℱ W P)
    (C : ℝ → Matrix (Fin n) (Fin n) ℝ) (Γ : ℝ → Matrix (Fin n) (Fin N) ℝ)
    (Z₀ : Ω → Fin n → ℝ) (ε t : ℝ) (ω : Ω) (r : Fin n) :
    linearPeriodicSDESol hW C Γ Z₀ ε t ω r =
      (fundamentalMatrix C t *ᵥ (Z₀ ω + Real.sqrt ε • itoIntegralVec hW C Γ t ω)) r := by rfl

private lemma continuous_toLp_fin :
    Continuous (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) := by fun_prop

private lemma continuous_toLp_prod :
    Continuous (WithLp.toLp 2 :
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
        WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) := by fun_prop

private lemma ae_fst_mem_Ioc_timeMeasure (T : ℝ≥0) (P : Measure Ω) [IsProbabilityMeasure P] :
    ∀ᵐ p ∂((timeMeasure T).prod P), p.1 ∈ Set.Ioc (0 : ℝ≥0) T := by
  rw [ae_iff]
  have hsub : {p : ℝ≥0 × Ω | ¬ p.1 ∈ Set.Ioc (0 : ℝ≥0) T} =
      (Set.Ioc (0 : ℝ≥0) T)ᶜ ×ˢ Set.univ := by
    ext p; simp
  rw [hsub, Measure.prod_prod, timeMeasure_def, Measure.restrict_apply' measurableSet_Ioc,
    Set.compl_inter_self, measure_empty, zero_mul]

private lemma brownianIntegrable_det (hW : IsFilteredIndepPreBrownian ℱ W P)
    {f : ℝ≥0 → ℝ} (hf : Continuous f) :
    BrownianIntegrable ℱ P (fun s (_ : Ω) ↦ f s) := by
  have := hW.isProbabilityMeasure
  have had : StronglyAdapted ℱ (fun s (_ : Ω) ↦ f s) := fun _ ↦ stronglyMeasurable_const
  refine ⟨had.isStronglyPredictable_of_continuous (fun _ ↦ hf), fun T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn (s := Set.Icc (0 : ℝ≥0) T))
  refine MemLp.of_bound (hf.measurable.comp measurable_fst).aestronglyMeasurable M ?_
  filter_upwards [ae_fst_mem_Ioc_timeMeasure T P] with p hp
  exact hM p.1 (Set.Ioc_subset_Icc_self hp)

private lemma continuous_integrandEntry {C : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Γ : ℝ → Matrix (Fin n) (Fin N) ℝ} (hC : Continuous C) (hΓ : Continuous Γ)
    (r : Fin n) (j : Fin N) :
    Continuous fun s : ℝ≥0 ↦ (fundamentalMatrixInv C (s : ℝ) * Γ (s : ℝ)) r j := by
  have h1 : Continuous fun s : ℝ ↦ (fundamentalMatrixInv C s * Γ s) r j := by
    simp only [Matrix.mul_apply]
    exact continuous_finsetSum _ fun k _ ↦
      ((continuous_apply_apply r k).comp (continuous_fundamentalMatrixInv hC)).mul
        ((continuous_apply_apply k j).comp hΓ)
  exact h1.comp NNReal.continuous_coe

/-- **Inner-integral representation**: pulling `\Phi_C(t)` inside the Itô stochastic integral
agrees almost surely with `linearPeriodicSDESol`. -/
theorem linearPeriodicSDESol_eq_ae_itoIntegral_inner
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (W j · ω))
    {C : ℝ → Matrix (Fin n) (Fin n) ℝ} {Γ : ℝ → Matrix (Fin n) (Fin N) ℝ}
    (hC : Continuous C) (hΓ : Continuous Γ)
    (Z₀ : Ω → Fin n → ℝ) (ε t : ℝ) :
    ∀ᵐ ω ∂P, ∀ r : Fin n,
      linearPeriodicSDESol hW C Γ Z₀ ε t ω r =
        (fundamentalMatrix C t *ᵥ Z₀ ω) r +
          Real.sqrt ε * ∑ j : Fin N,
            (hW.coord_isFilteredPreBrownianReal j).itoIntegral
              (fun s _ ↦ (fundamentalMatrix C t * fundamentalMatrixInv C (s : ℝ) * Γ (s : ℝ)) r j)
              t.toNNReal ω := by
  have hlin : ∀ (r : Fin n) (j : Fin N),
      (hW.coord_isFilteredPreBrownianReal j).itoIntegral
        (fun s _ ↦ (fundamentalMatrix C t * fundamentalMatrixInv C (s : ℝ) * Γ (s : ℝ)) r j)
        t.toNNReal =ᵐ[P]
      fun ω ↦ ∑ k : Fin n, fundamentalMatrix C t r k *
        (hW.coord_isFilteredPreBrownianReal j).itoIntegral
          (fun s _ ↦ (fundamentalMatrixInv C (s : ℝ) * Γ (s : ℝ)) k j) t.toNNReal ω := by
    intro r j
    let B := hW.coord_isFilteredPreBrownianReal j
    have hcongr_fn :
        (fun (s : ℝ≥0) (_ : Ω) ↦
          (fundamentalMatrix C t * fundamentalMatrixInv C (s : ℝ) * Γ (s : ℝ)) r j) =
        fun (s : ℝ≥0) (_ : Ω) ↦ ∑ k : Fin n, fundamentalMatrix C t r k *
          (fundamentalMatrixInv C (s : ℝ) * Γ (s : ℝ)) k j := by
      ext s _; rw [Matrix.mul_assoc, Matrix.mul_apply]
    rw [hcongr_fn]
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have hm := B.itoIntegral_const_mul_indist (hc j)
        (brownianIntegrable_det hW (f := fun _ : ℝ≥0 ↦ (0 : ℝ)) continuous_const) 0
      filter_upwards [hm.ae_eq_eval t.toNNReal] with ω hω
      have hfun : (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ) * (0 : ℝ)) =
          (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) := by ext; simp
      rw [hfun] at hω
      simpa using hω
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have hca : Continuous fun u : ℝ≥0 ↦
          fundamentalMatrix C t r a * (fundamentalMatrixInv C (u : ℝ) * Γ (u : ℝ)) a j :=
        continuous_const.mul (continuous_integrandEntry hC hΓ a j)
      have hcs : Continuous fun u : ℝ≥0 ↦
          ∑ k ∈ s, fundamentalMatrix C t r k *
            (fundamentalMatrixInv C (u : ℝ) * Γ (u : ℝ)) k j :=
        continuous_finsetSum s fun k _ ↦
          continuous_const.mul (continuous_integrandEntry hC hΓ k j)
      have hHa := brownianIntegrable_det hW hca
      have hHs := brownianIntegrable_det hW hcs
      have hadd := (B.itoIntegral_add_indist (hc j) hHa hHs).ae_eq_eval t.toNNReal
      have hmul := (B.itoIntegral_const_mul_indist (hc j)
        (brownianIntegrable_det hW (continuous_integrandEntry hC hΓ a j))
        (fundamentalMatrix C t r a)).ae_eq_eval t.toNNReal
      filter_upwards [hadd, hmul, ih] with ω h1 h2 h3
      have h1' : B.itoIntegral
          (fun u _ ↦ fundamentalMatrix C t r a *
              (fundamentalMatrixInv C (u : ℝ) * Γ (u : ℝ)) a j +
            ∑ k ∈ s, fundamentalMatrix C t r k *
              (fundamentalMatrixInv C (u : ℝ) * Γ (u : ℝ)) k j) t.toNNReal ω =
          B.itoIntegral
            (fun u _ ↦ fundamentalMatrix C t r a *
              (fundamentalMatrixInv C (u : ℝ) * Γ (u : ℝ)) a j) t.toNNReal ω +
          B.itoIntegral
            (fun u _ ↦ ∑ k ∈ s, fundamentalMatrix C t r k *
              (fundamentalMatrixInv C (u : ℝ) * Γ (u : ℝ)) k j) t.toNNReal ω := h1
      rw [h1', h2, h3]
  have hall : ∀ᵐ ω ∂P, ∀ (r : Fin n) (j : Fin N),
      (hW.coord_isFilteredPreBrownianReal j).itoIntegral
        (fun s _ ↦ (fundamentalMatrix C t * fundamentalMatrixInv C (s : ℝ) * Γ (s : ℝ)) r j)
        t.toNNReal ω =
      ∑ k : Fin n, fundamentalMatrix C t r k *
        (hW.coord_isFilteredPreBrownianReal j).itoIntegral
          (fun s _ ↦ (fundamentalMatrixInv C (s : ℝ) * Γ (s : ℝ)) k j) t.toNNReal ω :=
    ae_all_iff.mpr fun r ↦ ae_all_iff.mpr fun j ↦ hlin r j
  filter_upwards [hall] with ω hω r
  rw [linearPeriodicSDESol_apply, Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_smul,
    Pi.smul_apply, smul_eq_mul]
  congr 2
  simp_rw [hω r]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, Matrix.mulVec, dotProduct, itoIntegralVec_apply]

private def uniformGrid (T : ℝ≥0) (m k : ℕ) : ℝ≥0 := ((k : ℝ≥0) / ((m + 1 : ℕ) : ℝ≥0)) * T

private lemma uniformGrid_zero (T : ℝ≥0) (m : ℕ) : uniformGrid T m 0 = 0 := by simp [uniformGrid]

private lemma uniformGrid_last (T : ℝ≥0) (m : ℕ) :
    uniformGrid T m (m + 1) = T := by simp [uniformGrid]

private lemma uniformGrid_mono (T : ℝ≥0) (m : ℕ) :
    MonotoneOn (uniformGrid T m) (Set.Iic (m + 1)) := fun _ _ _ _ hab ↦
  mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) zero_le) zero_le

private lemma uniformGrid_sub_coe (T : ℝ≥0) (m k : ℕ) :
    (uniformGrid T m (k + 1) : ℝ) - (uniformGrid T m k : ℝ) = (T : ℝ) / ((m + 1 : ℕ) : ℝ) := by
  simp only [uniformGrid, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast]; push_cast; ring

private lemma exists_mem_Ioc_uniformGrid {T u : ℝ≥0} (hu : u ∈ Set.Ioc (0 : ℝ≥0) T) (m : ℕ) :
    ∃ k < m + 1, u ∈ Set.Ioc (uniformGrid T m k) (uniformGrid T m (k + 1)) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr (hu.1.trans_le hu.2)
  have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  let x : ℝ := (u : ℝ) * ((m + 1 : ℕ) : ℝ) / (T : ℝ)
  have hx_pos : 0 < x := div_pos (mul_pos (NNReal.coe_pos.mpr hu.1) hmpos) hTpos
  have hx_le : x ≤ ((m + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hTpos, mul_comm]
    exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hu.2) hmpos.le
  let c : ℕ := Nat.ceil x
  have hc_pos : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx_pos).ne'
  have hc_le : c ≤ m + 1 := Nat.ceil_le.mpr hx_le
  refine ⟨c - 1, by omega, ?_, ?_⟩
  · rw [← NNReal.coe_lt_coe]
    simp only [uniformGrid, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
      Nat.cast_sub hc_pos, Nat.cast_one]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hmpos]
    have hlt : ((c : ℝ) - 1) < x := by
      refine not_le.mp fun hle ↦ ?_
      rw [← Nat.cast_one, ← Nat.cast_sub hc_pos] at hle
      have := Nat.ceil_le.mpr hle; omega
    rw [lt_div_iff₀ hTpos] at hlt; linarith
  · rw [← NNReal.coe_le_coe]
    simp only [uniformGrid, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
      Nat.sub_add_cancel hc_pos]
    rw [div_mul_eq_mul_div, le_div_iff₀ hmpos]
    have hle : x ≤ (c : ℝ) := Nat.le_ceil x
    rw [div_le_iff₀ hTpos] at hle; linarith

private lemma tendsto_eLpNorm_simpleGains_det (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (W j · ω))
    {f : ℝ≥0 → ℝ} (hf : Continuous f) (j : Fin N) (T : ℝ≥0) :
    Tendsto
      (fun m ↦ eLpNorm
        (simpleGains (uniformGrid T m) (m + 1) (fun k _ ↦ f (uniformGrid T m k)) (W j) T -
          (hW.coord_isFilteredPreBrownianReal j).itoIntegral (fun s _ ↦ f s) T) 2 P)
      atTop (𝓝 0) := by
  have := hW.isProbabilityMeasure
  let B := hW.coord_isFilteredPreBrownianReal j
  refine (B.isBrownianItoIntegral_itoIntegral (hc j) (brownianIntegrable_det hW hf))
    |>.tendsto_simpleGains T (fun m ↦ m + 1) (uniformGrid T)
      (fun m k _ ↦ f (uniformGrid T m k)) (fun m ↦ uniformGrid_mono T m)
      (fun _ _ _ ↦ stronglyMeasurable_const) (fun m k _ ↦ memLp_const (f (uniformGrid T m k))) ?_
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  have hr₀_ex : ∃ r₀ : ℝ, 0 < r₀ ∧ ENNReal.ofReal r₀ < ε := by
    cases ε with
    | top => exact ⟨1, zero_lt_one, ENNReal.ofReal_lt_top⟩
    | coe a =>
      have ha : (0 : ℝ) < (a : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hε)
      refine ⟨(a : ℝ) / 2, half_pos ha, ?_⟩
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff ha).mpr (half_lt_self ha)
  obtain ⟨r₀, hr₀_pos, hr₀_lt⟩ := hr₀_ex
  let C_T : ℝ := ((T : ℝ) + 1) ^ (2⁻¹ : ℝ)
  have hCT_pos : 0 < C_T := Real.rpow_pos_of_pos (by positivity) _
  let δ_val : ℝ := r₀ / C_T
  have hδ_val_pos : 0 < δ_val := div_pos hr₀_pos hCT_pos
  have hunif : UniformContinuousOn f (Set.Icc (0 : ℝ≥0) T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif δ_val hδ_val_pos
  obtain ⟨M, hM⟩ := exists_nat_gt ((T : ℝ) / δ)
  refine ⟨M, fun m hm ↦ ?_⟩
  have hmesh : (T : ℝ) / ((m + 1 : ℕ) : ℝ) < δ := by
    have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    rw [div_lt_iff₀ hmpos]
    have h1 : (T : ℝ) / δ < ((m + 1 : ℕ) : ℝ) :=
      hM.trans_le (Nat.cast_le.mpr (hm.trans (Nat.le_succ m)))
    rw [div_lt_iff₀ hδ_pos] at h1; linarith
  let diff : ℝ≥0 × Ω → ℝ := fun p ↦
    simpleHolding (uniformGrid T m) (m + 1) (fun k _ ↦ f (uniformGrid T m k)) p.1 p.2 - f p.1
  have hdiff_meas : AEStronglyMeasurable diff ((timeMeasure T).prod P) := by
    have hsh : Measurable (fun p : ℝ≥0 × Ω ↦
        simpleHolding (uniformGrid T m) (m + 1) (fun k _ ↦ f (uniformGrid T m k)) p.1 p.2) := by
      simp_rw [simpleHolding_def]
      exact Finset.measurable_sum _ fun k _ ↦
        (measurable_const.indicator measurableSet_Ioc).comp measurable_fst
    exact (hsh.sub (hf.measurable.comp measurable_fst)).aestronglyMeasurable
  have hae_bound : ∀ᵐ p ∂((timeMeasure T).prod P), ‖diff p‖ ≤ δ_val := by
    filter_upwards [ae_fst_mem_Ioc_timeMeasure T P] with p hp
    obtain ⟨k, hk, hmem⟩ := exists_mem_Ioc_uniformGrid hp m
    dsimp only [diff]
    rw [simpleHolding_of_mem_Ioc (uniformGrid_mono T m) hk hmem p.2, Real.norm_eq_abs]
    have hdist : dist p.1 (uniformGrid T m k) < δ := by
      rw [NNReal.dist_eq, abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hmem.1))]
      have hle : (p.1 : ℝ) - (uniformGrid T m k : ℝ) ≤
          (uniformGrid T m (k + 1) : ℝ) - (uniformGrid T m k : ℝ) :=
        sub_le_sub_right (NNReal.coe_le_coe.mpr hmem.2) _
      rw [uniformGrid_sub_coe] at hle; exact hle.trans_lt hmesh
    rw [← Real.dist_eq, dist_comm]
    exact (hδ p.1 (Set.Ioc_subset_Icc_self hp) (uniformGrid T m k)
      ⟨zero_le, (uniformGrid_mono T m (Set.mem_Iic.mpr (Nat.le_of_lt hk))
        (Set.mem_Iic.mpr le_rfl) (Nat.le_of_lt hk)).trans_eq (uniformGrid_last T m)⟩
      hdist).le
  calc eLpNorm diff 2 ((timeMeasure T).prod P)
      ≤ ((timeMeasure T).prod P Set.univ) ^ (2⁻¹ : ℝ) * ENNReal.ofReal δ_val := by
        have h2 : (ENNReal.toReal 2)⁻¹ = (2⁻¹ : ℝ) := by norm_num
        rw [← h2]
        exact eLpNorm_le_of_ae_bound hdiff_meas hae_bound
    _ ≤ ENNReal.ofReal C_T * ENNReal.ofReal δ_val := by
        rw [← Set.univ_prod_univ, Measure.prod_prod, timeMeasure_univ, measure_univ, mul_one,
          ← ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg T) (by positivity)]
        refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
        exact Real.rpow_le_rpow (NNReal.coe_nonneg T) (by linarith) (by positivity)
    _ = ENNReal.ofReal r₀ := by
        rw [← ENNReal.ofReal_mul hCT_pos.le, mul_comm C_T, div_mul_cancel₀ _ hCT_pos.ne']
    _ ≤ ε := hr₀_lt.le

private lemma tendsto_sum_zero {ι α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] (s : Finset ι) {f : ι → ℕ → α}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∑ i ∈ s, f i m) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_riemannSum_quadratic
    {C : ℝ → Matrix (Fin n) (Fin n) ℝ} {Γ : ℝ → Matrix (Fin n) (Fin N) ℝ}
    (hC : Continuous C) (hΓ : Continuous Γ) (η : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto
      (fun m : ℕ ↦
        ∑ k ∈ Finset.range (m + 1),
          (∑ j : Fin N,
            (∑ r : Fin n, η.ofLp r *
              (fundamentalMatrixInv C (uniformGrid t.toNNReal m k : ℝ) *
                Γ (uniformGrid t.toNNReal m k : ℝ)) r j) ^ 2) *
            ((uniformGrid t.toNNReal m (k + 1) : ℝ) - (uniformGrid t.toNNReal m k : ℝ)))
      atTop (𝓝 (⟪η, (diffusionGramian C Γ t).toEuclideanLin η⟫_ℝ)) := by
  let T : ℝ≥0 := t.toNNReal
  have hT_coe : (T : ℝ) = t := Real.coe_toNNReal t ht
  let g : ℝ → ℝ := fun s ↦
    η.ofLp ⬝ᵥ (((fundamentalMatrixInv C s * Γ s) * (fundamentalMatrixInv C s * Γ s)ᵀ) *ᵥ η.ofLp)
  have hmat : Continuous fun s : ℝ ↦
      (fundamentalMatrixInv C s * Γ s) * (fundamentalMatrixInv C s * Γ s)ᵀ :=
    continuous_diffusionIntegrand hC hΓ
  have hg_cont : Continuous g :=
    Continuous.dotProduct continuous_const (hmat.matrix_mulVec continuous_const)
  have hg_eq : ∀ s : ℝ,
      ∑ j : Fin N,
        (∑ r : Fin n, η.ofLp r * (fundamentalMatrixInv C s * Γ s) r j) ^ 2 = g s := by
    intro s
    dsimp only [g]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    simp [Matrix.vecMul, dotProduct, sq]
  have hlim_eq : ⟪η, (diffusionGramian C Γ t).toEuclideanLin η⟫_ℝ = ∫ s in (0 : ℝ)..t, g s := by
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      Matrix.toLpLin_apply, WithLp.ofLp_toLp]
    exact dotProduct_diffusionGramian_mulVec hC hΓ η.ofLp t
  rw [hlim_eq]; simp_rw [hg_eq]; rw [Metric.tendsto_atTop]
  intro ε hε
  have hunif : UniformContinuousOn g (Set.Icc (0 : ℝ) t) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg_cont.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / (t + 1)) (by positivity)
  obtain ⟨M, hM⟩ := exists_nat_gt (t / δ)
  refine ⟨M, fun m hm ↦ ?_⟩
  have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hmesh : t / ((m + 1 : ℕ) : ℝ) < δ := by
    rw [div_lt_iff₀ hmpos]
    have h1 : t / δ < ((m + 1 : ℕ) : ℝ) :=
      hM.trans_le (Nat.cast_le.mpr (hm.trans (Nat.le_succ m)))
    rw [div_lt_iff₀ hδ_pos] at h1; linarith
  have hsplit_int : ∀ K ≤ m + 1,
      ∫ s in (0 : ℝ)..(uniformGrid T m K : ℝ), g s =
        ∑ k ∈ Finset.range K,
          ∫ s in (uniformGrid T m k : ℝ)..(uniformGrid T m (k + 1) : ℝ), g s := by
    intro K hK; induction K with
    | zero => simp [uniformGrid_zero]
    | succ K ih =>
      rw [Finset.sum_range_succ, ← ih (Nat.le_of_lt hK)]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (μ := volume) _ _)
        (hg_cont.intervalIntegrable (μ := volume) _ _)).symm
  have hfull := hsplit_int (m + 1) le_rfl
  rw [uniformGrid_last, hT_coe] at hfull
  rw [Real.dist_eq, hfull, ← Finset.sum_sub_distrib]
  have hstep_bound : ∀ k ∈ Finset.range (m + 1),
      |g (uniformGrid T m k : ℝ) *
          ((uniformGrid T m (k + 1) : ℝ) - (uniformGrid T m k : ℝ)) -
        ∫ s in (uniformGrid T m k : ℝ)..(uniformGrid T m (k + 1) : ℝ), g s| ≤
      (ε / (t + 1)) * (t / ((m + 1 : ℕ) : ℝ)) := by
    intro k hk
    have hk_lt : k < m + 1 := Finset.mem_range.mp hk
    set a : ℝ := (uniformGrid T m k : ℝ)
    set b : ℝ := (uniformGrid T m (k + 1) : ℝ)
    have hab : a ≤ b := NNReal.coe_le_coe.mpr
      (uniformGrid_mono T m (Set.mem_Iic.mpr (Nat.le_of_lt hk_lt))
        (Set.mem_Iic.mpr hk_lt) (Nat.le_succ k))
    have hbt : b ≤ t := by
      have hle := uniformGrid_mono T m (Set.mem_Iic.mpr hk_lt) (Set.mem_Iic.mpr le_rfl) hk_lt
      rw [uniformGrid_last] at hle; exact (NNReal.coe_le_coe.mpr hle).trans_eq hT_coe
    have hba : b - a = t / ((m + 1 : ℕ) : ℝ) := by
      dsimp only [a, b]; rw [uniformGrid_sub_coe, hT_coe]
    have hconst : g a * (b - a) = ∫ _ in a..b, g a := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [hconst, ← intervalIntegral.integral_sub
      (intervalIntegrable_const (μ := volume))
      (hg_cont.intervalIntegrable (μ := volume) a b)]
    calc |∫ s in a..b, (g a - g s)|
        ≤ ∫ s in a..b, |g a - g s| := intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ _ in a..b, (ε / (t + 1)) := by
          refine intervalIntegral.integral_mono_on hab
            ((continuous_const.sub hg_cont).abs.intervalIntegrable (μ := volume) a b)
            (intervalIntegrable_const (μ := volume)) fun s hs ↦ ?_
          rw [← Real.dist_eq]
          refine (hδ a ⟨NNReal.coe_nonneg _, hab.trans hbt⟩ s
            ⟨(NNReal.coe_nonneg _).trans hs.1, hs.2.trans hbt⟩ ?_).le
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.1), neg_sub]
          calc s - a ≤ b - a := sub_le_sub_right hs.2 a
            _ = t / ((m + 1 : ℕ) : ℝ) := hba
            _ < δ := hmesh
      _ = (ε / (t + 1)) * (t / ((m + 1 : ℕ) : ℝ)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hba, mul_comm]
  calc |∑ k ∈ Finset.range (m + 1),
          (g (uniformGrid T m k : ℝ) *
              ((uniformGrid T m (k + 1) : ℝ) - (uniformGrid T m k : ℝ)) -
            ∫ s in (uniformGrid T m k : ℝ)..(uniformGrid T m (k + 1) : ℝ), g s)|
      ≤ ∑ k ∈ Finset.range (m + 1),
          |g (uniformGrid T m k : ℝ) *
              ((uniformGrid T m (k + 1) : ℝ) - (uniformGrid T m k : ℝ)) -
            ∫ s in (uniformGrid T m k : ℝ)..(uniformGrid T m (k + 1) : ℝ), g s| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.range (m + 1), (ε / (t + 1)) * (t / ((m + 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum hstep_bound
    _ = ε * (t / (t + 1)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hmpos.ne']
    _ < ε := by
        have hlt : t / (t + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        nlinarith

/-- **Joint characteristic function and initial independence identity**: for any `ℱ 0`-measurable
initial condition `Z₀` and any `ξ, η : EuclideanSpace ℝ (Fin n)`,
`\mathbb{E}[\exp(i (\langle Z_0, \xi \rangle +
\langle \int_0^t \Phi_C^{-1}(s)\Gamma(s)\,dW_s, \eta \rangle))]
= \mathbb{E}[\exp(i \langle Z_0, \xi \rangle)]
\exp(-\tfrac{1}{2} \langle \eta, G(t) \eta \rangle)`. -/
theorem charFun_initial_add_itoIntegralVec
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (W j · ω))
    {C : ℝ → Matrix (Fin n) (Fin n) ℝ} {Γ : ℝ → Matrix (Fin n) (Fin N) ℝ}
    (hC : Continuous C) (hΓ : Continuous Γ)
    {Z₀ : Ω → Fin n → ℝ} (hZ₀ : Measurable[ℱ 0] Z₀)
    {t : ℝ} (ht : 0 ≤ t) (ξ η : EuclideanSpace ℝ (Fin n)) :
    ∫ ω, Complex.exp (Complex.I *
        (Complex.ofReal (⟪WithLp.toLp 2 (Z₀ ω), ξ⟫_ℝ) +
          Complex.ofReal (⟪WithLp.toLp 2 (itoIntegralVec hW C Γ t ω), η⟫_ℝ))) ∂P =
      (∫ ω, Complex.exp (Complex.I * Complex.ofReal (⟪WithLp.toLp 2 (Z₀ ω), ξ⟫_ℝ)) ∂P) *
        Complex.exp (-(1 / 2 : ℂ) *
          Complex.ofReal (⟪η, (diffusionGramian C Γ t).toEuclideanLin η⟫_ℝ)) := by
  have := hW.isProbabilityMeasure
  let T : ℝ≥0 := t.toNNReal
  let H : Fin n → Fin N → ℝ≥0 → ℝ :=
    fun r j s ↦ (fundamentalMatrixInv C (s : ℝ) * Γ (s : ℝ)) r j
  let S : ℕ → Ω → Fin n → ℝ := fun m ω r ↦
    ∑ j : Fin N, simpleGains (uniformGrid T m) (m + 1)
      (fun k _ ↦ H r j (uniformGrid T m k)) (W j) T ω
  let c : ℕ → ℕ → Fin N → ℝ := fun m k j ↦
    ∑ r : Fin n, η.ofLp r * H r j (uniformGrid T m k)
  let ΔW : ℕ → ℕ → Fin N → Ω → ℝ := fun m k j ω ↦
    W j (uniformGrid T m (k + 1)) ω - W j (uniformGrid T m k) ω
  let φZ : Ω → ℝ := fun ω ↦ ⟪WithLp.toLp 2 (Z₀ ω), ξ⟫_ℝ
  let φS : ℕ → Ω → ℝ := fun m ω ↦ ⟪WithLp.toLp 2 (S m ω), η⟫_ℝ
  let φI : Ω → ℝ := fun ω ↦ ⟪WithLp.toLp 2 (itoIntegralVec hW C Γ t ω), η⟫_ℝ
  let V : ℕ → ℕ → ℝ := fun m K ↦ ∑ k ∈ Finset.range K, ∑ j : Fin N,
    (c m k j) ^ 2 * ((uniformGrid T m (k + 1) : ℝ) - (uniformGrid T m k : ℝ))
  have hS_inner : ∀ m ω,
      φS m ω = ∑ k ∈ Finset.range (m + 1), ∑ j : Fin N, c m k j * ΔW m k j ω := by
    intro m ω; dsimp only [φS]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    have hsg : ∀ r j, simpleGains (uniformGrid T m) (m + 1)
        (fun k _ ↦ H r j (uniformGrid T m k)) (W j) T ω =
        ∑ k ∈ Finset.range (m + 1), H r j (uniformGrid T m k) * ΔW m k j ω := fun r j ↦ by
      have h1 := simpleGains_apply_eq_sum (τ := uniformGrid T m) (n := m + 1) (j := m + 1)
        (a := fun k _ ↦ H r j (uniformGrid T m k)) (uniformGrid_mono T m) le_rfl (W j) ω
      rwa [uniformGrid_last] at h1
    dsimp only [dotProduct, S, c]; simp_rw [hsg, Finset.mul_sum, Finset.sum_mul]
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range (m + 1))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  have hZ₀_meas_at : ∀ s : ℝ≥0, Measurable[ℱ s] φZ := fun s ↦
    (Continuous.inner continuous_toLp_fin continuous_const).measurable.comp
      (hZ₀.mono (ℱ.mono zero_le) le_rfl)
  have hΔW_meas : ∀ m k j, Measurable (ΔW m k j) := fun m k j ↦
    ((hW.2.2.1 j (uniformGrid T m (k + 1))).mono (ℱ.le _) le_rfl).sub
      ((hW.2.2.1 j (uniformGrid T m k)).mono (ℱ.le _) le_rfl)
  have hfinite : ∀ m K, K ≤ m + 1 →
      ∫ ω, Complex.exp (Complex.I *
          (Complex.ofReal (φZ ω) +
            Complex.ofReal (∑ k ∈ Finset.range K, ∑ j : Fin N, c m k j * ΔW m k j ω))) ∂P =
        (∫ ω, Complex.exp (Complex.I * Complex.ofReal (φZ ω)) ∂P) *
          Complex.exp (-(1 / 2 : ℂ) * Complex.ofReal (V m K)) := by
    intro m K hK; induction K with
    | zero => simp [V]
    | succ K ih =>
      have hK_lt : K < m + 1 := Nat.lt_of_succ_le hK
      have hstep_le : uniformGrid T m K ≤ uniformGrid T m (K + 1) :=
        uniformGrid_mono T m (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) (by omega)
      let Y : Ω → ℂ := fun ω ↦ Complex.exp (Complex.I *
        (Complex.ofReal (φZ ω) +
          Complex.ofReal (∑ k ∈ Finset.range K, ∑ j : Fin N, c m k j * ΔW m k j ω)))
      let Z : Ω → ℂ := fun ω ↦ Complex.exp (Complex.I *
        Complex.ofReal (∑ j : Fin N, c m K j * ΔW m K j ω))
      have hY_measF : Measurable[ℱ (uniformGrid T m K)] Y := by
        have hsum_meas : Measurable[ℱ (uniformGrid T m K)]
            (fun ω ↦ ∑ k ∈ Finset.range K, ∑ j : Fin N, c m k j * ΔW m k j ω) := by
          refine Finset.measurable_sum _ fun k hk ↦ Finset.measurable_sum _ fun j _ ↦ ?_
          have hk_lt : k < K := Finset.mem_range.mp hk
          have hk1_le : uniformGrid T m (k + 1) ≤ uniformGrid T m K :=
            uniformGrid_mono T m (Set.mem_Iic.mpr (by omega))
              (Set.mem_Iic.mpr (by omega)) (by omega)
          have hk0_le : uniformGrid T m k ≤ uniformGrid T m K :=
            uniformGrid_mono T m (Set.mem_Iic.mpr (by omega))
              (Set.mem_Iic.mpr (by omega)) (by omega)
          exact measurable_const.mul
            (((hW.2.2.1 j (uniformGrid T m (k + 1))).mono (ℱ.mono hk1_le) le_rfl).sub
              ((hW.2.2.1 j (uniformGrid T m k)).mono (ℱ.mono hk0_le) le_rfl))
        have hf_exp : Measurable (fun x : ℝ ↦ Complex.exp (Complex.I * Complex.ofReal x)) :=
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).measurable
        have hY_eq : Y = (fun x : ℝ ↦ Complex.exp (Complex.I * Complex.ofReal x)) ∘
            (fun ω ↦ φZ ω + ∑ k ∈ Finset.range K, ∑ j : Fin N, c m k j * ΔW m k j ω) := by
          ext ω; simp [Y, Complex.ofReal_add]
        rw [hY_eq]
        exact hf_exp.comp ((hZ₀_meas_at (uniformGrid T m K)).add hsum_meas)
      have hZ_factor : Measurable (fun v : Fin N → ℝ ↦
          Complex.exp (Complex.I * Complex.ofReal (∑ j : Fin N, c m K j * v j))) :=
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j)))))
          |>.measurable
      have hind_split := hW.2.2.2 hstep_le
      have hYZ_indep : IndepFun Y Z P := by
        have h1 : Indep
            (MeasurableSpace.comap (fun ω (j : Fin N) ↦ ΔW m K j ω) inferInstance)
            (MeasurableSpace.comap Y inferInstance) P :=
          indep_of_indep_of_le_right hind_split.2 hY_measF.comap_le
        exact (((IndepFun_iff_Indep _ _ _).mpr h1).comp hZ_factor measurable_id).symm
      have hsplit_exp : ∀ ω,
          Complex.exp (Complex.I *
            (Complex.ofReal (φZ ω) +
              Complex.ofReal (∑ k ∈ Finset.range (K + 1), ∑ j : Fin N, c m k j * ΔW m k j ω))) =
          Y ω * Z ω := by
        intro ω; dsimp only [Y, Z]
        rw [Finset.sum_range_succ, Complex.ofReal_add, ← Complex.exp_add]; congr 1; ring
      simp_rw [hsplit_exp]
      rw [hYZ_indep.integral_fun_mul_eq_mul_integral
          (hY_measF.mono (ℱ.le _) le_rfl).aestronglyMeasurable
          (hZ_factor.comp (Measurable.of_eval fun j ↦ hΔW_meas m K j)).aestronglyMeasurable,
        ih (Nat.le_of_lt hK_lt)]
      have hZ_prod : ∫ ω, Z ω ∂P =
          ∏ j : Fin N, Complex.exp (-(1 / 2 : ℂ) *
            Complex.ofReal ((c m K j) ^ 2 *
              ((uniformGrid T m (K + 1) : ℝ) - (uniformGrid T m K : ℝ)))) := by
        let g_j : Fin N → ℝ → ℂ :=
          fun j x ↦ Complex.exp (Complex.I * Complex.ofReal (c m K j * x))
        have hg_cont : ∀ j, Continuous (g_j j) := fun j ↦ by dsimp only [g_j]; fun_prop
        have hZ_eq_prod : ∀ ω, Z ω = ∏ j : Fin N, g_j j (ΔW m K j ω) := by
          intro ω; dsimp only [Z, g_j]; rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
        simp_rw [hZ_eq_prod]
        rw [hind_split.1.integral_fun_prod_comp (fun j ↦ (hΔW_meas m K j).aemeasurable)
          (fun j ↦ (hg_cont j).aestronglyMeasurable)]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hlaw := (hW.2.1 j).hasLaw_sub_of_le hstep_le
        have hchar := congrFun (congrArg charFun hlaw.map_eq) (c m K j)
        rw [charFun_apply_real, charFun_gaussianReal] at hchar
        have hterm :
            (∫ ω, g_j j (ΔW m K j ω) ∂P) =
              ∫ x, Complex.exp (Complex.ofReal (c m K j) * Complex.ofReal x * Complex.I)
                ∂(P.map (W j (uniformGrid T m (K + 1)) - W j (uniformGrid T m K))) := by
          have hf_c : Continuous fun x : ℝ ↦
              Complex.exp (Complex.ofReal (c m K j) * Complex.ofReal x * Complex.I) := by fun_prop
          rw [integral_map hlaw.aemeasurable hf_c.aestronglyMeasurable]
          exact integral_congr_ae (.of_forall fun ω ↦ by
            dsimp only [g_j, ΔW, Pi.sub_apply]; congr 1; push_cast; ring)
        rw [hterm, hchar, NNReal.coe_sub hstep_le]; congr 1; push_cast; ring
      dsimp only [V]
      rw [hZ_prod, ← Complex.exp_sum, Finset.sum_range_succ, Complex.ofReal_add, mul_add,
        Complex.exp_add, mul_assoc]
      congr 2; rw [Complex.ofReal_sum, Finset.mul_sum]
  have happrox_eq : ∀ m : ℕ,
      ∫ ω, Complex.exp (Complex.I * (Complex.ofReal (φZ ω) + Complex.ofReal (φS m ω))) ∂P =
        (∫ ω, Complex.exp (Complex.I * Complex.ofReal (φZ ω)) ∂P) *
          Complex.exp (-(1 / 2 : ℂ) * Complex.ofReal (V m (m + 1))) := by
    intro m; simp_rw [hS_inner]; exact hfinite m (m + 1) le_rfl
  have hS_tendsto_in_measure : TendstoInMeasure P φS atTop φI := by
    have hcoord : ∀ r : Fin n,
        Tendsto (fun m ↦ eLpNorm (fun ω ↦ S m ω r - itoIntegralVec hW C Γ t ω r) 2 P)
          atTop (𝓝 0) := by
      intro r
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_sum_zero Finset.univ fun j _ ↦
          tendsto_eLpNorm_simpleGains_det hW hc (continuous_integrandEntry hC hΓ r j) j T)
        (fun _ ↦ zero_le) fun m ↦ ?_
      have hdiff : (fun ω ↦ S m ω r - itoIntegralVec hW C Γ t ω r) =
          ∑ j : Fin N,
            (simpleGains (uniformGrid T m) (m + 1)
              (fun k _ ↦ H r j (uniformGrid T m k)) (W j) T -
            (hW.coord_isFilteredPreBrownianReal j).itoIntegral (fun s _ ↦ H r j s) T) := by
        ext ω; simp only [S, itoIntegralVec_apply, Finset.sum_apply, Pi.sub_apply,
          Finset.sum_sub_distrib]; rfl
      rw [hdiff]
      exact eLpNorm_sum_le one_le_two
    have hinner_lp :
        Tendsto (fun m ↦ eLpNorm (φS m - φI) 2 P) atTop (𝓝 0) := by
      have hbound :
          Tendsto
            (fun m ↦ ∑ r : Fin n, ‖η.ofLp r‖ₑ *
              eLpNorm (fun ω ↦ S m ω r - itoIntegralVec hW C Γ t ω r) 2 P)
            atTop (𝓝 0) :=
        tendsto_sum_zero Finset.univ fun r _ ↦ by
          simpa using ENNReal.Tendsto.const_mul (hcoord r) (Or.inr eNorm_ne_top)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
        (fun _ ↦ zero_le) fun m ↦ ?_
      have hdiff : φS m - φI =
          ∑ r : Fin n, (η.ofLp r) • (fun ω ↦ S m ω r - itoIntegralVec hW C Γ t ω r) := by
        ext ω
        simp only [φS, φI, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
          Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib,
          mul_sub]
      rw [hdiff]
      calc eLpNorm (∑ r : Fin n, (η.ofLp r) • (fun ω ↦ S m ω r - itoIntegralVec hW C Γ t ω r)) 2 P
          ≤ ∑ r : Fin n,
              eLpNorm ((η.ofLp r) • (fun ω ↦ S m ω r - itoIntegralVec hW C Γ t ω r)) 2 P :=
            eLpNorm_sum_le one_le_two
        _ = ∑ r : Fin n, ‖η.ofLp r‖ₑ *
              eLpNorm (fun ω ↦ S m ω r - itoIntegralVec hW C Γ t ω r) 2 P :=
            Finset.sum_congr rfl fun r _ ↦ eLpNorm_const_smul (η.ofLp r) _ 2 P
    exact tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hinner_lp
  have hlhs_tendsto :
      Tendsto
        (fun m ↦ ∫ ω,
          Complex.exp (Complex.I * (Complex.ofReal (φZ ω) + Complex.ofReal (φS m ω))) ∂P)
        atTop
        (𝓝 (∫ ω,
          Complex.exp (Complex.I * (Complex.ofReal (φZ ω) + Complex.ofReal (φI ω))) ∂P)) := by
    have hZ₀_real_meas : Measurable φZ := (hZ₀_meas_at 0).mono (ℱ.le 0) le_rfl
    have hS_real_meas : ∀ m, Measurable (φS m) := fun m ↦ by
      rw [funext (hS_inner m)]
      exact Finset.measurable_sum _ fun k _ ↦ Finset.measurable_sum _ fun j _ ↦
        measurable_const.mul (hΔW_meas m k j)
    have hcont_exp : Continuous fun p : ℝ × ℝ ↦
        Complex.exp (Complex.I * (Complex.ofReal p.1 + Complex.ofReal p.2)) := by fun_prop
    refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨φ, -, hφ_ae⟩ := (hS_tendsto_in_measure.comp hns).exists_seq_tendsto_ae
    refine ⟨φ, tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦ (hcont_exp.measurable.comp (hZ₀_real_meas.prodMk (hS_real_meas (ns (φ k)))))
        |>.aestronglyMeasurable) (integrable_const (1 : ℝ)) (fun k ↦ .of_forall fun ω ↦ ?_) ?_⟩
    · have hreal : Complex.I * (Complex.ofReal (φZ ω) + Complex.ofReal (φS (ns (φ k)) ω)) =
          Complex.ofReal (φZ ω + φS (ns (φ k)) ω) * Complex.I := by push_cast; ring
      rw [hreal, Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [hφ_ae] with ω hω
      have hcont_ω : Continuous fun y : ℝ ↦
          Complex.exp (Complex.I * (Complex.ofReal (φZ ω) + Complex.ofReal y)) := by fun_prop
      exact hcont_ω.continuousAt.tendsto.comp hω
  have hrhs_tendsto :
      Tendsto
        (fun m ↦ (∫ ω, Complex.exp (Complex.I * Complex.ofReal (φZ ω)) ∂P) *
          Complex.exp (-(1 / 2 : ℂ) * Complex.ofReal (V m (m + 1)))) atTop
        (𝓝 ((∫ ω, Complex.exp (Complex.I * Complex.ofReal (φZ ω)) ∂P) *
          Complex.exp (-(1 / 2 : ℂ) *
            Complex.ofReal (⟪η, (diffusionGramian C Γ t).toEuclideanLin η⟫_ℝ)))) := by
    have hriem' : Tendsto (fun m : ℕ ↦ V m (m + 1)) atTop
        (𝓝 ⟪η, (diffusionGramian C Γ t).toEuclideanLin η⟫_ℝ) := by
      simpa only [Finset.sum_mul, V, c, H, T] using tendsto_riemannSum_quadratic hC hΓ η ht
    have hcont_c : Continuous fun x : ℝ ↦
        (∫ ω, Complex.exp (Complex.I * Complex.ofReal (φZ ω)) ∂P) *
          Complex.exp (-(1 / 2 : ℂ) * Complex.ofReal x) := by fun_prop
    exact hcont_c.continuousAt.tendsto.comp hriem'
  simp_rw [happrox_eq] at hlhs_tendsto
  exact tendsto_nhds_unique hlhs_tendsto hrhs_tendsto

private lemma aemeasurable_itoIntegralVec (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (W j · ω))
    {C : ℝ → Matrix (Fin n) (Fin n) ℝ} {Γ : ℝ → Matrix (Fin n) (Fin N) ℝ}
    (hC : Continuous C) (hΓ : Continuous Γ) (t : ℝ) :
    AEMeasurable (fun ω ↦ WithLp.toLp 2 (itoIntegralVec hW C Γ t ω)) P :=
  continuous_toLp_fin.measurable.comp_aemeasurable
    (aemeasurable_pi_iff.mpr fun r ↦ Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
      ((hW.coord_isFilteredPreBrownianReal j).memLp_itoIntegral (hc j)
        (brownianIntegrable_det hW (continuous_integrandEntry hC hΓ r j)) t.toNNReal).aemeasurable)

private lemma continuous_charFun_integrand {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (q : E) :
    Continuous fun x : E ↦ Complex.exp (Complex.ofReal ⟪x, q⟫_ℝ * Complex.I) :=
  Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul continuous_const)

/-- **Multivariate Gaussian law of the vector Itô integral**: for `t ≥ 0`,
`WithLp.toLp 2 (itoIntegralVec hW C Γ t ·)` has law
`multivariateGaussian 0 (diffusionGramian C Γ t)`. -/
theorem hasLaw_itoIntegralVec (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (W j · ω))
    {C : ℝ → Matrix (Fin n) (Fin n) ℝ} {Γ : ℝ → Matrix (Fin n) (Fin N) ℝ}
    (hC : Continuous C) (hΓ : Continuous Γ) {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (itoIntegralVec hW C Γ t ω))
      (multivariateGaussian 0 (diffusionGramian C Γ t)) P where
  aemeasurable := aemeasurable_itoIntegralVec hW hc hC hΓ t
  map_eq := by
    have := hW.isProbabilityMeasure
    refine Measure.ext_of_charFun (funext fun η ↦ ?_)
    have hchar := charFun_initial_add_itoIntegralVec hW hc hC hΓ
      (Z₀ := fun _ _ ↦ 0) measurable_const ht 0 η
    simp only [inner_zero_right, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, integral_const, probReal_univ, one_smul, zero_add, one_mul] at hchar
    rw [charFun_apply, integral_map (aemeasurable_itoIntegralVec hW hc hC hΓ t)
      (continuous_charFun_integrand η).aestronglyMeasurable]
    have hlhs :
        (∫ ω, Complex.exp (Complex.ofReal (⟪WithLp.toLp 2 (itoIntegralVec hW C Γ t ω), η⟫_ℝ) *
          Complex.I) ∂P) =
        ∫ ω, Complex.exp (Complex.I *
          Complex.ofReal (⟪WithLp.toLp 2 (itoIntegralVec hW C Γ t ω), η⟫_ℝ)) ∂P :=
      integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [mul_comm])
    rw [hlhs, hchar, charFun_multivariateGaussian (posSemidef_diffusionGramian hC hΓ ht),
      inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub,
      real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      Matrix.toLpLin_apply, WithLp.ofLp_toLp]
    congr 1; ring

/-- **Independence of the vector Itô integral from the initial state**: for `t ≥ 0` and any
`ℱ 0`-measurable `Z₀`, `WithLp.toLp 2 (Z₀ ·)` and `WithLp.toLp 2 (itoIntegralVec hW C Γ t ·)` are
independent under `P`. -/
theorem indepFun_initial_itoIntegralVec (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (W j · ω))
    {C : ℝ → Matrix (Fin n) (Fin n) ℝ} {Γ : ℝ → Matrix (Fin n) (Fin N) ℝ}
    (hC : Continuous C) (hΓ : Continuous Γ)
    {Z₀ : Ω → Fin n → ℝ} (hZ₀ : Measurable[ℱ 0] Z₀) {t : ℝ} (ht : 0 ≤ t) :
    IndepFun (fun ω ↦ WithLp.toLp 2 (Z₀ ω))
      (fun ω ↦ WithLp.toLp 2 (itoIntegralVec hW C Γ t ω)) P := by
  have := hW.isProbabilityMeasure
  have hX_meas : Measurable (fun ω ↦ WithLp.toLp 2 (Z₀ ω)) :=
    continuous_toLp_fin.measurable.comp (hZ₀.mono (ℱ.le 0) le_rfl)
  have hY_law := hasLaw_itoIntegralVec hW hc hC hΓ ht
  rw [indepFun_iff_charFun_prod (hX_meas.aemeasurable (μ := P)) hY_law.aemeasurable]
  intro p
  have hpair_aem : AEMeasurable
      (fun ω ↦ WithLp.toLp 2
        (WithLp.toLp 2 (Z₀ ω), WithLp.toLp 2 (itoIntegralVec hW C Γ t ω))) P :=
    continuous_toLp_prod.measurable.comp_aemeasurable
      ((hX_meas.aemeasurable (μ := P)).prodMk hY_law.aemeasurable)
  have hchar_prod :
      charFun (P.map (fun ω ↦ WithLp.toLp 2
        (WithLp.toLp 2 (Z₀ ω), WithLp.toLp 2 (itoIntegralVec hW C Γ t ω)))) p =
      ∫ ω, Complex.exp (Complex.I *
        (Complex.ofReal (⟪WithLp.toLp 2 (Z₀ ω), p.ofLp.1⟫_ℝ) +
          Complex.ofReal (⟪WithLp.toLp 2 (itoIntegralVec hW C Γ t ω), p.ofLp.2⟫_ℝ))) ∂P := by
    rw [charFun_apply, integral_map hpair_aem (continuous_charFun_integrand p).aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only; congr 1; rw [WithLp.prod_inner_apply]; push_cast; ring
  have hchar_X :
      charFun (P.map (fun ω ↦ WithLp.toLp 2 (Z₀ ω))) p.ofLp.1 =
      ∫ ω, Complex.exp (Complex.I * Complex.ofReal (⟪WithLp.toLp 2 (Z₀ ω), p.ofLp.1⟫_ℝ)) ∂P := by
    rw [charFun_apply, integral_map (hX_meas.aemeasurable (μ := P))
      (continuous_charFun_integrand p.ofLp.1).aestronglyMeasurable]
    exact integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [mul_comm])
  have hchar_Y :
      charFun (P.map (fun ω ↦ WithLp.toLp 2 (itoIntegralVec hW C Γ t ω))) p.ofLp.2 =
      Complex.exp (-(1 / 2 : ℂ) *
        Complex.ofReal (⟪p.ofLp.2, (diffusionGramian C Γ t).toEuclideanLin p.ofLp.2⟫_ℝ)) := by
    rw [hY_law.map_eq, charFun_multivariateGaussian (posSemidef_diffusionGramian hC hΓ ht),
      inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub,
      real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      Matrix.toLpLin_apply, WithLp.ofLp_toLp]
    congr 1; ring
  rw [hchar_prod, hchar_X, hchar_Y]
  exact charFun_initial_add_itoIntegralVec hW hc hC hΓ hZ₀ ht p.ofLp.1 p.ofLp.2

private lemma aemeasurable_linearPeriodicSDESol (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (W j · ω))
    {C : ℝ → Matrix (Fin n) (Fin n) ℝ} {Γ : ℝ → Matrix (Fin n) (Fin N) ℝ}
    (hC : Continuous C) (hΓ : Continuous Γ)
    {Z₀ : Ω → Fin n → ℝ} (hZ₀ : Measurable[ℱ 0] Z₀) (ε t : ℝ) :
    AEMeasurable (fun ω ↦ WithLp.toLp 2 (linearPeriodicSDESol hW C Γ Z₀ ε t ω)) P := by
  let L : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n) :=
    { toFun := fun p ↦ WithLp.toLp 2
        (fundamentalMatrix C t *ᵥ (p.1.ofLp + Real.sqrt ε • p.2.ofLp))
      map_add' := fun p q ↦ by ext r; simp [Matrix.mulVec_add, smul_add, add_add_add_comm]
      map_smul' := fun a p ↦ by
        ext r; simp [Matrix.mulVec_add, Matrix.mulVec_smul, smul_add, smul_comm a] }
  have hX_meas : Measurable (fun ω ↦ WithLp.toLp 2 (Z₀ ω)) :=
    continuous_toLp_fin.measurable.comp (hZ₀.mono (ℱ.le 0) le_rfl)
  exact L.toContinuousLinearMap.continuous.measurable.comp_aemeasurable
    ((hX_meas.aemeasurable (μ := P)).prodMk (aemeasurable_itoIntegralVec hW hc hC hΓ t))

/-- **Gaussian distribution of the linear periodic SDE solution**: if `Z₀` is `ℱ 0`-measurable
with Gaussian law `\mathbb{N}_n(\mu_0, S_0)` (`S_0 \succeq 0`), then for all `t ≥ 0` and `ε ≥ 0`,
`\mathbf{Z}_\epsilon(t)` follows `\mathbb{N}_n(\Phi_C(t)\mu_0, \Sigma_\epsilon^c(t))`. -/
theorem hasLaw_linearPeriodicSDESol (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (W j · ω))
    {C : ℝ → Matrix (Fin n) (Fin n) ℝ} {Γ : ℝ → Matrix (Fin n) (Fin N) ℝ}
    (hC : Continuous C) (hΓ : Continuous Γ)
    {Z₀ : Ω → Fin n → ℝ} (hZ₀ : Measurable[ℱ 0] Z₀)
    {μ₀ : EuclideanSpace ℝ (Fin n)} {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef)
    (hZ₀_law : HasLaw (fun ω ↦ WithLp.toLp 2 (Z₀ ω)) (multivariateGaussian μ₀ S₀) P)
    {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (linearPeriodicSDESol hW C Γ Z₀ ε t ω))
      (multivariateGaussian (WithLp.toLp 2 (fundamentalMatrix C t *ᵥ μ₀.ofLp))
        (periodicCovariance C Γ S₀ ε t)) P where
  aemeasurable := aemeasurable_linearPeriodicSDESol hW hc hC hΓ hZ₀ ε t
  map_eq := by
    have := hW.isProbabilityMeasure
    refine Measure.ext_of_charFun (funext fun ζ ↦ ?_)
    let ξ : EuclideanSpace ℝ (Fin n) := (fundamentalMatrix C t)ᵀ.toEuclideanLin ζ
    let η : EuclideanSpace ℝ (Fin n) :=
      ((Real.sqrt ε) • (fundamentalMatrix C t)ᵀ).toEuclideanLin ζ
    have hinner_split : ∀ ω,
        ⟪WithLp.toLp 2 (linearPeriodicSDESol hW C Γ Z₀ ε t ω), ζ⟫_ℝ =
          ⟪WithLp.toLp 2 (Z₀ ω), ξ⟫_ℝ + ⟪WithLp.toLp 2 (itoIntegralVec hW C Γ t ω), η⟫_ℝ := by
      intro ω
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, star_trivial, star_trivial]
      change ζ.ofLp ⬝ᵥ linearPeriodicSDESol hW C Γ Z₀ ε t ω =
        ((fundamentalMatrix C t)ᵀ *ᵥ ζ.ofLp) ⬝ᵥ Z₀ ω +
          (((Real.sqrt ε) • (fundamentalMatrix C t)ᵀ) *ᵥ ζ.ofLp) ⬝ᵥ itoIntegralVec hW C Γ t ω
      rw [linearPeriodicSDESol_def, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
        dotProduct_smul, Matrix.smul_mulVec, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec]
    have hchar_sol :
        charFun (P.map (fun ω ↦ WithLp.toLp 2 (linearPeriodicSDESol hW C Γ Z₀ ε t ω))) ζ =
        (∫ ω, Complex.exp (Complex.I * Complex.ofReal (⟪WithLp.toLp 2 (Z₀ ω), ξ⟫_ℝ)) ∂P) *
          Complex.exp (-(1 / 2 : ℂ) *
            Complex.ofReal (⟪η, (diffusionGramian C Γ t).toEuclideanLin η⟫_ℝ)) := by
      rw [charFun_apply, integral_map (aemeasurable_linearPeriodicSDESol hW hc hC hΓ hZ₀ ε t)
        (continuous_charFun_integrand ζ).aestronglyMeasurable]
      have hcongr :
          (∫ ω, Complex.exp (Complex.ofReal
            (⟪WithLp.toLp 2 (linearPeriodicSDESol hW C Γ Z₀ ε t ω), ζ⟫_ℝ) * Complex.I) ∂P) =
          ∫ ω, Complex.exp (Complex.I *
            (Complex.ofReal (⟪WithLp.toLp 2 (Z₀ ω), ξ⟫_ℝ) +
              Complex.ofReal (⟪WithLp.toLp 2 (itoIntegralVec hW C Γ t ω), η⟫_ℝ))) ∂P :=
        integral_congr_ae (.of_forall fun ω ↦ by
          dsimp only; congr 1; rw [hinner_split ω, Complex.ofReal_add, mul_comm])
      rw [hcongr]
      exact charFun_initial_add_itoIntegralVec hW hc hC hΓ hZ₀ ht ξ η
    have hchar_Z₀ :
        (∫ ω, Complex.exp (Complex.I * Complex.ofReal (⟪WithLp.toLp 2 (Z₀ ω), ξ⟫_ℝ)) ∂P) =
        Complex.exp (Complex.ofReal (⟪ξ, μ₀⟫_ℝ) * Complex.I -
          Complex.ofReal (ξ.ofLp ⬝ᵥ S₀ *ᵥ ξ.ofLp) / 2) := by
      have h1 := congrFun (congrArg charFun hZ₀_law.map_eq) ξ
      rw [charFun_apply, integral_map hZ₀_law.aemeasurable
        (continuous_charFun_integrand ξ).aestronglyMeasurable,
        charFun_multivariateGaussian hS₀] at h1
      have h2 :
          (∫ ω, Complex.exp (Complex.I * Complex.ofReal (⟪WithLp.toLp 2 (Z₀ ω), ξ⟫_ℝ)) ∂P) =
          ∫ ω, Complex.exp (Complex.ofReal (⟪WithLp.toLp 2 (Z₀ ω), ξ⟫_ℝ) * Complex.I) ∂P :=
        integral_congr_ae (.of_forall fun ω ↦ by
          change Complex.exp _ = Complex.exp _; congr 1; ring)
      exact h2.trans h1
    have hmean_eq : ⟪ξ, μ₀⟫_ℝ = ⟪ζ, WithLp.toLp 2 (fundamentalMatrix C t *ᵥ μ₀.ofLp)⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, star_trivial]
      change μ₀.ofLp ⬝ᵥ ((fundamentalMatrix C t)ᵀ *ᵥ ζ.ofLp) =
        (fundamentalMatrix C t *ᵥ μ₀.ofLp) ⬝ᵥ ζ.ofLp
      rw [dotProduct_comm, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, dotProduct_comm]
    have hquad_S₀ : ξ.ofLp ⬝ᵥ S₀ *ᵥ ξ.ofLp =
        ζ.ofLp ⬝ᵥ (fundamentalMatrix C t * S₀ * (fundamentalMatrix C t)ᵀ) *ᵥ ζ.ofLp := by
      symm
      change ζ.ofLp ⬝ᵥ ((fundamentalMatrix C t * S₀ * (fundamentalMatrix C t)ᵀ) *ᵥ ζ.ofLp) =
        ((fundamentalMatrix C t)ᵀ *ᵥ ζ.ofLp) ⬝ᵥ (S₀ *ᵥ ((fundamentalMatrix C t)ᵀ *ᵥ ζ.ofLp))
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
    have hquad_G :
        ⟪η, (diffusionGramian C Γ t).toEuclideanLin η⟫_ℝ =
        ε * (ζ.ofLp ⬝ᵥ (fundamentalMatrix C t * diffusionGramian C Γ t *
          (fundamentalMatrix C t)ᵀ) *ᵥ ζ.ofLp) := by
      rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      change (((Real.sqrt ε) • (fundamentalMatrix C t)ᵀ) *ᵥ ζ.ofLp) ⬝ᵥ
          (diffusionGramian C Γ t *ᵥ (((Real.sqrt ε) • (fundamentalMatrix C t)ᵀ) *ᵥ ζ.ofLp)) = _
      rw [Matrix.smul_mulVec, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, ← mul_assoc, Real.mul_self_sqrt hε]
      congr 1; symm
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
    rw [hchar_sol, hchar_Z₀, ← Complex.exp_add,
      charFun_multivariateGaussian (posSemidef_periodicCovariance hC hΓ hS₀ hε ht),
      hmean_eq, hquad_S₀, hquad_G]
    congr 1
    simp only [periodicCovariance_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    push_cast; ring

/-- **Gaussian distribution of an affine-shifted linear periodic SDE solution**: adding a
deterministic vector `xStar : Fin n → ℝ` shifts the Gaussian mean to
`xStar + \Phi_C(t) \mu_0` while preserving covariance `\Sigma_\epsilon^c(t)`. -/
theorem hasLaw_const_add_linearPeriodicSDESol (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (W j · ω))
    {C : ℝ → Matrix (Fin n) (Fin n) ℝ} {Γ : ℝ → Matrix (Fin n) (Fin N) ℝ}
    (hC : Continuous C) (hΓ : Continuous Γ)
    {Z₀ : Ω → Fin n → ℝ} (hZ₀ : Measurable[ℱ 0] Z₀)
    {μ₀ : EuclideanSpace ℝ (Fin n)} {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef)
    (hZ₀_law : HasLaw (fun ω ↦ WithLp.toLp 2 (Z₀ ω)) (multivariateGaussian μ₀ S₀) P)
    (xStar : Fin n → ℝ) {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (xStar + linearPeriodicSDESol hW C Γ Z₀ ε t ω))
      (multivariateGaussian (WithLp.toLp 2 (xStar + fundamentalMatrix C t *ᵥ μ₀.ofLp))
        (periodicCovariance C Γ S₀ ε t)) P where
  aemeasurable := by
    have hcomp : (fun ω ↦ WithLp.toLp 2 (xStar + linearPeriodicSDESol hW C Γ Z₀ ε t ω)) =
        (fun z : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 xStar + z) ∘
          (fun ω ↦ WithLp.toLp 2 (linearPeriodicSDESol hW C Γ Z₀ ε t ω)) := by ext ω r; simp
    rw [hcomp]
    exact (continuous_const.add continuous_id).measurable.comp_aemeasurable
      (aemeasurable_linearPeriodicSDESol hW hc hC hΓ hZ₀ ε t)
  map_eq := by
    have hsol := hasLaw_linearPeriodicSDESol hW hc hC hΓ hZ₀ hS₀ hZ₀_law hε ht
    have hcov_psd := posSemidef_periodicCovariance hC hΓ hS₀ hε ht
    have hcomp : (fun ω ↦ WithLp.toLp 2 (xStar + linearPeriodicSDESol hW C Γ Z₀ ε t ω)) =
        (fun z : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 xStar + (1 : ℝ) • z) ∘
          (fun ω ↦ WithLp.toLp 2 (linearPeriodicSDESol hW C Γ Z₀ ε t ω)) := by ext ω r; simp
    have hshift_meas : Measurable
        (fun z : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 xStar + (1 : ℝ) • z) := by fun_prop
    rw [hcomp, ← hshift_meas.aemeasurable.map_map_of_aemeasurable hsol.aemeasurable, hsol.map_eq,
      map_add_smul_multivariateGaussian _ hcov_psd (WithLp.toLp 2 xStar) 1]
    simp [WithLp.toLp_add]

/-- **Periodicity in distribution**: when `μ₀ = 0`, `C` and `Γ` are continuous and `θ`-periodic
(`0 ≤ θ`, `0 ≤ t`), and `S₀` solves the periodic discrete Lyapunov equation at `θ`, the law of
`\mathbf{Z}_\epsilon(t + \theta)` equals the law of `\mathbf{Z}_\epsilon(t)`. -/
theorem hasLaw_linearPeriodicSDESol_add_period (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (W j · ω))
    {C : ℝ → Matrix (Fin n) (Fin n) ℝ} {Γ : ℝ → Matrix (Fin n) (Fin N) ℝ}
    (hC : Continuous C) (hΓ : Continuous Γ)
    {θ : ℝ} (hCper : Function.Periodic C θ) (hΓper : Function.Periodic Γ θ)
    {Z₀ : Ω → Fin n → ℝ} (hZ₀ : Measurable[ℱ 0] Z₀)
    {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef)
    (hZ₀_law : HasLaw (fun ω ↦ WithLp.toLp 2 (Z₀ ω)) (multivariateGaussian 0 S₀) P)
    {ε t : ℝ} (hε : 0 ≤ ε) (hθ : 0 ≤ θ) (ht : 0 ≤ t)
    (hlyap : discreteLyapunovOp S₀ (fundamentalMatrix C θ)
      (ε • (fundamentalMatrix C θ * diffusionGramian C Γ θ * (fundamentalMatrix C θ)ᵀ)) = 0) :
    P.map (fun ω ↦ WithLp.toLp 2 (linearPeriodicSDESol hW C Γ Z₀ ε (t + θ) ω)) =
      P.map (fun ω ↦ WithLp.toLp 2 (linearPeriodicSDESol hW C Γ Z₀ ε t ω)) := by
  have h1 := (hasLaw_linearPeriodicSDESol hW hc hC hΓ hZ₀ hS₀ hZ₀_law hε (add_nonneg ht hθ)).map_eq
  have h2 := (hasLaw_linearPeriodicSDESol hW hc hC hΓ hZ₀ hS₀ hZ₀_law hε ht).map_eq
  have hmean :
      (WithLp.toLp 2 (fundamentalMatrix C (t + θ) *ᵥ (0 : EuclideanSpace ℝ (Fin n)).ofLp) :
        EuclideanSpace ℝ (Fin n)) =
      WithLp.toLp 2 (fundamentalMatrix C t *ᵥ (0 : EuclideanSpace ℝ (Fin n)).ofLp) := by simp
  rw [h1, h2, hmean, periodicCovariance_add_period hC hΓ hCper hΓper hlyap t]

/-- **Existence of Lebesgue density for nondegenerate periodic covariance**: when
`\Sigma_\epsilon^c(t)` is positive definite, `\mathbf{Z}_\epsilon(t)` admits a density with
respect to Lebesgue measure. -/
theorem hasPDF_linearPeriodicSDESol (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (W j · ω))
    {C : ℝ → Matrix (Fin n) (Fin n) ℝ} {Γ : ℝ → Matrix (Fin n) (Fin N) ℝ}
    (hC : Continuous C) (hΓ : Continuous Γ)
    {Z₀ : Ω → Fin n → ℝ} (hZ₀ : Measurable[ℱ 0] Z₀)
    {μ₀ : EuclideanSpace ℝ (Fin n)} {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef)
    (hZ₀_law : HasLaw (fun ω ↦ WithLp.toLp 2 (Z₀ ω)) (multivariateGaussian μ₀ S₀) P)
    {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t) (hpos : (periodicCovariance C Γ S₀ ε t).PosDef) :
    HasPDF (fun ω ↦ WithLp.toLp 2 (linearPeriodicSDESol hW C Γ Z₀ ε t ω)) P :=
  hasPDF_of_hasLaw_multivariateGaussian hpos
    (hasLaw_linearPeriodicSDESol hW hc hC hΓ hZ₀ hS₀ hZ₀_law hε ht)

/-- **Explicit Gaussian density formula**: when `\Sigma_\epsilon^c(t)` is positive definite, the
Lebesgue density of `\mathbf{Z}_\epsilon(t)` equals
`multivariateGaussianPDF (\Phi_C(t)\mu_0) (\Sigma_\epsilon^c(t))` almost everywhere. -/
theorem pdf_linearPeriodicSDESol_eq (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (W j · ω))
    {C : ℝ → Matrix (Fin n) (Fin n) ℝ} {Γ : ℝ → Matrix (Fin n) (Fin N) ℝ}
    (hC : Continuous C) (hΓ : Continuous Γ)
    {Z₀ : Ω → Fin n → ℝ} (hZ₀ : Measurable[ℱ 0] Z₀)
    {μ₀ : EuclideanSpace ℝ (Fin n)} {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef)
    (hZ₀_law : HasLaw (fun ω ↦ WithLp.toLp 2 (Z₀ ω)) (multivariateGaussian μ₀ S₀) P)
    {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t) (hpos : (periodicCovariance C Γ S₀ ε t).PosDef) :
    pdf (fun ω ↦ WithLp.toLp 2 (linearPeriodicSDESol hW C Γ Z₀ ε t ω)) P =ᵐ[volume]
      multivariateGaussianPDF (WithLp.toLp 2 (fundamentalMatrix C t *ᵥ μ₀.ofLp))
        (periodicCovariance C Γ S₀ ε t) :=
  pdf_eq_multivariateGaussianPDF_of_hasLaw_multivariateGaussian hpos
    (hasLaw_linearPeriodicSDESol hW hc hC hΓ hZ₀ hS₀ hZ₀_law hε ht)

end LinearPeriodicSDESolution

end Papers.arxiv_2407_09901
