module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duc Trong Dang, Van Ha Hoang, Phuc Hung
   Thai, "Nonparametric density estimation for stationary processes under multiplicative
   measurement errors", arXiv:2403.13410, https://arxiv.org/abs/2403.13410. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
public import PaperLib.Statistics.Nonparametric.MinimaxLowerBound
public import PaperLib.Statistics.TimeSeries.MixingMoments
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Order.SetNotation
public import Papers.arxiv_2403_13410.AlmostSure
public import Papers.arxiv_2403_13410.MinimaxBumpKernel
public import Papers.arxiv_2403_13410.MinimaxChiSqReduction
public import Papers.arxiv_2403_13410.MinimaxLowerPerturbation

/-!
# Pointwise Minimax MSE Lower Bound over Stationary $\alpha$-Mixing Processes

This module proves Theorem 4.3 (`\label{th:lower-bounds-estimators}`) of
`main.tex` (`arXiv:2403.13410`), establishing the non-asymptotic
minimax lower bound $n^{-2s / (1 + 2\\kappa + 2s)}$ over all measurable estimators and all
admissible stationary $\alpha$-mixing multiplicative measurement-error processes $Y_j = X_j U_j$
with target density $f_X \in \mathcal{F}_{x,r}(A, s)$ and ordinary-smooth error density $g$
satisfying `AssumptionB1`.

## Main declarations

- `Papers.«arxiv-2403.13410».minimax_mse_lower_bound`: unconditional $\mathbb{R}_{\ge 0}^\infty$-
  valued minimax MSE lower bound over all measurable estimators and admissible stationary
  $\alpha$-mixing processes (Theorem 4.3, `\label{th:lower-bounds-estimators}`).
- `Papers.«arxiv-2403.13410».two_hypotheses_pointwise_mse_lower_bound`: explicit two-hypotheses
  i.i.d. witness lower bound for integrable squared error.
- `Papers.«arxiv-2403.13410».minimax_mse_lower_bound_bdd`: $\mathbb{R}$-valued Bochner minimax MSE
  lower bound over uniformly bounded measurable estimators.

## Source correspondence

- `main.tex` (`arXiv:2403.13410`): Section 4.2 (Theorem 4.3,
  `\label{th:lower-bounds-estimators}`, lines 303–314) and Section 5.4 (lines 802–810).

## Formalization notes

- None.
-/

public section

namespace Papers.arxiv_2403_13410

open MeasureTheory Complex Filter ProbabilityTheory InformationTheory
open PaperLib PaperLib.ProbabilityTheory
open scoped Topology ENNReal FourierTransform Convolution Interval

/-! ### 3. Theorem 4.3: Pointwise Minimax MSE Lower Bounds -/

section MinimaxLowerBounds

private lemma localHolderDensityClass_mono_A {x r A₁ A₂ s : ℝ} (hA : A₁ ≤ A₂)
    {f : ℝ → ℝ} (hf : f ∈ localHolderDensityClass x r A₁ s) :
    f ∈ localHolderDensityClass x r A₂ s := by
  rw [mem_localHolderDensityClass_iff] at hf ⊢
  refine ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1,
    fun k hk u hu ↦ (hf.2.2.2.2.1 k hk u hu).trans hA,
    fun u₁ hu₁ u₂ hu₂ ↦ (hf.2.2.2.2.2 u₁ hu₁ u₂ hu₂).trans
      (mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg (abs_nonneg _) _))⟩

private lemma minimax_two_hypotheses_core {g : ℝ → ℝ} {κ c C D x r A s : ℝ}
    (hB1 : AssumptionB1 g κ c C D) (hx : 0 < x) (hr : 1 < r) (hA : 0 < A) (hs : 0 < s) :
    ∃ C_low > 0, ∀ n : ℕ, 1 ≤ n →
      ∃ f₀ f₁ : ℝ → ℝ,
        ∃ (P₀ P₁ : Measure ((ℕ → ℝ) × (ℕ → ℝ))) (X₀ U₀ X₁ U₁ : ℕ → (ℕ → ℝ) × (ℕ → ℝ) → ℝ),
          f₀ ∈ localHolderDensityClass x r A s ∧
          f₁ ∈ localHolderDensityClass x r A s ∧
          IsAlphaMixingMultErrorProcess P₀ X₀ U₀ f₀ g ∧
          IsAlphaMixingMultErrorProcess P₁ X₁ U₁ f₁ g ∧
          (∀ k ≥ 1, natProcessAlphaMixing X₀ P₀ k = 0 ∧
            natProcessAlphaMixing U₀ P₀ k = 0 ∧
            natProcessAlphaMixing (fun j ω ↦ X₀ j ω * U₀ j ω) P₀ k = 0) ∧
          (∀ k ≥ 1, natProcessAlphaMixing X₁ P₁ k = 0 ∧
            natProcessAlphaMixing U₁ P₁ k = 0 ∧
            natProcessAlphaMixing (fun j ω ↦ X₁ j ω * U₁ j ω) P₁ k = 0) ∧
          ∀ f_hat : (Fin n → ℝ) → ℝ, Measurable f_hat →
            ENNReal.ofReal (C_low * (n : ℝ) ^ (-(2 * s / (1 + 2 * κ + 2 * s)))) ≤
              max (∫⁻ ω, ENNReal.ofReal
                  ((f_hat (fun i : Fin n ↦ X₀ i.1 ω * U₀ i.1 ω) - f₀ x) ^ 2) ∂P₀)
                (∫⁻ ω, ENNReal.ofReal
                  ((f_hat (fun i : Fin n ↦ X₁ i.1 ω * U₁ i.1 ω) - f₁ x) ^ 2) ∂P₁) := by
  obtain ⟨lam₀, hlam_pos, _, hf₀_half, _, hf₀_low, hf₀_mul⟩ :=
    exists_baseDensity_props hx hr hA hs
  let f₀ := baseDensity x r lam₀
  have hf₀_cls : f₀ ∈ localHolderDensityClass x r A s :=
    localHolderDensityClass_mono_A (by linarith) hf₀_half
  obtain ⟨hf₀_meas, hf₀_nn, hf₀_one, _, _, _⟩ := mem_localHolderDensityClass_iff.mp hf₀_half
  obtain ⟨c_f0, hcf0_pos, hconv_low⟩ := multConv_baseDensity_lower_bound hx hlam_pos
    hf₀_low hf₀_mul hf₀_meas hf₀_nn hB1.hg_meas hB1.hg_nonneg hB1.hg_int_one
  obtain ⟨c_max, _, hcmax_pos, _, _, hpert⟩ := exists_perturbation_amp_bound
    hx hr hA hs hlam_pos hf₀_half hf₀_low
  obtain ⟨M_b', hMb'_nn, hMb'_le⟩ := exists_deriv_bumpPhi_bound
  have hC_pos : 0 < C := lt_of_lt_of_le hB1.hc hB1.hcC
  let C_chi : ℝ := c_f0⁻¹ * (2 * C ^ 2 / Real.pi + 2 * (M_b' * C + D) ^ 2 / Real.pi)
  have hCchi_pos : 0 < C_chi := by dsimp only [C_chi]; have := hB1.hD; positivity
  let c_amp : ℝ := min c_max (Real.sqrt (1 / (2 * C_chi)))
  have hc_pos : 0 < c_amp := lt_min hcmax_pos (Real.sqrt_pos.mpr (by positivity))
  have hc_le : c_amp ≤ c_max := min_le_left _ _
  have hc_chi : C_chi * c_amp ^ 2 ≤ 1 / 2 := by
    have h1 : c_amp ^ 2 ≤ 1 / (2 * C_chi) := by
      calc c_amp ^ 2 ≤ (Real.sqrt (1 / (2 * C_chi))) ^ 2 :=
            pow_le_pow_left₀ hc_pos.le (min_le_right _ _) 2
        _ = 1 / (2 * C_chi) := Real.sq_sqrt (by positivity)
    calc C_chi * c_amp ^ 2 ≤ C_chi * (1 / (2 * C_chi)) :=
          mul_le_mul_of_nonneg_left h1 hCchi_pos.le
      _ = 1 / 2 := by field_simp [hCchi_pos.ne']
  let C_low : ℝ := ((c_amp * x⁻¹ * phiZero 0) / 2) ^ 2 * ((1 / 4 : ℝ) * Real.exp (-(1 / 2 : ℝ)))
  have hClow_pos : 0 < C_low := mul_pos (sq_pos_of_pos (div_pos
    (mul_pos (mul_pos hc_pos (inv_pos.mpr hx)) phiZero_pos_at_zero) (by norm_num)))
    (mul_pos (by norm_num) (Real.exp_pos _))
  refine ⟨C_low, hClow_pos, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hden_pos : 0 < 1 + 2 * κ + 2 * s := by linarith [hB1.hκ]
  let ω : ℝ := (n : ℝ) ^ (1 / (1 + 2 * κ + 2 * s))
  have hω_ge1 : 1 ≤ ω := Real.one_le_rpow hn_ge1 (by positivity)
  obtain ⟨h_half, hf₁_cls⟩ := hpert ω c_amp hω_ge1 hc_pos hc_le
  let ψ := perturbation x ω c_amp s
  let f₁ : ℝ → ℝ := fun u ↦ f₀ u + ψ u
  obtain ⟨hf₁_meas, hf₁_nn, hf₁_one, _, _, _⟩ := mem_localHolderDensityClass_iff.mp hf₁_cls
  obtain ⟨_, hP0, hP1, hchi_le⟩ := chiSqDiv_perturbation_bound hB1 hx hf₀_mul hf₀_meas hf₀_nn
    hf₀_one hcf0_pos hconv_low hMb'_nn hMb'_le hω_ge1 hc_pos h_half hf₁_one
  let μY₀ := (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
    fun y ↦ ENNReal.ofReal (multConv f₀ g y)
  let μY₁ := (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
    fun y ↦ ENNReal.ofReal (multConv f₁ g y)
  obtain ⟨hproc₀, hmix₀, hlaw₀⟩ := iid_witness_of_densities hf₀_meas hf₀_nn hf₀_one
    hB1.hg_meas hB1.hg_nonneg hB1.hg_int_one n
  obtain ⟨hproc₁, hmix₁, hlaw₁⟩ := iid_witness_of_densities hf₁_meas hf₁_nn hf₁_one
    hB1.hg_meas hB1.hg_nonneg hB1.hg_int_one n
  let P₀ : Measure ((ℕ → ℝ) × (ℕ → ℝ)) :=
    (Measure.infinitePi fun _ : ℕ ↦
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (f₀ t)).prod
    (Measure.infinitePi fun _ : ℕ ↦
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun u ↦ ENNReal.ofReal (g u))
  let P₁ : Measure ((ℕ → ℝ) × (ℕ → ℝ)) :=
    (Measure.infinitePi fun _ : ℕ ↦
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (f₁ t)).prod
    (Measure.infinitePi fun _ : ℕ ↦
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun u ↦ ENNReal.ofReal (g u))
  let X₀ : ℕ → (ℕ → ℝ) × (ℕ → ℝ) → ℝ := fun j p ↦ p.1 j
  let U₀ : ℕ → (ℕ → ℝ) × (ℕ → ℝ) → ℝ := fun j p ↦ p.2 j
  have hP0_prob : IsProbabilityMeasure P₀ := hproc₀.1
  have hP1_prob : IsProbabilityMeasure P₁ := hproc₁.1
  refine ⟨f₀, f₁, P₀, P₁, X₀, U₀, X₀, U₀, hf₀_cls, hf₁_cls, hproc₀, hproc₁, hmix₀, hmix₁,
    fun f_hat hf_hat ↦ ?_⟩
  let Q₀ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μY₀
  let Q₁ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μY₁
  have hQ₀_prob : IsProbabilityMeasure Q₀ := inferInstance
  have hQ₁_prob : IsProbabilityMeasure Q₁ := inferInstance
  have hω_pow_inv : (n : ℝ) * ω ^ (-(1 + 2 * κ + 2 * s)) = 1 := by
    dsimp only [ω]
    rw [← Real.rpow_mul hn_pos.le, one_div, mul_neg, inv_mul_cancel₀ hden_pos.ne',
      Real.rpow_neg_one, mul_inv_cancel₀ hn_pos.ne']
  have hn_kl_le : klDiv Q₁ Q₀ ≤ ENNReal.ofReal (1 / 2) := by
    calc klDiv Q₁ Q₀ = (n : ℝ≥0∞) * klDiv μY₁ μY₀ := by
          simpa using klDiv_pi_const (ι := Fin n) μY₁ μY₀
      _ ≤ (n : ℝ≥0∞) * chiSqDiv μY₁ μY₀ :=
          mul_le_mul_of_nonneg_left (klDiv_le_chiSqDiv μY₁ μY₀) (bot_le : (0 : ℝ≥0∞) ≤ n)
      _ ≤ (n : ℝ≥0∞) * ENNReal.ofReal (C_chi * c_amp ^ 2 * ω ^ (-(1 + 2 * κ + 2 * s))) :=
          mul_le_mul_of_nonneg_left hchi_le (bot_le : (0 : ℝ≥0∞) ≤ n)
      _ = ENNReal.ofReal ((n : ℝ) * (C_chi * c_amp ^ 2 * ω ^ (-(1 + 2 * κ + 2 * s)))) := by
          rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul hn_pos.le]
      _ = ENNReal.ofReal (C_chi * c_amp ^ 2) := by
          congr 1; rw [mul_comm (C_chi * c_amp ^ 2), ← mul_assoc, hω_pow_inv, one_mul]
      _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal hc_chi
  have hkl_fin : klDiv Q₁ Q₀ ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hn_kl_le
  have hkl_real : (klDiv Q₁ Q₀).toReal ≤ 1 / 2 := by
    simpa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hn_kl_le
  let r_n : ℝ := ((c_amp * x⁻¹ * phiZero 0) / 2) * (n : ℝ) ^ (-(s / (1 + 2 * κ + 2 * s)))
  have hrn_pos : 0 < r_n := mul_pos (div_pos
    (mul_pos (mul_pos hc_pos (inv_pos.mpr hx)) phiZero_pos_at_zero) (by norm_num))
    (Real.rpow_pos_of_pos hn_pos _)
  have h_dist : dist (f₀ x) (f₁ x) = c_amp * x⁻¹ * phiZero 0 * ω ^ (-s) := by
    rw [Real.dist_eq, show f₀ x - f₁ x = -ψ x by dsimp only [f₁]; ring, abs_neg]
    dsimp only [ψ]
    rw [perturbation_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hx h),
      div_self hx.ne', Real.log_one, mul_zero,
      abs_of_pos (mul_pos (mul_pos (mul_pos hc_pos (Real.rpow_pos_of_pos
        (lt_of_lt_of_le zero_lt_one hω_ge1) (-s))) (inv_pos.mpr hx)) phiZero_pos_at_zero)]
    ring
  have h_sep : 2 * r_n ≤ dist (f₀ x) (f₁ x) := by
    rw [h_dist]
    have hωs : ω ^ (-s) = (n : ℝ) ^ (-(s / (1 + 2 * κ + 2 * s))) := by
      dsimp only [ω]; rw [← Real.rpow_mul hn_pos.le]; congr 1; ring
    dsimp only [r_n]; rw [hωs]; ring_nf; exact le_rfl
  let E₀ : Set (Fin n → ℝ) := {y | r_n ≤ dist (f_hat y) (f₀ x)}
  let E₁ : Set (Fin n → ℝ) := {y | r_n ≤ dist (f_hat y) (f₁ x)}
  have hE₀_meas : MeasurableSet E₀ :=
    measurableSet_le measurable_const (hf_hat.dist measurable_const)
  have h_bh : (1 / 4 : ℝ) * Real.exp (-(1 / 2 : ℝ)) ≤ max (Q₀.real E₀) (Q₁.real E₁) := by
    have hbh0 := two_hypotheses_bretagnolleHuber_lower_bound Q₀ Q₁ h_sep hkl_fin f_hat hE₀_meas
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hkl_real))
      (by norm_num)).trans hbh0
  let Yobs : (ℕ → ℝ) × (ℕ → ℝ) → Fin n → ℝ := fun p i ↦ X₀ i.1 p * U₀ i.1 p
  have hYobs_meas : Measurable Yobs := Measurable.of_eval fun i ↦
    ((measurable_pi_apply i.1).comp measurable_fst).mul
      ((measurable_pi_apply i.1).comp measurable_snd)
  have h_markov : ∀ (P : Measure ((ℕ → ℝ) × (ℕ → ℝ))) (f_hyp : ℝ → ℝ) (Q : Measure (Fin n → ℝ)),
      IsProbabilityMeasure P → P.map Yobs = Q →
      let E : Set (Fin n → ℝ) := {y | r_n ≤ dist (f_hat y) (f_hyp x)}
      ENNReal.ofReal (r_n ^ 2 * Q.real E) ≤
        ∫⁻ p, ENNReal.ofReal ((f_hat (Yobs p) - f_hyp x) ^ 2) ∂P := by
    intro P f_hyp Q hP hmap E
    let Z : (ℕ → ℝ) × (ℕ → ℝ) → ℝ≥0∞ := fun p ↦
      ENNReal.ofReal ((f_hat (Yobs p) - f_hyp x) ^ 2)
    have hZ_meas : Measurable Z :=
      ((hf_hat.comp hYobs_meas).sub measurable_const |>.pow_const 2).ennreal_ofReal
    have hE_meas : MeasurableSet E :=
      measurableSet_le measurable_const (hf_hat.dist measurable_const)
    have hpre_eq : Yobs ⁻¹' E = {p | ENNReal.ofReal (r_n ^ 2) ≤ Z p} := by
      ext p
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, E, Z, Real.dist_eq,
        ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)]
      rw [← sq_abs (f_hat (Yobs p) - f_hyp x)]
      exact (sq_le_sq₀ hrn_pos.le (abs_nonneg _)).symm
    have hQE_ne_top : Q E ≠ ∞ := by
      rw [← hmap, Measure.map_apply hYobs_meas hE_meas]
      exact measure_ne_top P _
    have hP_pre : P (Yobs ⁻¹' E) = ENNReal.ofReal (Q.real E) := by
      rw [← Measure.map_apply hYobs_meas hE_meas, hmap, Measure.real_def,
        ENNReal.ofReal_toReal hQE_ne_top]
    calc ENNReal.ofReal (r_n ^ 2 * Q.real E)
        = ENNReal.ofReal (r_n ^ 2) * ENNReal.ofReal (Q.real E) :=
          ENNReal.ofReal_mul (sq_nonneg _)
      _ = ENNReal.ofReal (r_n ^ 2) * P {p | ENNReal.ofReal (r_n ^ 2) ≤ Z p} := by
          rw [← hP_pre, hpre_eq]
      _ ≤ ∫⁻ p, Z p ∂P := mul_meas_ge_le_lintegral hZ_meas (ENNReal.ofReal (r_n ^ 2))
  have hmk0 := h_markov P₀ f₀ Q₀ hP0_prob hlaw₀
  have hmk1 := h_markov P₁ f₁ Q₁ hP1_prob hlaw₁
  have hrn_sq_eq : r_n ^ 2 * ((1 / 4 : ℝ) * Real.exp (-(1 / 2 : ℝ))) =
      C_low * (n : ℝ) ^ (-(2 * s / (1 + 2 * κ + 2 * s))) := by
    have hpow2 : ((n : ℝ) ^ (-(s / (1 + 2 * κ + 2 * s)))) ^ 2 =
        (n : ℝ) ^ (-(2 * s / (1 + 2 * κ + 2 * s))) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (-(s / (1 + 2 * κ + 2 * s)))) 2,
        ← Real.rpow_mul hn_pos.le, Nat.cast_ofNat]
      congr 1; ring
    dsimp only [r_n, C_low]
    rw [mul_pow, hpow2]
    ring
  calc ENNReal.ofReal (C_low * (n : ℝ) ^ (-(2 * s / (1 + 2 * κ + 2 * s))))
      = ENNReal.ofReal (r_n ^ 2 * ((1 / 4 : ℝ) * Real.exp (-(1 / 2 : ℝ)))) := by rw [hrn_sq_eq]
    _ ≤ ENNReal.ofReal (r_n ^ 2 * max (Q₀.real E₀) (Q₁.real E₁)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h_bh (sq_nonneg _))
    _ = max (ENNReal.ofReal (r_n ^ 2 * Q₀.real E₀)) (ENNReal.ofReal (r_n ^ 2 * Q₁.real E₁)) := by
        rw [mul_max_of_nonneg _ _ (sq_nonneg _), ENNReal.ofReal_mono.map_max]
    _ ≤ max (∫⁻ p, ENNReal.ofReal ((f_hat (Yobs p) - f₀ x) ^ 2) ∂P₀)
          (∫⁻ p, ENNReal.ofReal ((f_hat (Yobs p) - f₁ x) ^ 2) ∂P₁) := max_le_max hmk0 hmk1

/-- **Theorem 4.3 (`\label{th:lower-bounds-estimators}`), unconditional `ℝ≥0∞`-valued minimax MSE
lower bound**: under `AssumptionB1`, over all measurable $n$-sample estimators and all admissible
stationary $\alpha$-mixing multiplicative measurement-error processes with $f_X \in
\mathcal{F}_{x,r}(A, s)$, the minimax mean squared error at $x > 0$ is at least
$C_{\mathrm{low}} n^{-2s / (1 + 2\kappa + 2s)}$ for all $n \ge 1$. -/
theorem minimax_mse_lower_bound {g : ℝ → ℝ} {κ c C D x r A s : ℝ}
    (hB1 : AssumptionB1 g κ c C D) (hx : 0 < x) (hr : 1 < r) (hA : 0 < A) (hs : 0 < s) :
    ∃ C_low > 0, ∀ n : ℕ, 1 ≤ n →
      ENNReal.ofReal (C_low * (n : ℝ) ^ (-(2 * s / (1 + 2 * κ + 2 * s)))) ≤
        ⨅ (f_hat : {f : (Fin n → ℝ) → ℝ // Measurable f}),
          ⨆ (M : {M : Σ (Ω : Type) (_ : MeasurableSpace Ω),
              Measure Ω × (ℕ → Ω → ℝ) × (ℕ → Ω → ℝ) × (ℝ → ℝ) //
              let _ := M.2.1
              M.2.2.2.2.2 ∈ localHolderDensityClass x r A s ∧
              IsAlphaMixingMultErrorProcess M.2.2.1 M.2.2.2.1 M.2.2.2.2.1
                M.2.2.2.2.2 g}),
            let _ := M.1.2.1
            ∫⁻ ω, ENNReal.ofReal
              ((f_hat.1 (fun i : Fin n ↦ M.1.2.2.2.1 i.1 ω * M.1.2.2.2.2.1 i.1 ω) -
                M.1.2.2.2.2.2 x) ^ 2) ∂M.1.2.2.1 := by
  obtain ⟨C_low, hClow_pos, hcore⟩ := minimax_two_hypotheses_core hB1 hx hr hA hs
  refine ⟨C_low, hClow_pos, fun n hn ↦ ?_⟩
  obtain ⟨f₀, f₁, P₀, P₁, X₀, U₀, X₁, U₁, hf₀, hf₁, hproc₀, hproc₁, _, _, hbound⟩ :=
    hcore n hn
  refine le_iInf fun f_hat ↦ ?_
  let M_type := {M : Σ (Ω : Type) (_ : MeasurableSpace Ω),
      Measure Ω × (ℕ → Ω → ℝ) × (ℕ → Ω → ℝ) × (ℝ → ℝ) //
      let _ := M.2.1
      M.2.2.2.2.2 ∈ localHolderDensityClass x r A s ∧
      IsAlphaMixingMultErrorProcess M.2.2.1 M.2.2.2.1 M.2.2.2.2.1 M.2.2.2.2.2 g}
  let risk : M_type → ℝ≥0∞ := fun M ↦
    let _ := M.1.2.1
    ∫⁻ ω, ENNReal.ofReal
      ((f_hat.1 (fun i : Fin n ↦ M.1.2.2.2.1 i.1 ω * M.1.2.2.2.2.1 i.1 ω) -
        M.1.2.2.2.2.2 x) ^ 2) ∂M.1.2.2.1
  let M₀ : M_type :=
    ⟨⟨(ℕ → ℝ) × (ℕ → ℝ), inferInstance, P₀, X₀, U₀, f₀⟩, hf₀, hproc₀⟩
  let M₁ : M_type :=
    ⟨⟨(ℕ → ℝ) × (ℕ → ℝ), inferInstance, P₁, X₁, U₁, f₁⟩, hf₁, hproc₁⟩
  exact (hbound f_hat.1 f_hat.2).trans (max_le (le_iSup risk M₀) (le_iSup risk M₁))

/-- **Theorem 4.3 (`\label{th:lower-bounds-estimators}`), two-hypotheses i.i.d. witness lower
bound**: under `AssumptionB1`, for any $n \ge 1$ there exist explicit densities
$f_0, f_1 \in \mathcal{F}_{x,r}(A, s)$ and admissible i.i.d. stationary $\alpha$-mixing
measurement-error models such that every measurable estimator with integrable squared errors under
both hypotheses has worst-case Bochner MSE at least
$C_{\mathrm{low}} n^{-2s / (1 + 2\kappa + 2s)}$. -/
theorem two_hypotheses_pointwise_mse_lower_bound {g : ℝ → ℝ} {κ c C D x r A s : ℝ}
    (hB1 : AssumptionB1 g κ c C D) (hx : 0 < x) (hr : 1 < r) (hA : 0 < A) (hs : 0 < s) :
    ∃ C_low > 0, ∀ n : ℕ, 1 ≤ n →
      ∃ f₀ f₁ : ℝ → ℝ,
        ∃ (P₀ P₁ : Measure ((ℕ → ℝ) × (ℕ → ℝ))) (X₀ U₀ X₁ U₁ : ℕ → (ℕ → ℝ) × (ℕ → ℝ) → ℝ),
          f₀ ∈ localHolderDensityClass x r A s ∧
          f₁ ∈ localHolderDensityClass x r A s ∧
          IsAlphaMixingMultErrorProcess P₀ X₀ U₀ f₀ g ∧
          IsAlphaMixingMultErrorProcess P₁ X₁ U₁ f₁ g ∧
          (∀ k ≥ 1, natProcessAlphaMixing X₀ P₀ k = 0 ∧
            natProcessAlphaMixing U₀ P₀ k = 0 ∧
            natProcessAlphaMixing (fun j ω ↦ X₀ j ω * U₀ j ω) P₀ k = 0) ∧
          (∀ k ≥ 1, natProcessAlphaMixing X₁ P₁ k = 0 ∧
            natProcessAlphaMixing U₁ P₁ k = 0 ∧
            natProcessAlphaMixing (fun j ω ↦ X₁ j ω * U₁ j ω) P₁ k = 0) ∧
          ∀ f_hat : (Fin n → ℝ) → ℝ, Measurable f_hat →
            Integrable (fun ω ↦
              (f_hat (fun i : Fin n ↦ X₀ i.1 ω * U₀ i.1 ω) - f₀ x) ^ 2) P₀ →
            Integrable (fun ω ↦
              (f_hat (fun i : Fin n ↦ X₁ i.1 ω * U₁ i.1 ω) - f₁ x) ^ 2) P₁ →
            C_low * (n : ℝ) ^ (-(2 * s / (1 + 2 * κ + 2 * s))) ≤
              max (∫ ω, (f_hat (fun i : Fin n ↦ X₀ i.1 ω * U₀ i.1 ω) - f₀ x) ^ 2 ∂P₀)
                  (∫ ω, (f_hat (fun i : Fin n ↦ X₁ i.1 ω * U₁ i.1 ω) - f₁ x) ^ 2 ∂P₁) := by
  obtain ⟨C_low, hClow_pos, hcore⟩ := minimax_two_hypotheses_core hB1 hx hr hA hs
  refine ⟨C_low, hClow_pos, fun n hn ↦ ?_⟩
  obtain ⟨f₀, f₁, P₀, P₁, X₀, U₀, X₁, U₁, hf₀, hf₁, hproc₀, hproc₁, hmix₀, hmix₁, hbound⟩ :=
    hcore n hn
  refine ⟨f₀, f₁, P₀, P₁, X₀, U₀, X₁, U₁, hf₀, hf₁, hproc₀, hproc₁, hmix₀, hmix₁,
    fun f_hat hf_hat hint₀ hint₁ ↦ ?_⟩
  have h_nn₀ : 0 ≤ ∫ ω, (f_hat (fun i : Fin n ↦ X₀ i.1 ω * U₀ i.1 ω) - f₀ x) ^ 2 ∂P₀ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have h_nn₁ : 0 ≤ ∫ ω, (f_hat (fun i : Fin n ↦ X₁ i.1 ω * U₁ i.1 ω) - f₁ x) ^ 2 ∂P₁ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hle_ofReal : ENNReal.ofReal (C_low * (n : ℝ) ^ (-(2 * s / (1 + 2 * κ + 2 * s)))) ≤
      ENNReal.ofReal (max
        (∫ ω, (f_hat (fun i : Fin n ↦ X₀ i.1 ω * U₀ i.1 ω) - f₀ x) ^ 2 ∂P₀)
        (∫ ω, (f_hat (fun i : Fin n ↦ X₁ i.1 ω * U₁ i.1 ω) - f₁ x) ^ 2 ∂P₁)) := by
    rw [ENNReal.ofReal_mono.map_max,
      ofReal_integral_eq_lintegral_ofReal hint₀ (.of_forall fun _ ↦ sq_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hint₁ (.of_forall fun _ ↦ sq_nonneg _)]
    exact hbound f_hat hf_hat
  exact (ENNReal.ofReal_le_ofReal_iff (le_max_of_le_left h_nn₀)).mp hle_ofReal

/-- **Theorem 4.3 (`\label{th:lower-bounds-estimators}`), `ℝ`-valued Bochner minimax MSE lower
bound over uniformly bounded measurable estimators**: for uniformly bounded measurable estimators
(for which worst-case MSE is uniformly bounded above over $\mathcal{F}_{x,r}(A, s)$), the
$\mathbb{R}$-valued Bochner `iInf`/`iSup` minimax MSE is at least
$C_{\mathrm{low}} n^{-2s / (1 + 2\kappa + 2s)}$ for all $n \ge 1$. -/
theorem minimax_mse_lower_bound_bdd {g : ℝ → ℝ} {κ c C D x r A s : ℝ}
    (hB1 : AssumptionB1 g κ c C D) (hx : 0 < x) (hr : 1 < r) (hA : 0 < A) (hs : 0 < s) :
    ∃ C_low > 0, ∀ n : ℕ, 1 ≤ n →
      C_low * (n : ℝ) ^ (-(2 * s / (1 + 2 * κ + 2 * s))) ≤
        ⨅ (f_hat : {f : (Fin n → ℝ) → ℝ // Measurable f ∧ ∃ B_est : ℝ, ∀ y, |f y| ≤ B_est}),
          ⨆ (M : {M : Σ (Ω : Type) (_ : MeasurableSpace Ω),
              Measure Ω × (ℕ → Ω → ℝ) × (ℕ → Ω → ℝ) × (ℝ → ℝ) //
              let _ := M.2.1
              M.2.2.2.2.2 ∈ localHolderDensityClass x r A s ∧
              IsAlphaMixingMultErrorProcess M.2.2.1 M.2.2.2.1 M.2.2.2.2.1
                M.2.2.2.2.2 g}),
            let _ := M.1.2.1
            ∫ ω, (f_hat.1 (fun i : Fin n ↦ M.1.2.2.2.1 i.1 ω * M.1.2.2.2.2.1 i.1 ω) -
              M.1.2.2.2.2.2 x) ^ 2 ∂M.1.2.2.1 := by
  obtain ⟨M₀, hM₀_pos, hM₀_bdd⟩ := localHolderDensityClass_uniform_bound hx hr hA hs
  have hx_mem : x ∈ Set.Icc (r⁻¹ * x) (r * x) :=
    ⟨mul_le_of_le_one_left hx.le (inv_le_one_of_one_le₀ hr.le),
      le_mul_of_one_le_left hx.le hr.le⟩
  obtain ⟨C_low, hClow_pos, h2⟩ :=
    two_hypotheses_pointwise_mse_lower_bound hB1 hx hr hA hs
  refine ⟨C_low, hClow_pos, fun n hn ↦ ?_⟩
  obtain ⟨f₀, f₁, P₀, P₁, X₀, U₀, X₁, U₁, hf₀, hf₁, hproc₀, hproc₁, _, _, hbound⟩ := h2 n hn
  have : Nonempty
      {f : (Fin n → ℝ) → ℝ // Measurable f ∧ ∃ B_est : ℝ, ∀ y, |f y| ≤ B_est} :=
    ⟨⟨fun _ ↦ 0, measurable_const, 0, fun _ ↦ by simp⟩⟩
  refine le_ciInf fun f_hat ↦ ?_
  obtain ⟨hf_meas, B_est, hB_est⟩ := f_hat.2
  let M_type := {M : Σ (Ω : Type) (_ : MeasurableSpace Ω),
      Measure Ω × (ℕ → Ω → ℝ) × (ℕ → Ω → ℝ) × (ℝ → ℝ) //
      let _ := M.2.1
      M.2.2.2.2.2 ∈ localHolderDensityClass x r A s ∧
      IsAlphaMixingMultErrorProcess M.2.2.1 M.2.2.2.1 M.2.2.2.2.1 M.2.2.2.2.2 g}
  let risk : M_type → ℝ := fun M ↦
    let _ := M.1.2.1
    ∫ ω, (f_hat.1 (fun i : Fin n ↦ M.1.2.2.2.1 i.1 ω * M.1.2.2.2.2.1 i.1 ω) -
      M.1.2.2.2.2.2 x) ^ 2 ∂M.1.2.2.1
  have h_integrable_and_le : ∀ (M : M_type),
      let _ := M.1.2.1
      Integrable (fun ω ↦ (f_hat.1 (fun i : Fin n ↦ M.1.2.2.2.1 i.1 ω * M.1.2.2.2.2.1 i.1 ω) -
        M.1.2.2.2.2.2 x) ^ 2) M.1.2.2.1 ∧
      risk M ≤ (B_est + M₀) ^ 2 := by
    intro M
    let _ : MeasurableSpace M.1.1 := M.1.2.1
    have hM_cls := M.2.1
    have hM_proc := M.2.2
    have : IsProbabilityMeasure M.1.2.2.1 := hM_proc.1
    have hfX_nn := (mem_localHolderDensityClass_iff.mp hM_cls).2.1 x
    have hfX_le : M.1.2.2.2.2.2 x ≤ M₀ := hM₀_bdd M.1.2.2.2.2.2 hM_cls x hx_mem
    have hY_meas : Measurable (fun ω (i : Fin n) ↦ M.1.2.2.2.1 i.1 ω * M.1.2.2.2.2.1 i.1 ω) :=
      Measurable.of_eval fun i ↦ (hM_proc.2.1 i.1).mul (hM_proc.2.2.1 i.1)
    have h_fn_meas : Measurable (fun ω ↦
        (f_hat.1 (fun i : Fin n ↦ M.1.2.2.2.1 i.1 ω * M.1.2.2.2.2.1 i.1 ω) -
          M.1.2.2.2.2.2 x) ^ 2) :=
      ((hf_meas.comp hY_meas).sub measurable_const).pow_const 2
    have h_pt_le : ∀ ω,
        ‖(f_hat.1 (fun i : Fin n ↦ M.1.2.2.2.1 i.1 ω * M.1.2.2.2.2.1 i.1 ω) -
          M.1.2.2.2.2.2 x) ^ 2‖ ≤ (B_est + M₀) ^ 2 := fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      have hB_nn : 0 ≤ B_est := (abs_nonneg _).trans (hB_est (fun _ ↦ 0))
      refine sq_le_sq'
        (le_trans (neg_nonpos.mpr (add_nonneg hB_nn hM₀_pos.le)) (abs_nonneg _)) ?_
      · calc |f_hat.1 (fun i : Fin n ↦ M.1.2.2.2.1 i.1 ω * M.1.2.2.2.2.1 i.1 ω) -
              M.1.2.2.2.2.2 x|
            ≤ |f_hat.1 _| + |M.1.2.2.2.2.2 x| := abs_sub _ _
          _ ≤ B_est + M₀ := add_le_add (hB_est _) ((abs_of_nonneg hfX_nn).trans_le hfX_le)
    have h_int : Integrable (fun ω ↦
        (f_hat.1 (fun i : Fin n ↦ M.1.2.2.2.1 i.1 ω * M.1.2.2.2.2.1 i.1 ω) -
          M.1.2.2.2.2.2 x) ^ 2) M.1.2.2.1 :=
      (integrable_const ((B_est + M₀) ^ 2)).mono' h_fn_meas.aestronglyMeasurable
        (.of_forall h_pt_le)
    refine ⟨h_int, ?_⟩
    dsimp only [risk]
    calc ∫ ω, (f_hat.1 (fun i : Fin n ↦ M.1.2.2.2.1 i.1 ω * M.1.2.2.2.2.1 i.1 ω) -
            M.1.2.2.2.2.2 x) ^ 2 ∂M.1.2.2.1
        ≤ ∫ _, (B_est + M₀) ^ 2 ∂M.1.2.2.1 :=
          integral_mono h_int (integrable_const _) fun ω ↦ by
            simpa only [Real.norm_of_nonneg (sq_nonneg _)] using h_pt_le ω
      _ = (B_est + M₀) ^ 2 := by simp
  have hbdd : BddAbove (Set.range risk) := by
    refine ⟨(B_est + M₀) ^ 2, ?_⟩
    rintro _ ⟨M, rfl⟩
    exact (h_integrable_and_le M).2
  let M₀_w : M_type := ⟨⟨(ℕ → ℝ) × (ℕ → ℝ), inferInstance, P₀, X₀, U₀, f₀⟩, hf₀, hproc₀⟩
  let M₁_w : M_type := ⟨⟨(ℕ → ℝ) × (ℕ → ℝ), inferInstance, P₁, X₁, U₁, f₁⟩, hf₁, hproc₁⟩
  have hint₀ := (h_integrable_and_le M₀_w).1
  have hint₁ := (h_integrable_and_le M₁_w).1
  exact (hbound f_hat.1 hf_meas hint₀ hint₁).trans
    (max_le (le_ciSup hbdd M₀_w) (le_ciSup hbdd M₁_w))

end MinimaxLowerBounds

end Papers.arxiv_2403_13410
