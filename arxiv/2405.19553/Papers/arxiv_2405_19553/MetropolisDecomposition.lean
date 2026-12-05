module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holden Lee, Matheau Santana-Gijzen,
   "Convergence Bounds for Sequential Monte Carlo on Multimodal Distributions using Soft
   Decomposition", arXiv:2405.19553, https://arxiv.org/abs/2405.19553. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.CarreDuChamp
public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import Papers.arxiv_2405_19553.LpNormTools

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Papers.arxiv_2405_19553.PoissonSemigroup

/-!
# Metropolis–Hastings Soft-Decomposition Example (`Proposition \ref{MH:assumptions}`)

This module formalizes the Metropolis–Hastings subsection of Section 3.1 of Holden Lee &
Matheau Santana-Gijzen (`arXiv:2405.19553`, `main.tex:533–558`), verifying Condition (2) of
`Assumption \ref{a}` on `PaperLib`'s canonical `ProbabilityTheory.mhKernel` and
`ProbabilityTheory.mhAcceptProb` over an arbitrary measurable space `E` with `σ`-finite reference
measure `ν`:

- `neg_inner_mhKernel_eq_flux`: expresses the Dirichlet form of `mhKernel ν π q` against
  `ν.withDensity π` via the flux `min (π x * q x y) (π y * q y x)`.
- `mhKernel_generator_mixture_le`: proves
  `⟨f, (Q - I) f⟩_π ≤ ∑ k, w k * ⟨f, (Q_k - I) f⟩_{π_k}` for a finite mixture density
  `π = ∑ k, w k • π_k` with shared proposal density `q`, using pointwise superadditivity of `min`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal BigOperators

namespace Papers.arxiv_2405_19553

/-! ### Metropolis–Hastings Chains (`Proposition \ref{MH:assumptions}`) -/

section MetropolisHastingsDecomposition

/-- Dirichlet-form `compProd` identity for a general finite measure `μ` and reversible Markov kernel
`κ`: `-⟨f, (κ - I) f⟩_μ = (1 / 2) ∫ (f x - f y)² d(μ ⊗ₘ κ)`. -/
private lemma neg_inner_markovDiffGenerator_eq_compProd {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (κ : Kernel E E) [IsMarkovKernel κ]
    (hrev : κ.IsReversible μ) {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    -(∫ x, f x * markovDiffGenerator κ f x ∂μ) =
      (1 / 2 : ℝ) * ∫ p : E × E, (f p.1 - f p.2) ^ 2 ∂(μ ⊗ₘ κ) := by
  by_cases hμ0 : μ Set.univ = 0
  · have hμz : μ = 0 := Measure.measure_univ_eq_zero.mp hμ0
    simp [hμz]
  · let c : ℝ≥0∞ := (μ Set.univ)⁻¹
    have hc_pos : c ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top μ Set.univ)
    have hc_top : c ≠ ⊤ := ENNReal.inv_ne_top.mpr hμ0
    have hc_real_pos : 0 < c.toReal := ENNReal.toReal_pos hc_pos hc_top
    let μ1 : Measure E := c • μ
    have : IsProbabilityMeasure μ1 :=
      ⟨by simp [μ1, c, ENNReal.inv_mul_cancel hμ0 (measure_ne_top μ Set.univ)]⟩
    have hrev1 : κ.IsReversible μ1 := isReversible_smul_measure hrev c
    have h1 := integral_compProd_sub_mul_sub_eq hrev1 hf hf
    have hsq : (fun p : E × E ↦ (f p.1 - f p.2) * (f p.1 - f p.2)) =
        fun p ↦ (f p.1 - f p.2) ^ 2 := by ext p; ring
    rw [hsq] at h1
    have hcp_smul : μ1 ⊗ₘ κ = c • (μ ⊗ₘ κ) := by
      ext s hs
      rw [Measure.compProd_apply hs, smul_apply, Measure.compProd_apply hs, lintegral_smul_measure]
    rw [hcp_smul, integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul] at h1
    have hcancel : ∫ p : E × E, (f p.1 - f p.2) ^ 2 ∂(μ ⊗ₘ κ) =
        -2 * ∫ x, f x * markovDiffGenerator κ f x ∂μ := by
      apply mul_left_cancel₀ hc_real_pos.ne'
      linarith
    linarith

/-- Canonical Dirichlet-form flux representation for `ProbabilityTheory.mhKernel` on a general
measurable space `E` with `σ`-finite reference measure `ν` (`main.tex:550–552`):
`-(∫ x, f x * (mhKernel ν π q - I) f x ∂(ν.withDensity π)) =
  (1 / 2) * ∫ x, ∫ y, (f x - f y)² * (min (π x * q x y) (π y * q y x)).toReal ∂ν ∂ν`. -/
theorem neg_inner_mhKernel_eq_flux {E : Type*} [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν]
    {π : E → ℝ≥0∞} {q : E → E → ℝ≥0∞}
    (hπ_meas : Measurable π) (hq_meas : Measurable (Function.uncurry q))
    (hπ_top : ∀ x, π x ≠ ⊤) (hq_top : ∀ x y, q x y ≠ ⊤)
    (hπ_int : ∫⁻ x, π x ∂ν ≠ ⊤)
    (hprob : ∀ x, ∫⁻ y, q x y ∂ν = 1)
    {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    -(∫ x, f x * markovDiffGenerator (mhKernel ν π q) f x ∂(ν.withDensity π)) =
      (1 / 2 : ℝ) *
        ∫ x, ∫ y, (f x - f y) ^ 2 *
          (min (π x * q x y) (π y * q y x)).toReal ∂ν ∂ν := by
  have : IsMarkovKernel (mhKernel ν π q) := isMarkovKernel_mhKernel ν hπ_meas hq_meas hprob
  have : IsFiniteMeasure (ν.withDensity π) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hπ_int.lt_top⟩
  have hrev := isReversible_mhKernel ν hπ_meas hq_meas hπ_top hq_top
  rw [neg_inner_markovDiffGenerator_eq_compProd (ν.withDensity π) (mhKernel ν π q) hrev hf]
  congr 1
  have hbm_sq : IsBoundedMeasurable (fun p : E × E ↦ (f p.1 - f p.2) ^ 2) := by
    obtain ⟨M, hM⟩ := hf.exists_abs_le
    refine ⟨((hf.measurable.comp measurable_fst).sub
      (hf.measurable.comp measurable_snd)).pow_const 2, (2 * M) ^ 2, fun p ↦ ?_⟩
    rw [abs_of_nonneg (sq_nonneg _)]
    have hab : |f p.1 - f p.2| ≤ 2 * M := by
      calc |f p.1 - f p.2| ≤ |f p.1| + |f p.2| := abs_sub _ _
        _ ≤ M + M := add_le_add (hM p.1) (hM p.2)
        _ = 2 * M := by ring
    nlinarith [abs_nonneg (f p.1 - f p.2), sq_abs (f p.1 - f p.2)]
  rw [Measure.integral_compProd hbm_sq.integrable_finite]
  have hinner : ∀ x : E,
      ∫ y, (f x - f y) ^ 2 ∂(mhKernel ν π q x) =
        ∫ y, (f x - f y) ^ 2 * (q x y * mhAcceptProb π q x y).toReal ∂ν := fun x ↦ by
    rw [mhKernel_apply ν hπ_meas hq_meas hq_top x]
    have hbm_y : IsBoundedMeasurable (fun y ↦ (f x - f y) ^ 2) :=
      ((isBoundedMeasurable_const (f x)).sub hf).pow 2
    have hacc_fin : IsFiniteMeasure ((ν.withDensity (q x)).withDensity (mhAcceptProb π q x)) := by
      refine ⟨?_⟩
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        lintegral_withDensity_eq_lintegral_mul ν hq_meas.of_uncurry_left
          (measurable_uncurry_mhAcceptProb hπ_meas hq_meas).of_uncurry_left]
      calc ∫⁻ y, q x y * mhAcceptProb π q x y ∂ν
          ≤ ∫⁻ y, q x y * 1 ∂ν := lintegral_mono fun y ↦
            mul_le_mul_right (mhAcceptProb_le_one π q x y) _
        _ = 1 := by simp [hprob x]
        _ < ⊤ := ENNReal.one_lt_top
    have hrej_le1 : acceptRejectRejectionProb (proposalDensityKernel ν q)
        (mhAcceptProb π q) x ≤ 1 := by
      have : IsMarkovKernel (proposalDensityKernel ν q) :=
        isMarkovKernel_proposalDensityKernel ν hq_meas hprob
      rw [acceptRejectRejectionProb_apply]
      calc ∫⁻ y, (1 - mhAcceptProb π q x y) ∂(proposalDensityKernel ν q x)
          ≤ ∫⁻ _y, (1 : ℝ≥0∞) ∂(proposalDensityKernel ν q x) := lintegral_mono fun _ ↦ tsub_le_self
        _ = 1 := by simp
    have hrej_fin : IsFiniteMeasure
        (acceptRejectRejectionProb (proposalDensityKernel ν q) (mhAcceptProb π q) x •
          Measure.dirac x) := by
      refine ⟨?_⟩
      simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
      exact lt_of_le_of_lt hrej_le1 ENNReal.one_lt_top
    have hdirac_zero : ∫ y, (f x - f y) ^ 2 ∂(Measure.dirac x) = 0 := by
      rw [integral_dirac' _ x hbm_y.measurable.stronglyMeasurable]
      simp
    rw [integral_add_measure hbm_y.integrable_finite hbm_y.integrable_finite,
      integral_smul_measure, hdirac_zero, smul_zero, add_zero]
    have hwd : (ν.withDensity (q x)).withDensity (mhAcceptProb π q x) =
        ν.withDensity (fun y ↦ q x y * mhAcceptProb π q x y) := by
      ext s hs
      rw [withDensity_apply _ hs, withDensity_apply _ hs,
        setLIntegral_withDensity_eq_setLIntegral_mul ν hq_meas.of_uncurry_left
          (measurable_uncurry_mhAcceptProb hπ_meas hq_meas).of_uncurry_left hs]
      rfl
    rw [hwd]
    have hm_prod : Measurable (fun y ↦ q x y * mhAcceptProb π q x y) :=
      hq_meas.of_uncurry_left.mul (measurable_uncurry_mhAcceptProb hπ_meas hq_meas).of_uncurry_left
    have hae_top : ∀ᵐ y ∂ν, q x y * mhAcceptProb π q x y < ⊤ :=
      ae_of_all _ fun y ↦
        ENNReal.mul_lt_top (hq_top x y).lt_top (mhAcceptProb_ne_top π q x y).lt_top
    rw [integral_withDensity_eq_integral_toReal_smul hm_prod hae_top]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp [smul_eq_mul, mul_comm]
  simp_rw [hinner]
  rw [integral_withDensity_eq_integral_toReal_smul hπ_meas (ae_of_all _ fun x ↦ (hπ_top x).lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  have hflux : (π x).toReal * (q x y * mhAcceptProb π q x y).toReal =
      (min (π x * q x y) (π y * q y x)).toReal := by
    rw [← ENNReal.toReal_mul, ← mul_assoc,
      mul_mhAcceptProb_eq_min (ENNReal.mul_ne_top (hπ_top x) (hq_top x y))]
  calc (π x).toReal * ((f x - f y) ^ 2 * (q x y * mhAcceptProb π q x y).toReal)
      = (f x - f y) ^ 2 * ((π x).toReal * (q x y * mhAcceptProb π q x y).toReal) := by ring
    _ = (f x - f y) ^ 2 * (min (π x * q x y) (π y * q y x)).toReal := by rw [hflux]

/-- Pointwise superadditivity of `min` for finite mixtures in `ℝ≥0∞`:
`∑ k, w_k * min (a_k, b_k) ≤ min (∑ k, w_k * a_k, ∑ k, w_k * b_k)`. -/
private lemma sum_mul_min_le_min_sum {M : ℕ} (w a b : Fin M → ℝ≥0∞) :
    (∑ k : Fin M, w k * min (a k) (b k)) ≤
      min (∑ k : Fin M, w k * a k) (∑ k : Fin M, w k * b k) :=
  le_min (Finset.sum_le_sum fun _ _ ↦ mul_le_mul_right (min_le_left _ _) _)
    (Finset.sum_le_sum fun _ _ ↦ mul_le_mul_right (min_le_right _ _) _)

/-- **Metropolis–Hastings Soft Decomposition (`Proposition \ref{MH:assumptions}`,
`main.tex:539–558`)**:
on a general measurable space `E` with `σ`-finite reference measure `ν`, let
`π(x) = ∑ k, ENNReal.ofReal (w k) * πComp k x` be a finite mixture of normalized probability
densities (`∫⁻ πComp k dν = 1`, `w k ≥ 0`, `∑ w k = 1`) and let `q` be a shared normalized
proposal density (`∫⁻ q x y dν = 1`). Writing `μ_k = ν.withDensity (πComp k)` and
`μ = ν.withDensity π = mixtureMeasure w μ_k`, the Metropolis–Hastings generators
`L = mhKernel ν π q - I` and `L_k = mhKernel ν (πComp k) q - I` satisfy Condition (2) of
`Assumption \ref{a}`:
`⟨f, L f⟩_μ ≤ ∑ k, w k * ⟨f, L_k f⟩_{μ_k}`. -/
theorem mhKernel_generator_mixture_le {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [SigmaFinite ν] {M : ℕ} {w : Fin M → ℝ} (hw_nn : ∀ k, 0 ≤ w k)
    {πComp : Fin M → E → ℝ≥0∞}
    (hπ_meas : ∀ k, Measurable (πComp k))
    (hπ_top : ∀ k x, πComp k x ≠ ⊤)
    (hπ_int : ∀ k, ∫⁻ x, πComp k x ∂ν ≠ ⊤)
    {q : E → E → ℝ≥0∞} (hq_meas : Measurable (Function.uncurry q))
    (hq_top : ∀ x y, q x y ≠ ⊤)
    (hprob : ∀ x, ∫⁻ y, q x y ∂ν = 1)
    {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    let π : E → ℝ≥0∞ := fun x ↦ ∑ k : Fin M, ENNReal.ofReal (w k) * πComp k x
    ∫ x, f x * markovDiffGenerator (mhKernel ν π q) f x ∂(ν.withDensity π) ≤
      ∑ k : Fin M, w k *
        ∫ x, f x * markovDiffGenerator (mhKernel ν (πComp k) q) f x
          ∂(ν.withDensity (πComp k)) := by
  intro π
  have hπ_mix_meas : Measurable π :=
    Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul (hπ_meas k)
  have hπ_mix_top : ∀ x, π x ≠ ⊤ := fun x ↦
    ENNReal.sum_ne_top.mpr fun k _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hπ_top k x)
  have hπ_mix_int : ∫⁻ x, π x ∂ν ≠ ⊤ := by
    have hsum : ∫⁻ x, π x ∂ν = ∑ k : Fin M, ∫⁻ x, ENNReal.ofReal (w k) * πComp k x ∂ν := by
      dsimp only [π]
      exact lintegral_finsetSum Finset.univ fun k _ ↦ measurable_const.mul (hπ_meas k)
    rw [hsum]
    refine ENNReal.sum_ne_top.mpr fun k _ ↦ ?_
    rw [lintegral_const_mul _ (hπ_meas k)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hπ_int k)
  suffices hdir :
      ∑ k : Fin M, w k *
          (-(∫ x, f x * markovDiffGenerator (mhKernel ν (πComp k) q) f x
              ∂(ν.withDensity (πComp k)))) ≤
        -(∫ x, f x * markovDiffGenerator (mhKernel ν π q) f x ∂(ν.withDensity π)) by
    simp only [mul_neg, Finset.sum_neg_distrib] at hdir
    linarith
  rw [neg_inner_mhKernel_eq_flux ν hπ_mix_meas hq_meas hπ_mix_top hq_top hπ_mix_int hprob hf]
  have hcomp_dir : ∀ k : Fin M,
      -(∫ x, f x * markovDiffGenerator (mhKernel ν (πComp k) q) f x
          ∂(ν.withDensity (πComp k))) =
        (1 / 2 : ℝ) * ∫ x, ∫ y, (f x - f y) ^ 2 *
          (min (πComp k x * q x y) (πComp k y * q y x)).toReal ∂ν ∂ν := fun k ↦
    neg_inner_mhKernel_eq_flux ν (hπ_meas k) hq_meas (hπ_top k) hq_top (hπ_int k) hprob hf
  simp_rw [hcomp_dir, ← mul_assoc, mul_comm _ (1 / 2 : ℝ), mul_assoc, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  obtain ⟨Mf0, hMf0⟩ := hf.exists_abs_le
  let Mf : ℝ := max Mf0 0
  have hMf : ∀ x, |f x| ≤ Mf := fun x ↦ (hMf0 x).trans (le_max_left _ _)
  have hMf_nn : 0 ≤ Mf := le_max_right _ _
  have hflux_int : ∀ (ρ : E → ℝ≥0∞), Measurable ρ → (∀ x, ρ x ≠ ⊤) → (∫⁻ x, ρ x ∂ν ≠ ⊤) →
      (∀ x, Integrable (fun y ↦ (f x - f y) ^ 2 * (min (ρ x * q x y) (ρ y * q y x)).toReal) ν) ∧
      Integrable (fun x ↦ ∫ y, (f x - f y) ^ 2 *
        (min (ρ x * q x y) (ρ y * q y x)).toReal ∂ν) ν := by
    intro ρ hρ_meas hρ_top hρ_int
    have hmin_meas : Measurable (fun p : E × E ↦
        (min (ρ p.1 * q p.1 p.2) (ρ p.2 * q p.2 p.1)).toReal) :=
      (((hρ_meas.comp measurable_fst).mul hq_meas).min
        ((hρ_meas.comp measurable_snd).mul (hq_meas.comp measurable_swap))).ennreal_toReal
    have hprod_meas : Measurable (fun p : E × E ↦
        (f p.1 - f p.2) ^ 2 * (min (ρ p.1 * q p.1 p.2) (ρ p.2 * q p.2 p.1)).toReal) :=
      (((hf.measurable.comp measurable_fst).sub (hf.measurable.comp measurable_snd)).pow_const
        2).mul hmin_meas
    have hbound : ∀ x y : E,
        ‖(f x - f y) ^ 2 * (min (ρ x * q x y) (ρ y * q y x)).toReal‖ ≤
          (2 * Mf) ^ 2 * ((ρ x).toReal * (q x y).toReal) := fun x y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)]
      have hsq : (f x - f y) ^ 2 ≤ (2 * Mf) ^ 2 := by
        have hab : |f x - f y| ≤ 2 * Mf :=
          (abs_sub _ _).trans (by linarith [hMf x, hMf y])
        nlinarith [abs_nonneg (f x - f y), sq_abs (f x - f y)]
      have hmin_le : (min (ρ x * q x y) (ρ y * q y x)).toReal ≤ (ρ x).toReal * (q x y).toReal := by
        rw [← ENNReal.toReal_mul]
        exact ENNReal.toReal_mono (ENNReal.mul_ne_top (hρ_top x) (hq_top x y)) (min_le_left _ _)
      exact mul_le_mul hsq hmin_le ENNReal.toReal_nonneg (sq_nonneg _)
    have hinner_int : ∀ x : E,
        Integrable (fun y ↦ (f x - f y) ^ 2 * (min (ρ x * q x y) (ρ y * q y x)).toReal) ν := by
      intro x
      refine ⟨(hprod_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y ↦
        mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)]
      calc ∫⁻ y, ENNReal.ofReal
              ((f x - f y) ^ 2 * (min (ρ x * q x y) (ρ y * q y x)).toReal) ∂ν
          ≤ ∫⁻ y, ENNReal.ofReal ((2 * Mf) ^ 2 * ((ρ x).toReal * (q x y).toReal)) ∂ν :=
            lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (by
              have hb := hbound x y
              rwa [Real.norm_eq_abs, abs_of_nonneg
                (mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)] at hb)
        _ = ENNReal.ofReal ((2 * Mf) ^ 2 * (ρ x).toReal) := by
            have hpt : ∀ y, ENNReal.ofReal ((2 * Mf) ^ 2 * ((ρ x).toReal * (q x y).toReal)) =
                ENNReal.ofReal ((2 * Mf) ^ 2 * (ρ x).toReal) * q x y := fun y ↦ by
              rw [← mul_assoc, ENNReal.ofReal_mul (by positivity),
                ENNReal.ofReal_toReal (hq_top x y)]
            simp_rw [hpt, lintegral_const_mul _ hq_meas.of_uncurry_left, hprob x, mul_one]
        _ < ⊤ := ENNReal.ofReal_lt_top
    refine ⟨hinner_int, ?_⟩
    have hmeas_out : Measurable (fun x ↦ ∫ y, (f x - f y) ^ 2 *
        (min (ρ x * q x y) (ρ y * q y x)).toReal ∂ν) :=
      hprod_meas.stronglyMeasurable.integral_prod_right.measurable
    refine ⟨hmeas_out.aestronglyMeasurable, ?_⟩
    have houter_le : ∀ x : E,
        ∫ y, (f x - f y) ^ 2 * (min (ρ x * q x y) (ρ y * q y x)).toReal ∂ν ≤
          (2 * Mf) ^ 2 * (ρ x).toReal := fun x ↦ by
      have hdom_int : Integrable (fun y ↦ (2 * Mf) ^ 2 * ((ρ x).toReal * (q x y).toReal)) ν := by
        refine ⟨(measurable_const.mul (measurable_const.mul
          hq_meas.of_uncurry_left.ennreal_toReal)).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y ↦ by positivity)]
        have hpt : ∀ y, ENNReal.ofReal ((2 * Mf) ^ 2 * ((ρ x).toReal * (q x y).toReal)) =
            ENNReal.ofReal ((2 * Mf) ^ 2 * (ρ x).toReal) * q x y := fun y ↦ by
          rw [← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (hq_top x y)]
        simp_rw [hpt, lintegral_const_mul _ hq_meas.of_uncurry_left, hprob x, mul_one]
        exact ENNReal.ofReal_lt_top
      calc ∫ y, (f x - f y) ^ 2 * (min (ρ x * q x y) (ρ y * q y x)).toReal ∂ν
          ≤ ∫ y, (2 * Mf) ^ 2 * ((ρ x).toReal * (q x y).toReal) ∂ν :=
            integral_mono (hinner_int x) hdom_int fun y ↦ by
              have hb := hbound x y
              rwa [Real.norm_eq_abs, abs_of_nonneg
                (mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)] at hb
        _ = (2 * Mf) ^ 2 * (ρ x).toReal * ∫ y, (q x y).toReal ∂ν := by
            simp_rw [← mul_assoc]; rw [integral_const_mul]
        _ = (2 * Mf) ^ 2 * (ρ x).toReal := by
            have hq_real : ∫ y, (q x y).toReal ∂ν = 1 := by
              rw [integral_toReal hq_meas.of_uncurry_left.aemeasurable
                (ae_of_all _ fun y ↦ (hq_top x y).lt_top), hprob x, ENNReal.toReal_one]
            rw [hq_real, mul_one]
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦
      integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)]
    calc ∫⁻ x, ENNReal.ofReal (∫ y, (f x - f y) ^ 2 *
            (min (ρ x * q x y) (ρ y * q y x)).toReal ∂ν) ∂ν
        ≤ ∫⁻ x, ENNReal.ofReal ((2 * Mf) ^ 2 * (ρ x).toReal) ∂ν :=
          lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (houter_le x)
      _ = ENNReal.ofReal ((2 * Mf) ^ 2) * ∫⁻ x, ρ x ∂ν := by
          have hpt : ∀ x, ENNReal.ofReal ((2 * Mf) ^ 2 * (ρ x).toReal) =
              ENNReal.ofReal ((2 * Mf) ^ 2) * ρ x := fun x ↦ by
            rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_toReal (hρ_top x)]
          simp_rw [hpt, lintegral_const_mul _ hρ_meas]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hρ_int.lt_top
  have hmix_int := hflux_int π hπ_mix_meas hπ_mix_top hπ_mix_int
  have hcomp_int := fun k ↦ hflux_int (πComp k) (hπ_meas k) (hπ_top k) (hπ_int k)
  have hint_sum_fn : ∀ (s : Finset (Fin M)) (g : Fin M → E → ℝ),
      (∀ i ∈ s, Integrable (g i) ν) → Integrable (fun z ↦ ∑ i ∈ s, g i z) ν := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hpt : (fun z ↦ ∑ i ∈ insert a s, g i z) =
          fun z ↦ g a z + ∑ i ∈ s, g i z := by
        ext z; exact Finset.sum_insert ha
      rw [hpt]
      exact (hg a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
  have hlhs_pull :
      ∑ k : Fin M, w k * ∫ x, ∫ y, (f x - f y) ^ 2 *
          (min (πComp k x * q x y) (πComp k y * q y x)).toReal ∂ν ∂ν =
      ∫ x, ∫ y, (f x - f y) ^ 2 *
        (∑ k : Fin M, w k * (min (πComp k x * q x y) (πComp k y * q y x)).toReal) ∂ν ∂ν := by
    have hstep1 : (∑ k : Fin M, w k * ∫ x, ∫ y, (f x - f y) ^ 2 *
          (min (πComp k x * q x y) (πComp k y * q y x)).toReal ∂ν ∂ν) =
        ∑ k : Fin M, ∫ x, w k * ∫ y, (f x - f y) ^ 2 *
          (min (πComp k x * q x y) (πComp k y * q y x)).toReal ∂ν ∂ν :=
      Finset.sum_congr rfl fun k _ ↦ (integral_const_mul _ _).symm
    rw [hstep1, ← integral_finsetSum Finset.univ fun k _ ↦ (hcomp_int k).2.const_mul (w k)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    have hstep2 : (∑ k : Fin M, w k * ∫ y, (f x - f y) ^ 2 *
          (min (πComp k x * q x y) (πComp k y * q y x)).toReal ∂ν) =
        ∑ k : Fin M, ∫ y, w k * ((f x - f y) ^ 2 *
          (min (πComp k x * q x y) (πComp k y * q y x)).toReal) ∂ν :=
      Finset.sum_congr rfl fun k _ ↦ (integral_const_mul _ _).symm
    rw [hstep2, ← integral_finsetSum Finset.univ fun k _ ↦ (hcomp_int k).1 x |>.const_mul (w k)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hlhs_pull]
  have hsum_inner_int : ∀ x : E,
      Integrable (fun y ↦ (f x - f y) ^ 2 *
        ∑ k : Fin M, w k * (min (πComp k x * q x y) (πComp k y * q y x)).toReal) ν := fun x ↦ by
    have hpt : (fun y ↦ (f x - f y) ^ 2 *
        ∑ k : Fin M, w k * (min (πComp k x * q x y) (πComp k y * q y x)).toReal) =
        fun y ↦ ∑ k : Fin M, w k * ((f x - f y) ^ 2 *
          (min (πComp k x * q x y) (πComp k y * q y x)).toReal) := by
      ext y; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hpt]
    exact hint_sum_fn Finset.univ
      (fun k y ↦ w k * ((f x - f y) ^ 2 *
        (min (πComp k x * q x y) (πComp k y * q y x)).toReal))
      fun k _ ↦ (hcomp_int k).1 x |>.const_mul (w k)
  have hsum_outer_int :
      Integrable (fun x ↦ ∫ y, (f x - f y) ^ 2 *
        ∑ k : Fin M, w k * (min (πComp k x * q x y) (πComp k y * q y x)).toReal ∂ν) ν := by
    have hpt : (fun x ↦ ∫ y, (f x - f y) ^ 2 *
        ∑ k : Fin M, w k * (min (πComp k x * q x y) (πComp k y * q y x)).toReal ∂ν) =
        fun x ↦ ∑ k : Fin M, w k * ∫ y, (f x - f y) ^ 2 *
          (min (πComp k x * q x y) (πComp k y * q y x)).toReal ∂ν := by
      ext x
      have hstep : (∑ k : Fin M, w k * ∫ y, (f x - f y) ^ 2 *
            (min (πComp k x * q x y) (πComp k y * q y x)).toReal ∂ν) =
          ∑ k : Fin M, ∫ y, w k * ((f x - f y) ^ 2 *
            (min (πComp k x * q x y) (πComp k y * q y x)).toReal) ∂ν :=
        Finset.sum_congr rfl fun k _ ↦ (integral_const_mul _ _).symm
      rw [hstep, ← integral_finsetSum Finset.univ fun k _ ↦ (hcomp_int k).1 x |>.const_mul (w k)]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hpt]
    exact hint_sum_fn Finset.univ
      (fun k x ↦ w k * ∫ y, (f x - f y) ^ 2 *
        (min (πComp k x * q x y) (πComp k y * q y x)).toReal ∂ν)
      fun k _ ↦ (hcomp_int k).2.const_mul (w k)
  refine integral_mono hsum_outer_int hmix_int.2 fun x ↦ ?_
  refine integral_mono (hsum_inner_int x) (hmix_int.1 x) fun y ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hmin_fin : min (π x * q x y) (π y * q y x) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (hπ_mix_top x) (hq_top x y)) (min_le_left _ _)
  have hterm_fin : ∀ k : Fin M,
      ENNReal.ofReal (w k) * min (πComp k x * q x y) (πComp k y * q y x) ≠ ⊤ := fun k ↦
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top (hπ_top k x) (hq_top x y)) (min_le_left _ _))
  have hlhs_toReal :
      (∑ k : Fin M, w k * (min (πComp k x * q x y) (πComp k y * q y x)).toReal) =
        (∑ k : Fin M, ENNReal.ofReal (w k) *
          min (πComp k x * q x y) (πComp k y * q y x)).toReal := by
    rw [ENNReal.toReal_sum fun k _ ↦ hterm_fin k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw_nn k)]
  rw [hlhs_toReal]
  refine ENNReal.toReal_mono hmin_fin ?_
  have hsum_xy : π x * q x y = ∑ k : Fin M, ENNReal.ofReal (w k) * (πComp k x * q x y) := by
    dsimp only [π]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hsum_yx : π y * q y x = ∑ k : Fin M, ENNReal.ofReal (w k) * (πComp k y * q y x) := by
    dsimp only [π]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum_xy, hsum_yx]
  exact sum_mul_min_le_min_sum (fun k ↦ ENNReal.ofReal (w k))
    (fun k ↦ πComp k x * q x y) (fun k ↦ πComp k y * q y x)

end MetropolisHastingsDecomposition

end Papers.arxiv_2405_19553
